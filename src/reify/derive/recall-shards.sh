#!/usr/bin/env bash
# Recall shard driver (design-v2 6.1): run a range of recall rows on N slots.
# The slots take rows one at a time from a shared queue: a slot that
# finishes a row starts the next row that no slot has started, so the
# slowest row, not the slowest fixed range, sets the wall time. Each row
# is one tool process (`--recall <row>-<row>`) in its own systemd scope
# with MemoryMax = B/N, MemoryHigh = 0.9 B/N and no swap, so at most N
# scopes run at the same time. The rows are merged in row order.
#
# A tool process has no start-up cost that a second row could save: the
# whole-tool setup before the first row is under 1 s (the engine log has
# `phase=between wall_ms=56`), and the critical pairs and step 1 are per row.
# So one process per row loses nothing.
#
# Each row writes its table row to stdout and its `recall: row` line to
# stderr. When the driver starts again with the same output directory, it
# skips the rows that finished; a row that was running when the driver was
# killed runs again from its start.
#
# usage: recall-shards.sh --exe <reify_rules> --out <dir> --rows <first>-<last>
#          --shards <N> --budget-mb <B> [--workers <W>] [--sig S2] [--k 6]
#          [--jobs <step 1 tasks>] [--z3-memory <MB>] [--timeout <s>]
#          [--tmpdir <dir>] [--order <file>] [-- <more tool arguments>]
#
# --order <file> lists row numbers, one per line, most costly first (blank
# lines and lines that start with # are ignored). The queue takes the rows
# of the range in that order, then the rows the file does not list in row
# order. Without --order the queue takes the rows in row order. Starting
# the costly rows first keeps a long row from starting late. The files
# recall-order-s1.txt and recall-order-s2.txt give the order for S1 and S2.
# The merged results stay in row order.
#
# Output in <dir>:
#   row-<r>/attempt-<n>.{out,err,log,time}   stdout, stderr, engine log, /usr/bin/time of each attempt of row r
#   results.txt   every `recall: row` line, in row order
#   table.md      the recall table: every row line in row order, and the count of rows found
#   driver.log    the slot that took each row, with its start time
#
# W defaults to 6. The candidate loop sends 8 windows of claims ahead and
# keeps 1 worker for the queries it waits on, so S2 row 60 alone takes
# 8.5 min at W = 6 and 9.5 to 11 min at W = 3. With 5 slots in 32768 MB,
# a slot has 6553 MB, which holds 1 + (6553 - 1024 - 1024 - 512) / 256 = 16
# workers; a slot at W = 6 peaks near 2.2 GB.
set -u

exe= out= rows= shards= budget_mb= workers=6 sig=S2 k=6 jobs= z3_memory=1024 timeout_s=172800 tmpdir= order=
extra=()
while [ $# -gt 0 ]; do
  case "$1" in
    --exe) exe=$2; shift 2 ;;
    --out) out=$2; shift 2 ;;
    --rows) rows=$2; shift 2 ;;
    --shards) shards=$2; shift 2 ;;
    --budget-mb) budget_mb=$2; shift 2 ;;
    --workers) workers=$2; shift 2 ;;
    --sig) sig=$2; shift 2 ;;
    --k) k=$2; shift 2 ;;
    --jobs) jobs=$2; shift 2 ;;
    --z3-memory) z3_memory=$2; shift 2 ;;
    --timeout) timeout_s=$2; shift 2 ;;
    --tmpdir) tmpdir=$2; shift 2 ;;
    --order) order=$2; shift 2 ;;
    --) shift; extra=("$@"); break ;;
    *) echo "recall-shards: unknown argument $1" >&2; exit 2 ;;
  esac
done
for v in exe out rows shards budget_mb workers; do
  if [ -z "${!v}" ]; then echo "recall-shards: --${v//_/-} is required" >&2; exit 2; fi
done
first=${rows%-*} last=${rows#*-}
if ! [[ $first =~ ^[0-9]+$ && $last =~ ^[0-9]+$ && $first -le $last && $shards -ge 1 ]]; then
  echo "recall-shards: bad --rows or --shards" >&2; exit 2
fi
jobs=${jobs:-$workers}
exe=$(realpath "$exe")
mkdir -p "$out"; out=$(realpath "$out")
# The tool reads its table and ledger from the repository root.
repo=$(cd "$(dirname "$(realpath "$0")")/../../.." && pwd)
tmpdir=${tmpdir:-$repo/.tmp/tmp}
mkdir -p "$tmpdir"

count=$((last - first + 1))
shard_mb=$((budget_mb / shards))
high_mb=$((shard_mb * 9 / 10))
echo "recall-shards: rows $first-$last over $shards slots, ${shard_mb} MB each (high ${high_mb} MB), $workers workers and $jobs step 1 tasks per slot" | tee -a "$out/driver.log"

# A row is done when an attempt wrote its `recall: row` line and its table row.
row_done() {
  local d=$out/row-$1
  cat "$d"/attempt-*.err 2>/dev/null | grep -q "^recall: row $1 " &&
    cat "$d"/attempt-*.out 2>/dev/null | grep -qE "^\| $1 \|"
}

# The rows of the range in queue order: the --order file first, then the rest.
queue=()
if [ -n "$order" ]; then
  [ -r "$order" ] || { echo "recall-shards: cannot read --order $order" >&2; exit 2; }
  declare -A queued=()
  while IFS= read -r r; do
    [[ $r =~ ^[0-9]+$ ]] || { echo "recall-shards: --order $order: not a row number: $r" >&2; exit 2; }
    r=$((10#$r))
    if [ "$r" -ge "$first" ] && [ "$r" -le "$last" ] && [ -z "${queued[$r]:-}" ]; then
      queued[$r]=1
      queue+=("$r")
    fi
  done < <(grep -vE '^[[:space:]]*(#|$)' "$order")
  for ((r = first; r <= last; r++)); do
    [ -z "${queued[$r]:-}" ] && queue+=("$r")
  done
else
  for ((r = first; r <= last; r++)); do queue+=("$r"); done
fi

pending=()
for r in "${queue[@]}"; do
  if row_done "$r"; then
    echo "recall-shards: row $r is done" >> "$out/driver.log"
  else
    pending+=("$r")
  fi
done
echo "recall-shards: ${#pending[@]} of $count rows to run, in this order: ${pending[*]}" | tee -a "$out/driver.log"

# One row in the scope of slot $1. Returns the tool's exit code.
run_row() {
  local slot=$1 r=$2 d n
  d=$out/row-$r
  mkdir -p "$d"
  n=$(ls "$d"/attempt-*.err 2>/dev/null | wc -l)
  n=$((n + 1))
  echo "recall-shards: $(date +%FT%T) slot $slot row $r, attempt $n" | tee -a "$out/driver.log"
  (
    cd "$repo" || exit 1
    systemd-run --user --scope --quiet -p MemoryMax=${shard_mb}M -p MemoryHigh=${high_mb}M -p MemorySwapMax=0 -E TMPDIR="$tmpdir" \
      bash -c 'cg=/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)
        timeout "$1" /usr/bin/time -v -o "$2.time" "${@:3}" > "$2.out" 2> "$2.err"
        rc=$?
        echo "exit $rc" >> "$2.time"
        echo "scope memory.peak $(cat $cg/memory.peak)" >> "$2.time"
        exit $rc' _ "$timeout_s" "$d/attempt-$n" \
      "$exe" --sig "$sig" --k "$k" --recall "$r-$r" --jobs "$jobs" --workers "$workers" \
      --z3-memory "$z3_memory" --engine-log "$d/attempt-$n.log" "${extra[@]}"
  )
}

# A slot takes the next pending row that no slot has claimed. The claim is
# atomic (a redirect with noclobber opens the file with O_EXCL; mkdir
# is not atomic in every coreutils); the claims are new at each start of the driver.
rm -rf "$out/claims"
mkdir -p "$out/claims"
slot() {
  local r rc=0
  for r in "${pending[@]}"; do
    (set -o noclobber; : > "$out/claims/$r") 2>/dev/null || continue
    run_row "$1" "$r" || rc=1
  done
  return $rc
}

# Kill the slots and every process below them when the driver is stopped.
kill_tree() {
  local c
  for c in $(pgrep -P "$1" 2>/dev/null); do kill_tree "$c"; done
  kill -TERM "$1" 2>/dev/null
}
pids=()
trap 'for p in "${pids[@]}"; do kill_tree "$p"; done; exit 143' INT TERM
for ((i = 0; i < shards && i < ${#pending[@]}; i++)); do
  slot "$i" &
  pids+=($!)
done

status=0
for p in "${pids[@]}"; do
  wait "$p" || status=1
done
echo "recall-shards: $(date +%FT%T) every slot ended (status $status)" | tee -a "$out/driver.log"

# Merge in row order. A row that an interrupted attempt did not finish is
# left out; a finished row comes from its first attempt that finished it.
: > "$out/results.txt"
{
  printf '# reify-rules knockout recall (criterion 1)\n\n| Row | Step | Left size | k | Witnesses | Joined | Admissible groups | Groups | Found | First admissible rule | Missed witness |\n|---|---|---|---|---|---|---|---|---|---|---|\n'
  for ((r = first; r <= last; r++)); do
    for e in "$out/row-$r"/attempt-*.err; do
      [ -e "$e" ] || continue
      if grep -q "^recall: row $r " "$e" && grep -qE "^\| $r \|" "${e%.err}.out"; then
        grep "^recall: row $r " "$e" >> "$out/results.txt"
        grep -E "^\| $r \|" "${e%.err}.out"
        break
      fi
    done
  done
} > "$out/table.md"
found=$(grep -cE '^\| [0-9]+ \|.*\| yes \|' "$out/table.md")
total=$(grep -cE '^\| [0-9]+ \|' "$out/table.md")
printf '\n%d of %d rows found.\n' "$found" "$total" >> "$out/table.md"
echo "recall-shards: $found of $total rows found; results in $out/results.txt and $out/table.md" | tee -a "$out/driver.log"
exit $status
