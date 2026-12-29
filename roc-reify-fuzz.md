# Compile-time reifier fuzzer: implementation plan

This plan builds a fuzzer for the compile-time behaviour of the reifier. The
fuzzer generates Roc programs with many `Code(...)` sites. It compiles each
program in its own process with a Debug compiler. It judges each site. None of
the new fuzzer is built yet.

| Question | Answer | Section |
|---|---|---|
| What does the fuzzer find? | compile-time failures at real `Code(...)` sites: crashes, wrong compile errors, wrong refusals | 1 |
| Where does the expected outcome come from? | one admission table in `design.md`. It does not exist yet | 2.2 |
| How is a program made from a seed? | each choice is a hash of the seed, the site and the path | 2.3 |
| How do seeds give different programs? | each site gets its own target combination of features | 2.4, 3 |
| Which steps, in which order? | steps 0 to 8, then optional steps 9 and 10 | 4 |
| Does the fuzzer need AFL? | no. It runs seed campaigns | 2.7 |
| Which decisions does the user make? | each disagreement between the table and the code, and two smaller points | 4, 6 |

---

## 1. Goal and scope

In scope:

- a crash, a failed debug assertion or a leak while the compiler runs
- a time or memory blowup while the compiler runs
- a compile error that the spec does not predict
- a refusal of a construct that the spec admits
- a refusal with a reason other than the one the spec names
- a description of a construct that the spec refuses.

Out of scope: the runtime correctness of reified code. The L4 and L5 fuzzer
(`src/compile/reify_fuzz.zig`) does that job.

The fuzzer runs the compiler in process, in a Debug build. Every site is a real
`Code(...)` site that the checker records. The existing fuzzer does not do
this: it walks lambdas by hand with `CodeReifier.Walk` and compiles only with
`.lss`. So it does not reach these parts through a site:

- the description step (`describeModule` in `src/eval/code_descriptions.zig`)
- `CodeOutput` (`src/check/code_output.zig`) and the stored `Code` images
- the `Graph` API at compile time
- `Code.Bound`, instance tables and closing uses.

The compiler does not change. No step needs a developer-diagnostic environment
variable.

---

## 2. Decisions

### 2.1 Harness stages

One batch is one program. The driver compiles it as
`roc build --no-cache` does.

| Stage | What runs |
|---|---|
| 1 | parse, canonicalize and check every module. The checker records the sites and applies the position rules |
| 2 | code slots: cuts and inventories, filled at finalization |
| 3 | finalization: the description step walks every site and reports each refusal |
| 4 | compile-time evaluation: each translator constant runs over the stored `Code` value |
| 5 | lowering to LIR, with `.lss` or `.boxy`. No backend code is emitted |
| 6 (optional) | warm leg: compile the same files again with a cache directory under `.tmp/`, so stored `Code` data is serialized, validated and restored |

The driver builds a `BuildEnv` as `test/fuzzing/BuildFuzzDriver.zig` does:
`CompileConfig.initBuildEnv`, `setPostCheckPublicationMode(.executable_artifacts)`,
`setRuntimeLowering`, then `compileDiscovered`. `BuildEnv.compileDiscovered`
runs `finishCheckedProgram`. The compile is single-threaded.

For each module, the driver reads:

- the `CodeOutput` entry of each site (described or refused)
- each `staged_code` problem: reason, detail, region and `reached`
- each other report and its region
- whether each translator constant was stored.

The child calls `FuzzHarness.installCrashHandling()`, so a fault aborts it.

Observations have these classes:

| Observation | Class |
|---|---|
| panic, failed assertion, `unreachable`, segfault, stack overflow | crash |
| the child exceeds its memory cap or time limit | blowup |
| DebugAllocator reports a leak | leak |
| an admitted site is refused | wrong refusal |
| a site is refused with another reason | wrong reason |
| a `refused` site is described | missed refusal |
| a report that the table does not predict at a site | unexpected compile error |
| a report outside every site and every `reached` place | misplaced report |
| a `limit` site is described | stale limit (low severity) |

The driver maps a `staged_code` report to a site by its `region`, not by
`reached`. A refusal reached outside the site still carries the site in
`region`.

### 2.2 The admission table

The generator and the oracle read one source: a table in `design.md`, section
"Code Reification", under the heading "What A Code Site Admits".

No such table exists today:

- `docs/langref/reifying.md`, "What Is Refused and Why", states a rule: a
  function describes when everything it names is fixed when checking ends. It
  names the exclusions and a short table of limits. It says "Everything else in
  pure Roc describes."
- `design.md` "Code Reification" describes stages and invariants only.
- The code holds the reasons in two enums: `CodeReifier.Rejection.Kind` (22
  members, `src/check/code_reifier.zig`) and `problem.StagedCode.Reason`
  (`src/check/problem/types.zig`).
- `src/check/code_reifier.zig` has 81 lines that call `rejectError` with
  `.unsupported_expression` or `.unsupported_type`.

The code disagrees with the langref rule. It refuses these pure constructs, and
the langref limits table does not list them:

- a destructuring pattern that can fail
- a range outside a `for`
- a `var` that holds a function
- a call to a function defined inside another function
- a conversion that calls itself
- a record pattern whose `..` binds a name
- an assignment that writes more than one name
- a recursive type
- derived equality on some builtin types
- a negation of some types
- a record literal that leaves out a field with a computed default.

The table has one row for each construct and context, between the marker lines
`<!-- code-admission:begin -->` and `<!-- code-admission:end -->`:

| Column | Content |
|---|---|
| `id` | production name. The generator has one production for each id |
| `construct` | plain English for readers |
| `context` | a closed vocabulary: site kind, translator kind, chain, generic, value fixed or run-time, reached from `main!`. The first matching row wins |
| `outcome` | `admitted`, `refused` (excluded by the rule), `limit` (refused today, not part of the rule) or `any_named` |
| `reason` | a `problem.StagedCode.Reason` member, or a report kind for refusals outside the description step |
| `detail` | for the two `unsupported_*` reasons, the detail string the reifier records |

`any_named` accepts a description or a named refusal. It still rejects a crash
and a stray report. Use it for contexts that are hard to model (instance sites
with derived evidence, platform requirements, bound calls in implicit methods)
and for rows that wait for a decision.

The compiler does not read the table. A build tool parses it into a Zig module
for the fuzzer. Three tests keep the spec, the code and the fuzzer in step:

| Test | Checks |
|---|---|
| T1 | every `Reason` member appears in a row, or in a list of reasons that are not constructs (`checking_error`, `exceeds_a_bound`) |
| T2 | every `unsupported_*` detail string literal in `code_reifier.zig` appears in a row. The test scans the source with `@embedFile`. A detail built from names matches by its static prefix |
| T3 | the generator's `Production` enum and the table ids are the same set |

### 2.3 Generator model

All randomness comes from one function:

```
choose(n, key) = splitmix64(hash(campaign_key, seed, site_index, path)) mod n
```

`path` is the sequence of production ids and hole indices from the site root.
`campaign_key` hashes the generator version and the options. So:

- one (generator version, options, seed) gives one program
- a change in one subtree does not change its siblings
- (seed, site index) replays one site.

The generator reads choices through a `Choices` interface with two
implementations: the hash and a choice tape. In record mode, the generator
writes each choice to the tape. In replay mode, it reads the tape. Choice 0 is
always the smallest option (a leaf, the shortest list, the narrowest type), so
a smaller tape gives a smaller program.

A site is a tree of productions. A production is one small typed construct with
typed holes. Each production records its id, hole types, needed context, given
context, bound names and size. Generation is type-directed, as in
`TypedCodeGenerator.genExpr`. When the fuel ends, the generator writes a
literal form. It reuses the type, symbol and literal modules of
`test/fuzzing/typed_gen/`.

After generation, the oracle applies the table to every production of the site:

| Rows that match | Expected outcome |
|---|---|
| all `admitted` | described |
| one `refused` or `limit` | refused with that reason and detail |
| one or more `any_named` | described or a named refusal |

The generator puts at most one refused production in a site, so the expected
reason is unique. The oracle computes the outcome from the term each time,
also after a shrink.

Program shape:

- Each site owns its helpers, types and constants. Sites share only the
  translators, the platform and, when a feature needs it, a `Shared` module or
  a `lib` package.
- Each site has its own window of symbol ids. A change to one site leaves the
  text of the other sites the same. Bisection and shrinking need this.
- Sites with an expected refusal go into a `Refused` module. A module that
  reports is never cached, so this keeps the warm leg useful.
- Some sites are called from `main!`. The program is never run.
- Translators are harness frame, like the platform. The generator composes
  their bodies from small `Graph` probes that fold over finite lists.

| Translator kind | Signature shape |
|---|---|
| plain | `Code(f) -> U64` |
| typed | `Code(A -> B) -> U64` |
| generic row | `List(row), Code(row -> Bool) -> U64` |
| value | `Code(T) -> U64`, `T` not a function |
| bound | `Code(A -> B) -> Code.Bound(Str)`, at the end of a chain |
| binds | `Code.Binds(Code(a), Fmt) -> Code.Bound(Str)` |
| views | the same over `Code.Inlined(f)`, `Code.Outlined(f)`, `Code.Lawful(f)` |
| generic wrapper | an app function that passes its `Code` on to a translator |

### 2.4 Diversity

A feature is one of these:

| Kind | Examples | Count, about |
|---|---|---|
| construct | the table ids | 50 |
| context | site kind, translator kind, chain, generic wrapper, closing use, reached from `main!`, cross-module, cross-package | 20 |
| type shape | union width 1 or 4 and more, record width 6 and more, two instances of one parameterized nominal, phantom parameter, recursive type | 20 |

A target is a tuple of t distinct features and a nesting order. There are about
4,000 pair targets and 117,000 triple tuples (times 6 orders).

1. At startup, remove the tuples that cannot exist (for example two site
   kinds). Each feature declares its exclusive groups and requirements.
2. Number the remaining targets 0 to M-1 in a fixed order.
3. Map a running index to a target with a keyed Feistel permutation on [0, M).
4. Give batch N, with K sites, the targets P(K*N) to P(K*N + K - 1).

This gives:

- no two sites of one campaign share a target until all M are used
- neighbour seeds get unrelated targets
- batch N needs no earlier batch.

Campaigns run pairs first, then triples, then sampled 4-tuples.

Forced interaction: the generator puts all target features on one nesting
path. f1 stands in a hole of f2, which stands in a hole of f3, or a binding
carries a value from one to the next. When the types do not fit, the generator
inserts a short bridge (`if`, field read, `match` arm, `let`) that it finds by
a search of depth 3. Context features shape the frame of the site. Type-shape
features constrain the types on the path. If no order fits, the generator
counts the target as unrealizable and takes the next index.

Fill and size: the generator fills the other holes at random. Each site has a
size target (median 40 nodes, cap 200). A site has at least 3 targeted features
on its path and a nesting depth of at least 3.

Each campaign prints the targets realized, unrealizable and covered by chance,
the feature pairs and triples present, and the count of distinct site
skeletons. It counts repeated skeletons and does not remove them.

### 2.5 Batches, site isolation and shrinking

The supervisor loads `BuiltinModules` once and starts no threads. It forks one
child for each batch, with the helpers of `src/build/test_harness.zig`. The
child sets its limits, writes the program under `.tmp/reify-fuzz/work/`,
compiles, and writes one result line for each site to a pipe.

When the child dies:

1. Bisect the set of sites (ddmin). Keep the text of each kept site the same.
2. Confirm that the culprit set alone gives the same signature.
3. Run the batch without the culprit set, so the other sites get a result.
4. Repeat for at most 3 culprit sets, then run the rest as two halves.

A batch costs at most about 4 + 3 log2(K) compiles. A non-crash finding
already names its site. A misplaced report is bisected like a crash.

Shrinking has a budget of 200 compiles or 10 minutes for each finding:

1. Edit the tape: delete a span, set a choice to 0, lower a choice. The
   generator replays each edit, so each candidate is typed.
2. Then edit the term: replace a subterm by a literal, inline a helper, narrow
   a union, drop an unread field, remove a context feature.
3. Keep a candidate that gives the same signature. For a wrong outcome, keep
   the same class and actual reason, and compute the expected outcome again.

Control compile: for an unexpected compile error, compile the same site with an
ordinary use of the function in place of the translator call. If the control
program has the same error, the generator has a bug. If not, the compiler has
a finding.

### 2.6 Limits

The values are first guesses. Tune them from measurements.

| Limit | Value | Enforced by |
|---|---|---|
| child address space (`RLIMIT_AS`) | 6 GiB | child, see 6 |
| child data (`RLIMIT_DATA`) | 4 GiB | child |
| child wall time | 120 s for each batch | supervisor, SIGKILL |
| child CPU time | 150 s | child |
| children at once | 1 for each campaign process | supervisor |
| campaign processes at once | 3, each in its own job slot | `job.sh` |
| sites in a batch | 64, or 32 for `.boxy` and warm-leg batches | generator |
| nodes | 200 for a site, 8,000 for a batch | generator |
| source bytes in a batch | 256 KiB | generator |
| nesting depth | 8 | generator |
| types | 40 in a batch, union width 6, record width 8, generic arity 3, nominal depth 4 | generator |
| helper call depth | 4 | generator |
| loops that compile-time evaluation runs | `for` over a literal range of at most 64 or over a literal list. No `while` | generator |
| recursion | a decreasing `U64` fuel parameter, at most 16 at the start | generator |

A lambda that is only described can hold a `while`, because the compile does
not run it. Never raise a cap to make a batch pass. A cap hit is a finding.

### 2.7 How campaigns run

The campaign executable takes seed ranges:

```
reify-compile-campaign --tier pairs|triples|quads --from N --count M
    [--strategy lss|boxy|both] [--warm] [--sites K] [--out DIR]
```

`--out` defaults to `.tmp/reify-fuzz/`. A run stops at a batch boundary before
its job time limit and prints the next `--from`.

The new fuzzer has no AFL lane at first. A Debug compile for each input gives
few runs, and byte mutation works against the target schedule. Step 9 can add a
lane where the input is a target index and a tape, with one site for each
batch.

### 2.8 Findings and replay

A signature is the class plus:

- for a crash: the panic message without numbers, and the top 5 compiler
  frames
- for a wrong outcome: the id of the deciding row, the expected outcome and the
  actual reason.

Findings with one signature are one finding. The store keeps the smallest case:

```
.tmp/reify-fuzz/findings/<class>-<signature hash>/
    meta.txt     key = value lines: version, options, strategy, leg, tier,
                 seed, site, target, signature, expected, actual, first seen,
                 count
    batch.roc    the batch source (other modules as batch-<name>.roc)
    site.tape    the choice tape of the site, in hex
    shrunk/      the shrunk program
    log.txt      the stderr of the child
```

The store uses no JSON.

| Option | Replays |
|---|---|
| `--replay DIR` | the saved source. It needs no generator |
| `--seed N --site i` | one site from the current generator |
| `--tape FILE` | a program from a tape |

When a finding is fixed, turn its shrunk program into a source test
(`test/cli` or `src/compile/test/code_reifier_test.zig`). Do not check in seeds
or tapes.

---

## 3. What "distinct, arcane, deterministic by seed" gets

The requirement: seeds give distinct, unusual combinations of pure functions,
and the same seed gives the same program.

Guaranteed:

| Property | Meaning |
|---|---|
| determinism | one (generator version, options, seed) gives one program |
| distinct targets | no two sites of one campaign share a targeted feature combination until the target space is used up |
| forced interaction | the targeted features are on one nesting path |
| measured coverage | each campaign reports the feature pairs and triples present |

Not guaranteed:

- Every program is new in every respect. The random fill of two sites can be
  the same. This needs state across seeds, which the plan does not keep.
- Coverage of constructs that the vocabulary does not name. Only the random
  fill reaches them.
- Every admitted program. The generator writes a subset of Roc, and some
  admitted tuples are unrealizable for it.
- Direction to bugs. There is no coverage feedback, so the schedule is
  breadth-first.
- Stable seeds across generator versions. A saved finding keeps its source.

The plan does not use bijective unranking of typed terms. Counting well-typed
terms with binders and inference is hard, and neighbour ranks give near-equal
programs.

The AGENTS.md fuzzer rule holds: each production is one small construct, and
the generator composes them by type. The target schedule only states which
constructs must be on one path. No step writes a scenario emitter.

The known user bugs are evidence for the feature vocabulary. The fuzzer does
not copy them. Most combine two or three features at a parameter boundary:
derived `==` on a wide tag union, two instances of one parameterized nominal in
one record, a capture with a run-time value in one `Code.Bound` chain, a generic
translator `Code(a)` given a run-time value.

---

## 4. Steps

Each step merges on its own. Sizes are rough line counts.

| Step | Content | Size | Depends on | User decision |
|---|---|---|---|---|
| 0 | fix the existing `fuzz-reify` target | 60 | none | no |
| 1 | admission table and its parser | 400 table and prose, 300 Zig | none | yes, for each disagreement |
| 2 | in-process driver | 600 | none | no |
| 3 | supervisor | 450 | 2 | no |
| 4 | generator core | 2,000 to 2,500 | 1 | no |
| 5 | diversity schedule | 600 | 4 | no |
| 6 | shrinker and control compile | 550 | 3, 4 | no |
| 7 | findings store, replay, campaign executable | 350 | 3, 5, 6 | no |
| 8 | small seed campaign in the compile tests | 80 | 2, 4, 5 | yes, if it exceeds the test time budget |
| 9 | optional: AFL lane, exhaustive skeletons, target ordering | 300 | 7 | no |
| 10 | optional: `detail` enum in the compiler | 300 | 1 | yes |

Steps 0, 1 and 2 can go in parallel.

### Step 0: fix `test/fuzzing/fuzz-reify.zig`

Two defects:

- The target hardcodes `tmp_root = "/tmp/roc-fuzz-reify"`.
- The target calls `runCase`, which uses default `reify.fuzz_gen.Options`. So
  AFL never fuzzes `m10`, `m11`, `m12`, `m13`, `m17`, `numerals` or `opsw`.

Work:

1. Replace the `/tmp` path with a directory under `.tmp/` or `.zig-cache/tmp`
   of the working directory. Give each process its own subdirectory.
2. Take the seven option bits from the first input byte. A set bit turns its
   option on. Keep `m7` on, which is its default.
3. Pass the rest of the input to `runCaseWith`.
4. Update the header comment, also its `/tmp` corpus commands.

Files: `test/fuzzing/fuzz-reify.zig`, and
`test/fuzzing/corpus/reify/seed-zero-byte.bin` if the replay needs a new seed.

Tests: `run-test-fuzz-corpus` passes. `build-repro-reify` builds. The repro runs
one input for each option bit.

Expect findings. The seed tests in `code_reifier_test.zig` run each option
alone, mostly with `m7` off. No test runs combinations. `m7` also has a known
open failure (seed 0x5eed, case 119, an N5 placement gap).

Other fuzz targets also use `/tmp`. This step does not change them.

### Step 1: admission table and parser

Work:

1. Audit every `rejectError` call and every `Reason` member.
2. Write the table in `design.md` "Code Reification".
3. Link the table from `docs/langref/reifying.md`.
4. Write `test/fuzzing/code_admission_gen.zig`. It parses the marked block and
   writes the module `code_admission_table`. Follow
   `test/fuzzing/builtin_surface_gen.zig`.
5. Add the build step in `build.zig`.
6. Add tests T1 and T2 of 2.2, in `src/check/test/`.

Tests: T1, T2, and a parser test on a bad row.

User decision: give the user each disagreement between the langref rule and the
code. The user decides for each one: fix the compiler, or name it as a limit.
Until the decision, the row is `any_named`, so the fuzzer still finds crashes
there. A fix of the compiler is separate work with its own tests.

### Step 2: in-process driver

Work: write `src/compile/reify_compile_fuzz.zig`, beside `reify_fuzz.zig`. It
takes program files, a strategy and the warm-leg option. It compiles them as
2.1 says, gets one outcome for each site, maps report regions to site spans and
classifies each outcome against given expectations.

Package isolation must use a root under `.tmp/`
(`FuzzHarness.isolatePackages`).

Files: the new driver, `src/compile/mod.zig`, `build.zig` for the module
imports.

Tests: a few small fixed programs for the driver only. Cover a described site,
a refused site, a position error and a type error outside every site. Run both
strategies and the warm leg.

### Step 3: supervisor

Work: fork one child for each batch, set the limits of 2.6, define the pipe
line protocol, bisect, and continue after a crash (2.5).

Files: new supervisor file beside the driver,
`src/build/test_harness.zig` (reuse).

Tests: a test child that panics on a chosen site, one that sleeps past the time
limit, and one that allocates past the cap. Give each test child a hard step
limit. Check that bisection names the site and that the other sites get a
result.

### Step 4: generator core

Work:

1. `Choices` with the hash and the tape.
2. One production for each table id, and an adapter for `typed_gen` code that
   takes a `*FuzzReader`.
3. The program frame: modules, translators from probes, platform, symbol
   windows.
4. The type-directed fill and the expected outcome.

Files: new generator directory (this plan proposes `test/fuzzing/reify_gen/`),
`test/fuzzing/typed_gen/`, `build.zig`.

Tests: T3. One seed gives the same bytes twice. A recorded tape replays to the
same bytes. A change to one site leaves the other site texts the same. Each
translator probe runs on fixed input before the generator uses it. A fixed seed
set checks and reaches described and refused outcomes.

### Step 5: diversity schedule

Work: the feature vocabulary, the admissible target space, the Feistel
permutation, realization with bridges, size targets and the metrics of 2.4.

Files: the generator directory.

Tests: the permutation is a bijection for several values of M, including values
that are not powers of two. No target repeats in a campaign. Each realized
target has its features on one path. The size floor holds.

### Step 6: shrinker and control compile

Work: tape passes, term passes, the signature predicate, the budget and the
control compile of 2.5.

Tests: a fake predicate shrinks a known term to a known minimum. The shrinker
stops at its budget. A shrink that turns a wrong refusal into a correct one is
rejected. The control compile separates an ill-typed program from a `Code`
error.

### Step 7: store, replay and campaign executable

Work: the findings store and signature dedup (2.8), the three replay options,
the executable `reify-compile-campaign` with the build step
`build-reify-compile-campaign`, and a section in `test/fuzzing/README.md`.

Tests: save and replay one finding. Two findings with one signature give one
directory with count 2.

### Step 8: seed campaign in the tests

Work: write `src/compile/test/reify_compile_fuzz_test.zig`. It runs 4 batches of
32 sites, pairs tier, seed 0, both strategies. It asserts no finding, and that
each expected outcome class occurs at least once. It writes under
`std.testing.tmpDir`.

Measure its time first. If it does not fit the `zig build minici` budget, the
user decides: a smaller campaign, or no campaign in the tests.

### Step 9 (optional)

- AFL lane over (target index, tape).
- Bounded-exhaustive tier: all skeletons of up to 5 construct productions.
- A target order that adapts to campaign history. It must not change the map
  from a seed to a program.

### Step 10 (optional): `detail` enum

Turn the free-text `detail` of the two `unsupported_*` reasons into an enum
that travels with the text. Then T2 is a comptime check. This changes
`Rejection`, `problem.StagedCode` and their serialized form. Do it only if
string matching breaks often. The user decides.

---

## 5. How to run it on this machine

`R` is `/home/george/dev/Karakatiza666/roc`. `JOB` is
`/home/george/dev/Karakatiza666/roc-shpadoinkle/scripts/job.sh`. `R/.tmp` is
not tracked.

| Task | Command, from `R` |
|---|---|
| build | `R/.tmp/zig-build.sh build-reify-compile-campaign` (the script takes the slots and caps the build) |
| compile tests | `R/.tmp/zig-build.sh run-test-zig-module-compile` |
| fuzz corpus replay | `R/.tmp/zig-build.sh run-test-fuzz-corpus` |
| campaign | `TMPDIR=R/.tmp/tmp JOB heavy --peak -- ./zig-out/bin/reify-compile-campaign ...` |

Rules:

- Write temporary files only under `R/.tmp/` or the Zig cache of the
  repository. Never use `/tmp`.
- Run the campaign as a heavy job until `--peak` shows a peak of 4 GB or less.
- A job has 600 s at most. Chain long campaigns with `--from` and `--count`.
- Test drivers and mutants must have a step or time limit.
- Do not run stress tests.
- Do not report timings of a Debug compiler as performance data.

---

## 6. Risks and open questions

| Risk or question | Answer or mitigation |
|---|---|
| the time of a Debug compile of a 64-site batch is unknown | measure it for planning. It sets the batch size, the length of the triple campaign and step 8 |
| the table shows many refusals that the langref rule admits | the user decides each one (step 1). Until then, `any_named` |
| the oracle is wrong | each finding names the table row, so a reviewer sees which side is wrong |
| sites in one module share instance tables, instantiations and cacheability | ddmin finds a pair. A single culprit must reproduce alone. Use shared modules only for the features that need them |
| `RLIMIT_AS` fails on the address space that the compiler reserves | use `RLIMIT_DATA` only and keep the job cgroup as the hard limit, or give each child its own scope |
| a thread exists when the supervisor forks | the supervisor never compiles. Only children compile |
| a translator probe has a bug | the probe tests of step 4 |
| many triples are unrealizable | the campaign reports them. Add a production or a bridge for each common one |
| a new generator version changes what a seed means | findings keep their source. Campaign logs record the version |
| the user reads the target schedule as a catalog fuzzer, which AGENTS.md forbids | open for the user. The generator works without the schedule, but then section 3 loses the distinct-target guarantee |
