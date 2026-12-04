BoxyRepeatedRowTail :: [].{}

# The receiver of `map_try` is generic, so `map_try` is a `where` method and
# its result error row `err` is a variable of `all`'s scheme. The result row
# of `all` is `[Bad(b), ..err]`. A use binds `err` to the whole row
# `[Bad(Str)]` that `List.map_try` gives, so the row repeats `Bad` (design.md
# "Row Union Normalization").
all = |xs| if xs.is_empty() Err(Bad("a")) else Ok(xs.map_try(|_| Err(Bad("b")))?)

expect all([]) == Err(Bad("a"))

expect all([1.U8]) == Err(Bad("b"))
