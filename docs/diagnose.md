# Every obstacle, not only the first

`strict_candidate` answers with its first reason. `pastalean.diagnose.diagnose(source, session=None)` reads the whole
module and gives all of them. It admits nothing, and no translation depends on it.

```python
from pastalean.diagnose import diagnose
report = diagnose(source)              # bytes or str; needs no backend
report = diagnose(source, session)     # and the selector's answer, with what the backend refused
```

`python -m pastalean.diagnose FILE ...` prints one JSON object, by file.

## The report

| Field | Meaning |
|---|---|
| `schema` | 1; changes when a field changes its meaning |
| `source` | SHA-256 of the bytes read |
| `rules` | the rules for one function that were tried, in the order of the selector; an obstacle in `module` stops these |
| `module` | obstacles of the file as a whole: several functions, a class, an import |
| `calls` | for a file of functions, also of one, which the selector tries when the rules for one function fail: does `calls` or `blocks` take the file (`taken`, `rule`, `why`, `entry`), its first refusal for each function (`functions`), and the `obligations` of the inner calls ([facts.md](facts.md)) |
| `functions` | one entry for each function, also a method or a function made in another one |
| `selector` | with a session: `status`, `reason`, `rule`, `mode`, `error` of `strict_candidate` |

Each function has `name` (qualified), `span`, `obstacles`, `nearest` (the rule with the fewest obstacles), `taken_by` (the
rules that take its text), `counterfactual`, and `split`: the first reason of the mode that splits a function with an
interpreter ([split.md](split.md)), `null` when it takes the text.

An obstacle is `{phase, code, function, node, span, says, stage, rules}`. `span` is `[line, column, end line, end column]`
as in `ast`; `rules` are the rules that it stops. `stage` is `selector` when the rule refuses the text, and `backend` when the
rule takes it and the check of the certificate will refuse it.

| Phase | What it holds |
|---|---|
| `file structure` | several functions, a class, a decorator, a default, a name of the rules bound again |
| `annotation` | no annotation, or one that no rule or not this rule has |
| `statement` | a statement that the rule does not read |
| `expression` | an expression that the rule does not read, or of another type than its place |
| `missing fact` | nothing says what a name, a called object or an argument is |
| `effect` | a write, a second name for a list, a loop that writes for the caller |
| `certificate` | a path without a value, a loop in a loop, a refusal of the backend |
| `law` | an operation known elsewhere, whose meaning is not written in the rules (`%`, `sort`, slices) |

An obstacle does not hide the next one. The value of what could not be read has an unknown type, and what is done with it
gives no obstacle by itself: so one cause is said once, and an operation on it that no rule has is still said.

## The annotations: what if

For each annotation that no rule has, `counterfactual` says whether the body would pass with each supported one, the text
being the same: `would_pass: {"int": false, "list[int]": true, ...}`, with the rules in `rules`. When several annotations are
in the way, each combination is tried (up to four), and the last entry, `what: "all"`, gives one that passes, or what is
left in the body whatever the types are. This reads the text only: no certificate is checked.

## What agrees with the selector

`tests/test_diagnose.py` checks, on every program of the strict tests and on 12000 changed at random: a rule takes a function
exactly when no obstacle of the stage `selector` names it. With the backend: an admitted program has no obstacle, a
refused one has one for each rule that was tried. If a rule refused something that the report does not explain, the
report would say so with the code `unexplained`; no program of the tests gives it.
