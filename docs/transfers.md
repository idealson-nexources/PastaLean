# Programs chosen before the rule

`tests/transfers/` holds programs written and pushed before the rule that is to read them, two for each rule, with their calls
(`cases.json`). A rule that takes only the programs it was made for shows little; these say whether it goes further.

- A program is not changed once it is pushed. If a rule cannot read it, the table says so and why.
- `python3 tests/transfers/check.py`, with CPython 3.12, prints how each call ends and what the lists hold after it.

| Rule | Programs | State |
|---|---|---|
| `xs[k] = e`, `xs[k] += e`, branches that return, `bool` results | `parcel`, `dial` | all taken by `blocks`, unchanged |
| `xs.pop()`, `xs.pop(k)` | `undo`, `counter_queue` | all taken by `blocks`, unchanged |
| `//`, `%` | `coins`, `shift_plan` | all taken by `blocks`, unchanged |
| `for` with integers that change and writes: `range`, a list | `water_meter`, `smooth` | all taken by `blocks`, unchanged |
| a file where several functions are called from outside | `locker`, `ferry` | all taken by `blocks`, unchanged |
| split: a call of a function that appends, between parts left to the interpreter | `parking`, `kitchen` | both are split and proved; run in an interpreter, the 8 calls end as in CPython, and the region runs in each of the 5 that come to it: in the 3 others Python raises before |
| split: an integer expression between parts left to the interpreter, classes among them | `ticket`, `caption` | both are split and proved, unchanged; run in an interpreter, the 8 calls end as in CPython: the region runs in 5, is left to the interpreter in 2 (a `float`, a `bool`), and in 1 Python raises before |
| a truth value that a loop changes | `staircase`, `toggles` | all taken by `blocks`, unchanged |
| `xs.remove(e)` | `guest_list`, `swap_shift` | all taken by `blocks`, unchanged |
| a comparison of three parts or more, whose middle may write | `thermostat`, `podium` | all taken by `blocks`, unchanged |
| `^`, `&`, `\|`, `~`, `<<`, `>>`, `**` | `flag_word`, `dice` | all taken by `blocks`, unchanged |
| a loop that names each list of a list of lists | `pantry`, `benches` | chosen; the rule is not written yet |
| a parameter that is a truth value | `night_rate`, `draft` | both taken by `blocks`, unchanged |
| an import without effect above the functions: a name that nothing uses, a name of a type | `tide_marks`, `cold_shelf` | written and pushed before the rule. `cold_shelf` stays refused, and is without its import too: it returns a list that it makes, with `append` on another one |
| the same | `rain_log` | written after the rule, in the place of `cold_shelf`; the rule was not changed for it |
| split: a function of the file that captures a variable is refused | `turnstile` (captures nothing), `tasting` (its property does) | `turnstile` is split and proved, `tasting` is refused; both unchanged |
| a name for a type, above the functions | `tide_table`, `stamp_book` | both taken, unchanged |
| the text that says what a file or a function is | `tally_sheet`, `night_shift` | both taken, unchanged |
| `return` in a loop | `first_gap`, `customs` | both taken by `blocks`, unchanged |
| `range` with a start | `relay`, `rungs` | both taken by `blocks`, unchanged |
| `range` with a step | `fence`, `patrol` | both taken by `blocks`, unchanged |
| `enumerate` | `roll_call`, `seat_tax` | both taken by `blocks`, unchanged |
| `while`, with a proof that it ends | `thaw`, `meeting` | both taken by `blocks`, unchanged |
| `list[bool]` | `lamp_row`, `attendance` | chosen; the rule is not written yet. Written without this form, both are taken |
| `import m` and `m.f(x)` | `tests/modules/clinic`, `tests/modules/nursery` | both taken, unchanged; `nursery` with a summary for `water.pour` |
| a module that imports another one | `tests/modules/bakery`, `tests/modules/harbor` (which needs `m.f(x)` too, and reaches one module by two ways) | `harbor` is taken, unchanged. `bakery` is put together and stays refused, rightly: with one list for `trays` and `orders`, its loop never ends |
| the same | `tests/modules/bakehouse` | written after the rule, in the place of `bakery`; the rule was not changed for it |
