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
| split: an integer expression between parts left to the interpreter, classes among them | `ticket`, `caption` | chosen; the rule is not written yet |
