# `list[bool]` in the rule `blocks`: a second kind of list

A parameter may be a `list[bool]`. It is read, written, made longer and shorter, gone over by a loop and given to another function of the file:
`tests/transfers/lamp_row.py` and `attendance.py`, which were chosen before the rule.

## The meaning

- `Ty.flags`, and `Arg.flags (r : Ref (List Bool))`. The rules `lists` and `calls` share these definitions, and refuse both.
- The cells are those of the emitted text, `Ref (List Bool)`: `True` and `False`, never `1` and `0`.
- No new environment: `REnv` keeps an address, and `argRefs` gives `⟨r.addr⟩` for a list of truth values. Which kind of cell is there is known of the name (`Known.flagRefs`).
- `[Storable V (List Bool)]` stands beside the two instances for lists of integers and lists of lists. `flagsAsInts` is the instance for a file that has no such list,
  for any `V` with lists of integers; it can be reduced, and no argument of type `flags` fits with it.
- `Term`: `flagItem`, `flagPop`, `flagSize`, and `flags`, an argument. `Block`: `flagPush`, `flagPut` (the value, then the index, as in Python).
  `Source`: `marks`, asked for its item at each turn, and `marksKept`, when the body changes no list.

## Types

- A `list[bool]` is never a `list[int]`, as an argument, by a second name or by an item: Python would run such a program, and it is refused.
- The caller does not give one empty list as two kinds, itself or as an item of a `list[list[int]]`. Each fact is then true in Python, which goes on; the emitted text may raise a
  `TypeError` of its heap. The facts do not say it: `proved.premises` of the answer does (`different-lists`, `docs/strict-rules.md`), and the theorems exclude it (`Fit.flags_ints`,
  `flags_rows`, `ints_rows`, `flags_item`, `rows_item`). `same_empty` in `tests/test_strict_blocks.py` runs both.
- `FlagsThere F q H r`: the cell at this address holds a list of truth values, is not frozen unless `q`, and `FlagsApart V`: **no value of the universe is a list of
  truth values and a list of another kind**. Without the last part a write in a `list[int]` could spoil a `list[bool]`. `FlagsApart` is a premise of `table_good` and `inner_arguments`
  for a function with such a parameter, as `Apart` is for lists of lists. It is proved of the emitted cells at each translation (`file.flags_apart`), and
  refuted in `tests/test_strict_blocks.py` (`apart`) for cells that keep truth values as integers. The theorem of each translation (`f x₀ … = (table fns n).int […]`) does not need it.
- `Holds.flags` and `Grows.flags`, last fields: a cell of truth values stays one through every write, of any kind. Only `FlagsApart` gives this, so a program without such a list
  has nothing to show: its `Known.flagRefs` is empty.

## Refused, in the proposer and again in the backend when it reads the function

`[True, n > 2]` and `[]` for such a list, a function that returns one, a second name for one, `xs.pop()` as a statement, `remove`, `enumerate`, `xs[k] += …`, slices, an item where an
integer is wanted, `xs[0] == True`, `if xs:`, and `len(xs)` in the bound of a `while`: what proves the end speaks of the lengths of lists of integers.
A loop variable that has a truth value before (`for x in xs: for x in xs:`) is refused by the proposer, and by the backend when it types the certificate.

## Who uses these definitions

- A statement that names `V` needs `[Storable V (List Bool)]`, or the instance `flagsAsInts`.
- A `match` or a `cases` on `Arg`, `Ty`, `Term`, `Block` or `Source` needs the new cases. For a program without `list[bool]` they are never reached.
- `Holds`, `Grows` and `Known` have one field more, the last one: `⟨…⟩` needs one more place, `[]` for `Known`.
- To relate the heap of an interpreter to this one, a list of truth values has to be related item by item to its own `True` and `False`: not to `1` and `0`, which
  are equal and are other objects.
