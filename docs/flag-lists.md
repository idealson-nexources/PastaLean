# `list[bool]` in the rule `blocks`: what a second kind of cell changes

**A plan, nothing here is written yet.** Today a signature with `list[bool]` is refused, and so are `tests/transfers/lamp_row.py` and `attendance.py`,
which were chosen for it. The emitted text already has such lists, as `Ref (List Bool)`: what is missing is their meaning, and the proofs.

## The meaning

- `Ty.flags`, and `Arg.flags (r : Ref (List Bool))`. Their definitions are shared with the rules `lists` and `calls`, where the last case (`_, _ => False`) already refuses them.
- No new environment: `REnv` keeps an address, and `argRefs` gives `⟨r.addr⟩` for a list of truth values. Which kind of cell is there is known of the name, not of the reference.
- `[Storable V (List Bool)]` beside the two instances of now, in each definition and each theorem that names `V`. `flagsAsInts` stands for it in a file
  that has no such list, as `rowsAsInts` does for lists of lists.
- `Term`: an item (`runBool`), `pop` (`runBool`), `len`. `Block`: `append` and `xs[k] = b`. `Source`: a list that the body does not change; and one asked at each
  turn. `Res`: a function that gives such a list is refused at first, and so are `[True, n > 2]` written in the text, `remove`, `enumerate`, `xs[k] += …`.
- A `list[bool]` is never a `list[int]`: an argument of the other kind is refused, though Python would run it.

## Types

- `Known.flagRefs`, apart from `refs`: a name is of one kind, and `Known.keeps` and `Known.fresh` look at the new list too.
- `FlagsThere F q H r`: the cell at this address holds a list of truth values, is not frozen unless `q`, **and no value of the universe is of two kinds** (`Apart`, now
  for three kinds). Without the last part a write in a `list[int]` could spoil a `list[bool]`: today only lists of lists need it, and nothing writes in them.
- `Holds.flags`, and `Grows.flags`: a cell of truth values stays one. `good_write`, `good_alloc`, `good_push`, `good_store` have to keep the three kinds; the same four are wanted for the new cells.

## The end

`Term.finishes` does not change. The length of a `list[bool]` in the bound of a `while` is refused at first: `Long` speaks of lists of integers.

## Quiet turns

`Term.quiet`, `Block.quiet` and `plain` get a case for each new constructor: an item, a `len` and a `kept` list are quiet, `append`, `pop` and a write are not. The frozen cells
(`Holds.frozen`) are of both kinds. `kept_is_live` is wanted a second time, for the new source.

## The price

Some 40 theorems of `BlocksSound.lean` get one more instance, most with no other change; the four on writes, `term_good`, `block_good`, `over_good`, `quiet_term` get new cases. The reader
(`BlocksTask.lean`), the proposer and the forged certificates follow. Nothing that is taken today may change its certificate or its text.

## Who uses these definitions

- A statement that names `V` needs `[Storable V (List Bool)]`, or the instance `flagsAsInts`.
- A `match` or a `cases` on `Arg`, `Ty`, `Term`, `Block` or `Source` needs the new cases. For a program without `list[bool]` they are never reached.
- `Holds` and `Grows` get a field, so an anonymous constructor `⟨…⟩` of them needs one more place.
- To relate the heap of an interpreter to this one, a list of truth values has to be related item by item to its own `True` and `False`: not to `1` and `0`, which
  are equal and are other objects.
