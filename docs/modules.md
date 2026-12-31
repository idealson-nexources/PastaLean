# A file that takes functions of another one

```python
info, result = session.strict_candidate(source, modules={"rates": rates_bytes}, summaries=None, module="road")
```

`modules` has the bytes of each file that `source` names in `from m import f` or `import m`; `module` is the name of `source`, for the messages.
The functions that are taken, and those of their module that they speak of, are written after the functions of `source`, in one
text: `info["composed"]["text"]`. The lines of `source` stay where they were. That text is then read, translated and proved like
any file of functions ([facts.md](facts.md)), and `info["source"]` is the digest of `source` alone.

**Proved**, by the kernel, of the emitted text: each function means what the composed text says. **Checked** here, by the proposer:
that the composed text is made of these files, and that no name of it finds another function than in its own file (but by `eval`, `exec`, `globals()` or in a class,
which no rule reads). A name that is made here (`m_f`, for `m.f`) stands in none of the files, whatever it would be there. **Tested**: the
composed text and a real import do the same in CPython. **Supposed**, and listed in `info["supposed"]`: Python imports these
very texts, and nothing else writes in the modules.

## What is read

- At the top of `source`: `from m import f`, `from m import f as g`, `import m`, `import m as n`, then functions.
- `m.f(x)`, where `m` is such a module: `m_f(x)` is written in its place, which has the same length, so that nothing moves. That is what
  Python does: it finds `m`, then `f`, then evaluates the arguments, and nobody binds either again. `m` in any other place is refused
  (`m.f` without a call, `m.f = g`, `s = m`, a parameter or an `except … as m`), and so is a file where the name `m_f` is there already.
- A module is a list of functions, with no decorator, no default and no other annotation than the types of the rules, so that
  loading it runs nothing. A function that is not taken may be anything else inside, but for `global` and `import`.
- Refused: `import a.b`, `*`, one function under two names (`f(x)` and `m.f(x)`), an import in a function, a name bound twice, any other statement at the top (so
  `m.f = g` and `f = g`), a name that would find the function of another file (`len` defined in one of them),
  a name that is written with letters that Python reads as others where it has to be written anew, a name with two underscores before it, `int`, `list` or `bool` bound by one of the files, and the names of the modules of Python.
- A module may import too, in the same ways: `modules` then has each file that is loaded, also one that nothing is taken from, since its import runs. Each
  function has one name in the composed text, whichever way each file calls it: the one that `source` gives it, or its own. Two functions of one name are refused,
  and so is a name that a file only has by an import (`from store import cut`, where `store` has it from `shop`).
- Recursion is refused. Two files that import each other are too, with `recursion` and the way round (`gate -> store -> gate`).

## The summaries

A module whose functions have all their types needs no summary. Where a parameter has no annotation, a summary gives its type:

```json
{"schema": 1, "summaries": [
  {"module": "rates", "function": "taken", "source": "<SHA-256 of the bytes of rates.py>", "code": "<SHA-256 of the function>",
   "consumer": {"source": "<SHA-256 of the bytes of road.py>", "name": "taken"},
   "arguments": ["live-int-list", "exact-int"], "result": "exact-int",
   "writes": [0], "appends": [], "cuts": [], "returns": "perhaps",
   "entry": {"from": "callers", "calls": [{"in": "road.crossed"}], "supposed": "no other caller"},
   "assumed": [], "status": "verified", "certificate": {"any": "reference to the proof"}}]}
```

`consumer.name` is the name as the file that calls writes it: `taken`, or `rates.taken` with `import rates`. `code` is the digest of `ast.get_source_segment(text, d)` in UTF-8, where `d` is the function: no decorator is in it. `writes`,
`appends` and `cuts` are the numbers of the arguments of which items may be replaced, appended, taken away. `entry` says where the
types come from: `{"from": "declared"}`, `{"from": "uses"}`, or `callers` as above. `result` is a conclusion, or `none`.

| What is given | `reason` |
|---|---|
| no summary for a function with a parameter without type | `summary-missing`; `detail` names each call, `road@6:16`, and the parameters |
| another `source`, `code` or `consumer.source` than these files | `summary-stale` |
| a `status` that is not `verified`, or something in `assumed` | `summary-supposed` |
| a field that is unknown or absent, another schema, a type that is none of the rules, no certificate, two summaries of one name | `summary-refused` |
| an effect of the text that it does not say, a type that is declared otherwise, another result | `summary-disagrees` |
| types with which the text cannot be read | the reasons of [strict-rules.md](strict-rules.md) |
| a file that is not given; a module that does more than define functions; a name bound twice; another way to bind a name | `module-missing`; `module-does-more`; `name-bound-twice`; `binding-not-read` |
| files that import each other | `recursion` |

**A summary admits nothing wrong.** It gives types to be tried: the body is read again with them, and each argument must have
the type of its parameter. What is false is refused, or was of no use. `returns` is not looked at: the rules say themselves which
exceptions a call raises. The effects are read from above, in the composed text, so those of a function of a third file count; but `source` and `code` are of the file
of the function alone: a summary is not stale when a file that this one imports changes: a list that a call gives back may be each of its arguments. A list that is an item of an argument is not looked at. With `entry` from the callers, `info["supposed"]` has "no other caller"; the translation does not rest on it.

PastaLean does not open the certificate; `info["summaries"]` repeats the reference.

Tests: `tests/test_modules.py`; `tests/modules/ferry` and `tests/modules/larder` were chosen before the rule, `clinic` and `nursery` before that of `m.f(x)`,
`bakery` and `harbor` before that of modules that import. Files at random, cut into modules at random, are put together and compared with a real import in CPython.
