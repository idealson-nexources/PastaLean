# One function, a part of it in Lean and a part in an interpreter

`pastalean.split.split(session, source, name)` takes a module and the name of one of its functions, finds what may
run as translated Lean, and gives a program and a decision. It is for an interpreter written in Lean that wants to
run a pure loop of a Python function as compiled code, and to keep the rest, on the same objects.

```python
def mixed(xs, d, gate):
    total = weighted(xs)        # pure: a function of the module, a loop on integers
    d["a"].append(total)        # state: lists and dicts, whose operations have a known law
    y = gate.value              # interpreted: a property, any Python code
    return len(d["b"]), y is d["b"]     # state
```

gives

```lean
def mixed {m : Type → Type} [Monad m] {V : Type} (rt : PastaLean.Split.Runtime m V) (v0 v1 v2 : V) : m V := do
  if ← rt.quiet then
    -- pure
    let t1 ← rt.region "weighted" ["len"] [.ints] (fun gs => weighted_array (PastaLean.Split.intsAt gs 0)) [v0]
    let mut v3 := t1
    -- state
    let t2 ← rt.item v1 "a"
    rt.append t2 v3
    -- interpreted
    let t3 ← rt.attr v2 "value"
    ...
  else rt.whole [v0, v1, v2]
```

`Runtime` (`PyAPI/Split.lean`, which imports nothing) is the interface, a parameter: a record of operations in the
monad and on the objects of the interpreter. PastaLean has no implementation of it, only the model below.

## The three regions

| Region | What it holds | Where it runs |
|---|---|---|
| pure | the call of a function defined once at the top of the module, annotated with `int` and `list[int]`, that the rules for lists admit in value mode ([strict-rules.md](strict-rules.md)) and that makes no list | the emitted definition, on an `Array Int` |
| state | `d["k"]`, `len`, `.append`, `is`, `+ - *`, comparisons, `if` | the operations of `Runtime` |
| interpreted | the read of an attribute | the interpreter |

A state operation on an object of another kind, or on a key that is not there, is the interpreter's too: the region
says what is expected, not what is assumed.

## What is looked at when the program runs

- At the entry: nobody traces (`quiet`). Else the interpreter runs the whole function, before any effect.
- Where each pure region begins, `region`: nobody traces; the name `weighted`, and the builtins that it reads, give
  what the module says (`still`); the arguments are exact integers and exact lists of exact integers (`given`). Else the
  interpreter makes that call.

**The name bound again, a list changed.** The property may bind `weighted` again, put a text in `xs`, or begin to
trace. A pure region before it has run already, as in Python. One after it looks again: it then sees the new list, or
leaves the call to the interpreter, which calls the new function. So the split needs no rule that forbids a pure
region after an interpreted one.

## What is proved

`Strict/Split.lean`, once:

- `Host` is any interpreter. It has a state of its own and, for every operation that the known laws do not cover, any
  function of the whole world: its own state and the shared cells. It may append to `d["a"]`, count, bind names, raise.
- `Prog.python` is what Python does: at a pure call, while nobody traces and the names are what they were, the text of
  the function runs on the cells (`Lists.Prog.run`); otherwise the host says what happens.
- `region_sound`: a pure region gives the value of the call and leaves the cells as they were.
- `split_sound`: for every host, all arguments and every world, the split function ends as the interpreter that runs the
  whole function does: the same value or the same exception, in the same world. So what was written before an exception
  is there, and nothing after it has run (`stops`).

For each split, by the kernel, on the emitted text itself, with no other axiom than the three standard ones:

1. `Prog.value weighted [xs] = .ok (weighted xs)`: the loop ends and no index is outside;
2. `weighted_array xs = weighted xs.toList`: the text on arrays is the one on lists;
3. `mixed rt v0 v1 v2 = Prog.split rt p codes [v0, v1, v2]` for every `rt` in every lawful monad;
4. `∀ h, h.Faithful p → ∀ v0 v1 v2, mixed h.runtime v0 v1 v2 = h.whole [v0, v1, v2]`.

`Faithful` is the hypothesis on the interpreter: where nobody traces when the function starts, running it whole does
what `Prog.python` says. `faithful_met`: any host can be completed so that it holds.

The certificate says the body, the regions, the checks, the hypotheses and the cost. The backend reads the function
again from the IR, computes them again and refuses any difference (`Strict/SplitTask.lean`).

## What is not proved

- `runtime-laws`: that the `Runtime` of a real interpreter does what `Host.runtime` says, in particular that `quiet`,
  `still` and `given` run no Python code and say the truth. That is for the interpreter to prove or to test.
- `faithful-interpreter`: `Faithful` itself. It leaves out the frame: an interpreted region that looks at the frame of
  its caller, or sets a trace on it, sees that `mixed` has none.
- That the compiler of Lean gives what the term says, and that memory suffices.

## The cost

`cost` in the certificate counts what can be counted without a run: the lists read whole (`copies`), the pure
functions with a loop (`loops`), the operations given to the interpreter (`handed`); `remark` says it in words. The
content of a list is copied to an `Array Int` where a pure region begins, one step for each item: a gain only when
the loop does more than that. A pure function without a loop costs more than it saves. Nothing is measured here.

## Refused

The called function writes, makes a list, reads an attribute, has an index or a loop that is not proved; it is
decorated, defined twice or bound again by the module; its name is a parameter or a local; the argument of a call or of
`append` is more than a name or a constant (Python looks `append` up before it evaluates the argument); `d["k"] = v`,
`del`, `+=`, other methods, loops, `try`, `yield`, `and`/`or`, a condition that is not one comparison; a name that a path
leaves unbound; no pure call at all.

Tests: `tests/test_split.py`. The programs run with an interpreter written in Lean for the test, whose property
does all of the above, against CPython.
