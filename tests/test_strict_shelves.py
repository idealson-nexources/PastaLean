"""Strict translation of lists held in a dict with text keys (`PastaLean/PyVerify/Strict/Shelves.lean`)."""
import ast
import copy
import json
import subprocess
import sys

from pastalean import Session
from pastalean.backend.lean import run_program
from test_strict_rules import refused, rename

D = "d: dict[str, list[int]]"

#: Source, the cells that may change, calls in Python (their printed line is compared), changes of the emitted Lean.
ADMITTED = [
    (f"def add({D}, x: int) -> int:\n    d[\"a\"].append(x)\n    return len(d[\"b\"])\n", ['v0["a"]'],
     ["p, d = [1], {'z': [0], 'a': [5], 'b': [6]}; print(add(d, 7), d)",
      "p = [1]; d = {'b': p, 'a': p}; print(add(d, 7), d)",
      "p, d = [1], {'a': [5]}; print(call(add, d, 7), d)", "p, d = [1], {'b': [5]}; print(call(add, d, 7), d)"],
     [('getItemM d "b"', 'getItemM d "a"'), ('getItemM d "a"', 'getItemM d "b"'), ("pyAppend __hc_l x", "__hc_l")]),
    (f"def same({D}, y: list[int], x: int) -> tuple[int, bool]:\n    d[\"a\"].append(len(y) * x)\n"
     "    return len(d[\"b\"]), y is d[\"b\"]\n", ['v0["a"]'],
     ["p = [1]; d = {'a': p, 'b': p}; n, b = same(d, p, 3); print(n, b, d)",
      "p = [1]; d = {'a': p, 'b': [1, 3]}; n, b = same(d, p, 3); print(n, b, d)"],
     [("PastaLean.pyIs y (←", "! PastaLean.pyIs y (←"), ('PastaLean.pyIs y (← PastaLean.getItemM d "b")', "true")]),
    (f"def put({D}, y: list[int], k: str) -> bool:\n    d[k] = y\n    del d[\"b\"]\n    y.append(1)\n"
     "    return y is not d[\"c\"]\n", ["v1", "keys of v0"],
     ["p = [1]; d = {'a': [0], 'b': [2], 'c': [3]}; print(put(d, p, 'a'), d)",  # replaced: keeps its place
      "p = [1]; d = {'a': [0], 'b': [2], 'c': [3]}; print(put(d, p, 'z'), d)",  # new: at the end
      "p = [1]; d = {'a': [0], 'b': [2]}; print(put(d, p, 'c'), d)",
      "p = [1]; d = {'a': [0]}; print(call(put, d, p, 'q\\'\\n'), d)"],  # KeyError after the first write
     [('PastaLean.delItemM d "b"', "pure ()"), ("setItemM d k y", 'setItemM d "k" y')]),
    (f"def again({D}) -> int:\n    x = d[\"a\"]\n    del d[\"a\"]\n    d[\"a\"] = x\n    x.append(9)\n"
     "    return d[\"a\"][-1] + len(d)\n", ['v0["a"]', "keys of v0"],
     ["d = {'a': [1], 'b': [2]}; print(again(d), d)"],  # deleted and put back: the last key
     [('PastaLean.delItemM d "a"', "pure ()")]),
    (f"def share({D}, k: str) -> int:\n    x = d[\"a\"]\n    if k in d:\n        x.append(1)\n"
     "    elif \"b\" not in d:\n        d[\"b\"] = x\n    else:\n        d[\"b\"] = d[\"a\"]\n"
     "    d[\"b\"].append(len(d))\n    return d[\"a\"][-1]\n",
     ['v0["b"]', 'v0["a"]', "keys of v0"],
     ["d = {'a': [1], 'b': [2]}; print(share(d, 'b'), d)", "d = {'a': [1], 'b': [2]}; print(share(d, 'q'), d)",
      "d = {'a': [1]}; print(share(d, 'q'), d)", "d = {'a': [1]}; print(call(share, d, 'a'), d)"],
     [("if h_2 : !", "if h_2 : ")]),
    (f"def fresh({D}, x: int) -> None:\n    n = [x, len(d[\"a\"])]\n    d[\"n\"] = n\n    n.append(3)\n", ["keys of v0"],
     ["d = {'a': [1]}; print(fresh(d, 4), d)", "d = {'n': [1], 'a': []}; print(fresh(d, 4), d)"],
     [('getItemM d "a"', 'getItemM d "n"')]),
    (f"def index({D}, k: str, i: int) -> int:\n    d[\"a\"].append(d[\"b\"][len(d[\"a\"]) - i])\n"
     "    if len(d[\"a\"]) < d[k][0] + i:\n        return i\n    return d[k][i]\n", ['v0["a"]'],
     ["d = {'a': [1], 'b': [5, 6]}; print(index(d, 'a', 0), d)", "d = {'a': [1], 'b': [5, 6]}; print(index(d, 'b', 1), d)",
      "d = {'a': [1], 'b': []}; print(call(index, d, 'b', 1), d)"],
     [("(0 : Int)) +ₚ i", "(1 : Int)) +ₚ i")]),
    (f"def look(e: dict[str, list[int]], {D}, y: list[int]) -> tuple[int, bool]:\n    t = len(y)\n    e[\"a\"] = y\n"
     "    if y is d[\"a\"]:\n        t += 1\n    return t, \"b\" in d\n", ["keys of v0"],
     ["p = [1]; d = {'a': [1]}; n, b = look(d, d, p); print(n, b, d)",  # the same dict twice
      "p = [1]; d = {'a': [1]}; e = {}; n, b = look(e, d, p); print(n, b, d, e)"],
     [("if h_1 : PastaLean.pyIs y", "if h_1 : ! PastaLean.pyIs y")]),
    (f"def nothing({D}) -> bool:\n    return len(d) == 0\n", [],
     ["print(nothing({}))", "print(nothing({'a': []}))"], [("(0 : Int)", "(1 : Int)")]),
]

#: Source and a part of the reason.
KEPT_OUT = [
    (f"def f({D}) -> int:\n    d[1] = d[\"a\"]\n    return 0\n", "name-or-type"),  # `1` and `True` are one key
    (f"def f({D}) -> int:\n    return len(d[True])\n", "name-or-type"),
    (f"def f({D}, k: int) -> int:\n    return len(d[k])\n", "name-or-type"),
    ("def f(d: dict[int, list[int]]) -> int:\n    return len(d)\n", "type"),
    ("def f(d: dict, x: int) -> int:\n    return x\n", "type"),
    ("def f(d: dict[str, int]) -> int:\n    return d[\"a\"]\n", "type"),
    (f"def f({D}) -> list[int]:\n    return d[\"a\"]\n", "type"),
    (f"def f({D}) -> int:\n    e = d\n    return len(e)\n", ""),
    (f"def f({D}) -> bool:\n    return d[\"a\"] == d[\"b\"]\n", "name-or-type"),  # `==` compares the contents
    (f"def f({D}) -> int:\n    return len(d.get(\"a\"))\n", ""),
    (f"def f({D}) -> int:\n    n = 0\n    for k in d:\n        n += 1\n    return n\n", "For"),
    (f"def f({D}) -> int:\n    d[\"a\"] = []\n    return 0\n", "name-or-type"),
    (f"def f({D}) -> int:\n    d[\"a\"] += [1]\n    return 0\n", "name-or-type"),
    (f"def f({D}) -> int:\n    d[\"a\"][0] = 1\n    return 0\n", "name-or-type"),
    (f"def f({D}) -> int:\n    d[\"a\"].pop()\n    return 0\n", "Expr"),
    (f"def f({D}) -> int:\n    del d\n    return 0\n", "Delete"),
    (f"def f({D}) -> int:\n    x = d[\"a\"]\n    x = 1\n    return x\n", "type of a local"),
    (f"def f({D}) -> int:\n    if \"a\" in d:\n        x = d[\"a\"]\n    return len(x)\n", ""),
    (f"def f({D}) -> int:\n    if \"a\" in d:\n        return 1\n", "end-without-return"),
    (f"def f({D}) -> None:\n    print(d)\n", "Expr"),
    ("def f(str: int, d: dict[str, list[int]]) -> int:\n    return str\n", "type"),
]

CALL = """
def call(f, *a):
    try:
        return f(*a)
    except (KeyError, IndexError) as e:
        return f"{type(e).__name__} {e}"
"""


def in_lean(source, code, calls):
    """What the emitted program gives for the calls, the arguments being made by a small reader of `calls`."""
    name = ast.parse(source).body[0].name
    lines = []
    for line in calls:
        env, made, heap = {}, {}, ["do"]

        def make(node):
            """The Lean name of the cell of a list or a dict, made once for each object."""
            match node:
                case ast.Name(x):
                    return env[x]
                case ast.List(es):
                    n = f"c{len(made)}"
                    made[n] = 1
                    heap.append(f"    let {n} : Ref (List Int) ← alloc [{', '.join(ast.unparse(e) for e in es)}]")
                    return n
                case ast.Dict(ks, vs):
                    vs = [make(v) for v in vs]
                    n = f"c{len(made)}"
                    made[n] = 1
                    pairs = ", ".join(f"({json.dumps(k.value)}, {v})" for k, v in zip(ks, vs))
                    heap.append(f"    let {n} : Ref (PyOrdDict String (Ref (List Int))) ← "
                                f"alloc (PyOrdDict.ofList [{pairs}])")
                    return n
                case ast.Constant(value=str() as s):
                    return json.dumps(s)
            return f"({ast.unparse(node)})"

        *before, last = ast.parse(line).body
        call = None
        for node in before:
            pairs = zip(node.targets[0].elts, node.value.elts) if isinstance(node.value, ast.Tuple) \
                else [(node.targets[0], node.value)]
            for x, v in pairs:
                if isinstance(v, ast.Call):
                    call = v
                else:
                    env[x.id] = make(v)
        shown = [n.id for n in last.value.args if isinstance(n, ast.Name) and n.id in env]
        call = call or last.value.args[0]
        args = call.args[1:] if call.func.id == "call" else call.args
        heap.append(f"    let cs := [{', '.join(env[x] for x in shown)}]" if shown else
                    "    let cs : List (Ref (PyOrdDict String (Ref (List Int)))) := []")
        heap.append(f"    let out ← tryCatch (do return said (← {name} {' '.join(map(make, args))})) "
                    "fun e => return s!\"{e.kind} {e.msg}\"")
        heap.append("    let ds ← cs.mapM fun c => do")
        heap.append("      let ps ← (← readRef c).items.mapM fun (k, r) => do return (k, ← readRef r)")
        heap.append("      return pyStringify (PyOrdDict.mk ps)")
        heap.append("    return \" \".intercalate (out :: ds)")
        body = "\n".join(heap)
        lines.append(f"  show_ ({body} : HeapM Val String)")
    head, end = code.rsplit("end PastaLean.User.Root", 1)
    return head + """
class Said (α : Type) where said : α → String
export Said (said)
instance : Said Unit := ⟨fun _ => "None"⟩
instance : Said Int := ⟨toString⟩
instance : Said Bool := ⟨fun b => pyStringify b⟩
instance : Said (Int × Bool) := ⟨fun (n, b) => s!"{n} {pyStringify b}"⟩
def show_ (p : HeapM Val String) : IO Unit := match p.run ⟨fun _ => none, 0, fun _ _ => rfl⟩ with
  | .ok s _ => IO.println s | .error e _ => IO.println s!"!{e.kind}"
end PastaLean.User.Root
open PastaLean.User.Root in
def main : IO Unit := do
""" + "\n".join(lines) + end


def main():
    wrong = calls_ = 0
    with Session(mode="run", best_effort=False) as s:
        for source, writes, calls, changes in ADMITTED:
            info, result = s.strict_candidate(source.encode())
            assert result is not None, (source, info)
            cert, code, ir = info["certificate"], result.lean_code, info["trace"]["frontend"]
            assert info["rule"] == "shelves" and info["mode"] == "heap" and cert["writes"] == writes, info
            assert set(info["proved"]["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"}
            other, again = s.strict_candidate(rename(source).encode())
            assert again is not None and other["proved"]["function"] == info["proved"]["function"], other
            for old, new in changes:
                assert old in code, (old, code)
                refused(s, ir, cert, code.replace(old, new, 1), "emitted")
                wrong += 1
            for i in range(len(cert["facts"])):
                refused(s, ir, {**cert, "facts": cert["facts"][:i] + cert["facts"][i + 1:]}, code, "certificate", "facts")
            for part in ("reads", "writes"):
                if cert[part]:
                    refused(s, ir, {**cert, part: cert[part][1:]}, code, "certificate", part)
            refused(s, ir, {**cert, "mode": "value"}, code, "certificate", "observable-state-requires-heap")
            refused(s, ir, {**cert, "body": cert["body"].replace("v0", "v1")}, code, "certificate", "body")
            python = subprocess.run([sys.executable, "-c", source + CALL + "\n" + "\n".join(calls)],
                                    capture_output=True, text=True)
            assert not python.stderr, python.stderr
            lean = run_program(in_lean(source, code, calls), timeout=120)
            assert lean.stdout == python.stdout, (source, python.stdout, lean.stdout, lean.stderr)
            calls_ += len(calls)
        for source, part in KEPT_OUT:
            info, result = s.strict_candidate(source.encode())
            assert result is None and part in info.get("detail", "") + str(info.get("error")), (source, info)
        # The proposer is not trusted: a key that is no text, in the IR and in the text of the certificate.
        source = f"def f({D}) -> int:\n    return len(d[1])\n"
        refused(s, s.to_json_ir(source), dict(
            mode="heap", facts=[["live-dict-of-int-lists", 0], ["builtin-len"]], reads=["v0[1]"], writes=[],
            body="return len(v0[1]); "), "", "function")
        # The right IR with a store changed there and in the Lean: the proposer read another source.
        source = ADMITTED[0][0]
        info, result = s.strict_candidate(source.encode())
        ir = copy.deepcopy(info["trace"]["frontend"])
        ir["body"][0]["body"][0]["value"]["func"]["value"]["slice"]["value"] = "b"
        refused(s, ir, info["certificate"], result.lean_code.replace('d "a"', 'd "b"'), "certificate", "body")
    print(f"strict rules for lists in a dict passed: {len(ADMITTED)} functions and their renamed variants, {calls_} "
          f"calls as in Python, {wrong} wrong translations, {len(KEPT_OUT)} forms refused")


if __name__ == "__main__":
    main()
