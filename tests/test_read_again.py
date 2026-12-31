"""Is each text that is emitted read by Lean as the term that the generator made (`PastaLean/ReadAgain.lean`)? The examples, the programs chosen
before the rules, and programs made at random whose lines begin with each kind of expression. A line that begins with a minus was read as a
subtraction from the line before.

  python3 test_read_again.py [SEED [HOW MANY]]"""
import collections
import os
import pathlib
import random
import re
import subprocess
import sys

os.environ["PASTALEAN_READ_AGAIN"] = "1"
from pastalean import Session
from test_strict_blocks import Bodies

ROOT = pathlib.Path(__file__).resolve().parent.parent
LAST = {"int": ["n", "-n", "3", "-2"], "bool": ["b", "not b", "n > 1"], "list": ["xs", "[n]", "[]"], "tuple": ["(n, 1)"], "str": ["s", "'a'"]}
#: `I`, `B`, `L`, `T`, `S`: an expression of this type.
FORMS = {
    "int": ["-I", "~I", "+I", "(I - I)", "I + I", "I * I", "-I * I", "len(L)", "[I, I][0]", "L[0]", "sum(L)", "(I if B else I)", "(lambda k: I - k)(I)", "T[0]", "-L[0]",
            "sum([-k for k in L])", "max(I, I)", "I // 3", "-I % 5", "abs(I)", "int(B)"],
    "bool": ["not B", "B and B", "B or B", "I < I", "-I < I <= I", "I in L", "L == L", "-I == I"],
    "list": ["[I, -I]", "[-k for k in L]", "[k for k in L if -k > I]", "sorted(L)", "L + L", "[I] + L", "L[1:]", "list(range(I))", "(L if B else L)"],
    "tuple": ["(I, I)", "(-I, I)"], "str": ["S + S", "str(I)", "'-' + S"]}
WORDS = {"int": "int", "bool": "bool", "list": "list[int]", "tuple": "tuple[int, int]", "str": "str"}
KINDS = {k[0].upper(): k for k in WORDS}
#: The generator without `guardMinus`: the term as it was, and the text that Lean's printer gives of it.
SEEN = """import PastaLean.ReadAgain
open Lean
def tried (code : TSyntax `term) : CoreM String := do
  try PastaLean.readAgain `term code (← PrettyPrinter.ppTerm code); return "same" catch e => return (← e.toMessageData.toString).takeWhile (· != '\\n') |>.toString
run_cmd Elab.Command.liftCoreM do
  let x := mkIdent `x
  -- Two names that are written `x`; a `do` that is a value, and a statement.
  IO.println (← tried (← `(fun ($x : Nat) => let x := 5; $x)))
  let d := mkIdent `default
  IO.println (← tried (← `(fun ($d : Nat) => (default : Nat))))
  IO.println (← tried (← `(fun ($x : Option Nat) => if let some x := (none : Option Nat) then $x else $x)))
  let inner : TSyntax `doElem := ⟨mkNode ``Lean.Parser.Term.doExpr #[← `(do return 1)]⟩
  IO.println (← tried (← `((do $inner:doElem; return 2 : Id Nat))))
  let one ← `(do return 1)
  let nested : TSyntax `doElem := ⟨mkNode ``Lean.Parser.Term.doNested #[mkAtom "do", one.raw[1]]⟩
  let more : TSyntax `doElem := ⟨mkNode ``Lean.Parser.Term.doExpr #[← `(do $nested:doElem)]⟩
  IO.println (← tried (← `((do $more:doElem; return 2 : Id Nat))))
  for body in [← `(- n), ← `((- n)), ← `((n, v))] do
    IO.println (← tried (← `(fun (n v : Int) =>
      let x := v
      $body)))
  IO.println (← tried (← `((do (do return 1); return 2 : Id Nat))))
"""


def expression(rand, t, depth=0):
    if depth > 2:
        return rand.choice(LAST[t])
    return re.sub(r"[IBLTS]", lambda m: expression(rand, KINDS[m[0]], depth + 1), rand.choice(FORMS[t]))


def program(rand):
    t = rand.choice([*WORDS, "int"])
    lines = [f"def f(n: int, b: bool, xs: list[int], s: str) -> {WORDS[t]}:"]
    for k in range(rand.randrange(1, 5)):
        lines += rand.choice([[f"v{k} = {expression(rand, rand.choice([*WORDS]))}"], [f"v{k} = {expression(rand, rand.choice([*WORDS]))}"],
                              [f"if {expression(rand, 'bool')}:", f"    return {expression(rand, t)}"], [f"a{k}, c{k} = {expression(rand, 'int')}, {expression(rand, 'int')}"],
                              [f"g{k} = lambda k: {expression(rand, 'int')}"],
                              [f"w{k} = 0", f"for q in {expression(rand, 'list')}:", f"    w{k} += {expression(rand, 'int')}"]])
    return "\n    ".join([*lines, f"return {expression(rand, t)}"]) + "\n"


def main():
    seed, many = map(int, [*sys.argv[1:], *[5, 150][len(sys.argv) - 1:]])
    ran = subprocess.run(["lake", "env", "lean", "--stdin"], input=SEEN, capture_output=True, text=True, cwd=ROOT)
    said = ran.stdout.strip().split("\n")
    assert len(said) == 9 and all(s.startswith("read again:") for s in said[:6]) and said[6:] == ["same"] * 3, ran
    rand, bodies = random.Random(seed), Bodies(random.Random(seed))
    texts = [(str(f.relative_to(ROOT)), f.read_text()) for d in ("example_scripts", "tests/transfers", "tests/modules") for f in sorted((ROOT / d).rglob("*.py"))]
    texts = [(name, text) for name, text in texts if len(text) < 12000]
    texts.append(("a name of the generator", "def f(m: list[list[int]], row: int) -> list[int]:\n    return m[:, row]\n"))
    for i in range(many):
        try:
            texts.append((f"at random {i}", bodies.file()[0] if i % 3 == 0 else program(rand)))
        except RecursionError:  # An expression that has no end.
            pass
    done, wrong = collections.Counter(), []
    with Session(mode="run", best_effort=False) as session:
        for name, text in texts:
            for heap in (False, True):
                try:
                    result = session.translate(text, heap=heap)
                except Exception as why:  # The file is refused before the backend sees it.
                    done["refused"] += 1
                    assert "read again" not in str(why), (name, why)
                    continue
                done["read again" if result.ok else "refused"] += 1
                if "read again:" in str(result.error):
                    wrong.append((name, heap, text, str(result.error)[:1500]))
    assert not wrong, "\n".join(map(str, wrong[:3]))
    assert done["read again"] > len(texts), done
    print(f"texts that Lean reads as they were made: {done['read again']}, of {len(texts)} programs with and without --heap; {done['refused']} refused")


if __name__ == "__main__":
    main()
