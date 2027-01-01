"""Functions with branches, loops, item writes and `pop` (`PastaLean/PyVerify/Strict/Blocks.lean`).

Needs a backend. `CPYTHON` is the interpreter that the emitted programs are compared with. `python3 test_strict_blocks.py
random [seed]`: only the files at random;
`elsewhere`: the forms that the rules for one function refuse and that this one takes."""
import ast
import copy
import json
import random
import re
import sys
from pathlib import Path

from pastalean import Session
from pastalean.backend.lean import run_program
from bounded import watch
from test_strict_calls import SHOWN, Maker, compared, refused, rename, sample

HERE = Path(__file__).resolve().parent / "transfers"


def transfer(name):
    """A program that was chosen before the rule, and its calls, in the form that `compared` takes."""
    case = next(c for c in json.loads((HERE / "cases.json").read_text())["cases"] if c["file"] == f"{name}.py")
    calls = []
    for call in case["calls"]:
        # `compared` takes a name with `r` for a list of lists.
        *made, last = re.sub(r"\br\b", "q", call).split("; ")
        if "list[bool]" in (HERE / case["file"]).read_text():  # Its first list, `x` or `p`: with `on` for one of truth values.
            made, last = [re.sub(r"\b[xp]\b", "on", m) for m in made], re.sub(r"\b[xp]\b", "on", last)
        while plain := re.search(r"(?<=[(,\s])\[[-\d, ]*\](?=[,)])", last):
            made.append(f"{'zyx'[len(made)]} = {plain[0]}")
            last = last.replace(plain[0], made[-1][0], 1)
        calls.append((last[:last.index("(")], ";".join(m.replace(" ", "") for m in made), last[last.index("(") + 1:-1]))
    return (HERE / case["file"]).read_text(), calls


#: The body of a loop that reads the list as it was before the first turn.
FROZEN = ("PastaLean.iterStepM p'_hc_of_x_1 p'_hc_size_x_1 p'_hc_at_x_1",
          "(if p'_hc_at_x_1 < p'_hc_size_x_1 then PastaLean.iterStepM p'_hc_of_x_1 p'_hc_size_x_1 p'_hc_at_x_1 else pure none)")
#: Source, calls, wrong translations: a change of the emitted text.
ADMITTED = [
    (*transfer("parcel"), [("> limit", "≥ limit"), ("return Bool.false", "return Bool.true")]),
    (*transfer("dial"), [("value < low", "value ≤ low")]),
    (*transfer("undo"), [("popItemM moves (-1 : Int)", "popItemM moves (0 : Int)"), ("≤ kept", "< kept")]),
    (*transfer("counter_queue"), [("popItemM waiting place", "getItemM waiting place")]),
    (*transfer("coins"), [("pyFloorDivM amount coin", "pyFloorDivM coin amount")]),
    (*transfer("shift_plan"), [("setItemM plan there saved", "setItemM plan here saved")]),
    (*transfer("water_meter"), [("total +ₚ (1 : Int)", "total +ₚ (2 : Int)"), ("p'_broke_1 := true", "p'_broke_1 := false")]),
    (*transfer("smooth"), [("changed +ₚ (1 : Int)", "changed"), ("p'_hc_at_level_1 + 1", "p'_hc_at_level_1 + 2")]),
    (*transfer("locker"), [("uses i (0 : Int)", "uses i (1 : Int)"), ("≤ limit", "< limit"), ("seen +ₚ", "seen -ₚ")]),
    (*transfer("ferry"), [("> best", "≥ best"), ("(-1 : Int)", "(0 : Int)")]),
    (*transfer("staircase"), [("rising := Bool.false", "rising := Bool.true"), ("then decide (last > (0 : Int)) else rising", "then rising else decide (last > (0 : Int))")]),
    (*transfer("toggles"), [("lit := !PastaLean.pyTruthy lit", "lit := PastaLean.pyTruthy lit"), ("!PastaLean.pyTruthy loud", "PastaLean.pyTruthy loud"),
                            ("let mut loud : Bool := Bool.false", "let mut loud : Bool := Bool.true")]),
    (*transfer("guest_list"), [("removeM guests guest", "removeM guests (0 : Int)"), ("removeM guests guest", "removeM gone guest"),
                               ("iterStepM p'_hc_of_guest_1 p'_hc_size_guest_1 p'_hc_at_guest_1",
                                "(if p'_hc_at_guest_1 < p'_hc_size_guest_1 then PastaLean.iterStepM p'_hc_of_guest_1 p'_hc_size_guest_1 p'_hc_at_guest_1 else pure none)")]),
    (*transfer("swap_shift"), [("removeM early worker", "removeM late worker"),
                               ("PastaLean.removeM early worker", "let _ ← PastaLean.popItemM early (0 : Int)")]),
    # The middle twice, a part evaluated after a comparison that is false, the last two in the other order.
    (*transfer("thermostat"), [("pure (decide (p'_part_1 ≤", "pure (decide ((← PastaLean.popItemM readings (-1 : Int)) ≤"),
                               ("let p'_part_1 := (← PastaLean.popItemM readings (-1 : Int))",
                                "let p'_part_1 := (← PastaLean.popItemM readings (-1 : Int))\n                  let _ ← next_high limits"),
                               ("pure false", "pure true"), ("p'_part_0 < p'_part_1", "p'_part_1 < p'_part_0")]),
    (*transfer("podium"), [("p'_part_1 > p'_part_2", "p'_part_0 > p'_part_2"), ("p'_part_2 ≥", "p'_part_2 >")]),
    # A parameter that is a truth value: read, changed by a loop, given to a function by its name, a comparison and a constant.
    (*transfer("night_rate"), [("pyTruthy night then", "pyTruthy !night then"), ("(2 : Int) *ₚ", "(3 : Int) *ₚ")]),
    (*transfer("draft"), [("!PastaLean.pyTruthy sealed)", "sealed)"), ("!PastaLean.pyTruthy done", "done"), ("urgent ||", "urgent &&")]),
    ("def odd(b: bool, n: int) -> bool:\n    for i in range(n):\n        b = not b\n    return b\n\n"
     "def f(xs: list[int], b: bool, n: int) -> bool:\n    if odd(n > 2, n) and odd(True, 2) or odd(b, len(xs)):\n        xs.append(n)\n    b = not b\n    return b\n",
     [("a=[]", "a, True, 3"), ("a=[]", "a, False, 0"), ("a=[1]", "a, False, 4"), ("a=[1]", "a, True, 1")],
     [("n > (2 : Int)", "n > (3 : Int)"), ("odd b ", "odd (!b) "), ("odd Bool.true", "odd Bool.false")]),
    # Truth values that a loop over a growing list changes, with integers between them; one bound in a branch.
    ("def flags(xs: list[int], n: int) -> bool:\n    a = n > 0\n    k = 0\n    b: bool = False\n    for x in xs:\n        a, b = b, a\n"
     "        k += 1\n        if a or k > n:\n            b = not b\n        c = a and b\n        if len(xs) < 5 and not c:\n            xs.append(k)\n"
     "        elif k == 7:\n            break\n    else:\n        b = k == n\n    return b or a and k > 2\n".replace("a, b = b, a", "t = a\n        a = b\n        b = t"),
     [("a=[1]", "a, 5"), ("a=[]", "a, 0"), ("a=[1,2,3]", "a, 2"), ("a=[1]", "a, -1")],
     [FROZEN, ("a := b", "a := a"), ("k == n", "k != n")]),
    # Lists of truth values: read, written, longer in a loop, gone over; `not` of the wrong item, `>` for `≥`, a copy.
    (*transfer("lamp_row"), [("«at» !PastaLean.pyTruthy", "«at» PastaLean.pyTruthy"), ("let p'_ret_1 := (← PastaLean.getItemM lamps «at»)",
        "let p'_ret_1 := !(← PastaLean.getItemM lamps «at»)"), ("switch lamps", "switch (← PastaLean.allocM (← PastaLean.readRefM lamps))")]),
    (*transfer("attendance"), [("a > limit", "a ≥ limit"), ("PastaLean.pyTruthy p then", "!PastaLean.pyTruthy p then"),
                               ("modifyRefM present (fun __hc_l => PastaLean.pyAppend __hc_l (decide (a > limit)))",
                                "modifyRefM present (fun __hc_l => (decide (a > limit)) :: __hc_l)")]),
    ('def f(xs: list[bool]) -> None:\n'
     '    for i in range(len(xs)):\n'
     '        xs[i] = not xs[i]\n',
     [("on=[True,False]", "on"), ("on=[]", "on")], [("i !PastaLean.pyTruthy", "i PastaLean.pyTruthy"), ("p'_hc_r_1 i !", "p'_hc_r_1 (0 : Int) !")]),
    # The three kinds of lists in one file, a call that writes in a condition, and an index below the start.
    ('def mark(seen: list[bool], rows: list[list[int]], at: int) -> bool:\n'
     '    if seen[at]:\n'
     '        return False\n'
     '    seen[at] = True\n'
     '    rows[0].append(at)\n'
     '    return True\n'
     '\n'
     '\n'
     'def visit(seen: list[bool], rows: list[list[int]], order: list[int], n: int) -> int:\n'
     '    fresh = 0\n'
     '    for i in range(n):\n'
     '        if mark(seen, rows, order[i]) and len(seen) > fresh:\n'
     '            fresh += 1\n'
     '            order.append(len(seen))\n'
     '    last = seen.pop()\n'
     '    seen.append(last or fresh == 0)\n'
     '    return fresh\n',
     [("on=[False,False,True];a=[];r=[a];b=[0,1,2]", "on, r, b, 3"), ("on=[False,False];a=[5];r=[a]", "on, r, a, 3"), ("on=[True];r=[];b=[0]", "on, r, b, 0"),
      ("on=[];r=[];b=[0]", "on, r, b, 1"), ("on=[False];r=[];b=[-1]", "on, r, b, 1"), ("on=[False];a=[];r=[a];b=[-2]", "on, r, b, 1")],
     [("setItemM seen «at» Bool.true", "setItemM seen «at» Bool.false"), ("popItemM seen (-1 : Int)", "getItemM seen (-1 : Int)"),
      ("> fresh", "≥ fresh"), ("then last else", "then Bool.false else")]),
    # Two names for one list, which a loop over the other makes longer: the item is read at its turn.
    ('def spread(xs: list[bool], ys: list[bool], n: int) -> int:\n'
     '    k = 0\n'
     '    for x in xs:\n'
     '        k += 1\n'
     '        if len(ys) < n:\n'
     '            ys.append(not x)\n'
     '        elif x:\n'
     '            ys[-k] = False\n'
     '    return k\n',
     [("on=[True,False]", "on, on, 6"), ("on=[True];on2=[]", "on, on2, 3"), ("on=[];on2=[True]", "on, on2, 3"), ("on=[True,True]", "on, on, 0"), ("on=[True,True];on2=[]", "on, on2, 1")],
     [FROZEN, ("__hc_l !PastaLean.pyTruthy x", "__hc_l PastaLean.pyTruthy x"), ("(-k) Bool.false", "(-k) Bool.true"), ("setItemM ys", "setItemM xs")]),
    # The end of a function in a loop over such a list, that is frozen or grows; `pop` at an index that is a name.
    ('def last_one(xs: list[bool], n: int) -> bool:\n'
     '    for x in xs:\n'
     '        if x:\n'
     '            return n > 0\n'
     '    for x in xs:\n'
     '        xs.append(x or n > 3)\n'
     '        if len(xs) > n:\n'
     '            return xs.pop(n)\n'
     '    else:\n'
     '        n = len(xs)\n'
     '    return n == 0\n',
     [("on=[True]", "on, 1"), ("on=[False]", "on, 5"), ("on=[False,False]", "on, 2"), ("on=[False]", "on, 0"), ("on=[False]", "on, -9"), ("on=[]", "on, 0"),
      ("on=[False]", f"on, {-2 ** 63 - 1}")],
     [tuple(p.replace("at_x_1", "at_x_2") for p in FROZEN),
      ("popItemM xs n", "popItemM xs (0 : Int)"), ("PastaLean.pyTruthy x then x", "PastaLean.pyTruthy x then Bool.false")]),
    (*transfer("flag_word"), [("pyBitXor word", "pyBitOr word"), ("pyShiftLeft word (1 : Int)", "pyShiftLeft word (2 : Int)"), ("-word - 1", "-word")]),
    (*transfer("dice"), [("(7 : Int)", "(8 : Int)"), ("^ₚ (2 : Int)", "^ₚ (3 : Int)"), ("pyBitAnd", "pyBitOr")]),
    # Two's complements without an end, for integers of any size and sign.
    ("def bits(xs: list[int], a: int, b: int) -> int:\n    xs.append(a & b)\n    xs.append(a | b)\n    xs.append(a ^ b)\n    xs.append(~a & ~b)\n"
     "    xs.append(a >> 3)\n    xs.append(b >> 70)\n    xs.append(a << 0)\n    xs.append(b << 65)\n    a |= b\n    b >>= 1\n    a **= 3\n    b <<= 2\n"
     "    return a ** 0 + b ** 1 ^ a\n",
     [("a=[]", f"a, {x}, {y}") for x in (0, -1, 5, -(2 ** 63), 2 ** 80 + 7) for y in (0, -1, 6, 2 ** 63 - 1, -(2 ** 64) - 3)],
     [("pyBitAnd a b", "pyBitAnd b (a + 1)"), ("pyBitOr a b", "pyBitXor a b"), ("(70 : Int)", "(71 : Int)")]),
    # An item is read at its turn, after what the turns before have written; the last text goes over a copy.
    ("def carry(xs: list[int]) -> int:\n    k = 0\n    for x in xs:\n        k += 1\n        if k < len(xs):\n            xs[k] += x\n    return k\n",
     [("a=[1,2,3]", "a"), ("a=[]", "a"), (f"a=[{2 ** 63 - 1},1,-{2 ** 64}]", "a")],
     [FROZEN, ("let p'_hc_of_x_1 := xs", "let p'_hc_of_x_1 ← PastaLean.allocM (← PastaLean.readRefM xs)")]),
    # The list that the loop goes over loses its items.
    ("def halve(xs: list[int]) -> int:\n    k = 0\n    for x in xs:\n        xs.remove(xs[-1])\n        k += x\n    return k\n",
     [("a=[1,2,3,4,5]", "a"), ("a=[]", "a"), ("a=[7,1,7]", "a"), (f"a=[{2 ** 70},{2 ** 70}]", "a")], [FROZEN]),
    # The list grows while the loop goes over it, up to `n` items.
    ("def grow(xs: list[int], n: int) -> int:\n    turns = 0\n    for x in xs:\n        turns += 1\n        if len(xs) < n:\n"
     "            xs.append(x + 1)\n    return turns\n",
     [("a=[1]", "a, 5"), ("a=[]", "a, 5"), ("a=[1,2,3]", "a, 2")],
     [FROZEN, ("turns +ₚ (1 : Int)", "turns +ₚ x"), ("< n", "≤ n")]),
    # `continue`, `break`, `else`, and what the loop has changed read after it.
    ("def total(xs: list[int], cap: int) -> int:\n    s = 0\n    seen = 0\n    for x in xs:\n        if x == 0:\n            continue\n"
     "        if s > cap:\n            seen = -1\n            break\n        s += x\n        xs[0] = s\n    else:\n        seen = len(xs)\n"
     "    return s * 10 + seen\n",
     [("a=[1,0,2]", "a, 9"), ("a=[4,4,4]", "a, 3"), ("a=[]", "a, 0"), ("a=[0,0]", "a, -1")],
     [FROZEN, ("p'_broke_1 := true", "p'_broke_1 := false"), ("seen := -(1 : Int)", "seen := (1 : Int)"), ("(!p'_broke_1)", "(p'_broke_1)")]),
    # Loops in loops: `break` leaves the inner one only.
    ("def grid(xs: list[int], n: int) -> int:\n    k = 0\n    for i in range(n):\n        for j in range(i):\n"
     "            if (i + j) % 2 == 0 and not j == 1:\n                xs.append(i * j)\n            elif j > 3 or i < 2:\n                break\n"
     "            k += 1\n        k -= 1\n    return k\n",
     [("a=[]", "a, 6"), ("a=[1]", "a, 0"), ("a=[1]", "a, -4")],
     [("j > (3 : Int)", "j > (2 : Int)"), ("pyRange i", "pyRange n"), ("k -ₚ (1 : Int)", "k")]),
    # Integers beyond 64 bits in the middle of a sum, and back.
    ("def swing(xs: list[int], n: int) -> int:\n    s = 0\n    for i in range(n):\n        s += xs[i] * 1000000000000000000000\n        xs[i] = s\n"
     "    for i in range(n):\n        s -= xs[i] // 3 % 1000\n    return s % 1000000007 - s // 7\n",
     [("a=[9223372036854775807,-9223372036854775807]", "a, 2"), ("a=[5,-7,2]", "a, 3"), ("a=[1]", "a, 2"), ("a=[]", "a, 0")],
     [("(1000 : Int)", "(1001 : Int)"), ("(3 : Int)", "(4 : Int)")]),
    # Results without annotation, read from the first `return`.
    ("def over(n: int, m: int):\n    return n > m\n\ndef cap(xs: list[int], n: int, m: int):\n    if over(n, m):\n        xs[0] = m\n        return m\n"
     "    return n\n\ndef caps(xs: list[int], n: int) -> int:\n    return cap(xs, n, 3) + cap(xs, 9, n)\n",
     [("a=[7]", "a, 2"), ("a=[7]", "a, 5"), ("a=[7]", "a, 10"), ("a=[]", "a, 9")],
     [("n > m", "n ≥ m"), ("return n)", "return m)")]),
    # A truth value that nobody reads, in a branch of a loop that ends the function.
    ("def unread(xs: list[int], k: int) -> int:\n    for i in range(3):\n        if k == 0:\n            xs.append(1)\n        else:\n"
     "            b = k != 2\n            k *= 2\n        if k != 1:\n            xs.append(2)\n    return k\n",
     [("a=[]", "a, 0"), ("a=[]", "a, 1"), ("a=[]", "a, 2")],
     [("__hc_l (1 : Int)", "__hc_l (2 : Int)"), ("k *ₚ (2 : Int)", "k")]),
    # Truth values: `and` and `or` stop, `not`, a comparison of three parts, a call that writes in a condition.
    ("def between(a: int, b: int, c: int) -> bool:\n    return a < b <= c\n\ndef push(xs: list[int], n: int) -> bool:\n    if between(0, n, 9):\n"
     "        xs.append(n)\n        return True\n    raise ValueError(\"no\")\n\ndef both(xs: list[int], n: int) -> bool:\n"
     "    return push(xs, n) and push(xs, n + 1) or len(xs) == 0\n",
     [("a=[]", "a, 1"), ("a=[]", "a, 9"), ("a=[]", "a, 0")],
     [("b ≤ c", "b < c"), ("== (0 : Int)", "!= (0 : Int)"), ("n +ₚ (1 : Int)", "n +ₚ (2 : Int)")]),
    # What is written before `pop` is read before it; an item of an inner list; the target is evaluated once.
    ("def pops(xs: list[int], rows: list[list[int]], n: int) -> int:\n    k = xs[0] + xs.pop(0) * len(xs)\n    rows[0][-1] -= xs.pop()\n"
     "    xs.pop(n)\n    rows[n].pop()\n    return k // n - k % n\n",
     [("a=[1,2,3,4,5];r=[a,[7]]", "a, r, 1"), ("a=[1,2,3];b=[4];r=[b,[7]]", "a, r, 0"), ("a=[1];r=[a]", "a, r, 0"), ("a=[];r=[a]", "a, r, 0")],
     [("popItemM xs n", "popItemM xs (0 : Int)"), ("pyModM k n", "pyModM n k")]),
    # Calls: in a loop, with a summary that writes; the result of one is the index of the other.
    ("def step(cursor: list[int]) -> int:\n    cursor[0] += 1\n    return cursor[0] - 1\n\ndef reset(scores: list[int], factor: int) -> int:\n"
     "    total = 0\n    for i in range(len(scores)):\n        total += scores[i] * factor\n        scores[i] = 0\n    return total\n\n"
     "def turns(scores: list[int], cursor: list[int], n: int) -> int:\n    for i in range(n):\n        scores[step(cursor) % len(scores)] += reset(scores, i)\n"
     "    return cursor[0]\n",
     [("a=[1,2,3];c=[0]", "a, c, 4"), ("a=[1,2]", "a, a, 3"), ("a=[];c=[5]", "a, c, 1"), ("a=[1];c=[]", "a, c, 0"), ("a=[1];c=[]", "a, c, 1")],
     [("reset scores i", "reset scores (1 : Int)"), ("step cursor", "step scores")]),
    # `range` with a start and a step.
    (*transfer("relay"), [("pyRange last (first +ₚ (1 : Int))", "pyRange last first"), ("gap > best", "gap ≥ best +ₚ (0 : Int) -ₚ (1 : Int)")]),
    (*transfer("rungs"), [("pyRange top (2 : Int)", "pyRange top (1 : Int)"), ("pyRange top (2 : Int)", "pyRange top")]),
    (*transfer("fence"), [("(0 : Int) (3 : Int)", "(0 : Int) (2 : Int)"), ("pyRange (-(1 : Int))", "pyRange (0 : Int)"), ("(-(2 : Int))", "(2 : Int)")]),
    (*transfer("patrol"), [("← PastaLean.pyRangeM stop start step", "PastaLean.pyRange stop start step"),
                           ("pyRangeM stop start step", "pyRangeM start stop step")]),
    # The arguments from left to right, before the first turn: each changes the list that the next one reads.
    ("def f(xs: list[int]) -> int:\n    t = 0\n    for i in range(xs.pop(), xs.pop(0)):\n        t = t * 3 + i\n    for i in range(xs[0], len(xs), xs.pop()):\n"
     "        t = t * 3 + i\n        xs.append(i)\n    return t\n",
     [("a=[5,2,1]", "a"), ("a=[1]", "a"), ("a=[]", "a"), ("a=[9,0,1,1,2]", "a"), ("a=[9,3,0,-1,2]", "a"), ("a=[3,1,0,2]", "a")],
     [("start := (← PastaLean.popItemM xs (-1 : Int))", "start := (← PastaLean.popItemM xs (0 : Int))")]),
    (*transfer("roll_call"), [("names", "late"), ("let name := Prod.snd p'_pair_1", "let name := Prod.fst p'_pair_1"),
                              ("from_p'_pair_1_1 : Int := 0", "from_p'_pair_1_1 : Int := 1")]),
    (*transfer("seat_tax"), [("Int := base", "Int := 0"), ("price +ₚ row", "price")]),
    # `enumerate`: the first number is read once, after the list; the names that the body changes are the turn's own; the list shrinks and grows.
    ("def f(xs: list[int], n: int) -> int:\n    t = 0\n    for i, x in enumerate(xs, start=xs.pop()):\n        t = t * 10 + i * x\n        i += 1\n        x = i\n"
     "        if i < n:\n            xs.append(x)\n        elif i % 2 == 0:\n            xs.pop()\n    return t\n",
     [("a=[5,2,1]", "a, 6"), ("a=[]", "a, 1"), ("a=[1,2,3,4,5]", "a, 0"), ("a=[7]", "a, 9")],
     [("← PastaLean.popItemM xs (-1 : Int)", "← PastaLean.getItemM xs (-1 : Int)")]),
    ("def g(xs: list[int], n: int) -> int:\n    t = 0\n    for i, x in enumerate(xs, n):\n        t += i * x\n    return t\n\n"
     "def f(xs: list[int], n: int) -> int:\n    xs.append(1)\n    for i in range(n, 5, 2):\n        n += g(xs, i)\n    return n\n",
     [("a=[5,2,1]", "a, 1"), ("a=[]", "a, 4"), ("a=[1]", "a, 7")], [("pyRange (5 : Int) n (2 : Int)", "pyRange (5 : Int) n (1 : Int)")]),
    # `return` in a turn: of a loop over a list that the body changes, of a loop in a loop, beside `break` and `else`, of nothing.
    (*transfer("first_gap"), [("return p'_ret_1\n        else", "break\n        else"), ("free := (0 : Int)\n      let", "free := free\n      let")]),
    (*transfer("customs"), [("return Bool.false", "return Bool.true"), ("return Bool.false", "break"), ("bag *ₚ (2 : Int)", "bag")]),
    ("def f(xs: list[int], n: int) -> int:\n    t = 0\n    for x in xs:\n        xs.append(t)\n        if x == n:\n            return x + t\n        if len(xs) > 9:\n"
     "            break\n        t += x\n    else:\n        xs.append(-1)\n    return t\n",
     [("a=[1,2,3]", "a, 3"), ("a=[1]", "a, 5"), ("a=[]", "a, 2"), ("a=[4]", "a, 4")],
     [("return p'_ret_1", "break"), ("x +ₚ t", "t +ₚ t")]),
    ("def f(xs: list[int], n: int) -> None:\n    for i in range(n):\n        if i == 3:\n            return\n        xs.append(i)\n    xs.append(n)\n",
     [("a=[]", "a, 2"), ("a=[]", "a, 3"), ("a=[]", "a, 4"), ("a=[]", "a, -1")], [("return ()", "break")]),
    # `while`, with its end.
    (*transfer("thaw"), [("ice > (0 : Int)", "ice > (1 : Int)"), ("ice -ₚ (3 : Int)", "ice -ₚ (2 : Int)"), ("while (ice > (0 : Int)) do", "if ice > (0 : Int) then")]),
    (*transfer("meeting"), [("low < high", "low ≤ high"), ("high := high -ₚ (1 : Int)", "high := high -ₚ (2 : Int)"), ("== want then \n          break", "== want then \n          low := low +ₚ (1 : Int)")]),
    ("def f(xs: list[int], n: int) -> int:\n    i = 0\n    t = 0\n    while i < len(xs) and xs[i] != n:\n        t = t * 3 + xs[i]\n        i += 1\n    xs.append(t)\n    return i\n",
     [("a=[1,2,3]", "a, 3"), ("a=[1]", "a, 5"), ("a=[]", "a, 2"), ("a=[4]", "a, 4")], [("i +ₚ (1 : Int)", "i +ₚ (2 : Int)"), ("!= n", "== n")]),
    ("def f(xs: list[int], n: int) -> int:\n    on = True\n    while n >= 1 and on:\n        xs.append(n)\n        n //= 2\n        on = n != 5\n        k = 0\n"
     "        while k < n:\n            k += 2\n            if k == 6:\n                return k\n            if k == n:\n                continue\n            xs[0] = k\n    else:\n        n -= 7\n    return n\n",
     [("a=[]", "a, 3"), ("a=[1]", "a, 11"), ("a=[]", "a, 0"), ("a=[4]", "a, 5"), ("a=[4]", "a, 25"), ("a=[4]", "a, -5")],
     [("k +ₚ (2 : Int)", "k +ₚ (3 : Int)"), ("on := n != (5 : Int)", "on := n == (5 : Int)")]),
    # The test writes; a call in a turn.
    ("def g(xs: list[int], n: int) -> int:\n    while n > 0 and xs.pop() > 0:\n        n -= 1\n    return n\n\ndef f(xs: list[int], n: int) -> int:\n    t = 0\n    while n > 0:\n"
     "        n -= 1\n        xs.append(n)\n        t = t * 5 + g(xs, n)\n    return t\n",
     [("a=[1,2,3]", "a, 3"), ("a=[1]", "a, 5"), ("a=[]", "a, 2"), ("a=[4]", "a, 1")], [("popItemM xs", "getItemM xs"), ("g xs n", "g xs t")]),
    # The same as values: functions that touch no list.
    ("def g(n: int, m: int) -> int:\n    k = 0\n    while n > 0 and k < m:\n        n -= 3\n        if n == 7:\n            return 5\n        k += 1\n        if n == 9:\n            break\n"
     "        if n % 2 == 0:\n            n = n - 1\n    return n + k\n\ndef h(n: int) -> int:\n    k = 0\n    while n > 0:\n        n //= 2\n        i = 0\n        while i < n:\n            i += 2\n"
     "            k += i\n    return k\n\ndef f(xs: list[int], n: int) -> int:\n    xs.append(h(n))\n    return g(n * 3, 4) + g(n, n)\n",
     [("a=[]", f"a, {n}") for n in (-2, 0, 1, 4, 5, 10, 33)], [("n -ₚ (3 : Int)", "n -ₚ (2 : Int)"), ("k < m", "k ≤ m"), ("pyFloorDiv n (2 : Int)", "pyFloorDiv n (3 : Int)")]),
    # A minus at the beginning of a line, after a `let`: Lean would read a subtraction.
    ("def entry(n: int) -> int:\n    v = 7\n    return -~n\n\ndef f(xs: list[int], n: int) -> int:\n    xs.append(entry(n))\n    return ~-1 + entry(-n)\n",
     [("a=[]", f"a, {n}") for n in (-3, 0, 4)], [("-n - 1", "-n - 2")]),
    # As values, with the part that ends the loop in the second place, in a chain, and with a shift.
    ("def g(n: int, m: int) -> int:\n    k = 0\n    while k < m and n > 0:\n        n -= 1\n    while 0 < m < 50:\n        m += 2\n    return n + m\n\ndef h(n: int) -> int:\n"
     "    k = 0\n    while n > 0:\n        n >>= 1\n        k += 1\n    return k\n\ndef f(xs: list[int], n: int) -> int:\n    xs.append(h(n))\n    return g(n, 7) + g(n, n)\n",
     [("a=[]", f"a, {n}") for n in (-3, 0, 2, 9, 60)], [("k < m", "k ≤ m +ₚ (1 : Int) *ₚ m"), ("pyShiftRight n (1 : Int)", "pyShiftRight n (2 : Int)"), ("m +ₚ (2 : Int)", "m +ₚ (3 : Int)")]),
]

ENDLESS = "a while whose end is not proved"
HEAD = "def note(xs: list[int]) -> None:\n    xs.append(len(xs))\n\n"
LOOP = "def f(xs: list[int], n: int) -> int:\n    k = 0\n    xs[0] = k\n    for {}:\n        {}\n    return k\n"
#: Near ones, refused: source, a part of the detail.
T = "def f(xs: list[bool], ns: list[int], n: int) -> int:\n    xs[0] = True\n    {}\n    return n\n"
#: What a list of truth values is not, and the forms that no term has yet. The backend refuses each when it reads the function, whatever the
#: certificate says.
FLAGS_OUT = [
    # An item is no integer, and an integer is no item: Python runs these, and `True + 1` is 2.
    (T.format("xs.append(1)"), "condition: Constant"), (T.format("xs.append(n)"), "name-or-type"), (T.format("xs[0] = 1"), "an item that is no truth value"),
    (T.format("ns.append(xs[0])"), "name-or-type"), (T.format("ns[0] = xs[0]"), "an item that is no integer"), (T.format("ns[0] = xs.pop()"), "an item that is no integer"),
    (T.format("n += xs[0]"), "name-or-type"), (T.format("xs[0] += 1"), "name-or-type"), (T.format("n = xs[0]"), "type of a local"),
    (T.format("for x in xs:\n        n += x"), "name-or-type"), (T.format("for n in xs:\n        n = True"), "type of a local"),
    (T.format("if xs[0] == True:\n        n = 1"), "name-or-type"), (T.format("if xs[0] < xs[1]:\n        n = 1"), "name-or-type"),
    (T.format("n = ns[xs[0]]"), "name-or-type"), (T.format("if ns[0]:\n        n = 1"), "condition: Subscript"), (T.format("if xs:\n        n = 1"), "name-or-type"),
    # A list of the other kind, by a name, a call or a display; Python runs these too.
    (T.format("xs = ns"), "type of a local"), (T.format("ns = xs"), "type of a local"), (T.format("ys = xs"), "type of a local"),
    (T.format("xs = [True]"), "Constant"), (T.format("ys = [True, n > 2]"), "Constant"),
    (T.format("ys: list[bool] = []"), "type of a local"),
    *[(f"def g(ys: list[{k}]) -> None:\n    ys.pop{'()' if k == 'int' else '(0)'}\n\n".replace("ys.pop(0)", "ys.append(True)") + T.format(f"g({a})"), why) for k, a, why in [
        ("bool", "ns", "live-list-of-bools"), ("int", "xs", "live-int-list"), ("bool", "[True]", "live-list-of-bools"), ("bool", "[]", "live-list-of-bools"), ("bool", "xs[0]", "live-list-of-bools"),
        ("bool", "n", "live-list-of-bools")]],
    ("def g(b: bool, ys: list[bool]) -> None:\n    ys.append(b)\n\n" + T.format("g(xs, xs)"), "exact-bool"),
    ("def g(b: bool, ys: list[bool]) -> None:\n    ys.append(b)\n\n" + T.format("g(ns[0], xs)"), "exact-bool"),
    # Forms that are not read yet, and a name that Python may not have bound.
    (T.format("xs.pop()"), "pop on a list of truth values"), (T.format("xs.remove(True)"), "remove on a list of truth values"),
    (T.format("for i, x in enumerate(xs):\n        n += i"), "name-or-type"), (T.format("xs[:] = xs"), "target"),
    (T.format("while n < len(xs):\n        n += 1"), "a while whose end is not proved"),
    (T.format("for x in xs:\n        n += 1\n    xs[0] = x"), "unbound name x"),
    ("def f(xs: list[bool]) -> list[bool]:\n    xs.append(True)\n    return xs\n", "type"),
]
KEPT_OUT = [
    # A name that Python may not have bound.
    (LOOP.format("i in range(n)", "k += i").replace("return k", "return i"), "unbound name i"),
    ("def f(xs: list[int], n: int) -> int:\n    if n > 0:\n        k = xs.pop()\n    return k\n", "unbound name k"),
    (LOOP.format("i in range(n)", "t = i").replace("return k", "return t"), "unbound name t"),
    # The loop would give a truth value to a name that has one: the proposer says it, and the types of the certificate do not fit.
    (T.format("for x in xs:\n        for x in xs:\n            n += 1"), "a loop variable that has a truth value before"),
    (T.format("x = n > 0\n    for x in xs:\n        n += 1"), "a loop variable that has a truth value before"),
    # Two `return`s without annotation that give two kinds, or one that gives nothing.
    ("def g(xs: list[int], n: int):\n    xs[0] = n\n    if n > 0:\n        return n\n    return n < -2\n\ndef f(xs: list[int], n: int) -> int:\n"
     "    return g(xs, n)\n", "Return"),
    ("def g(xs: list[int], n: int):\n    xs[0] = n\n    if n > 0:\n        return n\n    return\n\ndef f(xs: list[int], n: int) -> int:\n"
     "    return g(xs, n)\n", "Return"),
    # A path that gives no result, one that gives another kind, a `return` in a loop.
    ("def f(xs: list[int], n: int) -> int:\n    xs[0] = n\n    if n > 0:\n        return 1\n", "end-without-return"),
    ("def f(xs: list[int], n: int) -> bool:\n    xs[0] = n\n    return n\n", "Return"),
    (LOOP.format("i in range(n)", "return xs[i] > 0"), "Return"),
    (LOOP.format("i in range(n)", "return"), "Return"),
    # `range` without argument, with four or by name, and a `range` that is another function.
    (LOOP.format("i in range()", "xs[i] = k"), "arguments of range"),
    (LOOP.format("i in range(1, n, 2, 3)", "xs[i] = k"), "arguments of range"),
    (LOOP.format("i in range(n, step=2)", "xs[i] = k"), "arguments of range"),
    # `enumerate` with one name, twice the same, a name for the pair in a pair; with other arguments; another function.
    (LOOP.format("i in enumerate(xs)", "k += 1"), "target of enumerate"),
    (LOOP.format("i, i in enumerate(xs)", "k += i"), "target of enumerate"),
    (LOOP.format("i, (j, l) in enumerate(xs)", "k += i"), "target of enumerate"),
    (LOOP.format("i, x in enumerate(xs, 1, 2)", "k += i"), "arguments of enumerate"),
    (LOOP.format("i, x in enumerate(xs, begin=1)", "k += i"), "arguments of enumerate"),
    (LOOP.format("i, x in enumerate(range(n))", "k += i"), "Call"),
    (LOOP.format("i, x in xs", "k += i"), "target"),
    ("def enumerate(n: int) -> list[int]:\n    return [n]\n\n" + LOOP.format("i, x in enumerate(xs)", "xs[i] = k"), ""),
    (LOOP.format("i, x in enumerate(xs)", "k += i").replace("return k", "return x"), "unbound name x"),
    ("def range(n: int) -> list[int]:\n    return [n]\n\n" + LOOP.format("i in range(n)", "xs[i] = k"), ""),
    (LOOP.format("i in range(n)", "xs[i] = k").replace("n: int", "range: int").replace("(n)", "(range)"), "name-capture"),
    # A truth value is no integer here, nor the other way; a name has one kind.
    (LOOP.format("x in xs", "k += x > 0"), "Compare"),
    (LOOP.format("x in xs", "k = x > 0"), "type of a local"),
    (LOOP.format("x in xs", "b = x > 0\n        k += b"), "name-or-type"),
    (LOOP.format("x in xs", "b = x > 0\n        xs.append(b)"), "name-or-type"),
    (LOOP.format("x in xs", "b = x > 0").replace("return k", "return k if b else 0"), "IfExp"),
    (LOOP.format("x in xs", "b = x > 0").replace("    return k", "    if b:\n        k = 1\n    return k"), "unbound name b"),
    ("def f(xs: list[int], b: bool) -> int:\n    xs[0] = 1\n    return 1 if b else 0\n", "IfExp"),
    # A truth value is no integer here, and an integer is no truth value; a name keeps its kind.
    ("def f(xs: list[int], b: bool) -> int:\n    xs[0] = 1\n    return len(xs) + b\n", "name-or-type"),
    ("def f(xs: list[int], b: bool) -> bool:\n    xs[0] = 1\n    return b == True\n", "name-or-type"),
    ("def f(xs: list[int], b: bool) -> int:\n    b = 3\n    return len(xs)\n", "type of a local"),
    ("def g(b: bool) -> bool:\n    return not b\n\ndef f(xs: list[int], n: int) -> bool:\n    xs[0] = 1\n    return g(n)\n", "f@6:11/0: exact-bool"),
    ("def g(n: int) -> int:\n    return n\n\ndef f(xs: list[int], b: bool) -> int:\n    xs[0] = 1\n    return g(b)\n", "f@6:11/0: exact-int"),
    ("def f(xs: list[int], b: bool | None) -> int:\n    xs[0] = 1\n    return 1\n", ""),
    ("def f(xs: list[int], n: int) -> int:\n    xs[0] = 1\n    if n:\n        return 1\n    return 0\n", "name-or-type"),
    *FLAGS_OUT,
    # A comparison of three parts whose middle binds a name, or that is no comparison of integers.
    ("def f(xs: list[int]) -> bool:\n    return 0 < (k := xs.pop()) < 9 and k > 1\n", "NamedExpr"),
    ("def f(xs: list[int]) -> bool:\n    return 0 < xs.pop() in xs\n", "Compare"),
    # A shift or a power by what may be negative; an item changed by `^=`; `&` of truth values.
    ("def f(xs: list[int], n: int) -> int:\n    xs[0] = 1 << n\n    return 1\n", "LShift by what is no constant"),
    ("def f(xs: list[int], n: int) -> int:\n    xs[0] = n ** len(xs)\n    return 1\n", "Pow by what is no constant"),
    ("def f(xs: list[int], n: int) -> int:\n    xs[0] = n >> -1\n    return 1\n", "RShift by what is no constant"),
    ("def f(xs: list[int], n: int) -> int:\n    xs[0] = n ** 2000\n    return 1\n", "Pow by what is no constant"),
    ("def f(xs: list[int], n: int) -> int:\n    xs[0] ^= n\n    return 1\n", "AugAssign"),
    ("def f(xs: list[int], n: int) -> bool:\n    xs[0] = n\n    return (n > 0) & (n < 9)\n", ""),
    # `remove` gives nothing; not of a list of lists.
    ("def f(xs: list[int]) -> int:\n    return xs.remove(1)\n", "Call"),
    ("def f(rows: list[list[int]], xs: list[int]) -> None:\n    rows.remove(xs)\n", "name-or-type"),
    ("def f(xs: list[int]) -> None:\n    xs.remove(1, 2)\n", "Expr"),
    # A slice, a list of lists that changes.
    ("def f(xs: list[int]) -> None:\n    xs[:] = [1]\n", "target"),
    ("def f(rows: list[list[int]]) -> None:\n    rows[0] = [1]\n", "an item that is no integer"),
    ("def f(rows: list[list[int]]) -> None:\n    rows.pop()\n", "name-or-type"),
    # `while`: the end is not proved. Nothing counts, or not on all paths, or the wrong way, or by what may be 0; the bound moves; the test
    # is `!=` or an `or`; the length that it reads changes; a half that may stay the same; the counter moves in a loop only.
    *[(f"def f(xs: list[int], n: int) -> int:\n    k = 0\n    while {test}:\n        " + body.replace("; ", "\n        ") + "\n    xs.append(n)\n    return k\n", ENDLESS)
      for test, body in [
        ("True", "n -= 1; if n < 0:;     break"), ("n > 0", "if n % 2 == 0:;     continue; n -= 1"), ("n > 0", "n += 1; if n > 10:;     break"),
        ("n > 0", "n -= xs[0]"), ("n > 0", "n -= 0; if n == 1:;     break"), ("k < n", "k += 1; n += 1; if k > 9:;     break"),
        ("n != 0", "n -= 1; if n < 0:;     break"), ("n > 0 or xs[0] > 0", "n -= 1; xs[0] = 0"), ("k < len(xs)", "k += 1; if k < 4:;     xs.append(k)"),
        ("len(xs) > 0", "xs.pop()"), ("n >= 0", "n //= 2; if n == 0:;     break"), ("n > 0", "n = n // 1; if k == 0:;     break"),
        ("n > 0", "for i in range(2):;     n -= 1"), ("not n <= 0", "n -= 1"), ("n > xs[0]", "n -= 1")]],
    ("def g(n: int) -> int:\n    while n != 0:\n        n -= 1\n    return n\n\ndef f(xs: list[int], n: int) -> int:\n    xs.append(1)\n    return g(n)\n", ENDLESS),
    ("def f(xs: list[int], n: int) -> int:\n    while n > 0:\n        n -= 1\n        t = n\n    xs.append(1)\n    return t\n", "unbound name t"),
    # Two functions called from outside, and one of them is not read; two that call each other beside one that is.
    (HEAD + "def f(xs: list[int]) -> None:\n    xs.pop()\n\ndef g(xs: list[int]) -> None:\n    while len(xs) > 0:\n        note(xs)\n", ENDLESS),
    ("def f(xs: list[int]) -> None:\n    xs.pop()\n\ndef g(xs: list[int]) -> None:\n    h(xs)\n\ndef h(xs: list[int]) -> None:\n    g(xs)\n", ""),
    # The name of a function is another object between two calls.
    (HEAD + "def g(xs: list[int]) -> None:\n    xs.pop()\n\ndef f(xs: list[int]) -> None:\n    note(xs)\n    note = g\n    note(xs)\n", ""),
    (HEAD + "def g(xs: list[int]) -> None:\n    xs.pop()\n\nnote = g\n\ndef f(xs: list[int]) -> None:\n    note(xs)\n", ""),
    # Recursion, also through a loop; a call of a function that may not end.
    ("def f(xs: list[int], n: int) -> int:\n    if n > 0:\n        return f(xs, n - 1) + xs.pop()\n    return 0\n", "recursion"),
    ("def g(xs: list[int], n: int) -> int:\n    for i in range(n):\n        f(xs, i)\n    return n\n\ndef f(xs: list[int], n: int) -> int:\n"
     "    return g(xs, n)\n", ""),
    ("def g(xs: list[int]) -> int:\n    k = 0\n    for x in xs:\n        k += x\n        xs[0] = k\n    return k\n\ndef f(xs: list[int]) -> int:\n    return g(xs)\n",
     "call-of-a-loop"),
    (HEAD + "def f(xs: list[int]) -> int:\n    k = 0\n    for x in xs:\n        note(xs)\n        k += x\n    return k\n", "loop-with-calls"),
]


class Bodies(Maker):
    """Files at random: branches, loops, item writes and `pop`, with calls of the functions before."""

    def integer(self, env, depth=0):
        flat = [n for n, t in env.items() if t == "ints"]
        k = self.rand.randrange(16)
        if depth < 3 and k == 4 and (lists := self.flags(env)):
            return f"len({self.rand.choice(lists)})"
        if depth < 3 and k == 0 and flat:
            return f"{self.rand.choice(flat)}.pop({self.rand.choice(['', '0', '-1'])})"
        if depth < 3 and k == 3:
            x = self.integer(env, depth + 1)
            return self.rand.choice([f"({x} {self.rand.choice('&|^')} {self.integer(env, depth + 1)})", f"({x} >> {self.rand.randrange(4)})",
                                     f"({x} << {self.rand.randrange(3)})", f"({x} ** 2)", f"(~{x})"])
        if depth < 3 and k in (1, 2):
            return f"({self.integer(env, depth + 1)} {self.rand.choice(['//', '%'])} {self.rand.choice(['2', '3', '-2', self.integer(env, depth + 1)])})"
        return super().integer(env, depth)

    @staticmethod
    def flags(env):
        return [n for n, t in env.items() if t == "flags"]

    def truth(self, env, depth=0):
        k = self.rand.randrange(11 if depth < 2 else 5)
        if (lists := self.flags(env)) and self.rand.randrange(3) == 0:
            xs, i = self.rand.choice(lists), self.rand.choice(["0", "-1", self.integer(env, 3)])
            return f"{xs}[{i}]" if self.rand.randrange(4) else f"{xs}.pop({self.rand.choice(['', i])})"
        if k == 10:
            return "{} {} {} {} {}".format(self.integer(env), self.rand.choice(["<", "<=", "!="]), self.integer(env), self.rand.choice([">", "<=", "=="]),
                                           self.integer(env))
        if k > 7:
            flags = [n for n, t in env.items() if t == "bool"]
            return self.rand.choice(flags) if flags else self.rand.choice(["True", "False"])
        if k == 5:
            return f"not ({self.truth(env, depth + 1)})"
        if k > 5:
            return f"({self.truth(env, depth + 1)} {self.rand.choice(['and', 'or'])} {self.truth(env, depth + 1)})"
        return f"{self.integer(env, 2)} {self.rand.choice(['<', '<=', '>', '>=', '==', '!='])} {self.integer(env, 2)}"

    def place(self, env):
        flat = [n for n, t in env.items() if t == "ints"]
        return self.rand.choice(flat) if flat else None

    def block(self, env, depth, loop):
        """`loop`: 0 out of a loop, 1 in one over `range`, 2 in one over a list, where a list does not grow for ever."""
        out = []
        for _ in range(self.rand.randrange(1, 4)):
            k, at, self.count = self.rand.randrange(15), self.place(env), self.count + 1
            if (lists := self.flags(env)) and self.rand.randrange(4) == 0:
                xs, what = self.rand.choice(lists), self.rand.randrange(3 if self.lists and depth < 2 else 2)
                if what == 0:
                    out.append(f"{xs}[{self.rand.choice(['0', '-1', self.integer(env, 2)])}] = {self.truth(env)}")
                elif what == 1:
                    add = f"{xs}.append({self.truth(env)})"
                    out += [f"if len({xs}) < 6:", f"    {add}"] if loop == 2 else [add]
                else:
                    inner = {**env, f"e{self.count}": "bool"}
                    out.append(f"for e{self.count} in {xs}:")
                    out += ["    " + s for s in self.block(inner, depth + 1, 2)]
            elif k < 2:
                name = f"v{self.count}"
                out.append(f"{name} = {self.integer(env)}")
                env[name] = "int"
            elif k < 4 and (names := [n for n, t in env.items() if t == "int" and n[0] in "vp"]):
                out.append(f"{self.rand.choice(names)} {self.rand.choice(['+', '-', '*'])}= {self.integer(env, 2)}")
            elif k < 6 and at:
                i = self.rand.choice(["0", "-1", self.integer(env, 2)])
                out.append(f"{at}[{i}] {self.rand.choice(['', '+', '-', '*'])}= {self.integer(env, 1)}")
            elif k == 6 and at:
                add = f"{at}.append({self.integer(env, 2)})"
                out += [f"if len({at}) < 6:", f"    {add}"] if loop == 2 else [add]
            elif k == 7 and at:
                out.append(f"{at}.pop()")
            elif k == 12 and at:
                gone = f"{at}.remove({self.rand.choice([f'{at}[0]', f'{at}[-1]', self.integer(env, 2)])})"
                out += [f"if len({at}) > 0:", f"    {gone}"] if self.rand.randrange(3) else [gone]
            elif k > 12:
                old = [n for n, t in env.items() if t == "bool"]
                name = self.rand.choice(old) if old and self.rand.randrange(3) else f"b{self.count}"
                out.append(f"{name} = {self.truth(env)}")
                env[name] = "bool"
            elif k < 10 and depth < 3:
                out.append(f"if {self.truth(env)}:")
                out += ["    " + s for s in self.block(dict(env), depth + 1, loop) + ([self.rand.choice(["break", "continue", f"return {self.ends(env)}"])]
                        if loop and self.rand.randrange(3) == 0 else [])]
                if self.rand.randrange(2):
                    out += ["else:"] + ["    " + s for s in self.block(dict(env), depth + 1, loop)]
            elif k < 12 and depth < 2:
                over, n, inner, before = self.lists and at and self.rand.randrange(2), self.count, dict(env), []
                if self.rand.randrange(3) == 0:
                    over = False
                    more = f" and {self.truth(env, 1)}" if self.rand.randrange(2) else ""
                    if self.rand.randrange(2):
                        out += [f"w{n} = {self.rand.randrange(4)}", f"while w{n} > 0{more}:"]
                        before = [f"w{n} -= {self.rand.randrange(1, 3)}"]
                    else:
                        out += [f"w{n} = {self.rand.randrange(4)}", f"while w{n} <= 4{more}:"]
                        before = [f"w{n} = w{n} + {self.rand.randrange(1, 4)}"]
                    env[f"w{n}"] = inner[f"w{n}"] = "int"
                else:
                    span = self.rand.choice(["2", "3", f"len({at})" if at else "4", f"{self.integer(env, 2)}, 3, 10 ** 18",
                                             f"{self.rand.randrange(-3, 4)}, {self.rand.randrange(-3, 4)}, {self.rand.choice([1, 2, -1, -2, 0])}"])
                    if self.lists and at and self.rand.randrange(3) == 0:
                        over = True
                        first = self.rand.choice(["", f", {self.integer(env, 1)}", f", start={self.integer(env, 1)}"])
                        out.append(f"for i{n}, e{n} in enumerate({at}{first}):")
                        inner[f"e{n}"] = "int"
                    else:
                        out.append(f"for i{n} in {at if over else f'range({span})'}:")
                    inner[f"i{n}"] = "int"
                out += ["    " + s for s in before + self.block(inner, depth + 1, 2 if over or loop == 2 else 1)]
                if self.rand.randrange(3) == 0:
                    out += ["else:"] + ["    " + s for s in self.block(dict(env), depth + 1, loop)]
        return out or ["pass"]

    def function(self, name, result, lists=False):
        self.lists, self.count = lists, 0
        done, self.done = self.done, [] if lists else self.done
        kinds = [self.rand.choice(["int", "ints", "ints", "bool", "flags"]) for _ in range(self.rand.randrange(1, 4))]
        if "flags" in kinds and "ints" not in kinds:
            kinds.append("ints")  # Else a list written in the text has no cell.
        env = {f"p{i}": k for i, k in enumerate(kinds)}
        words = {"int": "int", "ints": "list[int]", "bool": "bool", "flags": "list[bool]"}
        ends = self.ends = {"int": self.integer, "bool": self.truth}[result]
        lines = self.block(env, 0, 0)
        if self.rand.randrange(3) == 0:
            lines += [f"if {self.truth(env)}:", f"    return {ends(env)}"]
        lines.append(f"return {ends(env)}")
        self.done = done
        head = f"def {name}({', '.join(f'p{i}: {words[k]}' for i, k in enumerate(kinds))}) -> {result}:"
        return "\n".join([head, *("    " + s for s in lines)]) + "\n", kinds

    def file(self):
        self.done, parts = [], []
        lists = self.rand.randrange(3) == 0
        if not lists:
            for i in range(self.rand.randrange(3)):
                text, kinds = self.function(f"g{i}", "int")
                parts.append(text)
                self.done.append((f"g{i}", kinds, "int"))
        text, kinds = self.function("entry", self.rand.choice(["int", "int", "bool"]), lists)
        parts.append(text)
        calls = []
        for _ in range(4):
            made, args = [], []
            for i, k in enumerate(kinds):
                if k == "int":
                    args.append(str(self.rand.choice([-3, -1, 0, 1, 2, 5, 10 ** 20])))
                elif k == "bool":
                    args.append(self.rand.choice(["True", "False"]))
                elif k == "flags":
                    if not any(m[0] == "o" for m in made) or self.rand.randrange(3):
                        made.append(f"on{i}=[{','.join(self.rand.choice(['True', 'False']) for _ in range(self.rand.randrange(5)))}]")
                    args.append(next(m for m in reversed(made) if m[0] == "o").split("=")[0])
                elif (old := [m for m in made if m[0] == "a"]) and self.rand.randrange(3) == 0:
                    args.append(old[0].split("=")[0])
                else:
                    made.append(f"a{i}=[{','.join(str(self.rand.randrange(-3, 6)) for _ in range(self.rand.randrange(5)))}]")
                    args.append(f"a{i}")
            calls.append((";".join(made), ", ".join(args)))
        return "\n".join(parts), calls


def at_random(s, seed, wanted):
    """Files that this rule takes, or `calls`, or one for a function without a list: what is emitted is as in Python."""
    maker, programs, tried, rules, large, taken = Bodies(random.Random(seed)), [], 0, {}, 0, 0
    while len(programs) < wanted:
        source, calls = maker.file()
        info, result = s.strict_candidate(source.encode(), entry="entry")
        tried += 1
        if result is None:
            # A list written in the text has no cell when no annotation speaks of lists; else only the size is an excuse, a rare one.
            if info["reason"] == "failed-or-degraded" or any(w in str(info["error"]) for w in ("identifier `Val`", "Storable Val (List")):
                continue
            assert any(w in str(info["error"]) for w in ("too many paths", "number of heartbeats", "maximum recursion depth")), source + str(info["error"])
            large += 1
            assert large < 6 + wanted // 5, (source, info)
            continue
        rules[info["rule"]] = rules.get(info["rule"], 0) + 1
        taken += "list[bool]" in source
        # An entry that touches no list is a value.
        if info["mode"] == "heap" and "inductive Val" in result.lean_code and "HeapM Val" in result.lean_code.rsplit("def entry ", 1)[1]:
            programs.append((source, result.lean_code, [("entry", *c) for c in calls]))
    return sum(compared(programs[i:i + 6]) for i in range(0, len(programs), 6)), tried, {**rules, "with list[bool]": taken}


def elsewhere(s):
    """The forms that the rules for one function refuse, and that `calls` or `blocks` takes: what is emitted is as in Python."""
    import test_strict_rules as rules
    forms = [k[0] for k in rules.KEPT_OUT] + [f"def f({p}) -> int:\n    {b}\n" for p, b, _ in rules.FAILING] + rules.PATHS + rules.OUTSIDE
    programs, taken = [], []
    for source in forms:
        if "ud800" in source:
            continue
        info, result = s.strict_candidate(source.encode())
        if result is None:
            continue
        taken.append(source)
        assert info["rule"] in ("calls", "blocks"), (source, info["rule"])
        calls = []
        for ints, items in (("0", "[]"), ("3", "[4,1]"), ("-2", "[0,2,5]")):
            made, args = [], []
            for a in ast.parse(source).body[0].args.args:
                if ast.unparse(a.annotation) == "int":
                    args.append(ints)
                else:
                    assert ast.unparse(a.annotation) == "list[int]", source
                    made.append(f"{a.arg}={items}")
                    args.append(a.arg)
            calls.append(("f", ";".join(made), ", ".join(args)))
        programs.append((source, result.lean_code, calls))
    assert len(taken) >= 20, taken
    return len(taken), sum(compared(programs[i:i + 12]) for i in range(0, len(programs), 12))


#: Programs, and what is proved of the run of the emitted text: it ends, with this result and this heap.
#: An index that does not fit in 64 bits has its own text, and is refused before the length is looked at. The bounds, and
#: what was written before.
EDGES = [0, -1, 1, 2 ** 63 - 1, 2 ** 63, -2 ** 63, -2 ** 63 - 1, 10 ** 30, -10 ** 30]
A, R = "a: list[int]", "r: list[list[int]]"
FAR = [(f"def f({params}, k: int) -> int:\n    {body}\n", [("f", made, f"{x}, {k}") for k in EDGES]) for params, body, made, x in [
    (A, "a.append(7)\n    return a[k]", "a=[]", "a"),
    (A, "a.append(7)\n    a[k] = len(a)\n    return 1", "a=[]", "a"),
    (A, "a.append(7)\n    a[k] += len(a)\n    return 1", "a=[]", "a"),
    (A, "a.append(7)\n    return a.pop(k)", "a=[]", "a"),
    (A, "a.append(7)\n    a[a[k]] = a[k - 1]\n    return 1", f"a=[{2 ** 70}]", "a"),
    (R, "r[k].append(1)\n    return len(r[k])", "a=[];r=[a]", "r"),
    (R, "r[k][k] = 5\n    return 1", "a=[4];r=[a]", "r"),
    (R, "r[0][k] += r[k][0]\n    return 1", "a=[4];r=[a]", "r"),
    (R, "r[k][0] += 1\n    return r[0].pop(k)", "a=[4];r=[a]", "r"),
    (A, "n = 0\n    for i in range(2):\n        a.append(i)\n        n += a[k]\n    return n", "a=[]", "a")]]


SUMS = [
    ("def total(xs: list[int]) -> int:\n    s = 0\n    for x in xs:\n        s += x\n    return s\n",
     "runFrom (total xs) H = (.ok l.sum, H) := sum_items h", ("s +ₚ x", "s +ₚ (2 : Int)")),
    ("def total(xs: list[int], n: int) -> int:\n    s = 0\n    for i in range(n):\n        s += xs[i]\n    return s\n",
     "runFrom (total xs n) H = (if n ≤ l.length then .ok (l.take n.toNat).sum else .error (Lists.indexErrorAt l.length), H) := sum_range h n",
     ("getItemM xs i", "getItemM xs (0 : Int)")),
    ("def total(xs: list[int], n: int) -> int:\n    s = 0\n    for x in xs:\n        s += x * n\n    for x in xs:\n        s -= x * n\n    return s\n",
     "runFrom (total xs n) H = (.ok 0, H) := sum_swing h n", ("s -ₚ", "s +ₚ")),
]


def sums(s):
    for source, said, change in SUMS:
        code = s.translate(source, heap=True).lean_code
        assert change[0] in code, code
        claim = ("\nopen PastaLean.Strict PastaLean.Strict.Blocks in\ntheorem PastaLean.User.Root.said (H : Heap Val) (xs : Ref (List Int)) (l : List Int) (n : Int)\n"
                 f"    (h : Cell H xs l) : {said}\n\ndef main : IO Unit := IO.println \"proved\"\n")
        for text, holds in ((code, True), (code.replace(*change), False)):
            run = run_program(text + claim, timeout=240)
            assert (run.ok and run.stdout == "proved\n") == holds, (source, holds, run)
            assert holds or "ype mismatch" in run.stderr + run.stdout, run


def apart(s):
    """`FlagsApart`, which `table_good` asks of a program with a list of truth values, holds of the cells that are emitted; not of
    cells that keep truth values as integers, where a write in one list could reach the other."""
    own = "Storable Val (List Int)"
    for source in [transfer("lamp_row")[0], *(a[0] for a in ADMITTED if a[0].startswith(("def mark(", "def last_one(")))]:
        code = s.translate(source, heap=True).lean_code
        text = "\nnamespace PastaLean.User.Root\nopen PastaLean.Strict\n"
        text += "" if own in code else f"noncomputable instance : {own} := Blocks.intsAsInt\n"
        text += "" if "Storable Val (List (Ref (List Int)))" in code else "noncomputable instance : Storable Val (List (Ref (List Int))) := rowsAsInts\n"
        text += "theorem said : Blocks.FlagsApart Val := by\n  intro v; cases v <;> simp [Storable.project]\n"
        if own in code:
            text += ("theorem other : ¬ @Blocks.FlagsApart Val _ _ flagsAsInts := by\n  intro h; have := h (Val.hc_List_Int [1])\n"
                     "  simp [Storable.project] at this\n"
                     "theorem no_call {F q H r} : ¬ @Blocks.Fit Val _ _ flagsAsInts F q H (.flags r) .flags := fun h => other h.1\n")
        run = run_program(code + text + "end PastaLean.User.Root\n\ndef main : IO Unit := IO.println \"proved\"\n", timeout=240)
        assert run.ok and run.stdout == "proved\n", (source, run)


#: One empty list given as two kinds: the source, the lists of Python, those of Lean with the arguments, the parameters that the premises name, and what the theorems exclude.
A = "let a : Ref (List Int) ← alloc []; "
SAME_EMPTY = [
    ("def f(xs: list[bool], ys: list[int]) -> int:\n    xs.append(True)\n    return len(ys)\n", "a = []; args = a, a", A + "f ⟨a.addr⟩ a", [[0, 1]],
     "example {F p q} {H : Heap Val} (a : Nat) : ¬ (Fit F p H (.flags ⟨a⟩) .flags ∧ Fit F q H (.ints ⟨a⟩) .ints) := fun h => h.1.flags_ints h.2 rfl"),
    ("def f(ys: list[int], rows: list[list[int]]) -> int:\n    for i in range(2):\n        ys.append(i)\n    return len(rows)\n", "a = []; args = a, a", A + "f a ⟨a.addr⟩", [[0, 1]],
     "example {F p q} {H : Heap Val} (a : Nat) : ¬ (Fit F p H (.ints ⟨a⟩) .ints ∧ Fit F q H (.rows ⟨a⟩) .rows) := fun h => h.1.ints_rows h.2 rfl"),
    ("def f(xs: list[bool], rows: list[list[int]]) -> int:\n    xs.append(True)\n    return len(rows[0])\n", "a = []; args = a, [a]", A + "f ⟨a.addr⟩ (← alloc [a])", [[0, 1]],
     "example {F p q} {H : Heap Val} (a : Nat) (s) (h : Cell H s [⟨a⟩]) : ¬ (Fit F p H (.flags ⟨a⟩) .flags ∧ Fit F q H (.rows s) .rows) :=\n"
     "  fun k => k.1.flags_item k.2 h ⟨a⟩ (by simp) rfl"),
    ("def f(rows: list[list[int]], more: list[list[int]]) -> int:\n    for i in range(2):\n        rows[0].append(i)\n    return len(more)\n", "a = []; args = [a], a", A + "f (← alloc [a]) ⟨a.addr⟩", [[0, 1]],
     "example {F p q} {H : Heap Val} (a : Nat) (s) (h : Cell H s [⟨a⟩]) : ¬ (Fit F p H (.rows ⟨a⟩) .rows ∧ Fit F q H (.rows s) .rows) :=\n"
     "  fun k => k.1.rows_item k.2 h ⟨a⟩ (by simp) rfl"),
]


def same_empty(s):
    """Python takes one empty list for two kinds of lists and the emitted function does not: each answer says so, and the theorems exclude it."""
    for source, made, call, params, excluded in SAME_EMPTY:
        info, result = s.strict_candidate(source.encode())
        assert result is not None and info["rule"] == "blocks", info
        said = info["proved"]["premises"]
        assert [p["parameters"] for p in said if p["premise"] == "different-lists" and not p["proved"]] == params, said
        cells = [p for p in said if p["premise"] == "cells-of-one-kind"]
        assert cells and all(p["proved"] and p["theorem"] for p in cells), said
        names = {}
        exec(source + made, names)
        assert type(names["f"](*names["args"])) is int
        code = result.lean_code
        more = "" if "Storable Val (List (Ref (List Int)))" in code else "noncomputable instance : Storable Val (List (Ref (List Int))) := Strict.rowsAsInts\n"
        more += "" if "Storable Val (List Bool)" in code else "noncomputable instance : Storable Val (List Bool) := Strict.flagsAsInts\n"
        main = f"def main_ : IO Unit := show_ (do {call.rsplit('; ', 1)[0]}; return toString (← {call.rsplit('; ', 1)[1]}))\n"
        run = run_program(code.replace("end PastaLean.User.Root", SHOWN + main + "section\nopen Strict Strict.Blocks\n" + more + excluded + "\nend\nend PastaLean.User.Root")
                          + "\ndef main := PastaLean.User.Root.main_\n", timeout=240)
        assert run.ok and run.stdout == "!TypeError\n", (source, run)


def main():
    watch()
    wrong = forged = 0
    with Session(mode="run", best_effort=False) as s:
        if sys.argv[1:2] == ["random"]:
            count, tried, rules = at_random(s, int((sys.argv + [35])[2]), 25)
            print(f"files at random: {count} calls as in Python, {tried} files tried, rules {rules}")
            return
        if sys.argv[1:2] == ["elsewhere"]:
            print("forms that other rules refuse: %d, %d calls as in Python" % elsewhere(s))
            return
        programs = []
        for source, calls, changes in ADMITTED:
            info, result = s.strict_candidate(source.encode())
            assert result is not None and info["rule"] == "blocks", (source, info)
            cert, code, ir = info["certificate"], result.lean_code, info["trace"]["frontend"]
            assert all(p["proved"] for p in info["proved"]["premises"] if p["premise"] != "different-lists"), info["proved"]
            assert ("list[bool]" in source) == any("FlagsApart" in p["statement"] for p in info["proved"]["premises"]), info["proved"]
            assert info["mode"] == "heap" and set(info["proved"]["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"}
            other, again = s.strict_candidate(rename(source).encode())
            assert again is not None and other["proved"]["function"] == info["proved"]["function"], other
            for old, new in changes:
                assert old in code, (old, code)
                refused(s, ir, cert, code.replace(old, new, 1), "emitted")
                wrong += 1
            for part in ("facts", "obligations"):
                for i in range(len(cert[part])):
                    refused(s, ir, {**cert, part: cert[part][:i] + cert[part][i + 1:]}, code, "certificate", part)
                    forged += 1
            fs = cert["functions"]
            refused(s, ir, {**cert, "functions": [[n, b + "return 0; ", w] for n, b, w in fs]}, code, "certificate", "body")
            refused(s, ir, {**cert, "functions": [[n, b, w[1:] or ["v9"]] for n, b, w in fs]}, code, "certificate", "body")
            assert not s.certify(ir, {**cert, "rule": "calls"}, code).get("accepted")
            forged += 3
            for e in info.get("entries", []):
                one, same = s.strict_candidate(source.encode(), entry=e["name"])
                assert same.lean_code == code and one["certificate"] == e["certificate"] and one["proved"] == e["proved"]
            programs.append((source, code, [c if len(c) == 3 else (cert["entry"], *c) for c in calls] + [sample(info)]))
        for source, calls in FAR:
            info, result = s.strict_candidate(source.encode())
            assert result is not None, (source, info)
            programs.append((source, result.lean_code, calls))
        for source, part in KEPT_OUT:
            info, result = s.strict_candidate(source.encode())
            assert result is None and part in info.get("detail", "") + str(info.get("error")), (source, info)
        # A summary that is out of date: the callee has changed since the certificate, or since the translation.
        source = next(a[0] for a in ADMITTED if "cursor[0] += 1" in a[0])
        later = source.replace("cursor[0] += 1", "cursor[0] += 2")
        old, new = (s.strict_candidate(t.encode()) for t in (source, later))
        ir = new[0]["trace"]["frontend"]
        refused(s, ir, old[0]["certificate"], old[1].lean_code, "certificate", "body")
        refused(s, ir, old[0]["certificate"], new[1].lean_code, "certificate", "body")
        refused(s, ir, new[0]["certificate"], old[1].lean_code, "emitted")
        # The backend reads the function before it looks at the certificate: this refusal is its own.
        for source, _ in FLAGS_OUT:
            names = [n.name for n in ast.parse(source).body]
            said = s.certify(s.to_json_ir(source), dict(rule="blocks", mode="heap", entry="f", functions=[[n, "", []] for n in names],
                                                        facts=[], obligations=[]), "")
            assert not said.get("accepted") and said["stage"] == "function", (source, said)
        # The proposer is not trusted: recursion in the IR, and a name read before it is bound, hidden by the certificate.
        source = KEPT_OUT[[k[1] for k in KEPT_OUT].index("recursion")][0]
        assert not s.certify(s.to_json_ir(source), dict(rule="blocks", mode="heap", entry="f", functions=[["f", "return 0; ", []]],
                                                        facts=[], obligations=[]), "").get("accepted")
        source = KEPT_OUT[0][0]
        body = "v2 = 0; v0[0] = v2; for v3 in range(v1): [v2 = (v2 + v3); ]; return v3; "
        said = s.certify(s.to_json_ir(source), dict(
            rule="blocks", mode="heap", entry="f", functions=[["f", body, []]], obligations=[],
            facts=[["live-int-list", 0], ["exact-int", 1], ["builtin-range"]]), "")
        assert not said.get("accepted"), said
        print("a name that may not be bound:", said)
        count = sum(compared(programs[i:i + 8]) for i in range(0, len(programs), 8))
        print("forms that other rules refuse: %d, %d calls as in Python" % elsewhere(s))
        sums(s)
        apart(s)
        same_empty(s)
    print(f"functions with branches, loops and writes passed: {len(ADMITTED)} files and their renamed variants, {count} calls as in "
          f"Python, {wrong} wrong translations, {forged} forged certificates, {len(KEPT_OUT)} forms refused")


if __name__ == "__main__":
    main()
