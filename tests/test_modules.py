"""Two files, one of which takes functions of the other: the answer with a summary, without, with one that is stale or
supposed, and what is refused (`docs/modules.md`). What is emitted for the file that calls is run against CPython.

`modules/ferry` and `modules/larder` were chosen before the rule."""
import ast
import copy
import hashlib
import json
import pathlib
import sys

from pastalean import Session
from pastalean.modules import Refused, compose, effects
from test_strict_calls import compared

HERE = pathlib.Path(__file__).resolve().parent / "modules"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def summary(source, other, module, function, arguments, result, name=None, **more):
    """As a checker of the types would give it; PastaLean does not open the certificate."""
    text = other.decode()
    fn = next(n for n in ast.parse(text).body if isinstance(n, ast.FunctionDef) and n.name == function)
    said = dict(module=module, function=function, source=sha(other), code=sha(ast.get_source_segment(text, fn).encode()),
                consumer=dict(source=sha(source), name=name or function), arguments=arguments, result=result, writes=[], appends=[],
                cuts=[], returns="perhaps", entry={"from": "uses"}, assumed=[], status="verified", certificate={"any": "reference"})
    return dict(said, **more)


def listed(*summaries):
    return dict(schema=1, summaries=list(summaries))


GATE = b"""from store import push


def f(xs: list[int], n: int) -> int:
    push(xs, n)
    return push(xs, n + 1) * len(xs)
"""
STORE = b"""def push(xs, v):
    xs.append(v)
    return xs[0] - v


def other(xs):
    xs.pop()
"""
SAID = summary(GATE, STORE, "store", "push", ["live-int-list", "exact-int"], "exact-int", appends=[0])


def change(**fields):
    return listed(dict(SAID, **fields))


#: Summary, reason, a part of the detail: for GATE and STORE as they are.
REFUSED = [
    (None, "summary-missing", "gate@5:4: store.push: no summary, and no type for xs, v; gate@6:11"),
    (listed(), "summary-missing", "gate@5:4"),
    (change(status="supposed"), "summary-supposed", "store.push"),
    (change(status="supposed", source=None, code=None, certificate=None, assumed=["store.push"], entry={"from": "declared"}), "summary-supposed", ""),
    (change(assumed=["vendor.step"]), "summary-supposed", "vendor.step"),
    # What a producer may add one day is not read, so it is refused: here, by which exceptions the call ends.
    (change(raises=[{"class": "IndexError", "appends": [0], "count": 1}]), "summary-refused", "fields: raises"),
    (change(raises=[]), "summary-refused", "fields: raises"),
    (change(source=sha(STORE + b"\n")), "summary-stale", "another text of `store`"),
    (change(code=sha(b"def push(xs, v): ...")), "summary-stale", "another text of the function"),
    (change(consumer=dict(source=sha(GATE + b"\n"), name="push")), "summary-stale", "the file that calls"),
    (change(consumer=dict(source=sha(GATE), name="pull")), "summary-refused", "pull"),
    (change(module="shop"), "summary-refused", "shop.push"),
    (change(function="other"), "summary-refused", "store.other"),
    (change(certificate=None), "summary-refused", "certificate"),
    (change(certificate={}), "summary-refused", "certificate"),
    (change(arguments=["live-int-list"]), "summary-refused", "arguments"),
    (change(arguments=["live-int-list", "a text"]), "summary-refused", "type"),
    (change(result="bool"), "summary-refused", "type"),
    (change(returns="never"), "summary-refused", ""),
    (change(entry={"from": "callers", "calls": [], "supposed": "no other caller"}), "summary-refused", "entry"),
    (change(entry={"from": "callers", "calls": [{"in": "gate.f"}]}), "summary-refused", "entry"),
    (change(appends=[1, 0]), "summary-refused", "appends"),
    (change(appends=[2]), "summary-refused", "appends"),
    (change(more=1), "summary-refused", "more"),
    ({"schema": 2, "summaries": [SAID]}, "summary-refused", "schema"),
    (listed(SAID, SAID), "summary-refused", "two summaries"),
    ({"schema": 1, "summaries": [{k: v for k, v in SAID.items() if k != "entry"}]}, "summary-refused", "entry"),
    # What it says is not what the text does; the types are wrong for the call, or for the body.
    (change(appends=[]), "summary-disagrees", "appends argument 0"),
    (change(result="none"), "summary-disagrees", "gives exact-int"),
    (change(arguments=["exact-int", "exact-int"]), "unsupported-effects-or-types", ""),
    (change(arguments=["live-int-list", "live-int-list"]), "unsupported-effects-or-types", ""),
]

BARE = STORE.replace(b"xs, v)", b"xs: list[int], v: int)", 1).replace(b"other(xs)", b"other(xs: list[int])")
#: The file that calls, the other one, the reason: with every type written, so that no summary is needed.
BINDINGS = [
    (GATE + b"\npush = f\n", BARE, "binding-not-read"),
    (GATE + b"\nstore.push = f\n", BARE, "binding-not-read"),
    (GATE.replace(b"    push(xs, n)\n", b"    push(xs, n)\n    store.push = f\n"), BARE, "unsupported-effects-or-types"),
    (GATE.replace(b"    push(xs, n)\n", b"    push(xs, n)\n    push = f\n"), BARE, "unsupported-effects-or-types"),
    (GATE.replace(b"    push(xs, n)\n", b"    global push\n    push = f\n"), BARE, "module-does-more"),
    (GATE + b"\ndef push(xs: list[int], v: int) -> int:\n    return v\n", BARE, "name-bound-twice"),
    (b"from store import other as push\n" + GATE, BARE, "name-bound-twice"),
    (GATE.replace(b"import push", b"import *"), BARE, "binding-not-read"),
    # The module is bound, and not the name `push`.
    (GATE.replace(b"from store import push", b"import store"), BARE, "unsupported-effects-or-types"),
    (GATE.replace(b"from store", b"from .store"), BARE, "binding-not-read"),
    (GATE.replace(b"import push", b"import pull as push"), BARE, "binding-not-read"),
    (GATE.replace(b"from store", b"from shop"), BARE, "module-missing"),
    (GATE.replace(b"from store import push\n", b"").replace(b"    push(xs, n)\n", b"    from store import push\n    push(xs, n)\n"), BARE, "module-does-more"),
    (GATE.replace(b"n: int", b"n: int = 1"), BARE, "module-does-more"),
    (GATE, BARE + b"\npush = other\n", "module-does-more"),
    (GATE, BARE + b"\nimport gate\n", "recursion"),
    # A module may import, but above its functions, and what is given.
    (GATE, BARE + b"\nimport shop\n", "binding-not-read"),
    (GATE, b"from shop import push\n", "module-missing"),
    (GATE, BARE + b"\ndef push(xs: list[int], v: int) -> int:\n    return v\n", "name-bound-twice"),
    (GATE, BARE + b"\n@other\ndef g() -> int:\n    return 1\n", "module-does-more"),
    (GATE, BARE + b"\ndef g(x: int = other([1])) -> int:\n    return x\n", "module-does-more"),
    (GATE, BARE + b"\ndef g(x: other([1])) -> int:\n    return x\n", "module-does-more"),
    (GATE, BARE + b"\ndef g(x: int) -> None:\n    global push\n    push = x\n", "module-does-more"),
    # `len` of the other file is not the one of this one, nor the other way.
    (GATE, BARE.replace(b"xs[0] - v", b"len(xs) - v") + b"\ndef len(xs: list[int]) -> int:\n    return 7\n", "name-bound-twice"),
    (GATE + b"\ndef len(xs: list[int]) -> int:\n    return 7\n", BARE.replace(b"xs[0] - v", b"len(xs) - v"), "name-bound-twice"),
    # A helper with the name of a function of this file; one function under two names.
    (GATE + b"\ndef other(xs: list[int]) -> int:\n    return 1\n", BARE.replace(b"    xs.append(v)", b"    other(xs)"), "name-bound-twice"),
    (GATE.replace(b"import push", b"import push, push as pull").replace(b"return push", b"return pull"), BARE, "name-bound-twice"),
    (GATE.replace(b"import push", b"import push as v").replace(b"push(", b"v("), BARE, "name-bound-twice"),
    (GATE, b"def push(:\n", "invalid-source"),
    (GATE.replace(b"\n", b"\r\n"), BARE, "invalid-source"),
    (b"# coding: latin-1\n" + GATE, BARE, "invalid-source"),
    (GATE, b"# coding: latin-1\n" + BARE, "invalid-source"),
]


#: By its module: the same calls, written `store.push(…)`.
DOTTED = GATE.replace(b"from store import push", b"import store").replace(b" push(", b" store.push(")
BINDINGS += [(new, BARE, reason) for reason, texts in {
    "binding-not-read": [
        DOTTED + b"\nstore.push = f\n", DOTTED.replace(b"    store.push(xs, n)\n", b"    store.push = f\n"),
        DOTTED.replace(b"    store.push(xs, n)\n", b"    p = store.push\n"), DOTTED.replace(b"    store.push(xs, n)\n", b"    s = store\n"),
        DOTTED.replace(b"    store.push(xs, n)\n", b"    store = xs\n"), DOTTED.replace(b"    store.push(xs, n)\n", b"    del store.push\n"),
        DOTTED.replace(b"xs: list[int], n", b"xs: list[int], store"), DOTTED.replace(b"f(xs", b"store(xs"),
        DOTTED.replace(b"    store.push(xs, n)\n", b"    try:\n        pass\n    except ValueError as store:\n        pass\n"),
        DOTTED.replace(b"    store.push(xs, n)\n", b"    match n:\n        case store:\n            pass\n"),
        DOTTED.replace(b"    store.push(xs, n)\n", b"    f(store, n)\n"), DOTTED.replace(b"    store.push(xs, n)\n", b"    global store\n"),
        DOTTED.replace(b"    store.push(xs, n)\n", b"    store.push.g(xs, n)\n"), DOTTED.replace(b"    store.push(xs, n)\n", b"    store . push(xs, n)\n"),
        DOTTED.replace(b"    store.push(xs, n)\n", b"    store.pull(xs, n)\n"), DOTTED.replace(b"    store.push(xs, n)\n", b"    store.__dict__(xs, n)\n"),
        DOTTED.replace(b"import store", b"import store.push")],
    # The module has another name here.
    "unsupported-effects-or-types": [DOTTED.replace(b"import store", b"import store as s")],
    "name-bound-twice": [
        DOTTED.replace(b"import store", b"import store as list"), DOTTED.replace(b"import store", b"import store, store"),
        DOTTED.replace(b"import store", b"import store\nfrom store import other as store"),
        # The name that is written for `store.push` is there already, or stands for two things.
        DOTTED.replace(b"n: int", b"store_push: int").replace(b", n)", b", 1)").replace(b"n + 1", b"1"),
        DOTTED + b"\ndef store_push(xs: list[int], v: int) -> int:\n    return 7\n",
        DOTTED.replace(b"import store", b"import store\nfrom store import push").replace(b"return store.push", b"return push"),
        # An import with the name that is written for `store.push`: it would be lost, with the module that it runs.
        DOTTED.replace(b"import store", b"import store\nfrom shop import store_push"), DOTTED.replace(b"import store", b"import store\nfrom store import other as store_push"),
        DOTTED.replace(b"import store", b"import store, shop as store_push")],
    "module-does-more": [DOTTED.replace(b"import store\n", b"").replace(b"    store.push(xs, n)\n", b"    import store\n    store.push(xs, n)\n")],
}.items() for new in texts]
BINDINGS += [(DOTTED, BARE.replace(b"xs[0] - v", b"xs[0] - store_push(xs)") + b"\ndef store_push(xs: list[int]) -> int:\n    return 7\n", "name-bound-twice"),
             (DOTTED, BARE + b"\nprint(1)\n", "module-does-more")]

#: Three files, `gate`, `store` and `shop`: what is changed in each, and the reason. As they are, they are taken.
THREE = dict(gate=GATE, store=b"from shop import cut\n\n\ndef push(xs: list[int], v: int) -> int:\n    xs.append(cut(v))\n    return len(xs)\n",
             shop=b"def cut(v: int) -> int:\n    return half(v) + 1\n\n\ndef half(v: int) -> int:\n    return v // 2\n")
DEEP = [
    (dict(shop=THREE["shop"] + b"\nprint(1)\n"), "module-does-more"),
    (dict(shop=THREE["shop"].replace(b"v // 2", b"v // 2 + w").replace(b"def cut", b"w = 1\n\n\ndef cut")), "module-does-more"),
    (dict(shop=b"import far\n" + THREE["shop"]), "module-missing"),
    (dict(shop=b"import gate\n" + THREE["shop"]), "recursion"),
    (dict(shop=b"import store\n" + THREE["shop"]), "recursion"),
    (dict(shop=b"import math\n" + THREE["shop"]), "module-missing"),
    # `cut` is a name of `store`, and no function of it.
    (dict(gate=GATE.replace(b"import push", b"import push, cut")), "binding-not-read"),
    (dict(store=THREE["store"].replace(b"import cut", b"import cat as cut")), "binding-not-read"),
    # The same name for two functions: in two files, and one of them the first.
    (dict(gate=GATE + b"\n\ndef cut(v: int) -> int:\n    return v\n"), "name-bound-twice"),
    (dict(gate=GATE + b"\n\ndef half(v: int) -> int:\n    return v\n"), "name-bound-twice"),
    (dict(store=THREE["store"].replace(b"cut(v)", b"half(cut(v))") + b"\n\ndef half(v: int) -> int:\n    return v * 2\n"), "name-bound-twice"),
    (dict(store=THREE["store"] + b"\n\ndef cut(v: int) -> int:\n    return v\n"), "name-bound-twice"),
    # A name of Python in one file, which another one defines and calls.
    (dict(shop=THREE["shop"].replace(b"half", b"len")), "name-bound-twice"),
    (dict(gate=GATE.replace(b"n + 1", b"abs(n)"), shop=THREE["shop"].replace(b"half", b"abs")), "name-bound-twice"),
    # A local with the name of a function of another file, as it is and as it is written there now.
    (dict(store=THREE["store"].replace(b"import cut", b"import cut as c").replace(b"cut(v)", b"c(v)").replace(b"v: int", b"cut: int").replace(b"c(v)", b"c(cut)")), "name-bound-twice"),
    (dict(store=THREE["store"].replace(b"from shop import cut", b"import shop").replace(b"cut(v)", b"shop.cut(cut)").replace(b"v: int", b"cut: int")), "name-bound-twice"),
    (dict(store=THREE["store"].replace(b"from shop import cut", b"import shop").replace(b"cut(v)", b"shop.cut(v)").replace(b"v: int", b"shop: int").replace(b"(v)", b"(shop)")), "binding-not-read"),
    (dict(store=THREE["store"].replace(b"from shop import cut", b"import shop").replace(b"cut(v)", b"cut(v)")), "unsupported-effects-or-types"),
]


TAKES = b"from store import push\n\n\ndef f(n: int) -> int:\n    return push(n) + 1\n"
GIVES = b"def push(v: int) -> int:\n    return v * 2\n"
#: Found by a reader who attacked the composition: the two files do something else than the text that was put together.
ATTACKS = [(TAKES, GIVES + b"\n\ndef " + more) for more in (
    b"g():\n    break\n", b"g():\n    nonlocal x\n", b"g(a, a):\n    pass\n", b"g(__debug__):\n    return 1\n", b"g():\n    await x\n",
    b"__getattr__(name):\n    raise ValueError(name)\n", b"__builtins__():\n    pass\n",
    b"list(x: int) -> int:\n    return x\n\n\ndef g(xs: list[int]) -> int:\n    return 1\n")] + [
    (TAKES.replace(b"import push", b"import push, push as __debug__"), GIVES),
    (TAKES.replace(b"import push", b"import push, push as __builtins__"), GIVES),
    (TAKES.replace(b"import push", b"import __class__ as push"), GIVES.replace(b"push", b"__class__")),
    (TAKES.replace(b"import push", b"import __dict__ as push"), GIVES.replace(b"push", b"__dict__")),
    (TAKES.replace(b"import push", b"import push, scale as s").replace(b"push(n) + 1", b"s(n) + push(n, n) + 1"),
     b"def scale(v: int) -> int:\n    return v * 2\n\n\ndef push(scale: int, x: int) -> int:\n    return scale(x)\n"),
    (TAKES.replace(b"import push", b"import push, push as list"), GIVES),
]


def answers(s):
    for source, other in ATTACKS:
        info, result = s.strict_candidate(source, modules={"store": other}, module="gate")
        assert result is None and info["reason"] in ("invalid-source", "name-bound-twice"), (source, other, info)
    twice = STORE.replace(b"    xs.append(v)", b"    ys = xs\n    ys.append(v)")
    same = b"\n\ndef same(ys: list[int]) -> list[int]:\n    return ys\n"
    for twice in (twice, twice.replace(b"ys = xs", b"ys: list[int] = xs"), twice.replace(b"ys = xs", b"ys = same(xs)") + same,
                  twice.replace(b"ys = xs", b"ys = xs if v else [v]"), twice.replace(b"ys = xs", b"zs, ys = v, xs"),
                  STORE.replace(b"xs.append(v)", b"same(xs).append(v)") + same, STORE.replace(b"xs.append(v)", b"(ys := xs).append(v)")):
        info, result = s.strict_candidate(GATE, modules={"store": twice}, module="gate", summaries=listed(
            summary(GATE, twice, "store", "push", ["live-int-list", "exact-int"], "exact-int")))
        assert result is None and info["reason"] == "summary-disagrees", info
    # A parameter that is a truth value has its type from the text, and a summary may not call it an integer.
    gate = b"from store import push\n\n\ndef f(xs: list[int], n: int) -> int:\n    return push(xs, n > 2)\n"
    store = b"def push(xs: list[int], v: bool) -> int:\n    if v:\n        xs.append(1)\n    return len(xs)\n"
    info, result = s.strict_candidate(gate, modules={"store": store}, module="gate")
    assert result is not None and [o["conclusion"] for o in info["obligations"]] == ["live-int-list", "exact-bool"], info
    info, result = s.strict_candidate(gate, modules={"store": store}, module="gate", summaries=listed(
        summary(gate, store, "store", "push", ["live-int-list", "exact-int"], "exact-int", appends=[0])))
    assert result is None and info["reason"] == "summary-disagrees" and "`v` is declared otherwise" in info["detail"], info
    for said, reason, part in REFUSED:
        info, result = s.strict_candidate(GATE, modules={"store": STORE}, summaries=said, module="gate")
        assert result is None and info["reason"] == reason and part in str(info.get("detail")), (said, info)
    for source, other, reason in BINDINGS:
        info, result = s.strict_candidate(source, modules={"store": other}, module="gate")
        assert result is None and info["reason"] == reason, (source, other, info["reason"], info.get("detail"))
    said = dict(SAID, consumer=dict(source=sha(DOTTED), name="store.push"))
    assert s.strict_candidate(DOTTED, modules={"store": STORE}, summaries=listed(said), module="gate")[1] is not None
    for name in ("push", "store_push", "store.other", "store"):
        info, result = s.strict_candidate(DOTTED, modules={"store": STORE}, summaries=listed(dict(said, consumer=dict(said["consumer"], name=name))), module="gate")
        assert result is None and info["reason"] == "summary-refused", (name, info)
    assert s.strict_candidate(GATE, modules={"store": THREE["store"], "shop": THREE["shop"]}, module="gate")[1] is not None
    for changed, reason in DEEP:
        assert all(changed[k] != THREE[k] for k in changed), changed
        files = {**THREE, **changed}
        info, result = s.strict_candidate(files.pop("gate"), modules=files, module="gate")
        assert result is None and info["reason"] == reason, (changed, info["reason"], info.get("detail"))
    # A name bound by a text of the tree, or written with letters that Python reads as others: the reader of one file does not see them either.
    out = b"def k(n: int) -> int:\n    return n * 3\n"
    inner = b"    def k(n):\n        return n * 100\n    return k(n)\n"
    for gate, store in (
            (b"import m\n\n\ndef f(\xef\xbd\x8d_g: int) -> int:\n    return m.g(\xef\xbd\x8d_g)\n", b"def g(n: int) -> int:\n    return n + 1\n"),
            (b"from m import g\n\n\ndef f(n: int) -> int:\n    return g(n)\n", b"from s import h as k\n\n\ndef g(n: int) -> int:\n" + inner),
            (b"from m import g as q, k as z\n\n\ndef f(n: int) -> int:\n    return q(n) + z(n)\n", b"def g(n: int) -> int:\n" + inner + b"\n\n" + out),
            (b"from m import g as q, k as z\n\n\ndef f(n: int) -> int:\n    return q(n) + z(n)\n",
             b"def g(n: int) -> int:\n    match n:\n        case k:\n            return k\n\n\n" + out)):
        try:
            compose(gate, {"m": store, "s": out.replace(b"k(", b"h(")}, None, "gate")
            raise AssertionError(gate + store)
        except Refused as why:
            assert why.reason == "name-bound-twice", (why.reason, why.detail)
    # A refusal, and not a fault of this program.
    for source, files, said in (
            (GATE, {"store": STORE}, change(arguments=[[], {}])), (GATE, {"store": STORE}, change(result=[])),
            (GATE, {"store": BARE + b"\n\ndef g(n: int) -> int:\n    return " + b"-" * 20000 + b"n\n"}, None),
            (GATE, {"store": BARE + b"\n\ndef g(n: int) -> int:\n    return " + b" + ".join([b"n"] * 9000) + b"\n"}, None),
            (b"from store import \xef\xac\x81 as w\n\n\ndef f(n: int) -> int:\n    return w(n)\n", {"store": b"def \xef\xac\x81(n: int) -> int:\n    return n\n"}, None),
            (b"import store\n# coding: latin-1\n\n\ndef f(n: int) -> int:\n    return store.push(n)\n", {"store": GIVES}, None)):
        info, result = s.strict_candidate(source, modules=files, summaries=said, module="gate")
        assert result is None and info["reason"] in ("invalid-source", "summary-refused"), info
    # Imports on one line, a semicolon, spaces at the end of the lines of a text.
    for source in (TAKES.replace(b"push\n", b"push;\n"), b"import store; from store import push  # both; here\n" + TAKES.split(b"\n", 1)[1]):
        assert s.strict_candidate(source, modules={"store": GIVES}, module="gate")[1] is not None, source
    assert '"""a  \n' in compose(b'from store import push\n\n\ndef f(n: int) -> int:\n    """a  \n    b"""\n    return push(n)\n', {"store": GIVES}, None, "gate")[0]
    # Each function calls the one before it twice: the effects are looked for once.
    many = b"def h0(xs, n):\n    xs.append(n)\n    return n\n" + b"".join(b"\n\ndef h%d(xs, n):\n    h%d(xs, n)\n    return h%d(xs, n)\n" % (i, i - 1, i - 1) for i in range(1, 60))
    assert effects({f.name: f for f in ast.parse(many).body}, "h59")["appends"] == {0}
    # A name that is made stands in no file: here in another one than where it is made, as each thing that a name can be.
    for more in (b"def m_g(n: int) -> int:\n    return n\n", b"def h(m_g: int) -> int:\n    return m_g\n", b"def h(n: int) -> int:\n    m_g = n\n    return m_g\n",
                 b"def h(n: int) -> int:\n    return sum([m_g for m_g in [n]])\n", b"def h(n: int) -> int:\n    return m_g(n)\n", b"def h(n: int) -> int:\n    return n.m_g\n"):
        for beside in (dict(m=b"def g(n: int) -> int:\n    return n\n", k=more), dict(m=b"def g(n: int) -> int:\n    return n\n\n\n" + more, k=GIVES)):
            info, result = s.strict_candidate(b"import m, k\n\n\ndef f(n: int) -> int:\n    return m.g(n)\n", modules=beside, module="gate")
            assert result is None and info["reason"] == "name-bound-twice", (beside, info)
    # The certificates of another tool may have words that are not known here: only `verified` is.
    for word in ("accepted", "accepted catches", "verified catches", "Verified", "", None):
        info, result = s.strict_candidate(GATE, modules={"store": STORE}, summaries=change(status=word), module="gate")
        assert result is None and info["reason"] == "summary-supposed", (word, info)
    # Two calls that would have one name: `a_b.c` and `a.b_c`.
    info, result = s.strict_candidate(b"import a, a_b\n\n\ndef f(n: int) -> int:\n    return a_b.c(n) + a.b_c(n)\n",
                                      modules={"a": b"def b_c(n: int) -> int:\n    return n\n", "a_b": b"def c(n: int) -> int:\n    return -n\n"}, module="gate")
    assert result is None and info["reason"] == "name-bound-twice", info
    # An import that nothing uses runs the module: it has to do nothing.
    for text, taken in (BARE, True), (BARE + b"\nprint(1)\n", False):
        info, result = s.strict_candidate(b"import store\n\n\ndef f(n: int) -> int:\n    return n + 1\n", modules={"store": text}, module="gate")
        assert (result is not None) == taken and (taken or info["reason"] == "module-does-more"), info
    for name in ("time", "gate", "__hello__", "__main__"):
        for text in (GATE, DOTTED):
            info, result = s.strict_candidate(text.replace(b"store", name.encode()), modules={name: BARE}, module="gate")
            assert result is None and info["reason"] == ("name-bound-twice" if text is DOTTED and name[0] == "_" else "binding-not-read"), info
    # Python reads the text of the exception as the first line says.
    text = "# coding: {}\ndef f(xs: list[int]) -> int:\n    if len(xs) > 9:\n        raise ValueError(\"é\")\n    return xs[0]\n"
    for coding, taken in ("utf-8", True), ("latin-1", False):
        info, result = s.strict_candidate(text.format(coding).encode())
        assert (result is not None) == taken and (taken or info["reason"] == "invalid-source"), info
    # What is a new list is no effect on the one that was given.
    copy = STORE.replace(b"    xs.append(v)", b"    ys = list(xs)\n    ys.append(v)\n    xs.append(v)")
    for text, wanted in (copy, {0}), (copy.replace(b"\n    xs.append(v)", b""), set()):
        functions = {f.name: f for f in ast.parse(text).body}
        assert effects(functions, "push")["appends"] == wanted, text
    # Files that call each other, two or three.
    info, result = s.strict_candidate(GATE, modules={"store": b"from gate import f\n" + BARE}, module="gate")
    assert result is None and info["reason"] == "recursion" and "gate -> store -> gate" in info["detail"], info
    info, result = s.strict_candidate(GATE, modules={"store": b"from shop import g\n" + BARE, "shop": b"from store import push\n"}, module="gate")
    assert result is None and info["reason"] == "recursion" and "store -> shop -> store" in info["detail"], info


def program(s, source, modules, summaries, calls):
    info, result = s.strict_candidate(source, modules=modules, summaries=summaries, module="here")
    assert result is not None, (info["reason"], info.get("detail"), info.get("error"))
    assert info["source"] == sha(source) and set(info["modules"]) == set(modules) and info["supposed"], info
    # CPython runs the files as they are, the emitted text comes from what was composed.
    return info, (info["composed"]["text"], result.lean_code, calls), run_apart(source, modules, calls)


def run_apart(source, modules, calls):
    """Each call in CPython, by a real import of the files."""
    import importlib
    import tempfile
    with tempfile.TemporaryDirectory() as d:
        for name, text in dict(modules, here_=source).items():
            pathlib.Path(d, name + ".py").write_bytes(text)
        sys.path.insert(0, d)
        try:
            for name in (*modules, "here_"):
                sys.modules.pop(name, None)
            importlib.invalidate_caches()
            return importlib.import_module("here_")
        finally:
            sys.path.remove(d)


def same_as_apart(composed, there, calls):
    """The text that was put together and the files themselves do the same, in CPython."""
    env = {}
    exec(composed, env)
    for fn, setup, args in calls:
        ends = []
        for call in (env[fn], getattr(there, fn)):
            local = {}
            exec(setup, {}, local)
            try:
                ends.append((repr(eval(f"call({args})", {"call": call}, local)), repr(local)))
            except Exception as e:
                ends.append((type(e).__name__, repr(local)))
        assert ends[0] == ends[1], (fn, setup, args, ends)


def at_random(seed, files):
    """Functions made at random, each in a file at random, called by its name, by another one or by its module: what is put together
    does what the files do. How many were put together, and why the others were not."""
    import random
    from collections import Counter
    from test_strict_blocks import Bodies
    rand, why, done = random.Random(seed), Counter(), 0
    maker = Bodies(random.Random(seed))
    for _ in range(files):
        try:
            text, calls = maker.file()
        except RecursionError:  # An expression that has no end.
            continue
        tree, texts, home = ast.parse(text), {}, {}
        for fn in tree.body:
            # A function calls those before it: the files are in the same order, so none import each other.
            home[fn.name] = "here_" if fn is tree.body[-1] else f"m{rand.randint(max([0, *(int(m[1:]) for m in home.values())]), 3)}"
            taken, body = {}, fn
            for n in ast.walk(body):
                if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and home.get(n.func.id, home[fn.name]) != home[fn.name]:
                    f, m = n.func.id, home[n.func.id]
                    taken.setdefault(f, rand.choice([(f"from {m} import {f}", f), (f"from {m} import {f} as a_{f}", f"a_{f}"), (f"import {m}", f"{m}.{f}"), (f"import {m} as k{m}", f"k{m}.{f}")]))
                    n.func = ast.parse(taken[f][1], mode="eval").body
            lines, bodies = texts.setdefault(home[fn.name], (set(), []))
            lines |= {line for line, _ in taken.values()}
            bodies.append(ast.unparse(body))
        made = {m: ("\n".join(sorted(lines)) + "\n\n\n" + "\n\n\n".join(bodies) + "\n").encode() for m, (lines, bodies) in texts.items()}
        source = made.pop("here_")
        try:
            whole = compose(source, made, None, "here_")[0]
        except Refused as no:
            why[no.reason] += 1
            continue
        done += len(made) > 0
        same_as_apart(whole, run_apart(source, made, calls), [("entry", setup, args) for setup, args in calls])
    return done, why


#: What a function does with `{w}`, a name, and `{c}`, a call.
SHAPES = ["return {c}", "{w} = 5\n    return {c} + {w}", "return {c} + sum([{w} for {w} in [n, 2]])", "return {c} + (lambda {w}: {w} * 2)(n)",
          "for {w} in [n]:\n        n += {w}\n    return {c}", "return {c} + (({w} := n) + {w})", "return {w}(n) + {c}", "{w} = {c}\n    return {w}",
          "try:\n        return {c} // 0\n    except ZeroDivisionError as {w}:\n        return n", "match n:\n        case {w}:\n            return {c} + {w}",
          "global {w}\n    {w} = n\n    return {c}", "return {c} + {c}", "import {w}\n    return {c}", "del n\n    n = 3\n    return {c}"]


def made_names(seed, many):
    """Three files in which each name is another one, but for one, anywhere, that is the name made for a call `m.f`: they are refused, or do what a
    real import does, also when it raises."""
    import random
    import re
    from collections import Counter
    rand, ends = random.Random(seed), Counter()
    for _ in range(many):
        size, texts, homes, dotted, also = 0, {}, {}, [], []

        def word():
            nonlocal size
            size += 1
            return f"<{size}>"

        for name in (word(), word(), "here_"):
            lines, calls = [], []
            for m in homes:
                for _ in range(rand.choice([0, 1, 2]) if homes[m] else 0):
                    f, a = rand.choice(homes[m]), word()
                    line, call = rand.choice([(f"import {m}", f"{m}.{f}"), (f"import {m}", f"{m}.{f}"), (f"import {m} as {a}", f"{a}.{f}"),
                                              (f"from {m} import {f}", f), (f"from {m} import {f} as {a}", a)])
                    also += [a] * (a in line)
                    dotted += [call.replace(".", "_")] * ("." in call)
                    lines.append(line)
                    # What is imported and not used has to be there all the same.
                    calls += [f"{call}(n)"] * (rand.random() < 0.6)
            homes[name] = [word() for _ in range(rand.choice([1, 2]))] + ["f"] * (name == "here_")
            bodies = []
            for f in homes[name]:
                arg, shape = word(), rand.choice([SHAPES[0], rand.choice(SHAPES)])
                body = shape.format(w=word(), c=" + ".join(rand.sample(calls, min(2, len(calls)))) or "n")
                bodies.append(f"def {f}({arg}: int) -> int:\n    n = {arg}\n    " + body + f" + {rand.randrange(1, 9)}" * body.startswith("return"))
            texts[name] = "\n".join(dict.fromkeys(lines)) + "\n\n\n" + "\n\n\n".join(bodies) + "\n"
        # An import that is lost shows when the module does something, or has not the function.
        if rand.random() < 0.3 and name == "here_":
            m = rand.choice([*homes][:2])
            texts[m] += rand.choice(["\n1 // 0\n", f"\n{homes[m][0]} = len\n"])
        place, like = rand.choice(also) if also and rand.random() < 0.4 else f"<{rand.randint(1, size)}>", rand.choice(dotted or ["m_g"])
        if place in like:
            continue

        def filled(text):
            return re.sub("<([0-9]+)>", r"w\1", text.replace(place, like))

        texts = {filled(m): filled(t).encode() for m, t in texts.items()}
        source = texts.pop("here_")
        try:
            whole = compose(source, texts, None, "here_")[0]
        except Refused as no:
            ends[no.reason] += 1
            continue
        ends["the same"] += 1
        try:
            same_as_apart(whole, run_apart(source, texts, []), [("f", "", str(n)) for n in (0, 3)])
        except Exception as why:
            raise AssertionError(source.decode() + "".join(f"\n# {m}\n{t.decode()}" for m, t in texts.items()) + "\n# made\n" + whole) from why
    return ends


def main():
    ends = made_names(int((sys.argv + [11])[1]), 1500)
    assert ends["the same"] > 100 and ends["name-bound-twice"] > 100 and ends["module-does-more"] > 100, ends
    done, why = at_random(int((sys.argv + [11])[1]), 400)
    assert done > 150 and set(why) <= {"name-bound-twice"}, (done, why)
    ints, one = "live-int-list", "exact-int"
    with Session(target="command", mode="run") as s:
        answers(s)
        programs = []

        def takes(source, modules, summaries, calls, wrong=()):
            info, done, there = program(s, source, modules, summaries, calls)
            same_as_apart(info["composed"]["text"], there, calls)
            for old, new in wrong:
                code = done[1]
                assert old in code, (old, code)
                verdict = s.certify(info["trace"]["frontend"], info["certificate"], code.replace(old, new, 1))
                assert not verdict.get("accepted"), (old, new)
            programs.append(done)
            return info

        takes(GATE, {"store": STORE}, listed(SAID), [("f", "a=[3]", "a, 2"), ("f", "a=[]", "a, 5")], [("(1 : Int)", "(2 : Int)")])
        # Every type is written: no summary is needed. The change of a function that is not taken changes nothing.
        takes(GATE, {"store": BARE}, None, [("f", "a=[3]", "a, 2")])
        takes(GATE, {"store": BARE.replace(b"pop()", b"pop(1)")}, None, [("f", "a=[3]", "a, 2")])

        quay, fares = ((HERE / "ferry" / n).read_bytes() for n in ("quay.py", "fares.py"))
        charge = summary(quay, fares, "fares", "charge", [ints, one, one], one, writes=[0], appends=[0],
                         entry={"from": "callers", "calls": [{"in": "quay.crossings"}], "supposed": "no other caller"})
        info = takes(quay, {"fares": fares}, listed(charge),
                     [("crossings", f"a={a};b={b}", f"a, b, {n}") for a, b, n in (([50, 1], [2, 7, 4], 3), ([5], [1] * 4, 0), ([], [], 1), ([10 ** 30], [10 ** 29, -4], 2))]
                     + [("crossings", "a=[9, 2]", "a, a, 1")])
        assert info["modules"]["fares"]["functions"] == ["rebate", "charge"] and "fares.charge: no other caller" in info["supposed"], info
        info, result = s.strict_candidate(quay, modules={"fares": fares}, module="quay")
        assert result is None and info["reason"] == "summary-missing" and "quay@7:17: fares.charge" in info["detail"], info

        cook, shelf = ((HERE / "larder" / n).read_bytes() for n in ("cook.py", "shelf.py"))
        kitchen = listed(summary(cook, shelf, "shelf", "draw", [ints, one], one, "fetch", cuts=[0]),
                         summary(cook, shelf, "shelf", "tidy", [ints, one], "none", appends=[0], cuts=[0]))
        info = takes(cook, {"shelf": shelf}, kitchen,
                     [("meal", "a=[8,9,10];b=[]", "a, b"), ("meal", "a=[8];b=[1]", "a, b"), ("meal", "a=[15,16,17]", "a, a"),
                      ("close", "a=[3,4,3]", "a, 3"), ("close", "a=[5]", "a, 5"), ("close", "a=[1,2]", "a, 9")])
        assert [e["name"] for e in info["entries"]] == ["meal", "close"] and "def fetch(jars, place):" in info["composed"]["text"], info
        # The other file changes: the summary of before is refused, and so is that of the file that did not change its call.
        for text in (shelf.replace(b"% 7", b"% 8"), shelf + b"\n"):
            info, result = s.strict_candidate(cook, modules={"shelf": text}, summaries=copy.deepcopy(kitchen), module="cook")
            assert result is None and info["reason"] == "summary-stale", info
        clinic = {n: (HERE / "clinic" / f"{n}.py").read_bytes() for n in ("desk", "queue_book", "doses")}
        info = takes(clinic.pop("desk"), clinic, None,
                     [("arrive", "a=[1]", "a, 7, 3"), ("arrive", "a=[1, 2, 3]", "a, 7, 3"), ("treat", "a=[4, 5];b=[]", "a, b, 90"), ("treat", "a=[];b=[1]", "a, b, 90"),
                      ("treat", "a=[6, 3]", "a, a, 11")], [("queue_book_leave waiting", "queue_book_enter waiting 1")])
        assert "    return queue_book_enter(waiting, person)" in info["composed"]["text"].replace("        ", "    "), info
        nursery = {n: (HERE / "nursery" / f"{n}.py").read_bytes() for n in ("rows", "water")}
        rows = nursery.pop("rows")
        takes(rows, nursery, listed(summary(rows, nursery["water"], "water", "pour", [ints, one, one], one, "water.pour", writes=[0])),
              [("rounds", f"a={a}", f"a, {n}") for a, n in (([0, 3, 1], 5), ([], 2), ([9], 1), ([-4, 0], 3))])
        counter, oven, flour = ((HERE / "bakery" / f"{n}.py").read_bytes() for n in ("counter", "oven", "flour"))
        # Refused by the rules on one file, not by what puts them together: called with one list for both, the loop never ends.
        info, result = s.strict_candidate(counter, modules={"oven": oven, "flour": flour}, module="counter")
        assert result is None and "loop-with-calls" in info["detail"], info
        kneads = [("morning", "a=[];b=[2, 5]", "a, b"), ("morning", "a=[7];b=[]", "a, b"), ("morning", "a=[1, 2];b=[1, 2]", "a, b"), ("morning", "a=[1, 2]", "a, a")]
        same_as_apart(info["composed"]["text"], run_apart(counter, {"oven": oven, "flour": flour}, []), kneads[:3])
        counter = (HERE / "bakehouse" / "counter.py").read_bytes()
        info = takes(counter, {"oven": oven, "flour": flour}, None, kneads,
                     [("(3 : Int)", "(4 : Int)")])
        assert {m: x["functions"] for m, x in info["modules"].items()} == {"oven": ["batch"], "flour": ["scoop", "weigh"]} and len(info["supposed"]) == 2, info
        # The summary is of the function that the first file takes, and what it does in the third file is seen.
        flat, deep = oven.replace(b"trays: list[int], loaves: int", b"trays, loaves").replace(b"weigh(loaves))", b"weigh(loaves))\n    empty(trays)").replace(b"weigh\n", b"weigh, empty\n"), \
            flour + b"\n\ndef empty(trays: list[int]) -> None:\n    trays.pop()\n"
        for cuts, reason in ([0], None), ([], "summary-disagrees"):
            info, result = s.strict_candidate(counter, modules={"oven": flat, "flour": deep}, module="counter",
                                              summaries=listed(summary(counter, flat, "oven", "batch", [ints, one], one, appends=[0], cuts=cuts)))
            assert (result is None) == bool(reason) and info.get("reason") == reason, info
        harbor = {n: (HERE / "harbor" / f"{n}.py").read_bytes() for n in ("pier", "crane", "ledger")}
        info = takes(harbor.pop("pier"), harbor, None, [("unload", "a=[3, 8];b=[]", "a, b, 9"), ("unload", "a=[3, 8];b=[]", "a, b, 7"), ("unload", "a=[];b=[1]", "a, b, 7"),
                                                        ("unload", "a=[2, 5]", "a, a, 5")])
        assert "    note(book, crate)" in info["composed"]["text"] and info["composed"]["text"].count("def note(") == 1, info
        count = compared(programs)
    print(f"files that import passed: {ends['the same']} with names of the form that is made here, {done} made at random and put together, {len(programs)} taken, {count} calls as in Python, {len(REFUSED) + len(BINDINGS) + len(DEEP) + len(ATTACKS) + 9} refused")


if __name__ == "__main__":
    main()
