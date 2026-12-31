"""Names of a program that the emitted text uses itself, as `true`, `none` or `List`: Lean would read the variable where the generator means the constant.
A variable, a parameter or a function gets another name. A class that has one is refused, for `repr` shows it, and so is an import, a class attribute and a static
method, which Lean would read in the methods of the class; a field or another method keeps its name, but where the constant is applied to a value."""
import ast
import re

#: What `PastaLean/PyGens` writes with no namespace: constants, types, and variables of its own. Names that Python has too (`map`, `hash`) are not here.
TAKEN = frozenset("""
    Array BEq Bool Char Coe CoeHead Decidable DecidableRel Except ExceptT Float HAdd Hashable HeapM Heap IO Id Inhabited Int LE LT Lean Libraries List Monad Nat
    Neg OfScientific Option Ord PastaLean Prod PyAny PyBool PyException Rat Raise Real Ref Repr StateM Std Storable String Subtype Sum ToString TypeInfer Unit Val beq bopGuard
    caught decide default dite false finalState getElem inferInstance inferInstanceAs initState inputStream inputText ite mapM none not_ outputLines pure rfl some throw toString toValue true truthy""".split())
MADE = re.compile(r"py[A-Z]|hc_|__hc_|__py_|__r$|__PastaLean")
#: Python says the names of a program with these, or finds a variable by a text.
BY_NAME = {"globals", "locals", "vars", "eval", "exec", "getattr", "setattr", "delattr", "hasattr", "__name__", "__qualname__", "__dict__"}


def taken(name):
    return name in TAKEN or bool(MADE.match(name))


def applied(name):
    """Does the text apply it to a value, which may be an object of the class that has a member of this name?"""
    return name in ("some", "pure", "throw", "decide", "toString", "toValue", "truthy", "beq", "getElem", "not_") or bool(MADE.match(name))


class Taken(ValueError):
    """A name that the emitted text uses itself, where it cannot be changed."""


def rename(tree, known=()):
    """Renames in the tree what can be, and says it: `{old: new}`. `known`: the modules that the generator knows itself.
    A new name stands nowhere in the file, and the tree with the old names back is the one that was given."""
    before = ast.dump(tree)
    new = renamed(tree, known, set(re.findall(r"\w+", before)))
    if new:
        old, back = {b: a for a, b in new.items()}, ast.dump(tree)
        assert len(old) == len(new) and before == re.sub(r"\w+", lambda m: old.get(m[0], m[0]), back), new
    return new


def renamed(tree, known, everywhere):
    members, classes, bound, words, imported = {}, {}, {}, set(), set()
    methods = {id(m) for n in ast.walk(tree) if isinstance(n, ast.ClassDef) for m in n.body}
    for n in ast.walk(tree):
        match n:
            case ast.Name(name):
                # The `__name__` of the module, and not of a function.
                words |= {name} - {"__name__"}
                if not isinstance(n.ctx, ast.Load):
                    bound.setdefault(name, n)
            case ast.Import(names) | ast.ImportFrom(names=names):
                for a in names:
                    name = (a.asname or a.name).split(".")[0]
                    imported.add(name)
                    if taken(name) and ((getattr(n, "module", None) or a.name).split(".")[0] not in known or getattr(n, "level", 0)):
                        raise Taken(f"line {n.lineno}: the import of `{name}`, a name that the emitted text uses itself")
            case ast.arg(name):
                bound.setdefault(name, n)
            case ast.ClassDef(name, _, _, body):
                classes.setdefault(name, n)
                for m in body:
                    # A field or a method takes the object: Lean does not read it for a constant, but for one that takes a value too.
                    for k in ([m.name] if isinstance(m, ast.ClassDef) or getattr(m, "decorator_list", ()) or applied(getattr(m, "name", "")) else
                              [t.id for t in ast.walk(m) if isinstance(t, ast.Name) and isinstance(t.ctx, ast.Store)] if not isinstance(m, (ast.FunctionDef, ast.AsyncFunctionDef)) else ()):
                        members.setdefault(k, m)
            case ast.FunctionDef(name) | ast.AsyncFunctionDef(name) if id(n) not in methods:
                bound.setdefault(name, n)
            case ast.Attribute(_, name):
                words.add(name)
                if applied(name) and isinstance(n.ctx, ast.Store):
                    members.setdefault(name, n)
            case ast.ExceptHandler(name=str(name)) | ast.MatchAs(name=str(name)) | ast.MatchStar(name=str(name)) | ast.MatchMapping(rest=str(name)):
                bound.setdefault(name, n)
            case ast.Global(names) | ast.Nonlocal(names):
                words.update(names)
    for name, n in (*classes.items(), *members.items()):
        if taken(name):
            raise Taken(f"line {n.lineno}: `{name}`, a class or a member of one, has a name that the emitted text uses itself")
    new = {}
    for name in sorted(filter(taken, bound)):
        other = f"v_{name}"
        while other in everywhere or other in new.values():
            other += "_"
        new[name] = other
    if not new:
        return {}
    if both := sorted(new.keys() & imported):
        raise Taken(f"`{both[0]}`, imported and bound again, is a name that the emitted text uses itself")
    if by := sorted(words & BY_NAME):
        raise Taken(f"`{min(new)}` is a name that the emitted text uses itself, and the program may ask for names (`{by[0]}`)")
    stars = any(isinstance(n, ast.arguments) and n.kwarg for n in ast.walk(tree))  # the word is then a key
    own = set()
    for n in ast.walk(tree):
        if isinstance(n, ast.Call) and any(k.arg is None or k.arg in new for k in n.keywords):
            # `f(default=3)`: a parameter of the program, or one of `max`.
            name = n.func.id if isinstance(n.func, ast.Name) else None
            if name in bound or name in classes:
                if stars or any(k.arg is None for k in n.keywords):
                    raise Taken(f"line {n.lineno}: a keyword that may be `{min(new)}`, a name that the emitted text uses itself")
                own.add(id(n))
            elif name not in ("max", "min", "print", "sorted"):
                raise Taken(f"line {n.lineno}: a keyword that may be `{min(new)}`, a name that the emitted text uses itself")
    # Nothing is written before this: a tree is renamed, or left as it was.
    for n in ast.walk(tree):
        match n:
            case ast.Name(name) if name in new:
                n.id = new[name]
            case ast.arg(name) if name in new:
                n.arg = new[name]
            case ast.FunctionDef(name) | ast.AsyncFunctionDef(name) | ast.ExceptHandler(name=name) | ast.MatchAs(name=name) | ast.MatchStar(name=name) if name in new and id(n) not in methods:
                n.name = new[name]
            case ast.MatchMapping(rest=name) if name in new:
                n.rest = new[name]
            case ast.Global(names) | ast.Nonlocal(names):
                n.names = [new.get(k, k) for k in names]
            case ast.Call(_, _, words_) if id(n) in own:
                for k in words_:
                    k.arg = new.get(k.arg, k.arg)
    return new
