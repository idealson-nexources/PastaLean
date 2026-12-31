"""Names of a program that the emitted text uses itself, as `true`, `none` or `List`: Lean would read the variable where the generator means the constant.
A variable, a parameter or a function gets another name; a class, or a member of one, is refused: its name is shown, by `repr` for instance."""
import ast
import re

#: What `PastaLean/PyGens` writes with no namespace: constants, types, and variables of its own. Names that Python has too (`map`, `hash`) are not here.
TAKEN = frozenset("""
    Array BEq Bool Char Coe CoeHead Decidable DecidableRel Except ExceptT Float HAdd Hashable HeapM Heap I IO Id Inhabited Int LE LT Lean Libraries List Monad Nat Neg
    OfScientific Option Ord PastaLean Prod Prop PyAny PyBool PyException Q Rat Raise Real Ref Repr Root Sort StateM Std Storable String Subtype Sum ToString Type TypeInfer Unit User V Val
    beq bopGuard caught decide default dite false finalState getElem inferInstance inferInstanceAs initState inputStream inputText ite mapM none not_ outputLines pure rfl some throw
    toString toValue true truthy _heap""".split())
MADE = re.compile(r"py[A-Z]|hc_|__hc_|__py_|__r$|__PastaLean")
#: Python says the names of a program with these, or finds a variable by a text.
BY_NAME = {"globals", "locals", "vars", "eval", "exec", "getattr", "setattr", "delattr", "hasattr", "__name__", "__qualname__", "__dict__"}


def taken(name):
    return name in TAKEN or bool(MADE.match(name))


def rename(tree):
    """Renames in the tree what can be; why the rest cannot, or `None`."""
    members, classes, bound, words, params = {}, {}, {}, set(), {}
    for n in ast.walk(tree):
        match n:
            case ast.Name(name):
                # The `__name__` of the module, and not of a function.
                words |= {name} - {"__name__"}
                if not isinstance(n.ctx, ast.Load):
                    bound.setdefault(name, n)
            case ast.arg(name):
                bound.setdefault(name, n)
            case ast.ClassDef(name, _, _, body):
                classes.setdefault(name, n)
                for m in body:
                    for k in ([m.name] if isinstance(m, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)) else
                              [t.id for t in ast.walk(m) if isinstance(t, ast.Name) and isinstance(t.ctx, ast.Store)]):
                        members.setdefault(k, m)
            case ast.FunctionDef(name) | ast.AsyncFunctionDef(name):
                bound.setdefault(name, n)
            case ast.Attribute(_, name):
                words.add(name)
                if isinstance(n.ctx, ast.Store):
                    members.setdefault(name, n)
            case ast.ExceptHandler(name=str(name)) | ast.MatchAs(name=str(name)) | ast.MatchStar(name=str(name)) | ast.MatchMapping(rest=str(name)):
                bound.setdefault(name, n)
            case ast.Global(names) | ast.Nonlocal(names):
                words.update(names)
    for name, n in (*classes.items(), *members.items()):
        if taken(name):
            return f"line {n.lineno}: `{name}`, a class or a member of one, has a name that the emitted text uses itself"
    new = {}
    for name in sorted(filter(taken, bound)):
        other = f"v_{name}"
        while other in words or other in bound or taken(other):
            other += "_"
        new[name] = other
    if not new:
        return None
    if by := sorted(words & BY_NAME):
        return f"`{min(new)}` is a name that the emitted text uses itself, and the program may ask for names (`{by[0]}`)"
    for n in ast.walk(tree):
        match n:
            case ast.Name(name) if name in new:
                n.id = new[name]
            case ast.arg(name) if name in new:
                n.arg = new[name]
            case ast.FunctionDef(name) | ast.AsyncFunctionDef(name) | ast.ExceptHandler(name=name) | ast.MatchAs(name=name) | ast.MatchStar(name=name) if name in new:
                n.name = new[name]
            case ast.MatchMapping(rest=name) if name in new:
                n.rest = new[name]
            case ast.Global(names) | ast.Nonlocal(names):
                n.names = [new.get(k, k) for k in names]
            case ast.Call(_, _, words_) if any(k.arg is None or k.arg in new for k in words_):
                # `f(default=3)`: a parameter of the program, or one of `max`.
                if any(k.arg is None for k in words_) or not isinstance(n.func, ast.Name) or n.func.id not in {*bound, *classes, *new.values()}:
                    if not (isinstance(n.func, ast.Name) and n.func.id in ("max", "min", "print", "sorted")):
                        return f"line {n.lineno}: a keyword that may be `{min(new)}`, a name that the emitted text uses itself"
                else:
                    for k in words_:
                        k.arg = new.get(k.arg, k.arg)
    return None
