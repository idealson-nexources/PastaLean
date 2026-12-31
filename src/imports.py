"""What stands above the functions of a file, or first in one, and changes nothing of what these do: imports, a name given to a type, a
text that says what the file is (`docs/strict-rules.md`, "Above the functions").

Only modules of Python in a closed list, which define and do nothing else that can be seen, and only if no name that they bind is used,
but `List` of `typing` in an annotation, which is read as `list`. What is imported is not looked at: that it is the module of
Python, and not a file beside with its name, is supposed, unless the names of the files beside are given."""
import ast
import builtins
import copy

# A module -> the names that may be taken from it. All of them are there in CPython 3.12 (`tests/test_imports.py`): another one would raise.
MODULES = {
    "__future__": {"annotations"},
    "bisect": {"bisect", "bisect_left", "bisect_right", "insort", "insort_left", "insort_right"},
    "collections": {"ChainMap", "Counter", "OrderedDict", "defaultdict", "deque", "namedtuple"},
    "copy": {"copy", "deepcopy"},
    "functools": {"cache", "cmp_to_key", "lru_cache", "partial", "reduce", "total_ordering", "wraps"},
    "heapq": {"heapify", "heappop", "heappush", "heappushpop", "heapreplace", "merge", "nlargest", "nsmallest"},
    "itertools": {"accumulate", "chain", "combinations", "combinations_with_replacement", "count", "cycle", "dropwhile", "groupby",
                  "islice", "pairwise", "permutations", "product", "repeat", "starmap", "takewhile", "zip_longest"},
    "math": {"ceil", "comb", "cos", "e", "exp", "fabs", "factorial", "floor", "fmod", "gcd", "hypot", "inf", "isclose", "isinf", "isnan", "isqrt",
             "lcm", "log", "log10", "log2", "nan", "perm", "pi", "prod", "sin", "sqrt", "tan", "trunc"},
    "operator": {"add", "attrgetter", "itemgetter", "mul", "sub", "xor"},
    "re": {"findall", "fullmatch", "match", "search", "split"},
    "string": {"ascii_letters", "ascii_lowercase", "ascii_uppercase", "digits", "punctuation"},
    "sys": {"maxsize"},
    "typing": {"Any", "Callable", "DefaultDict", "Deque", "Dict", "FrozenSet", "Generic", "Iterable", "Iterator", "List", "Mapping", "NamedTuple",
               "Optional", "Sequence", "Set", "Tuple", "TypeAlias", "TypeVar", "Union"},
}
#: Why a name of `typing` is not read as a type of the rules. `List` is `list`; the others say less, or something else.
UNREAD = {
    **dict.fromkeys(("Optional", "Union"), "the value may be of another type, or `None`"),
    **dict.fromkeys(("Any", "Generic", "TypeVar"), "it does not say which type"),
    **dict.fromkeys(("Sequence", "Iterable", "Iterator", "Mapping"), "values of other classes have this type too"),
    **dict.fromkeys(("Callable", "DefaultDict", "Deque", "Dict", "FrozenSet", "NamedTuple", "Set", "Tuple"), "no rule reads such a value"),
}


class Kept(Exception):
    """An import that is not left out, and why."""


def bound(node):
    """What an import binds: `(name here, module, name there or None)`."""
    if isinstance(node, ast.Import):
        found = [(a.asname or a.name, a.name, None) for a in node.names]
    else:
        found = [(a.asname or a.name, "." * node.level + (node.module or ""), a.name) for a in node.names]
    for _, module, name in found:
        if module not in MODULES or module == "__future__" and name is None:
            raise Kept(f"line {node.lineno}: nothing says what `{module}` runs")
        if name is not None and name not in MODULES[module]:
            raise Kept(f"line {node.lineno}: `{name}` of `{module}`")
    return found


def blanked(text, nodes):
    """The text with these statements blanked: every other character keeps its place."""
    lines = text.encode().splitlines(keepends=True)
    for n in nodes:
        for i in range(n.lineno - 1, n.end_lineno):
            line = lines[i]
            start = n.col_offset if i == n.lineno - 1 else 0
            end = n.end_col_offset if i == n.end_lineno - 1 else len(line.rstrip(b"\r\n"))
            lines[i] = line[:start] + b" " * (end - start) + line[end:]
    return b"".join(lines).decode()


class Types(ast.NodeTransformer):
    """`List[...]` of `typing` becomes `list[...]`, and a name given to a type becomes this type."""

    def __init__(self):
        self.lists, self.typing, self.given, self.marks, self.found = set(), set(), {}, set(), False

    def of_typing(self, node, name, names):
        return isinstance(node, ast.Name) and node.id in names or isinstance(node, ast.Attribute) and node.attr == name \
            and isinstance(node.value, ast.Name) and node.value.id in self.typing

    def visit_Subscript(self, node):
        v = node.value
        self.generic_visit(node)
        if self.of_typing(v, "List", self.lists):
            node.value, self.found = ast.copy_location(ast.Name("list", ast.Load()), v), True
        return node

    def visit_Name(self, node):
        if node.id not in self.given:
            return node
        self.found, made = True, copy.deepcopy(self.given[node.id])
        for n in ast.walk(made):
            ast.copy_location(n, node)
        return made

    def names(self, node):
        """The name that this statement gives to a type, and the type; `None` if it is something else. `type A = T`, `A = T` and
        `A: TypeAlias = T`, where `T` is made of `int`, `bool`, `list`, `List` and names of before: Python makes an object and does nothing else."""
        match node:
            case ast.TypeAlias(ast.Name(x), [], t) | ast.Assign([ast.Name(x)], t):
                pass
            case ast.AnnAssign(ast.Name(x), mark, t, 1) if t is not None and self.of_typing(mark, "TypeAlias", self.marks):
                pass
            case _:
                return None
        t = self.visit(copy.deepcopy(t))
        return (x, t) if plain(t) else None


def plain(t):
    match t:
        case ast.Name("int" | "bool"):
            return True
        case ast.Subscript(ast.Name("list"), item):
            return plain(item)
    return False


def says(node):
    """A text that stands alone."""
    return isinstance(node, ast.Expr) and isinstance(node.value, ast.Constant) and isinstance(node.value.value, str)


def without_imports(text, tree, beside=None):
    """The text and the tree without what stands above the functions, whether the tree says what the text does not, and what is supposed.
    `beside`: the names of the modules that stand where Python looks first, if they are known. Raises `Kept`."""
    change, nodes, names, taken, first = Types(), [], [], {}, True

    def bind(node, here):
        if here in names or here.startswith("__") or hasattr(builtins, here):
            raise Kept(f"line {node.lineno}: `{here}` has another meaning already")
        names.append(here)

    origin = {}
    for n in tree.body:
        future = isinstance(n, ast.ImportFrom) and n.module == "__future__"
        if says(n) and n is tree.body[0]:
            nodes.append(n)
        elif isinstance(n, (ast.Import, ast.ImportFrom)):
            nodes.append(n)
            first = first and future
            if future and not first:
                raise Kept(f"line {n.lineno}: `__future__` after another import")
            for here, module, name in bound(n):
                if module in (beside or ()):
                    raise Kept(f"line {n.lineno}: a file beside has the name of `{module}`")
                bind(n, here)
                taken[module] = None
                if module == "typing":
                    origin[here] = name
                    {None: change.typing, "List": change.lists, "TypeAlias": change.marks}.get(name, set()).add(here)
        elif given := change.names(n):
            nodes.append(n)
            first = False
            bind(n, given[0])
            change.given[given[0]] = given[1]
        else:
            break
    for fn in tree.body:
        if isinstance(fn, ast.FunctionDef) and says(fn.body[0]):
            break
    else:
        if not nodes:
            return text, tree, False, []
    whole = blanked(text, nodes)
    try:
        left = ast.parse(whole, feature_version=(3, 12))
    except SyntaxError:
        raise Kept(f"line {nodes[0].lineno}: a statement on the line of an import") from None
    if [ast.dump(n, include_attributes=True) for n in left.body] != [ast.dump(n, include_attributes=True) for n in tree.body[len(nodes):]]:
        raise Kept(f"line {nodes[0].lineno}: a statement on the line of an import")
    for fn in left.body:
        if isinstance(fn, ast.FunctionDef) and says(fn.body[0]):
            fn.body[:1] = [] if fn.body[1:] else [ast.copy_location(ast.Pass(), fn.body[0])]
            change.found = True
    for n in ast.walk(left):
        for field in ("annotation", "returns"):
            if isinstance(note := getattr(n, field, None), ast.expr):
                for m in ast.walk(note):
                    if isinstance(m, ast.Name) and origin.get(m.id) in UNREAD:
                        raise Kept(f"line {m.lineno}: `{m.id}` is imported, and used in a type: {UNREAD[origin[m.id]]}")
                    if isinstance(m, ast.Attribute) and m.attr in UNREAD and change.of_typing(m, m.attr, ()):
                        raise Kept(f"line {m.lineno}: `{ast.unparse(m)}` is imported, and used in a type: {UNREAD[m.attr]}")
                setattr(n, field, change.visit(note))
    for n in ast.walk(left):
        name = getattr(n, "id", None) or getattr(n, "arg", None) or getattr(n, "name", None)
        if name in names:
            raise Kept(f"line {getattr(n, 'lineno', 1)}: `{name}` is {'the name of a type' if name in change.given else 'imported'}, and used")
    return whole, left, change.found, [f"`{m}` is the module of Python: no file beside has its name" for m in taken if m != "__future__"] if beside is None else []
