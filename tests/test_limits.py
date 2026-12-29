"""The memory limit where the system allows less than we ask, or refuses it; the interpreted server on streams that
cannot be opened again by their names."""
import json
import logging
import os
import resource
import socket
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from src.api import Session
from src.backend import client as backend
from src.backend.lean import run_program
from src.paths import REPO_ROOT
from src.refute import limits

GB = 2 ** 30
PROGRAM = "import PastaLean\ndef main : IO Unit := IO.println (PastaLean.pyLen [1, 2])\n"
PYTHON = "def f(n: int) -> int:\n    return n + 1\n"


def under_a_hard_limit():
    """In a process of its own: a hard limit cannot be raised again."""
    resource.setrlimit(resource.RLIMIT_AS, (48 * GB, 48 * GB))
    run = run_program(PROGRAM, timeout=120)
    assert run.ok and run.stdout == "2\n" and run.memory_cap == 48 * GB, run


def refused():
    """The system refuses every limit, as macOS does."""
    said = []
    logging.getLogger("src.refute.limits").addHandler(handler := logging.Handler())
    handler.emit = lambda record: said.append(record.getMessage())

    def no(*_):
        raise ValueError("current limit exceeds maximum limit")
    resource.setrlimit = no
    run = run_program(PROGRAM, timeout=120)
    assert run.ok and run.stdout == "2\n" and run.memory_cap is None, run
    with Session(mode="run", best_effort=False) as session:
        assert session.translate(PYTHON).ok
    assert run_program(PROGRAM, timeout=120).memory_cap is None
    assert len(said) == 1 and "refuses" in said[0], said


def on(stdout, read):
    """The answer of the interpreted server, on this output."""
    client = backend.LeanBackendClient(REPO_ROOT, backend="interpreted")
    client._ensure_backend()
    server = subprocess.Popen(client._command(), cwd=REPO_ROOT, stdin=subprocess.PIPE, stdout=stdout, text=True,
                              env=limits.lean_env(client._lake_env()))
    server.communicate(json.dumps({"task": "no such task"}) + "\n", timeout=300)
    return read()


def streams():
    with tempfile.NamedTemporaryFile("r+") as file:
        file.write("kept\n")
        file.flush()
        first, answer = on(file.fileno(), lambda: Path(file.name).read_text()).split("\n", 1)
        assert first == "kept" and "result" in json.loads(answer), answer
    ours, theirs = socket.socketpair()   # on Linux, no name opens it again
    with ours, theirs:
        ours.settimeout(10)
        assert "result" in json.loads(on(theirs.fileno(), lambda: ours.recv(65536))), "socket"


def main():
    before = resource.getrlimit(resource.RLIMIT_AS)
    assert limits.memory_cap() == (limits.cap_bytes() if before[0] == resource.RLIM_INFINITY else before[0])
    assert resource.getrlimit(resource.RLIMIT_AS) == before
    os.environ["PASTALEAN_MEM_GB"] = "0"
    assert limits.memory_cap() is None
    del os.environ["PASTALEAN_MEM_GB"]
    for name in ("under_a_hard_limit", "refused"):
        subprocess.run([sys.executable, __file__, name], check=True, timeout=600)
    streams()
    print("limits and streams passed")


if __name__ == "__main__":
    globals()[sys.argv[1] if len(sys.argv) > 1 else "main"]()
