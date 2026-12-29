"""A limit on the memory of every process that a test starts: an emitted program may append without end."""
import os
import pathlib
import signal
import threading

LIMIT = 4 << 30


def children(pid):
    """The processes started by `pid`, and theirs."""
    found = []
    for task in pathlib.Path(f"/proc/{pid}/task").glob("*/children"):
        for child in task.read_text().split():
            found += [int(child), *children(child)]
    return found


def own_memory(pid):
    """What is its own: the libraries of Lean are files that all processes share."""
    for line in pathlib.Path(f"/proc/{pid}/status").read_text().splitlines():
        if line.startswith("RssAnon:"):
            return int(line.split()[1]) * 1024
    return 0


def watch(limit=LIMIT, every=0.5):
    """From now on, a process started by this one that has more than `limit` bytes is killed. Linux only."""
    def look(stop=threading.Event()):
        while not stop.wait(every):
            try:
                for pid in children(os.getpid()):
                    if own_memory(pid) > limit:
                        print(f"killed: process {pid} had more than {limit >> 20} MB", flush=True)
                        os.kill(pid, signal.SIGKILL)
            except (OSError, ValueError):
                pass  # It ended while we looked.
    if pathlib.Path("/proc/self/status").exists():
        threading.Thread(target=look, daemon=True).start()
