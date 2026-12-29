"""At its time limit a program is stopped with everything that was started for it."""
import subprocess
import time

from pastalean.backend.lean import run_program

LOOP = """def main : IO Unit := do
  IO.println "started"
  (← IO.getStdout).flush
  while true do IO.sleep 1
"""


def running(mark):
    return subprocess.run(["pgrep", "-f", mark], capture_output=True, text=True).stdout.split()


def main():
    import pastalean.backend.lean as lean
    seen, real = [], lean._materialise
    lean._materialise = lambda *a: seen.append(real(*a)) or seen[-1]
    result = run_program(LOOP, timeout=15)
    assert result.timed_out and not result.ok, result
    time.sleep(1)
    assert len(seen) == 1 and not running(str(seen[0])), seen
    assert run_program('def main : IO Unit := do IO.println (← (← IO.getStdin).getLine)', stdin="ok\n").stdout.strip() == "ok"
    print("time limit passed: no process is left")


if __name__ == "__main__":
    main()
