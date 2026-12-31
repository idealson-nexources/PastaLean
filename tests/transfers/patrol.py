# A step that is an argument: `range` raises when it is 0, before anything is done in the loop.
def patrol(doors: list[int], start: int, stop: int, step: int) -> int:
    doors.append(start)
    seen = 0
    for d in range(start, stop, step):
        seen = seen * 10 + d
        doors.append(d)
    return seen
