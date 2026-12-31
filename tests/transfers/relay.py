# `range` with a start that is no constant, below and above the end.
def relay(times: list[int], first: int, last: int) -> int:
    best = times[first]
    for k in range(first + 1, last):
        gap = times[k] - times[k - 1]
        if gap > best:
            best = gap
        times[k] = gap
    else:
        times.append(best)
    return best
