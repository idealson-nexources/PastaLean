def clamp(value: int, low: int, high: int) -> int:
    if value < low:
        return low
    elif value > high:
        return high
    return value


def adjust(dial: list[int], history: list[int], step: int) -> bool:
    before = dial[0]
    dial[0] = clamp(dial[0] + step, 0, 100)
    history.append(dial[0])
    return dial[0] != before
