# A `while` that counts down by steps that are not equal.
def thaw(ice: int, log: list[int]) -> int:
    days = 0
    while ice > 0:
        if ice % 2 == 0:
            ice -= 3
        else:
            ice -= 1
        log.append(ice)
        days += 1
    return days
