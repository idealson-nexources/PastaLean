# A list of truth values, read and written.
def switch(lamps: list[bool], at: int) -> bool:
    lamps[at] = not lamps[at]
    return lamps[at]


def night(lamps: list[bool], turns: list[int]) -> int:
    lit = 0
    for i in range(len(turns)):
        if switch(lamps, turns[i]):
            lit += 1
    return lit
