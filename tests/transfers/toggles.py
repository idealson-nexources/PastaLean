def play(presses: list[int], log: list[int]) -> int:
    lit = False
    loud = False
    turns = 0
    for i in range(len(presses)):
        if presses[i] == 0:
            lit = not lit
        elif lit:
            loud = presses[i] > 5
        else:
            continue
        if lit and not loud:
            log.append(i)
            turns += 1
    if loud:
        return -turns
    return turns
