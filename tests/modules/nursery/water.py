def dry(pots: list[int]) -> int:
    for i in range(len(pots)):
        if pots[i] < 2:
            return i
    return -1


def share(left: int) -> int:
    return 1 + left % 2


def pour(pots, spot, much):
    pots[spot] += much
    return much
