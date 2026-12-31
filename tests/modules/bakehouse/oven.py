from flour import weigh


def batch(trays: list[int], loaves: int) -> int:
    trays.append(weigh(loaves))
    return loaves


def clean(trays: list[int]) -> None:
    trays.pop()
