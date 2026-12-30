def board(deck: list[int], weight: int) -> None:
    deck.append(weight)


def leave(deck: list[int]) -> int:
    return deck.pop() - deck[0]


def heaviest(deck: list[int]) -> int:
    best = 0
    for weight in deck:
        if weight > best:
            best = weight
    return best
