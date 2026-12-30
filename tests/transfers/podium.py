def ordered(scores: list[int]) -> bool:
    return scores.pop() > scores.pop() > scores.pop() >= 0
