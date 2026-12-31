# `enumerate` over a list that the loop makes longer.
def roll_call(names: list[int], late: list[int]) -> int:
    score = 0
    for place, name in enumerate(names):
        if name < 0:
            late.append(place)
            continue
        if place > 6:
            break
        score += place * name
    return score
