# A `while` where two places come towards each other, with a `break`.
def meeting(steps: list[int], want: int) -> int:
    low = 0
    high = len(steps) - 1
    while low < high:
        both = steps[low] + steps[high]
        if both == want:
            break
        if both < want:
            low += 1
        else:
            high -= 1
    steps.append(high - low)
    return low * 100 + high
