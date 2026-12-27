import json

def ring(x: int) -> int:
    left = []
    right = []
    left.append(left)
    left.append(right)
    right.append(left)
    left[1][0].append(x)
    return len(right[0])

print(json.dumps(ring(-3)))
