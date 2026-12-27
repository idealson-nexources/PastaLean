# A repeated edge and two equal-but-distinct leaves must behave differently.
def nested(rows: list[list[int]], x: int) -> int:
    rows[0].append(x)
    return len(rows[1])


def through_alias(rows: list[list[int]], i: int, x: int) -> int:
    a = rows[i]
    a.append(x)
    return len(rows[-1])


if __name__ == "__main__":
    a = [1, 2]
    rows = [a, a]
    print(nested(rows, 3))
    print(len(a))
    b = [1, 2]
    c = [1, 2]
    pair = [b, c]
    print(nested(pair, 3))
    print(len(b))
    print(len(c))
    print(through_alias(pair, -1, -7))
    print(c)
    rows[0].append(len(pair[1]))
    print(rows[1])
    print(nested([[1, 2], [1, 2]], 3))
