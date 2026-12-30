from shelf import draw as fetch, tidy


def meal(jars: list[int], notes: list[int]) -> int:
    first = fetch(jars, 0)
    notes.append(first)
    second = fetch(jars, -1)
    return first * second + len(notes)


def close(jars: list[int], worst: int) -> bool:
    tidy(jars, worst)
    return jars[-1] == -worst and fetch(jars, 0) != worst
