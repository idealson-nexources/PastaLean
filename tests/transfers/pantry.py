def top_up(jars: list[list[int]], spoon: int) -> int:
    added = 0
    for jar in jars:
        empty = len(jar) == 0
        if empty:
            continue
        jar[-1] += spoon
        jar.append(added)
        added += spoon
    return added
