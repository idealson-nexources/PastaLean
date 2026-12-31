# A list of truth values that grows, and one that a loop goes over.
def attendance(present: list[bool], ages: list[int], limit: int) -> int:
    for a in ages:
        present.append(a > limit)
    count = 0
    for p in present:
        if p:
            count += 1
    return count
