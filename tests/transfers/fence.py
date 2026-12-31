# `range` with a step: every third post, and back by two.
def paint(posts: list[int], colour: int) -> int:
    done = 0
    for i in range(0, len(posts), 3):
        posts[i] = colour
        done += 1
    for i in range(len(posts) - 1, -1, -2):
        posts[i] += 1
        done += posts[i]
    return done
