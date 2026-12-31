from desk import arrive, treat

SAME = [6, 3]
for f, args in (arrive, ([1], 7, 3)), (arrive, ([1, 2, 3], 7, 3)), (treat, ([4, 5], [], 90)), (treat, ([], [1], 90)), (treat, (SAME, SAME, 11)):
    try:
        print(f.__name__, f(*args), *args)
    except IndexError as e:
        print(f.__name__, type(e).__name__, *args)
