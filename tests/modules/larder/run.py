from cook import close, meal

SAME = [15, 16, 17]
for f, args in (meal, ([8, 9, 10], [])), (meal, ([8], [1])), (meal, (SAME, SAME)), (close, ([3, 4, 3], 3)), (close, ([5], 5)), (close, ([1, 2], 9)):
    try:
        print(f.__name__, f(*args), *args)
    except (IndexError, ValueError) as e:
        print(f.__name__, type(e).__name__, *args)
