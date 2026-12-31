from pier import unload

SAME = [2, 5]
for ship, book, most in ([3, 8], [], 9), ([3, 8], [], 7), ([], [1], 7), (SAME, SAME, 5):
    try:
        print(unload(ship, book, most), ship, book)
    except IndexError as e:
        print(type(e).__name__, ship, book)
