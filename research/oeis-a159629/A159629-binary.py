"""Check both exact finite recurrences in A159629-binary.tex using integers."""


def bit(t, depth):
    for _ in range(depth):
        if t % 4:
            return int(t % 8 == 7)
        t //= 4
    return None


def check(depth, upper, lo, hi, shift):
    size = 2 * 4**depth
    nrows = size // 2

    def mismatch(t, d):
        a, b = bit(t, depth), bit(t + d, depth)
        if a is None or b is None:
            return not upper
        return a != b

    def distance(r, d):
        for gap in range(8):
            t = r + gap
            if d % 4 == 0:
                stop = t % 4 == 3 or (
                    t % 4 == 0 and mismatch(t // 4, d // 4)
                )
            else:
                stop = mismatch(t, d)
            if stop:
                return gap
        raise ArithmeticError((r, d))

    jump = [
        [
            [distance(r, 8 * i + 2 * k) for r in range(4 * size)]
            for k in range(1, 4)
        ]
        for i in range(nrows)
    ]
    old_min = -1
    array = [[8 if upper else 0] * size for _ in range(nrows)]
    for u in range(hi + 1):
        if u == lo:
            first, prev = array, old_min
        if u == hi:
            if not upper and old_min != prev + shift:
                raise ArithmeticError((old_min, prev))
            for i in range(nrows):
                for j in range(size):
                    if array[i][j] != first[i][j] + shift:
                        raise ArithmeticError((i, j, array[i][j], first[i][j]))
            print(f"{'Upper' if upper else 'Lower'} array at {hi} equals "
                  f"array at {lo} plus {shift} in all {nrows * size} entries.")
            if not upper:
                print(f"Previous minima are {prev} and {old_min}.")
            return
        out = []
        for i in range(nrows):
            rows = [array[(4 * i + k) % nrows] for k in range(4)]
            row = []
            for j in range(size):
                r = 4 * j + rows[0][4 * j % size]
                for k in range(1, 4):
                    r += jump[i][k - 1][r % (4 * size)]
                    r += rows[k][r % size]
                h = (r + 3) // 4 - j
                row.append(h if upper else max(h, 1 + old_min))
            out.append(row)
        old_min = min(map(min, array))
        array = out


if __name__ == "__main__":
    check(2, True, 4, 108, 128)
    check(3, False, 7, 423, 512)
