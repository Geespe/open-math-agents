"""Compare binary endpoint fibers from even and odd seeds at one even offset."""
from collections import defaultdict


def word_data(width):
    words = []
    for word in range(1 << width):
        weighted = sum(i << (width - i) for i in range(1, width + 1)
                       if (word >> (width - i)) & 1)
        trailing = (word ^ (word + 1)).bit_length() - 1
        words.append((word, weighted, (2 << trailing) - 2))
    return words


def fiber_limits(offset, width, words):
    period = 2 << width
    assert offset >= period
    limits = {}
    for word, weighted, gap in words:
        residue = (-word * offset - weighted) % period
        limits[residue] = max(limits.get(residue, 0), offset + width - gap)
    return limits


def covers(offset, width, words):
    period = 2 << width
    limits = fiber_limits(offset, width, words)
    for even_residue, odd_limit in limits.items():
        odd_residue = even_residue ^ (period // 2)
        last_odd = odd_limit - 1 - (odd_limit - 1 - odd_residue) % period
        if last_odd >= limits.get(odd_residue, 0):
            return False
    return True


def verify():
    for width in range(1, 8):
        words = word_data(width)
        period = 2 << width
        for offset in range(period, 3 * period + 1, 2):
            ends = [set(), set()]
            for seed in range(offset):
                value = seed
                for i in range(1, width + 1):
                    value = 2 * value % (offset + i)
                ends[seed % 2].add(value)
            limits = fiber_limits(offset, width, words)
            for parity in range(2):
                expected = set()
                for even_residue, limit in limits.items():
                    residue = even_residue ^ (parity << width)
                    expected.update(range(residue, limit, period))
                assert expected == ends[parity], (width, offset, parity)
            assert covers(offset, width, words) == (ends[1] <= ends[0])


if __name__ == '__main__':
    verify()
    covered = set()
    for width in range(1, 12):
        period = 2 << width
        words = word_data(width)
        inherited = set(covered) | {c + period // 2 for c in covered}
        covered = {c for c in range(0, period, 2)
                   if covers(2 * period + c, width, words)}
        assert inherited <= covered
        new = sorted(covered - inherited)
        print(width, len(covered), 'of', period // 2, 'new classes', new[:30])
