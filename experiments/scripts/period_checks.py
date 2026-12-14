import argparse
import json
from functools import cache
from itertools import permutations, product
from random import Random


def cube(dimension, radius):
    return tuple(product(range(-radius, radius + 1), repeat=dimension))


def dot(row, point):
    return sum(coefficient * coordinate for coefficient, coordinate in zip(row, point))


def diameter(values):
    values = tuple(values)
    return max(values) - min(values)


def widths(points, rows, lists, score):
    @cache
    def search(prefix, fibre):
        options = [diameter(score(point) for point in fibre)] if prefix in lists else []
        choices = {path[len(prefix)] for path in lists
                   if len(path) > len(prefix) and path[:len(prefix)] == prefix}
        for query in choices:
            parts = {}
            for point in fibre:
                parts.setdefault(dot(rows[query], point), []).append(point)
            options.append(max(search(prefix + (query,), tuple(part)) for part in parts.values()))
        return min(options)

    fixed = []
    for path in lists:
        groups = {}
        for point in points:
            answer = tuple(dot(rows[query], point) for query in path)
            groups.setdefault(answer, []).append(score(point))
        fixed.append(max(map(diameter, groups.values())))
    return min(fixed), search((), points)


def maximal_lists(lists):
    return tuple(sorted({path for path in lists if not any(
        len(other) > len(path) and other[:len(path)] == path for other in lists
    )}))


def pair_table_width(points, rows, lists, score):
    paths = maximal_lists(lists)
    pairs = [(left, right, score(right) - score(left)) for left in points for right in points]
    limits = []
    for path in paths:
        records = {}
        for left, right, gap in pairs:
            values = tuple(dot(rows[query], left) for query in path)
            if values == tuple(dot(rows[query], right) for query in path):
                records[values] = max(gap, records.get(values, 0))
        limits.append(records)

    def feasible(index, chosen, threshold):
        if index == len(paths):
            return True
        path = paths[index]
        for values, gap in limits[index].items():
            if gap < threshold:
                continue
            additions = {path[:edge + 1]: value for edge, value in enumerate(values)}
            if all(chosen.get(prefix, value) == value for prefix, value in additions.items()):
                if feasible(index + 1, chosen | additions, threshold):
                    return True
        return False

    static = min(max(record.values()) for record in limits)
    adaptive = next(threshold for threshold in range(static, -1, -1) if feasible(0, {}, threshold))
    return static, adaptive


def milp_width(radius, rows, lists, target, adaptive):
    import numpy as np
    from scipy.optimize import Bounds, LinearConstraint, milp

    paths = maximal_lists(lists)
    dimension = len(target)
    size = 2 * dimension * len(paths) + 1
    equations, upper, lower = [], [], []

    def add(entries, lo, hi):
        row = [0] * size
        for start, coefficients in entries:
            for index, coefficient in enumerate(coefficients, start):
                row[index] += coefficient
        equations.append(row)
        lower.append(lo)
        upper.append(hi)

    representatives = {}
    for index, path in enumerate(paths):
        start = 2 * dimension * index
        add([(start, target), (start + dimension, tuple(-value for value in target)),
             (size - 1, (1,))], -np.inf, 0)
        for depth, query in enumerate(path, 1):
            row = rows[query]
            opposite = tuple(-value for value in row)
            add([(start, row), (start + dimension, opposite)], 0, 0)
            prefix = path[:depth]
            first = representatives.setdefault(prefix, start)
            if adaptive and first != start:
                add([(first, row), (start, opposite)], 0, 0)

    cap = 2 * radius * sum(map(abs, target))
    bounds = Bounds([-radius] * (size - 1) + [0], [radius] * (size - 1) + [cap])
    model = milp([0] * (size - 1) + [-1], integrality=np.ones(size),
                 bounds=bounds, constraints=LinearConstraint(equations, lower, upper),
                 options={"mip_rel_gap": 0.0})
    assert model.success and model.x is not None, model.message
    witness = tuple(round(value) for value in model.x)
    assert all(abs(value - integer) <= 1e-6 for value, integer in zip(model.x, witness))
    assert all(-radius <= value <= radius for value in witness[:-1])
    assert 0 <= witness[-1] <= cap
    assert all(lo <= dot(row, witness) <= hi for row, lo, hi in zip(equations, lower, upper))
    return witness[-1]


def residue_models(period, radius):
    values = range(-radius, radius + 1)
    asymmetric = tuple((level, left, right) for level in range(radius + 1)
                       for left, right in product(values, repeat=2)
                       if abs(left) <= period * level
                       and (period - 1) * abs(right) <= period * (radius - level))
    rows = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    asymmetric_widths = widths(asymmetric, rows, ((0, 1), (0, 2)),
                               lambda point: point[1] + point[2])

    def relu_score(point):
        level, high, left, right = point
        return (min((period - 1) * max(left, 0), period * (period - 1) * max(level, 0))
                + min((period - 1) * max(right, 0), period * max(high - level, 0)))

    coordinate_rows = tuple(tuple(int(row == col) for col in range(4)) for row in range(4))
    relu_widths = widths(cube(4, radius), coordinate_rows, ((0, 1, 2), (0, 1, 3)), relu_score)
    return asymmetric_widths, relu_widths


def least_block(block):
    return next(shift for shift in range(1, len(block) + 1)
                if all(value == block[(index + shift) % len(block)]
                       for index, value in enumerate(block)))


def make_report():
    cases = []
    choices = tuple(permutations(range(3), 2))
    for index in range(1, 5):
        scale = 2 * index
        rows = ((1, 1, 0), (1, 0, 1), (scale - 1, 2 * scale, scale + 1))
        data = [widths(cube(3, radius), rows, choices, lambda point: point[0])
                for radius in range(scale + 2)]
        for radius, (static, adaptive) in enumerate(data):
            assert static == scale * (2 * radius // scale)
            assert (adaptive == 2 * radius) == (radius % scale == 0)
            if radius % scale == index:
                assert adaptive == 2 * scale * (radius // scale)
        blocks = [[2 * radius - data[radius][mode] for radius in range(scale)] for mode in range(2)]
        assert [least_block(block) for block in blocks] == [index, scale]
        cases.append({"k": index, "widths_from_radius_zero": data})

    equal_rows = ((1, 2, 3), (1, 0, 1), (1, 2, 0))
    equal = [widths(cube(3, radius), equal_rows, choices, lambda point: point[0])
             for radius in range(7)]
    assert equal == [(0, 0), (2, 1)] + [(2 * radius, 2 * radius) for radius in range(2, 7)]

    ratios = []
    for period in range(2, 6):
        for radius in range(2 * period):
            first, second = residue_models(period, radius)
            remainder = radius % period
            assert first == (2 * radius, 2 * radius - 2 * (remainder != 0))
            slope = (period - 1) * radius
            assert second == (slope, slope - min((period - 1) * remainder, period - remainder))
            ratios.append({"t": period, "radius": radius, "asymmetric": first, "relu": second})

    random = Random(20261214)
    cross_checks = 0
    finite_inequalities = 0
    for dimension in range(4):
        for _trial in range(8):
            rows = tuple(tuple(random.randint(-1, 1) for _coord in range(dimension)) for _row in range(3))
            target = tuple(random.randint(-1, 1) for _coord in range(dimension))
            lists = ((), (0,), (0, 0), (0, 1), (1, 2), (2,))
            score = lambda point: dot(target, point)
            sample = [widths(cube(dimension, radius), rows, lists, score) for radius in range(4)]
            assert sample[2][0] >= 2 * sample[1][0]
            assert sample[3][1] >= sample[1][1] + 2 * sample[1][0]
            finite_inequalities += 2
            points = cube(dimension, 1)
            expected = widths(points, rows, maximal_lists(lists), score)
            assert expected == sample[1]
            assert expected == pair_table_width(points, rows, lists, score)
            assert expected == tuple(milp_width(1, rows, lists, target, mode) for mode in (False, True))
            if dimension < 3:
                assert expected[0] == expected[1]
            cross_checks += 1
    line = tuple((x, x) for x in range(-2, 3))
    assert widths(line, ((1, -1),), ((), (0,), (0, 0)), lambda point: point[0]) == (4, 4)
    empty = widths(cube(0, 0), ((),), ((),), lambda point: 0)
    assert empty == (0, 0)
    return {"sharpness": cases, "equal_period_widths_from_radius_zero": equal,
            "arbitrary_period_ratios": ratios, "dp_pair_milp_cross_checks": cross_checks,
            "finite_inequalities": finite_inequalities, "seed": 20261214}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.parse_args()
    print(json.dumps(make_report(), indent=2))
