"""Verify that each listed polygon has a unique minimum cover with five slopes."""

import json
from fractions import Fraction
from functools import cache
from itertools import combinations, count, pairwise, product
from pathlib import Path


def cross(a, b, p):
    """Signed double area of triangle abp. Zero means the points are collinear."""
    return (b[0] - a[0]) * (p[1] - a[1]) - (b[1] - a[1]) * (p[0] - a[0])


def lattice_points(vertices):
    """For counterclockwise vertices, the polygon lies to the left of each edge."""
    edges = list(pairwise(vertices + vertices[:1]))
    xs, ys = zip(*vertices)
    box = product(range(min(xs), max(xs) + 1), range(min(ys), max(ys) + 1))
    return frozenset(p for p in box if all(cross(a, b, p) >= 0 for a, b in edges))


def unique_minimum_cover(points):
    # Identify a line through two points by the full set of points on it.
    lines = {frozenset(p for p in points if cross(a, b, p) == 0)
             for a, b in combinations(points, 2)}
    lines = sorted(lines, key=len, reverse=True)

    @cache
    def covers(left, k):
        if not left:
            return {frozenset()}  # One way to cover nothing with no further lines.
        if k == 0:
            return set()
        if len(left) <= k:
            # One line per remaining point, with freely chosen slopes.
            raise ValueError("The minimum cover is not unique")

        # Some line of every cover hits at least ceil(len(left) / k) points.
        needed = (len(left) + k - 1) // k
        answers = set()
        for line in lines:
            if len(line) < needed:
                break
            if len(left & line) >= needed:
                for rest in covers(left - line, k - 1):
                    answers.add(rest | {line})  # Forget the order of the lines.
        return answers

    for k in count():
        answers = covers(points, k)
        if len(answers) > 1:
            raise ValueError("The minimum cover is not unique")
        if answers:
            return next(iter(answers))


def slope(line):
    (x, y), (u, v) = list(line)[:2]
    return None if x == u else Fraction(v - y, u - x)


def main():
    examples = json.loads(Path(__file__).with_name("counterexamples.json").read_text())
    if len(examples) != 12:
        raise ValueError("Expected twelve labeled polygons")
    print("Polygon     Lattice points   Minimum lines   Fewest slopes")
    for name, vertices in examples.items():
        points = lattice_points(vertices)
        cover = unique_minimum_cover(points)
        slopes = {slope(line) for line in cover}
        if len(slopes) != 5:
            raise ValueError(f"{name}: expected five slopes, found {len(slopes)}")
        print(f"{name:10} {len(points):15} {len(cover):15} {len(slopes):15}")


if __name__ == "__main__":
    main()
