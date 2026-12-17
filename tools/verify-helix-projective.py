#!/usr/bin/env python3
"""Regenerate Helix's projective finite-field obstruction record.

The default check rebuilds PG(2,p) orbit classes and the bilinear score gate.
With --full-sat it also bit-blasts every score-compatible lawful-reader case.
Requires z3-solver 5.4.1.0.
"""

from __future__ import annotations

import argparse
import itertools
import json
from collections import Counter
from pathlib import Path

import z3


EXPECTED = {
    3: {"points": 13, "orbits": 26, "pairs": 676, "compatible": 448,
        "score_excluded": 228, "rank3": 9, "rank4": 439},
    5: {"points": 31, "orbits": 28, "pairs": 784, "compatible": 536,
        "score_excluded": 248, "rank3": 11, "rank4": 525},
    7: {"points": 57, "orbits": 30, "pairs": 900, "compatible": 632,
        "score_excluded": 268, "rank3": 13, "rank4": 619},
}
PRIMITIVE = {3: 2, 5: 2, 7: 3}
ALL, C0, C1, C2, ZERO = range(5)
STATES = range(4)
SYMBOLS = range(8)
TARGET_ROWS = ((1, 1, 1), (1, 0, 0), (0, 1, 0), (0, 0, 1))


def rank(rows: list[list[int]], prime: int) -> int:
    body = [[value % prime for value in row] for row in rows if any(value % prime for value in row)]
    row = 0
    for column in range(len(body[0]) if body else 0):
        pivot = next((index for index in range(row, len(body)) if body[index][column]), None)
        if pivot is None:
            continue
        body[row], body[pivot] = body[pivot], body[row]
        inverse = pow(body[row][column], prime - 2, prime)
        body[row] = [inverse * value % prime for value in body[row]]
        for index in range(len(body)):
            if index != row and body[index][column]:
                factor = body[index][column]
                body[index] = [(left - factor * right) % prime
                               for left, right in zip(body[index], body[row])]
        row += 1
    return row


def consistent(matrix: list[list[int]], values: list[int], prime: int) -> bool:
    return rank(matrix, prime) == rank([row + [value] for row, value in zip(matrix, values)], prime)


def canonical(vector: tuple[int, ...], prime: int) -> tuple[int, ...] | None:
    vector = tuple(value % prime for value in vector)
    first = next((index for index, value in enumerate(vector) if value), None)
    if first is None:
        return None
    inverse = pow(vector[first], prime - 2, prime)
    return tuple(inverse * value % prime for value in vector)


def projective_orbits(prime: int):
    points = sorted({canonical(vector, prime) for vector in itertools.product(range(prime), repeat=3)
                     if any(vector)})
    point_id = {point: index for index, point in enumerate(points)}
    primitive = PRIMITIVE[prime]
    generators = (
        ((0, 1, 0), (0, 0, 1), (1, 0, 0)),
        ((0, 1, 0), (1, 0, 0), (0, 0, 1)),
        ((1, 1, 0), (0, 1, 0), (0, 0, 1)),
        ((primitive, 0, 0), (0, 1, 0), (0, 0, 1)),
    )

    def apply(matrix, vector):
        return canonical(tuple(sum(matrix[i][j] * vector[j] for j in range(3)) % prime
                               for i in range(3)), prime)

    permutations = [tuple(point_id[apply(matrix, point)] for point in points) for matrix in generators]
    count = len(points)
    total = count ** 4
    seen = bytearray(total)

    def encode(quadruple):
        return ((quadruple[0] * count + quadruple[1]) * count + quadruple[2]) * count + quadruple[3]

    def decode(value):
        fourth = value % count
        value //= count
        third = value % count
        value //= count
        second = value % count
        return value // count, second, third, fourth

    representatives = []
    sizes = []
    for code in range(total):
        if seen[code]:
            continue
        root = decode(code)
        seen[code] = 1
        queue = [root]
        cursor = 0
        while cursor < len(queue):
            state = queue[cursor]
            cursor += 1
            for permutation in permutations:
                successor = tuple(permutation[index] for index in state)
                successor_code = encode(successor)
                if not seen[successor_code]:
                    seen[successor_code] = 1
                    queue.append(successor)
        representatives.append(root)
        sizes.append(len(queue))
    assert sum(sizes) == total
    return points, representatives


def score_compatible(points, representatives, prime: int):
    compatible = []
    ranks = Counter()
    for left_id, left_indices in enumerate(representatives):
        left = [points[index] for index in left_indices]
        for right_id, right_indices in enumerate(representatives):
            right = [points[index] for index in right_indices]
            witness = None
            for scales in itertools.product(range(1, prime), repeat=4):
                tensors = [[scales[state] * left[state][i] * right[state][j] % prime
                            for i in range(3) for j in range(3)] for state in range(4)]
                if all(consistent(tensors, [TARGET_ROWS[state][colour] for state in range(4)], prime)
                       for colour in range(3)):
                    witness = scales
                    break
            if witness is not None:
                tensor_rank = rank([[left[state][i] * right[state][j] % prime
                                     for i in range(3) for j in range(3)] for state in range(4)], prime)
                compatible.append((left_id, right_id, tensor_rank, witness))
                ranks[tensor_rank] += 1
    return compatible, ranks


def step(state: int, symbol: int) -> int:
    if symbol % 2:
        return state
    if symbol < 2:
        return ZERO
    colour = (symbol - 2) // 2
    if state == ALL:
        return C0 + colour
    return state if state == C0 + colour else ZERO


def lawful_unsat(prime: int, left_states, right_states) -> bool:
    field = z3.FiniteFieldSort(prime)
    zero = z3.FiniteFieldVal(0, field)
    one = z3.FiniteFieldVal(1, field)
    value = lambda integer: z3.FiniteFieldVal(integer % prime, field)

    class Reader:
        def __init__(self, prefix: str, right: bool):
            self.right = right
            var = lambda name: z3.Const(f"{prefix}_{name}", field)
            self.base = [[var(f"N_{i}_{j}") for j in range(3)] for i in range(3)]
            self.u = [var(f"u_{i}") for i in range(3)]
            self.v = [var(f"v_{i}") for i in range(3)]
            self.a = [[var(f"a_{c}_{i}") for i in range(3)] for c in range(3)]
            self.b = [[var(f"b_{c}_{i}") for i in range(3)] for c in range(3)]
            self.h = [var(f"h_{c}") for c in range(3)]

        @staticmethod
        def outer(left, right):
            return [[left[i] * right[j] for j in range(3)] for i in range(3)]

        @staticmethod
        def add(left, right):
            return [[left[i][j] + right[i][j] for j in range(3)] for i in range(3)]

        def transition(self, symbol):
            if symbol == 0:
                return self.base
            if symbol == 1:
                return self.add(self.base, self.outer(self.u, self.v))
            colour = (symbol - 2) // 2
            false = self.add(self.base, self.outer(self.a[colour], self.b[colour]))
            if symbol % 2 == 0:
                return false
            if self.right and colour == 2:
                left = [self.u[i] + self.h[colour] * self.a[colour][i] for i in range(3)]
                return self.add(false, self.outer(left, self.v))
            right = [self.v[i] + self.h[colour] * self.b[colour][i] for i in range(3)]
            return self.add(false, self.outer(self.u, right))

        @staticmethod
        def matvec(matrix, vector):
            return [sum((matrix[i][j] * vector[j] for j in range(3)), zero) for i in range(3)]

    left = Reader("A", False)
    right = Reader("B", True)
    solver = z3.Then("ff-simplify", "ff2bv", "bit-blast", "sat").solver()
    solver.add(z3.Or(*[entry != zero for entry in left.u]), z3.Or(*[entry != zero for entry in left.v]))
    solver.add(z3.Or(*[entry != zero for entry in right.u]), z3.Or(*[entry != zero for entry in right.v]))
    scales = {(side, state, symbol): z3.Const(f"scale_{side}_{state}_{symbol}", field)
              for side in ("A", "B") for state in STATES for symbol in SYMBOLS
              if step(state, symbol) != ZERO}
    for state in STATES:
        for symbol in SYMBOLS:
            target = step(state, symbol)
            left_image = left.matvec(left.transition(symbol), [value(x) for x in left_states[state]])
            right_image = right.matvec(right.transition(symbol), [value(x) for x in right_states[state]])
            if target == ZERO:
                solver.add(z3.Or(z3.And(*[x == zero for x in left_image]),
                                 z3.And(*[x == zero for x in right_image])))
            else:
                left_scale = scales[("A", state, symbol)]
                right_scale = scales[("B", state, symbol)]
                solver.add(left_scale != zero, right_scale != zero, left_scale * right_scale == one)
                for i in range(3):
                    solver.add(left_image[i] == left_scale * value(left_states[target][i]))
                    solver.add(right_image[i] == right_scale * value(right_states[target][i]))
    return solver.check() == z3.unsat


def verify_prime(prime: int, full_sat: bool):
    points, representatives = projective_orbits(prime)
    compatible, ranks = score_compatible(points, representatives, prime)
    observed = {
        "points": len(points), "orbits": len(representatives),
        "pairs": len(representatives) ** 2, "compatible": len(compatible),
        "score_excluded": len(representatives) ** 2 - len(compatible),
        "rank3": ranks[3], "rank4": ranks[4],
    }
    assert observed == EXPECTED[prime], (prime, observed, EXPECTED[prime])
    if full_sat:
        for index, (left_id, right_id, _, tensor_scales) in enumerate(compatible, 1):
            left_states = [tuple(tensor_scales[state] * value % prime
                                 for value in points[point])
                           for state, point in enumerate(representatives[left_id])]
            right_states = [points[point] for point in representatives[right_id]]
            assert lawful_unsat(prime, left_states, right_states), (prime, left_id, right_id)
            if index % 64 == 0:
                print(f"GF({prime}) lawful cases {index}/{len(compatible)}")
    print(f"GF({prime}) green {observed}")


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--full-sat", action="store_true")
    parser.add_argument("--primes", nargs="+", type=int, choices=tuple(EXPECTED), default=tuple(EXPECTED))
    args = parser.parse_args()
    assert z3.get_version_string() == "5.4.1", z3.get_version_string()
    for prime in args.primes:
        verify_prime(prime, args.full_sat)
    print("helix_projective_obstructions=green")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
