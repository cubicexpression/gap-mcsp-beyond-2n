"""Winding count, a shared polynomial, and the exact global tour law."""

from collections import Counter
from itertools import combinations, product
from math import comb, exp, sqrt
import unittest


def arc_types(orientation):
    arcs = []
    for j, reverse in enumerate(orientation):
        c, a, b, d = range(4*j, 4*j + 4)
        first, second = (b, a) if reverse else (a, b)
        successor = (4*j + 4) % (4*len(orientation))
        arcs.extend([(c, a), (c, b), (first, second), (a, d), (b, d), (d, successor)])
    return arcs


def circulations(arcs):
    possible = []
    for word in range(1 << len(arcs)):
        divergence = Counter()
        for i, (u, v) in enumerate(arcs):
            if word >> i & 1:
                divergence[u] -= 1
                divergence[v] += 1
        if not any(divergence.values()):
            possible.append(word)
    return possible


def isolation_degree(words, n, limit):
    # GF(2) span of monomial evaluations on a fiber with the origin first.
    basis = {}
    for degree in range(limit+1):
        for indices in combinations(range(n), degree):
            mask = sum(1 << i for i in indices)
            value = sum(1 << j for j, word in enumerate(words) if word & mask == mask)
            while value and value.bit_length() in basis:
                value ^= basis[value.bit_length()]
            if value:
                basis[value.bit_length()] = value
        if 1 in basis:
            return degree
    raise AssertionError('Point indicator not found')


class WindingCertificateTests(unittest.TestCase):
    def test_fixed_cut_on_every_circulation_and_subfamily(self):
        for orientation in product((False, True), repeat=2):
            arcs = arc_types(orientation)
            order = []
            for j, reverse in enumerate(orientation):
                order.extend([4*j, 4*j+1+reverse, 4*j+2-reverse, 4*j+3])
            traversed = []
            for u, v in arcs:
                start = order.index(u)
                width = (order.index(v)-start) % len(order)
                self.assertIn(width, (1, 2))
                traversed.append([(start + i) % len(order) for i in range(width)])
            for bits in product(range(2), repeat=len(arcs)):
                divergence = Counter()
                cuts = Counter()
                for i, active in enumerate(bits):
                    if active:
                        u, v = arcs[i]
                        divergence[u] -= 1
                        divergence[v] += 1
                        cuts.update(traversed[i])
                if any(divergence.values()):
                    continue
                self.assertEqual(len({cuts[i] for i in range(8)}), 1)
                self.assertLessEqual(cuts[0] * 8, 2 * sum(bits))
                bound = sum(bits) // 6
                self.assertLessEqual(cuts[0], bound)
                polynomial = sum(comb(cuts[0], j) for j in range(bound+1)) % 2
                self.assertEqual(polynomial, int(not any(bits)))

    def test_exact_degree_on_union_of_supports_at_every_small_budget(self):
        for reverse in (False, True):
            arcs = 2 * arc_types([reverse])
            fiber = circulations(arcs)
            for budget in range(9):
                words = [word for word in fiber if word.bit_count() <= budget]
                self.assertEqual(isolation_degree(words, len(arcs), 2), budget // 3)

    def test_all_orientations_planar_packing_matches_interpolation(self):
        graph = arc_types([False])
        for directions in product(range(2), repeat=len(graph)):
            arcs = [(v, u) if reverse else (u, v) for (u, v), reverse in zip(graph, directions)]
            fiber = circulations(arcs)
            packing = {0: 0}
            for cycle in fiber[1:]:
                for support, count in list(packing.items()):
                    if not support & cycle:
                        union = support | cycle
                        packing[union] = max(packing.get(union, 0), count+1)
            self.assertEqual(isolation_degree(fiber, len(arcs), len(arcs)), max(packing.values()))

    def test_nonplanar_overlapping_returns_have_order_three_on_eleven_arcs(self):
        private = [(2*i, 2*i+1) for i in range(3)]
        cross = [(2*i+1, 2*j) for i in range(3) for j in range(3) if i != j]
        base = circulations(private + cross)
        self.assertEqual(len(base), 6)
        self.assertTrue(all(a & b & 7 for a, b in combinations(base[1:], 2)))
        for i in range(9):
            self.assertEqual(sum((word >> i) & 1 for word in base) % 2, 0)
        self.assertEqual(isolation_degree(base, 9, 2), 2)
        full = circulations(private + cross + [(6, 7), (7, 6)])
        self.assertEqual(set(full), set(base) | {word | (3 << 9) for word in base})
        self.assertEqual(isolation_degree(full, 11, 3), 3)
        for degree in range(3):
            for indices in combinations(range(11), degree):
                mask = sum(1 << i for i in indices)
                self.assertEqual(sum(word & mask == mask for word in full) % 2, 0)
        self.assertFalse(any(not (a & b or b & c or c & a)
                             for a, b, c in combinations(full[1:], 3)))

    def test_subdivided_chains_allow_cross_copy_routing(self):
        # Two copies of the opposite-arc component after subdividing both
        # directions. In an actual return its segment copies can be mixed.
        types = [(0, 2), (2, 1), (1, 3), (3, 0)]
        mixed = False
        for word in circulations(2 * types):
            used = [(word >> i & 1) + (word >> (4+i) & 1) for i in range(4)]
            self.assertEqual(len(set(used)), 1)
            first_count = used[0] + used[2]
            self.assertEqual(word.bit_count(), 2*first_count)
            if word:
                self.assertGreaterEqual(word.bit_count(), 4)
            mixed |= bool((word ^ (word >> 1)) & 0b01010101)
        self.assertTrue(mixed)

    def test_integer_fiber_and_its_uniform_marginals(self):
        m = 4
        mass = sum(comb(m, k)**4 for k in range(m+1))
        incidence = Counter()
        for k in range(m+1):
            choices = list(combinations(range(m), k))
            for groups in product(choices, repeat=4):
                incidence[tuple(int(bit in groups[group]) for group, bit in [(0, 0), (0, 1), (2, 3)])] += 1
        self.assertEqual(sum(incidence.values()), mass)
        self.assertEqual(sum(c for assignment, c in incidence.items() if assignment[0]) * 2, mass)
        for pattern in product(range(2), repeat=3):
            expected = 0
            for k in range(m+1):
                a, b = k - sum(pattern[:2]), k-pattern[2]
                if 0 <= a <= m-2 and 0 <= b <= m-1:
                    expected += comb(m-2, a) * comb(m-1, b) * comb(m, k)**2
            self.assertEqual(incidence[pattern], expected)
        for m in (6, 20, 60):
            base = comb(m, m//2)
            for v in range(m//2 + 1):
                self.assertLessEqual(comb(m, m//2+v)/base, exp(-v*v/m) + 1e-14)
            tail = sum(comb(m, k)**8 for k in range(m+1) if abs(k - m/2) > sqrt(m))
            self.assertLessEqual(tail / base**8, (m+1)*exp(-8))


if __name__ == '__main__':
    unittest.main()
