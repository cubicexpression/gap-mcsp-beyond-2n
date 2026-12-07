"""Point-isolation degree, redundant affine ports, and the true suffix output."""

from fractions import Fraction
from itertools import combinations, product
from math import comb
import unittest

from test_third_margin_winding_certificate import isolation_degree
from test_private_tree_history_certificates import anf_degree
from test_fixed_unrestricted_surplus import trace


def degree_at(words, anchor, width):
    others = [x ^ anchor for x in words if x != anchor]
    return isolation_degree([0] + others, width, width)


def anchored_weight(words, anchor, width, degree):
    columns = [sum(int(x & mask == mask) << i for i, x in enumerate(words))
               for mask in range(1 << width) if mask.bit_count() < degree]
    for support in range(1 << len(words)):
        if (support >> words.index(anchor)) & 1 and all(
                (support & col).bit_count() % 2 == 0 for col in columns):
            return [x for i, x in enumerate(words) if (support >> i) & 1]
    raise AssertionError('No anchored dual weight')


class IsolationSuffixCertificate(unittest.TestCase):
    def test_every_three_bit_fiber_and_a_six_bit_cap(self):
        for support in range(1, 256):
            words = [x for x in range(8) if support >> x & 1]
            degrees = [degree_at(words, x, 3) for x in words]
            for d in range(4):
                self.assertLessEqual(sum(j <= d for j in degrees), sum(comb(3, k) for k in range(d+1)))
            for q in (Fraction(1, 4), Fraction(3, 8), Fraction(1, 2)):
                self.assertLessEqual(sum(q**d for d in degrees), (1 + q)**3)
            for x, d in zip(words, degrees):
                weight = anchored_weight(words, x, 3, d)
                self.assertIn(x, weight)
                self.assertGreaterEqual(len(weight), 2**d)

        cap = [0, 1, 2, 4, 8, 15, 16, 32, 51]
        self.assertEqual(len({x ^ y for x, y in combinations(cap, 2)}), comb(9, 2))
        self.assertEqual([degree_at(cap, x, 6) for x in cap], [2] * 9)

    def test_consistent_dual_product_preserves_the_physical_root(self):
        # Each of a,b,c is a triple of independent primary coordinates.
        def parity(a):
            return a.bit_count() % 2
        def crossing(p, b):
            return (p & (b & 1)) ^ (p & ((b >> 1) & 1)) ^ ((b >> 2) & 1)
        def label(a, b, c):
            return (a ^ (b >> 1) ^ (c >> 2)) & 1
        def suffix(p, k, r, c):
            choose = p & (r ^ ((c >> 1) & 1))
            return k ^ (c & 1) if choose else 1 ^ ((c >> 2) & 1) ^ r
        def actual(a, b, c):
            p = parity(a)
            return suffix(p, crossing(p, b), label(a, b, c), c)

        anchor = (1, 0, 1)
        a, b, c = anchor
        p, r = parity(a), label(a, b, c)
        k = crossing(p, b)
        self.assertEqual(actual(*anchor), 1)
        fibers = [[i for i in range(8) if parity(i) == p],
                  [i for i in range(8) if crossing(p, i) == k],
                  [i for i in range(8) if suffix(p, k, r, i)]]
        degrees = [degree_at(f, x, 3) for f, x in zip(fibers, anchor)]
        weights = [anchored_weight(f, x, 3, d) for f, x, d in zip(fibers, anchor, degrees)]
        self.assertEqual(degrees, [2, 2, 1])
        consistent = [z for z in product(*fibers) if label(*z) == r]
        self.assertEqual(len(consistent), 32)
        self.assertTrue(all(actual(*z) for z in consistent))
        self.assertEqual(sum(not actual(*z) for z in product(*fibers)), 16)
        glued = [z for z in product(*weights) if label(*z) == r]
        self.assertIn(anchor, glued)
        order = sum(degrees) - 1
        self.assertGreaterEqual(len(glued), 2**order)
        self.assertTrue(all(actual(*z) for z in glued))
        raw = [a | (b << 3) | (c << 6) for a, b, c in glued]
        for mask in range(512):
            if mask.bit_count() < order:
                self.assertEqual(sum(w & mask == mask for w in raw) % 2, 0)

    def test_linear_size_deep_equality_protects_all_affine_centers(self):
        for n in (3, 4):
            width = 1 << n
            gates = []
            def add(op, left, right):
                gates.append((op, left, right))
                return width + len(gates) - 1
            directions = [[] for _ in range(n)]
            for row in range(1, width):
                direction = row.bit_length() - 1
                parent = row ^ (1 << direction)
                directions[direction].append(add(6, row, parent))
            checks = [add(9, siblings[0], g) for siblings in directions for g in siblings[1:]]
            output = checks[0]
            for check in checks[1:]:
                output = add(8, output, check)
            self.assertEqual(len(gates), 3*width - 2*n - 4)
            def accepts(table):
                wires = [(table >> i) & 1 for i in range(width)]
                for op, i, j in gates:
                    wires.append((op >> (2*wires[i] + wires[j])) & 1)
                return wires[output]
            affine = {sum((offset ^ ((mask & i).bit_count() % 2)) << i for i in range(width))
                      for mask in range(width) for offset in (0, 1)}
            self.assertEqual({w for w in range(1 << width) if accepts(w)}, affine)
            cheap_and = sum(int(i & 3 == 3) << i for i in range(width))
            self.assertEqual(accepts(cheap_and), 0)

    def test_raw_pullback_of_pieces_with_overlapping_affine_bases(self):
        def labels(raw):
            x, y, z, u, v, w = [(raw >> i) & 1 for i in range(6)]
            # First and second local spans both contain x and z. The third
            # span also contains z. These nine labels jointly have rank six.
            return ((x ^ y) | (y << 1) | (z << 2), x | ((z ^ u) << 1) | (u << 2),
                    v | ((z ^ v) << 1) | ((v ^ w) << 2))
        def crossing(p, b):
            return (p & (b & 1)) ^ (p & ((b >> 1) & 1)) ^ ((b >> 2) & 1)
        def suffix(p, k, c):
            choose = p & (1 ^ ((c >> 1) & 1))
            return k ^ (c & 1) if choose else (c >> 2) & 1
        def actual(raw):
            a, b, c = labels(raw)
            p = a.bit_count() % 2
            return suffix(p, crossing(p, b), c)
        anchor = 1
        a, b, c = labels(anchor)
        p = a.bit_count() % 2
        k = crossing(p, b)
        fibers = [[i for i in range(8) if i.bit_count() % 2 == p],
                  [i for i in range(8) if crossing(p, i) == k],
                  [i for i in range(8) if suffix(p, k, i)]]
        degrees = [degree_at(s, x, 3) for s, x in zip(fibers, (a, b, c))]
        weights = [anchored_weight(s, x, 3, d) for s, x, d in zip(fibers, (a, b, c), degrees)]
        self.assertEqual(len({labels(raw) for raw in range(64)}), 64)
        self.assertEqual(degrees, [2, 2, 1])
        for weight, d in zip(weights, degrees):
            self.assertLessEqual(anf_degree([int(i in weight) for i in range(8)]), 3-d)
        # Multiplying the three indicators after substitution into *raw* bits
        # automatically respects all affine dependencies between the local bases.
        pullback = [int(all(i in s for i, s in zip(labels(raw), weights))) for raw in range(64)]
        self.assertEqual(pullback[anchor], 1)
        self.assertTrue(all(actual(raw) for raw in range(64) if pullback[raw]))
        self.assertEqual((anf_degree(pullback), sum(pullback)), (3, 8))
        self.assertLessEqual(anf_degree(pullback), 9 - sum(degrees))

    def test_extract_affine_front_and_tree_pieces_from_gate_list(self):
        n = 6
        gates = [(6, 0, 1), (8, 2, 3), (8, 6, 4), (14, 6, 5), (6, 7, 8),
                 (8, 7, 9), (14, 10, 11), (8, 0, 12), (6, 13, 1)]
        root = n + len(gates) - 1
        live = {root}
        for v in range(root, n-1, -1):
            if v in live:
                live.update(gates[v-n][1:])
        front = {v for v in live if v >= n and gates[v-n][0] in (6, 9)
                 and max(gates[v-n][1:]) < n}
        suffix = {v for v in live if v >= n} - front
        labels = {u for v in suffix for u in gates[v-n][1:]} - suffix
        # Retain the first outgoing slot as the tree parent. Close each piece
        # at two owned labels or at the output; other physical slots remain.
        pending, pieces = {}, []
        for v in sorted(labels | suffix):
            body = {v}
            if v in suffix:
                for u in gates[v-n][1:]:
                    body.update(pending.pop(u, ()))
            if len(body & labels) >= 2 or v == root:
                pieces.append(body)
            else:
                pending[v] = body
        self.assertFalse(pending)
        owner = {v: i for i, piece in enumerate(pieces) for v in piece}
        self.assertEqual(set(owner), labels | suffix)
        self.assertEqual(sum(map(len, pieces)), len(owner))
        slots = [(u, v) for v in suffix for u in gates[v-n][1:] if owner[u] != owner[v]]
        self.assertLessEqual(len(slots), len(suffix) - len(labels) + 1 + len(labels)//2)
        self.assertEqual((len(labels), len(suffix), len(pieces), len(slots)), (7, 8, 4, 5))
        self.assertEqual(front, {6})
        self.assertNotEqual(owner[8], owner[9])  # Two uses of the same affine front wire.
        traces = [trace([(x >> i) & 1 for i in range(n)], gates) for x in range(1 << n)]
        def local(vs, anchor, local_labels, word):
            bits = anchor.copy()  # All incoming crossings retain the anchor's values.
            for j, v in enumerate(local_labels):
                bits[v] = (word >> j) & 1
            for v in sorted(vs & suffix):
                op, left, right = gates[v-n]
                bits[v] = (op >> (2*bits[left] + bits[right])) & 1
            exits = {u for u, _ in slots if u in vs} | ({root} & vs)
            return all(bits[u] == anchor[u] for u in exits)

        largest = 0
        for x0, anchor in enumerate(traces):
            allowed = set(range(1 << n))
            dual_raw = set(allowed)
            for vs in pieces:
                local_labels = sorted(vs & labels)
                def pack(bits):
                    return sum(bits[u] << i for i, u in enumerate(local_labels))
                dim = len(local_labels)
                fiber = [w for w in range(1 << dim) if local(vs, anchor, local_labels, w)]
                degree = degree_at(fiber, pack(anchor), dim)
                dual = anchored_weight(fiber, pack(anchor), dim, degree)
                allowed = {x for x in allowed if pack(traces[x]) in fiber}
                dual_raw = {x for x in dual_raw if pack(traces[x]) in dual}
            expected = {x for x, bits in enumerate(traces) if bits[root] == anchor[root]
                        and all(bits[u] == anchor[u] for u, _ in slots)}
            self.assertEqual(allowed, expected)
            self.assertIn(x0, dual_raw)
            self.assertTrue(dual_raw <= expected)
            if anchor[root]:
                largest = max(largest, len(dual_raw))
        self.assertGreater(largest, 1)


if __name__ == '__main__':
    unittest.main()
