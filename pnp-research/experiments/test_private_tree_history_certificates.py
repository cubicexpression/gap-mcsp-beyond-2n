"""Finite checks for trace-polynomial lifting and conditional concentration."""

from fractions import Fraction
from itertools import product
import unittest


def anf_degree(values):
    coeff = list(values)
    n = (len(coeff) - 1).bit_length()
    for i in range(n):
        for mask in range(1 << n):
            if mask >> i & 1:
                coeff[mask] ^= coeff[mask ^ (1 << i)]
    return max((j.bit_count() for j, c in enumerate(coeff) if c), default=0)


def walsh(values):
    return [sum(v * (-1)**((x & k).bit_count()) for x, v in enumerate(values)) / len(values)
            for k in range(len(values))]


class PrivateTreeHistoryCertificateTests(unittest.TestCase):
    def test_trace_substitution_with_nonlinear_side_and_a_skipped_piece(self):
        # The side wire a*b*c is retained. The first piece has a nonsingleton
        # exit y=1, and the second has singleton exit z=1 on its two fresh raws.
        # At its singleton, its left arm is (left XOR side) and its right arm
        # is (right AND enable). The anchor's original first-piece bits are 1,0.
        lifted_by_side = [[], []]
        for a, b, c, pin, enable in product(range(2), repeat=5):
            side = a & b & c
            x1, x2 = 1, 0
            y = (x1 | x2) & pin
            left, right = 1 ^ side, 1
            old_trace = (x1, x2, y, left, left ^ side, right, right & enable, side)
            new_trace = (1, 0, 1, 1 ^ side, 1, 1, 1, side)
            if pin and enable:
                self.assertEqual(old_trace, new_trace)
                for i in range(len(old_trace)):
                    for j in range(len(old_trace)):
                        self.assertEqual(old_trace[i] & old_trace[j], new_trace[i] & new_trace[j])
                lifted_by_side[side].append(left)
            elif not pin:
                self.assertNotEqual(y, 1)
            else:
                self.assertEqual((left ^ side) & (right & enable), 0)
        self.assertEqual([set(v) for v in lifted_by_side], [{1}, {0}])
        self.assertEqual(anf_degree([1 ^ int(x == 7) for x in range(8)]), 3)
        self.assertEqual(anf_degree([1, 0]), 1)

    def test_parallel_dead_sink_substitution_degree_can_double(self):
        # Two parallel sink gates are removed in one round, then their four inputs.
        values = [int(x == 255) for x in range(256)]
        self.assertEqual(anf_degree(values), 8)
        self.assertEqual(anf_degree([int(x == 15) for x in range(16)]), 4)
        self.assertEqual(anf_degree([int(x == 3) for x in range(4)]), 2)
        for x in range(256):
            pairs = [int(x >> i & 3 == 3) for i in (0, 2, 4, 6)]
            sinks = (pairs[0] & pairs[1], pairs[2] & pairs[3])
            self.assertEqual(sinks[0] & sinks[1], values[x])

    def test_rare_input_chain_uses_true_unary_maps(self):
        # A kept source s feeds two deleted gates with rare side inputs.
        # Choosing an exceptional first output is also allowed. The default
        # zero-side chain differs from the restored wire on some anchors.
        mismatches = 0
        for b, c in product(range(2), repeat=2):
            for forced in (None, 0, 1):
                restored = []
                for source in range(2):
                    first = source ^ b if forced is None else forced
                    last = first | c
                    restored.append(last)
                    mismatches += last != source
                self.assertLessEqual(anf_degree(restored), 1)
                product_with_other = [restored[x & 1] & ((x >> 1) & 1) for x in range(4)]
                self.assertLessEqual(anf_degree(product_with_other), 2)
        self.assertGreater(mismatches, 0)

    def test_signed_score_even_moment_and_bias_obstruction(self):
        width = 6
        size = 1 << width
        bias = Fraction(1, 9)
        # Mixture of uniform input and one atom. Its parity bias is exactly
        # the atom's mixing weight, and conditioning on the atom fixes raws.
        probability = [Fraction(1 - bias, size) + bias * (x == 0) for x in range(size)]
        for signs in (0, 3, 21, 63):
            scores = [1 - Fraction(2 * (x ^ signs).bit_count(), width) for x in range(size)]
            self.assertEqual(sum(abs(v) for v in walsh(scores)), 1)
            for order in (2, 4, 6):
                moments = [v**order for v in scores]
                self.assertLessEqual(sum(abs(v) for v in walsh(moments)), 1)
                under_bias = sum(p * v for p, v in zip(probability, moments))
                uniform = sum(moments) / size
                self.assertLessEqual(abs(under_bias - uniform), bias)
                self.assertLessEqual(uniform, Fraction(order, width)**(order // 2))
        self.assertGreaterEqual(probability[0], bias)


if __name__ == '__main__':
    unittest.main()
