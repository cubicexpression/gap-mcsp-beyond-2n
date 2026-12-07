"""Check the private-XOR guard exchange on full cubes and its physical cost."""

from collections import Counter
from itertools import product
import unittest


def trace(raws, gates):
    bits = list(raws)
    for table, a, b in gates:
        bits.append(table >> (2 * bits[a] + bits[b]) & 1)
    return bits


def menu_cost(gates, menu):
    width = len(menu[0])
    menu_traces = [trace(raws, gates) for raws in menu]
    varying = sum(len(set(column)) == 2 for column in zip(*[xs[width:] for xs in menu_traces]))
    uses = Counter(wire for _, a, b in gates for wire in (a, b) if wire >= width)
    return len(gates), varying, sum(count - 1 for count in uses.values())


class FixedSurplusTests(unittest.TestCase):
    def test_shared_side_and_private_xor_meet_again_downstream(self):
        # The side has two bypassed uses: at h=f(g,S) and directly in B(h,S).
        # Test all binary tables there and both XOR signs and guard values.
        strict = checks = 0
        for f, body, phase, fixed in product(range(16), range(16), range(2), range(2)):
            for x, a, b, c in product(range(2), repeat=4):
                side = a ^ b ^ c
                g = x ^ side ^ phase
                first = f >> (2 * g + side) & 1
                original = body >> (2 * first + side) & 1

                bypass = x ^ phase ^ fixed
                replaced = f >> (2 * fixed + bypass) & 1
                guarded = (g == fixed) and (body >> (2 * replaced + bypass) & 1)
                self.assertEqual(guarded, bool(original and g == fixed))
                strict += original and not guarded
                checks += 1
        self.assertEqual(checks, 16384)
        self.assertGreater(strict, 0)

    def test_only_internal_fanout_breaks_the_tie(self):
        # Inputs x,a,b,c,z,w.  The complementary menu has g=0 and z XOR w=0.
        # h=g XOR (z XOR w) becomes z XOR w, losing one menu-constant gate.
        menu = [(0,) * 6, (1,) * 6]
        common = [
            (6, 1, 2),       # 6: a XOR b
            (6, 6, 3),       # 7: shared S
            (6, 0, 7),       # 8: private g=x XOR S
            (6, 4, 5),       # 9: z XOR w
        ]
        original = common + [
            (6, 8, 9),       # 10: h
            (6, 7, 1),       # 11: second use of S
            (9, 10, 11),     # 12: body
        ]
        guarded = common + [
            (6, 0, 1),       # 10: bypass S by x
            (9, 9, 10),      # 11: body with h simplified
            (4, 11, 8),      # 12: body AND NOT g
        ]
        self.assertEqual(menu_cost(original, menu), (7, 1, 1))
        self.assertEqual(menu_cost(guarded, menu), (7, 1, 0))
        self.assertTrue(all(trace(raws, guarded)[-1] for raws in menu))
        excluded = 0
        for raws in product(range(2), repeat=6):
            old = trace(raws, original)
            new = trace(raws, guarded)
            self.assertEqual(new[-1], old[-1] & (1 - old[8]))
            excluded += old[-1] > new[-1]
        self.assertGreater(excluded, 0)


if __name__ == "__main__":
    unittest.main()
