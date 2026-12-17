"""Finite checks for paper/34-endpoint-product-ranks.md.

1. The notes' rank count `compressed.py --cut` (with `groups.py`, `quadratic.py`,
   `cut.py`, `shared.py`) implements the per-side estimates of section 34 for the
   common placement: nine fresh slots on every pack of L_0, sixteen on every
   pack of L_1, no fixed call on the left, a correction loss of 576 bits and the
   right endpoint bound 192(58s - 35). Its endpoint table equals `endpointBounds`
   of EndpointBounds.lean entry by entry.
2. The probability that the bilinear row test of one five-cycle vanishes on two
   independent uniform arrays (used in Lemma 5.6).
3. The untested exceptions of H-end and H-prod in the common placement, against
   the `rare` term of budget.py --cut.

Run from this directory: python3 -I endpoint_ranks.py
"""

import os
import re
import sys
from fractions import Fraction as F
from math import comb, log2

HERE = os.path.dirname(os.path.abspath(__file__))
NOTES = os.path.normpath(os.path.join(HERE, "..", ".."))
LEAN = os.path.normpath(os.path.join(
    NOTES, "..", "..", "..", "formal", "Proofs", "lean_vm", "LeanVM", "Privacy",
    "EndpointBounds.lean"))
sys.path.insert(0, NOTES)


class Stop(Exception):
    pass


def run_compressed():
    """Execute compressed.py --cut and keep its globals (it exits after the product count)."""
    path = os.path.join(NOTES, "compressed.py")
    argv, exit_ = sys.argv, sys.exit
    sys.argv = ["compressed.py", "--cut"]

    def stop(code=0):
        raise Stop(code)

    sys.exit = stop
    g = {"__name__": "compressed", "__file__": path}
    try:
        exec(compile(open(path).read(), path, "exec"), g)
    except Stop:
        pass
    finally:
        sys.argv, sys.exit = argv, exit_
    return g


def lean_table():
    text = open(LEAN).read()
    body = text[text.index("def endpointBounds"):text.index("theorem endpointBounds_length")]
    table = {}
    for m in re.finditer(r"\|\s*([0-9 |]+?)\s*=>\s*\[([^\]]*)\]", body):
        keys = [int(k) for k in m.group(1).replace("|", " ").split()]
        values = [int(v) for v in m.group(2).replace("\n", " ").split(",")]
        for k in keys:
            table[k] = values
    return table


def table_from(g):
    bounds, right = g["bounds"], g["right"]
    out = {}
    for k in range(16):
        r = bounds[k]
        out[k] = [min(r[i] + r[n - i] for i in range(max(0, n - 12), min(12, n) + 1))
                  for n in range(1, 25)]
    out[16] = bounds[16][1:]
    out[17] = right[1:]
    return out


def five_cycle():
    """Pr[c = 0] for c_x = d_(x+1) e_(x+2) + e_(x+1) d_(x+2) on Z_5, d, e uniform."""
    zero = 0
    for d in range(32):
        for e in range(32):
            bit = lambda v, x: v >> (x % 5) & 1
            if all(bit(d, x + 1) * bit(e, x + 2) ^ bit(e, x + 1) * bit(d, x + 2) == 0
                   for x in range(5)):
                zero += 1
    return F(zero, 1024)


def loss(n):
    return F(1, 2**n)


def exceptions():
    """Untested exceptions of section 34, charged in distance."""
    q = 2**192
    supports = 2**12 - 1
    # Configurations (quarter, endpoint bit, side value) carrying a Markov step:
    # bits 1..15 on both quarters and both values, bit 16 on L_0 and L_1, bit 17 once.
    configs = 15*4 + 2 + 1
    small_configs = 11*4  # bits 1..11, where the many-group estimate may be selected
    c = {}
    c["Markov over pairs, every configuration and support"] = configs*supports*loss(160)
    c["small groups, stopped sequences, support one"] = 4*12*(loss(147) + 10*loss(150))
    c["small groups, stopped sequences, larger supports"] = small_configs*supports*loss(160)
    c["code weights of the fifteen large (n,k), all supports"] = 15*supports*4*loss(162)
    c["code weights, support one extensions"] = 15*12*loss(153)
    c["short lists, segment draws"] = 12*sum(h - 7 for h in range(8, 21))*F(2**33, q - 2)
    c["covers, segment draws"] = 12*132*F(2**14*1280, q - 2)
    c["nonzero position weights and ratio coupling"] = F(2**20 + 2**14, q - 2)
    # H-prod: old pack weights on the three cubes, and the edge test on segment draws.
    c["old pack weights (H-prod)"] = 3*(4096*loss(158) + 12*loss(154))
    c["edge field test, segment draws (H-prod)"] = 12*F(2**37, q - 2)
    return c


def main():
    g = run_compressed()
    mine, lean = table_from(g), lean_table()
    assert set(lean) == set(range(18)), sorted(lean)
    for k in range(18):
        assert mine[k] == lean[k], (k, mine[k][:4], lean[k][:4])
    print("endpoint table equals EndpointBounds.lean in all 18 blocks")
    assert g["right"][1:] == [192*(58*s - 35) for s in range(1, 13)]
    print("right endpoint 192(58s-35)")
    print("uncharged margin", g["uncharged"])
    p = five_cycle()
    assert p == F(154, 1024)
    print("five-cycle zero probability", p, "per row, 320 rows: 2^%.1f" % (320*log2(p)))
    assert F(3, 4)**640 < loss(265) and (F(5, 8))**128 < loss(86)
    c = exceptions()
    total = sum(c.values())
    for k, v in c.items():
        print("  %-58s 2^%.2f" % (k, log2(v)))
    print("H-end and H-prod untested exceptions: 2^%.3f" % log2(total))
    assert total < loss(139)


if __name__ == "__main__":
    main()
