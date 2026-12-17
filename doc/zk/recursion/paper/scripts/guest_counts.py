"""Recount the fixed outer shape and the child fit limits used in 40-guest.md.

Run with `python3 -I guest_counts.py`. The constants are re-derived from the
prototype sources (wide.rs, plan.rs, plan/joint.rs, memory.rs, whir.rs). The
child counts in FIT were measured on h3 with a private `--fit` mode that emits
the specialized child check of `bit_child` at the announced shapes.
"""

M = 1 << 22                      # plan.rs: KECCAK rows
L = 4 * M                        # memory.rs: bytecode slots and memory sector
ROWS = [M // 32, M // 4, 2048, M // 2, 8192, M]   # wide.rs, ISA order
assert ROWS == [131072, 1048576, 2048, 2097152, 8192, 4194304]
assert sum(ROWS) == 7481344
assert sum(ROWS) < L - 1 and L == 1 << 24          # straight line, halt at L-1
assert 8 * L == 1 << 27                            # memory log 27

# DEREF table: two rows per order pair, 15 reserved blocks, then filler.
orders_calls = 584768                              # plan/joint.rs assertion
assert 562880 + 6 * (4800 - 1152) == orders_calls  # single.py, mixed.md
orders_extra = (1280 - 256) // 2                   # wide.rs Reads::new
assert orders_extra == 512
reserved = 15 * 256
deref_used = 2 * orders_calls + 2 * orders_extra + reserved
assert deref_used == 1174400 and deref_used <= ROWS[3]
print("DEREF rows: orders", 2 * (orders_calls + orders_extra), "reserved", reserved,
      "filler", ROWS[3] - deref_used)

# Private KECCAK interval: R1 local packs 1792..2047, 16 rows per pack.
QUARTER = M // 4
private_first = QUARTER + 16 * 1792
assert (private_first, 16 * 256) == (1077248, 4096)

# Child memory region of memory.rs.
PRIVATE = M // 4 + 1024
ALIGNED = M // 4 + M // 8
assert ALIGNED - PRIVATE == 523264
MUL_FREE = 655404                                  # measured, Memory::new mul slots

# Fit constraints of wide::place and files.rs for a child with counts n.
def fits(n, cells, driver_cap=True):
    xor, mul, sets, deref, jump, keccak = n
    ok = (xor + 256 <= ROWS[0] and mul + 64 <= MUL_FREE and sets <= ROWS[2]
          and deref == 0 and (jump + 15) // 16 * 16 + 96 < ROWS[4] and keccak <= 4096
          and cells - 5 + 1 < ALIGNED - PRIVATE)
    return ok and (cells <= 260000 if driver_cap else True)

# (announced shape, stack log, counts [XOR, MUL, SET, DEREF, JUMP, KECCAK], cells)
FIT = [
    ([2, 0, 1, 0, 0, 0, 0, 4], 16, [94647, 86723, 264, 0, 4510, 2500], 216868),
    ([16, 0, 1, 0, 0, 0, 0, 4], 19, [100521, 96298, 284, 0, 4360, 2888], 236799),
    ([20, 0, 1, 0, 0, 0, 0, 4], 23, [121205, 119600, 297, 0, 4803, 3787], 291001),
    ([2, 65536, 262144, 1024, 4096, 1024, 16384, 4], 23, [127374, 121901, 278, 0, 5510, 3873], 301400),
    ([16, 65536, 262144, 1024, 4096, 1024, 16384, 4], 23, [127902, 122123, 292, 0, 5566, 3873], 302166),
    ([20, 65536, 262144, 1024, 4096, 1024, 16384, 4], 24, [136017, 131080, 299, 0, 5543, 4303], 323687),
    ([2, 262144, 1048576, 4096, 16384, 4096, 65536, 4], 25, [142413, 136772, 282, 0, 5987, 4508], 338683),
    ([26, 4194304, 16777216, 65536, 262144, 65536, 1048576, 4], 30, [171349, 169219, 316, 0, 6425, 5789], 415162),
]
for shape, stack, n, cells in FIT:
    print(f"stack {stack:2} shape {shape}: layout fit {fits(n, cells, False)}, file driver fit {fits(n, cells)}")
assert [fits(n, c, False) for _, _, n, c in FIT] == [True] * 5 + [False] * 3
assert [fits(n, c) for _, _, n, c in FIT] == [True, True] + [False] * 6


# Merkle path calls of the specialized child at log inverse rate 4 (whir.rs).
QUERIES = {16: [56, 32, 22], 23: [56, 32, 23, 18], 30: [57, 33, 23, 18, 15, 12]}
def path_calls(stack, rate=4):
    folds, rates, rest = [6], [rate], stack - 6
    while rest > 5:
        rates.append(rates[-1] + folds[-1] - (3 if len(folds) == 1 else 1))
        f = min(4, rest)
        rest -= f
        folds.append(f)
    total, done = 0, 0
    for level, (f, r, q) in enumerate(zip(folds, rates, QUERIES[stack])):
        done += f
        depth = stack - done + r
        words = 64 if level == 0 else 48
        total += q * ((words + 1 + 16) // 17 + depth)
    return total
assert path_calls(16) == 1850
print("path calls: stack 16", path_calls(16), "stack 23", path_calls(23), "stack 30", path_calls(30))
assert path_calls(30) > 4096
print("guest count checks passed")
