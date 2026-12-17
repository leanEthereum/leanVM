"""Counts behind paper/33-realization.md: the unknowns and equations of the realization system.

Exact integer arithmetic on the placement of prototype/src/plan/joint.rs (sizes of its coefficient sets and grids) and
the dimensions of section 20, Definition 5.0, and section 21, Definition 3.2. Nothing here reads a call, a child, a tape
or a private coin. The surjectivity itself is proved in the paper; these counts are a necessary condition and a
consistency check of the placement numbers.
"""

QUARTER = 2**20
SHARED_SITES = 600 * 16  # fresh calls of the shared packs in each of R0, R1, L0
PRIVATE_SITES = 256 * 16  # packs 1792..2047 of R1
SPARE = {"R0": 188416, "R1": 118416, "L0": 312232, "L1": 0}  # asserted by Plan::joint

# Right switch sites, by the sets of joint.rs.
r0_sets = {"lower kernel sets (8368)": (56, 8368), "upper kernel sets (5968)": (64, 5968)}
grid_main = 24576 + 512  # main_grid(): 192 patterns of 128 even packs, and 512 odd packs
bin_size = 6424 + 120
r1_sets = {
    "grid, instances 0 to 3": (4, grid_main),
    "grid auxiliary bins, instances 4 to 7": (4, bin_size),
    "projected sets": (16, bin_size),
    "halves of e' (instance 0)": (2, 2896),
    "e' at instances 1 to 15, labels {0,13}": (15, 400),
    "e at instances 4 to 15, ALL": (12, 2896),
    "right matched sets of C1, ALL": (61, 2896),
    "bus copies": (24, 208),
    "growth sets of C4, LAYERS": (197, 2320),
}
left_sets = {
    "left sets of e, e' at instance 0, labels {13,14}": (2, 400),
    "left matched sets of C1, LAYERS": (61, 2320),
}


def total(sets):
    return sum(n * size for n, size in sets.values())


r0 = total(r0_sets)
r1 = total(r1_sets)
assert r0 == QUARTER - SHARED_SITES - SPARE["R0"], r0
assert r1 == QUARTER - SHARED_SITES - PRIVATE_SITES - SPARE["R1"], r1
assert grid_main == 25088
print(f"right switch sites: R0 {r0}, R1 {r1}, total {r0 + r1}")
left = total(left_sets)
print(f"left switch sites in the sets of joint.rs: {left} (L0 spare {SPARE['L0']})")
assert left == 2 * 400 + 61 * 2320

# The 61 left matched sets: 2320 = 192*12 + 16 sites, binary rank 192*12 under test S.
assert 2320 == 192 * 12 + 16

# Codomain of the realization map Theta (section 33): the right image T_R and the responses.
E_BITS, K_BITS = 192, 64
right_image_E = {
    "P0 (T_0)": 66,
    "P1..P12 (Y)": 12 * 200,
    "bus, four residues": 4 * 8,
    "P14 (H_14)": 77,
    "S_{t,i}": 12 * 15,
    "SQ_{a,i}": 2 * 15,
    "hybrids h <= 16": 2 * 16,  # H_{a,17} is determined on the right (Corollary 5.3); F_21 is zero there
}
image_bits = E_BITS * sum(right_image_E.values())
words_bits = 13 * K_BITS * 57  # at most, all 57 positions high; low words have at most this many bits as well
m = [8] + [11] * 11
responses_bits = E_BITS * 16 * sum(m)
codomain = image_bits + words_bits + responses_bits
print(f"right image without words: {sum(right_image_E.values())} elements of E = {image_bits} bits")
print(f"words: at most {words_bits} bits; responses: 16 * {sum(m)} elements of E = {responses_bits} bits")
print(f"codomain of Theta: at most {codomain} bits, right switch sites {r0 + r1}, excess {r0 + r1 - codomain}")
assert codomain < r0 + r1

# Per-set budgets used by the proof (Lemma 3.3 needs, on each set, binary rank 192 s on the s classes it separates).
for name, (s, size) in {"ALL set": (15, 2896), "LAYERS set": (12, 2320), "{0,13} set": (2, 400), "bus copy": (1, 208)}.items():
    assert size == 192 * s + 16, name
print("all ordinary set sizes are 192 s + 16")
