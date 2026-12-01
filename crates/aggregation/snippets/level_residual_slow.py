# A `main` over the guest's helpers (crates/aggregation/src/tests.rs, `guest_snippet`), compiled by
# the Lean back end with them at the guest's placeholders (`lake exe guest-backend export snippets`).
def main():
    lam = hint_witness("lam")
    lam_n = hint_witness("lam_n")
    batches_g = hint_witness("batches")
    rest_g = hint_witness("rest")
    seed = hint_witness("seed")
    cs = HeapBuf(GEN ** 5)
    hint_witness(cs[0:5], "cs")
    positions = HeapBuf(GEN ** 64)
    for xq in mul_range(1, batches_g ** RES_BATCH * rest_g):
        positions[xq] = seed * xq + xq
    row_d = HeapBuf(GEN ** 5)
    scale = lam * lam * lam_n
    for t in unroll(0, 5):
        b = cs[GEN ** t] * VANISH_INVS_BY_COLS[15 + t]
        row_d[GEN ** t] = (1 + cs[GEN ** t]) * (1 / b)
        scale *= b
    hs = HeapBuf(GEN)
    hs[GEN ** 0] = 0
    h, h_high = level_residual(positions, row_d, hs, 1 / lam, batches_g, rest_g, 5, 1, 0)
    slow = level_residual_slow(positions, cs, cs * GEN ** 3, lam, 1, batches_g, rest_g, 3, 2, 15)
    off = level_residual_slow(positions, cs, cs * GEN ** 3, lam, 0, batches_g, rest_g, 3, 2, 15)
    public = GEN ** 0
    assert public[1] == slow + scale * h
    assert public[1] == off
    return
