module

public import LeanSphincs.Proof.Certificates.H28.B20

/-! Certificates for the FORS lifetimes at 143 bits (checked by the kernel with `decide +kernel`): total height 28 (layers 18 + 5 + 5, top first; a key keeps the instances
`idx < 2^r`, `2^(r - 10)` leaves of the top layer), FORS with 16 trees of height 10, hash values of
18 bytes, WOTS+C of 36 chains of length 16. The levels of the checks count the adversary's own hash calls
and those of the final verification.

The kept subtree is proved by the unified Monotone-Poissonization + Cell-Thinning + Bellman checker
(`checkUnifiedCert`, `Checkers/Unified.lean`): `H28/B20.lean` (`r = 20`, 340,000 signatures) covers `1 ≤ x ≤ qCut` (`qCut ≈ 2^141.994`) in its unified
  certificate (`UCheck`) and closes `[qCut + 1, 2^143]` with one heavy cover (`HeavyCoverData`,
  `HeavyCover`, checked with cushion `K = 1`). -/
