module

public import LeanSphincs.Proof.Own.Closing
public import LeanSphincs.Proof.Certificates.H28

@[expose] public section

/-! Proof of the lifetime at 143 bits of the key of height 28, at the adversary's own count: an adversary
that itself makes at most `q` hash calls forges with probability at most `(q + 814) / 2^143`, where 814 is the
812 hash calls of one verification and 2 (`SecurityBits`, `Rom/Game.lean`). The theorem holds for every
`Params` with the key's fields and applies the unified Monotone-Poissonization + Cell-Thinning + Bellman
closing theorem of `Own/Closing.lean` to the certificates of `Certificates/H28.lean`. -/

namespace leanSphincs.LifetimesH28

open Security ForsPotential

/-- The instances below 2^20 (2^10 of the 2^18 leaves of the top layer), 340,000 signatures. -/
theorem kept20_bits (P : Params) (hb0 : 0 < keptHeight topLayer) (hD : digestBits = 144)
    (hv : numChains ≤ 36) (hnb : EncodingCode.neighborBound + 1 = 1261)
    (hH : totalHeight = 28) (hb : subtreeHeight = 20) (hk : forsTrees = 16) (ha : forsHeight = 10)
    (hV : verifierHashCalls = 812) (hN : signatureLimit = 340000) :
    SecurityBits P 143 814 := by
  have h := @det_bitsUnified P hb0 144 36 28 20 16 10 340000 hD hv (by decide) hnb hH hb hk ha hN
    (by omega) Unified.cert_h28_b20 Unified.cert_h28_b20_ok [] [H0.coverh_h28_b20_0] H0.covers_h28_b20_ok
  rwa [hV] at h

end leanSphincs.LifetimesH28
