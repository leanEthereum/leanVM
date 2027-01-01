/-
  LeanVM.Guest.B1.Tables.VtC.APure

  `verify_tables`' callees but the rounds loop, complete within their bounds by exact trees, and the
  rounds loop's bound.
-/

module

import LeanVM.Guest.LitRef
public import LeanVM.Guest.B1.Tables.VtC.AObl
public import LeanVM.Guest.B1.Tables.VtC.APKids
public import LeanVM.Guest.B1.Tables.VtC.APEpc

/-!
# The prefix's callees and `eq_prefix_chain_rev`

`vt_pureOk`: the prefix's `vtNPre` calls (`VtPureOk`); `vt_epcOk`: `eq_prefix_chain_rev` (`VtEpcOk`);
`vt_loopB`: the rounds loop's run within its bound.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

set_option maxRecDepth 100000 in
/-- **The prefix's callees complete within their bounds**, by exact trees. -/
theorem vt_pureOk {κ : ℕ} (hκ : 14 ≤ κ) {H : VtHonest} (h : H.Ok) (hs : VtShape H) (_hμ : H.μ < 33)
    (_hn : H.n < 31) (B : VtBases) (W : VtWords fs) (S₀ : KeccakState) (_hS₀ : capOf S₀ = capOf H.S) :
    VtPureOk fs cert κ H B S₀ W := fun fp ↦
  kidsDem_pure _ _ fun i c hc _ ↦ vt_pure_call H B cert fs S₀ fp hκ h hs W H.n i c hc

/-- **`eq_prefix_chain_rev` complete within its bound**, by an exact tree. -/
theorem vt_epcOk {κ : ℕ} (hκ : 14 ≤ κ) {H : VtHonest} (h : H.Ok) (hs : VtShape H) (_hμ : H.μ < 33)
    (hn : H.n < 31) (B : VtBases) (W : VtWords fs) (S₀ : KeccakState) :
    VtEpcOk fs cert κ H B S₀ W :=
  vt_epcOk' hκ h hs hn B W S₀

/-- **The rounds loop's run within its bound.** -/
theorem vt_loopB (W : VtWords fs) {n : ℕ} (hn : 0 < n) :
    n * fs fn_idx% «verify_tables_loop0» + fs (tailKey fn_idx% «verify_tables_loop0») ≤
      (vtBsW W n).getD lit% vtNPre 0 := by
  rw [(vtBsW_tail W n).1, vtRunB]
  simp only [show n ≠ 0 by omega, ↓reduceIte]
  have := Nat.mul_le_mul_left n W.hK10
  have := W.htk10
  omega

end
end LeanVM.Guest.B1.Tables
