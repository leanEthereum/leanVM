/-
  Guest.Functions.Tables.VerifyTablesComplete.APure

  `verify_tables`' callees but the tail rounds and the rounds loop, complete within their bounds by
  exact trees, and the tail rounds' and the rounds loop's bounds.
-/

module

public import Guest.Functions.Tables.VerifyTablesComplete.AObl
public import Guest.Functions.Tables.VerifyTablesComplete.APKids
public import Guest.Functions.Tables.VerifyTablesComplete.APEpc

/-!
# The prefix's callees and `eq_prefix_chain_rev`

`vt_pureOk`: the prefix's `122` calls (`VtPureOk`); `vt_epcOk`: `eq_prefix_chain_rev` (`VtEpcOk`);
`vt_otrB`, `vt_loopB`: the tail rounds' frames and the rounds loop's run within their bounds.
-/

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.Verifier
open Common

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

set_option maxRecDepth 100000 in
/-- **The prefix's callees complete within their bounds**, by exact trees. -/
theorem vt_pureOk {κ : ℕ} (hκ : 14 ≤ κ) {H : VtHonest} (h : H.Ok) (hs : VtShape H) (_hμ : H.μ < 32)
    (_hn : H.n < 31) (B : VtBases) (W : VtWords fs) (S₀ : KeccakState) (_hS₀ : capOf S₀ = capOf H.S) :
    VtPureOk fs cert κ H B S₀ W := fun fp ↦
  kidsDem_pure _ _ fun i c hc _ ↦ vt_pure_call H B cert fs S₀ fp hκ h hs W H.n i c hc

/-- **`eq_prefix_chain_rev` complete within its bound**, by an exact tree. -/
theorem vt_epcOk {κ : ℕ} (hκ : 14 ≤ κ) {H : VtHonest} (h : H.Ok) (hs : VtShape H) (_hμ : H.μ < 32)
    (hn : H.n < 31) (B : VtBases) (W : VtWords fs) (S₀ : KeccakState) :
    VtEpcOk fs cert κ H B S₀ W :=
  vt_epcOk' hκ h hs hn B W S₀

/-- **The tail rounds' frames within their bounds.** -/
theorem vt_otrB (_hfit : Lift.RunsFit fs cert) (W : VtWords fs) (n : ℕ) :
    fs fn_idx% «opening_tail_round» ≤ (vtBsW W n).getD 122 0 ∧
      fs fn_idx% «opening_tail_round» ≤ (vtBsW W n).getD 123 0 ∧
      fs fn_idx% «opening_tail_round» ≤ (vtBsW W n).getD 124 0 :=
  vt_otrB' W n

/-- **The rounds loop's run within its bound.** -/
theorem vt_loopB (W : VtWords fs) {n : ℕ} (hn : 0 < n) :
    n * fs fn_idx% «verify_tables_loop0» + fs (tailKey fn_idx% «verify_tables_loop0») ≤ (vtBsW W n).getD 125 0 := by
  rw [(vtBsW_tail W n).2.1, vtRunB]
  simp only [show n ≠ 0 by omega, ↓reduceIte]
  have := Nat.mul_le_mul_left n W.hK10
  have := W.htk10
  omega

end
end LeanVM.Guest.Functions.Tables
