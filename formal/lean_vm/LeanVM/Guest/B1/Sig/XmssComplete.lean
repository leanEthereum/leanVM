/-
  LeanVM.Guest.B1.Sig.XmssComplete

  `verify_lean_xmss` inline in `main_loop2`, completely: names satisfying its commands make its
  statements hold, changing only the values it defines.
-/

module

public import LeanVM.Guest.B1.Sig.XmssLinks
public import LeanVM.Guest.B1.Sig.Frame
import LeanVM.Guest.B1.Sig.XmssLinksAll
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop2

/-!
# `verify_lean_xmss`, completely

`xSeg` reads one value it does not define, the claim's pointer `xSigner`, and defines values
numbered `xLo ..< xHi` (`x_frame`, decided). So names `ρ` satisfying `xmssRef`, the pointer's the
claim's, complete it (`xmss_complete_of_sat`): the valuation taking `xMap.sig ρ` on `xLo ..< xHi`
and `σ` elsewhere satisfies the statements.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

@[expose] public section

/-- The first value `xSeg` defines, the claim's first hinted cell. -/
def xLo : ℕ := val% «main_loop2» "s3.i2:verify_lean_xmss.s0#0"

/-- The first value after it, the counter's step. -/
def xHi : ℕ := val% «main_loop2» "s5#0"

/-- A value `xSeg` may name: the pointer, or one numbered `xLo ..< xHi`. -/
def xValOk (v : V) : Bool := v == xSigner || (v.path == [] && v.tag == 0 && xLo ≤ v.idx && v.idx < xHi)

/-- **The values of `xSeg`**: the pointer, and those it defines. -/
theorem x_frame : (Stmt.valsList xSeg).all xValOk = true := by
  decide +kernel

/-- The valuation taking `xMap.sig ρ` on `xLo ..< xHi` and `σ` elsewhere. -/
noncomputable def xPatch (σ : Val) (ρ : XName → E) : Val := fun v =>
  if v.path = [] ∧ v.tag = 0 ∧ xLo ≤ v.idx ∧ v.idx < xHi then xMap.sig ρ v else σ v

/-- **`verify_lean_xmss` is complete, given names satisfying its commands**: with the pointer's
word the claim's, the statements hold of `xPatch σ ρ`, which changes `σ` only on `xLo ..< xHi`. -/
theorem xmss_complete_of_sat {C : CallRel} {rd : Reader} {σ : Val} {ρ : XName → E}
    (hs : Cmd.SatList rd ρ xmssRef) (hsg : ρ .signer = σ xSigner) :
    Completes C rd xLo xHi xSeg σ (fun σ' => σ' = xPatch σ ρ) := by
  refine ⟨xPatch σ ρ, fun v hv => ?_, rfl, fun next kret hn => ?_⟩
  · refine ite_eq_right fun ⟨h1, h2, h3, h4⟩ => hv v.idx h3 h4 ?_
    cases v
    simp_all [V.n]
  · have hb := xmss_bwd (C := C) (rest := []) (next := next) (kret := kret) hs
      (by rw [Stmt.HoldsList]; exact hn)
    rw [List.append_nil] at hb
    refine (holdsList_congr xSeg (fun v hv => ?_) next kret).mp hb
    have hok := List.all_eq_true.mp x_frame v hv
    simp only [xValOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    rcases hok with rfl | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    · have hp := xmss_sig_pre (ρ := ρ) (xSigner.idx, .signer) (List.mem_cons_self ..)
      rw [xPatch, ite_eq_right (by decide), ← hsg]
      exact hp
    · rw [xPatch, ite_eq_left ⟨h1, h2, h3, h4⟩]

end
end LeanVM.Guest.B1.Sig
