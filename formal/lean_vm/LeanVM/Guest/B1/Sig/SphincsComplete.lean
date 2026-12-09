/-
  LeanVM.Guest.B1.Sig.SphincsComplete

  `verify_lean_sphincs` inline in `main_loop3`, completely: names satisfying its commands make its
  statements hold, changing only the values it defines.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsLinks
public import LeanVM.Guest.B1.Sig.Frame
import LeanVM.Guest.B1.Sig.SphincsLinksAll
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop3

/-!
# `verify_lean_sphincs`, completely

`sphSeg` reads two values it does not define, the claim's pointer `sphSigner` and the byte table's
`sphBb`, and defines values numbered `sphLo ..< sphHi` (`sph_frame`, decided). So names `ρ`
satisfying `sphincsRef`, the pointers' the claim's and the table's, complete it
(`sphincs_complete_of_sat`) wherever the call relation reads `sp_layer` as `spLayerR`: the
valuation taking `sphMap.sig ρ` on `sphLo ..< sphHi` and `σ` elsewhere satisfies the statements.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

@[expose] public section

/-- The first value `sphSeg` defines, the claim's first cell. -/
def sphLo : ℕ := val% «main_loop3» "s3.i2:verify_lean_sphincs.s0#0"

/-- The first value after it, the counter's step. -/
def sphHi : ℕ := val% «main_loop3» "s5#0"

/-- A value `sphSeg` may name: a pointer, or one numbered `sphLo ..< sphHi`. -/
def sphValOk (v : V) : Bool :=
  v == sphSigner || v == sphBb || (v.path == [] && v.tag == 0 && sphLo ≤ v.idx && v.idx < sphHi)

/-- **The values of `sphSeg`**: the pointers, and those it defines. -/
theorem sph_frame : (Stmt.valsList sphSeg).all sphValOk = true := by
  decide +kernel

/-- The pointers lie below the values the segment defines. -/
theorem sph_ptrs_lo : sphSigner.idx < sphLo ∧ sphBb.idx < sphLo := ⟨by decide, by decide⟩

/-- The valuation taking `sphMap.sig ρ` on `sphLo ..< sphHi` and `σ` elsewhere. -/
noncomputable def sphPatch (σ : Val) (ρ : SphName → E) : Val := fun v =>
  if v.path = [] ∧ v.tag = 0 ∧ sphLo ≤ v.idx ∧ v.idx < sphHi then sphMap.sig ρ v else σ v

/-- **`verify_lean_sphincs` is complete, given names satisfying its commands**: where `C` reads
`sp_layer` as `spLayerR`, with the pointers' words the claim's and the table's, the statements hold
of `sphPatch σ ρ`, which changes `σ` only on `sphLo ..< sphHi`. -/
theorem sphincs_complete_of_sat {C : CallRel} {rd : Reader} {σ : Val} {ρ : SphName → E}
    (hC : ∀ args rets, C fn_idx% «sp_layer» args rets ↔ spLayerR rd args rets)
    (hs : Cmd.SatList rd ρ sphincsRef) (hsg : ρ .signer = σ sphSigner) (hbb : ρ .bb = σ sphBb) :
    Completes C rd sphLo sphHi sphSeg σ (fun σ' => σ' = sphPatch σ ρ) := by
  refine ⟨sphPatch σ ρ, fun v hv => ?_, rfl, fun next kret hn => ?_⟩
  · refine ite_eq_right fun ⟨h1, h2, h3, h4⟩ => hv v.idx h3 h4 ?_
    cases v
    simp_all [V.n]
  · have hb := sphincs_bwd_layer (C := C) (rest := []) (next := next) (kret := kret) hC hs
      (by rw [Stmt.HoldsList]; exact hn)
    rw [List.append_nil] at hb
    refine (holdsList_congr sphSeg (fun v hv => ?_) next kret).mp hb
    have hok := List.all_eq_true.mp sph_frame v hv
    simp only [sphValOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    rcases hok with (rfl | rfl) | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    · have hp := sphincs_sig_pre (ρ := ρ) (sphSigner.idx, .signer) (by simp [sphPreOwners, sphPre, spPreNames])
      rw [sphPatch, ite_eq_right (by intro h; have := sph_ptrs_lo.1; omega), ← hsg]
      exact hp
    · have hp := sphincs_sig_pre (ρ := ρ) (sphBb.idx, .bb) (by simp [sphPreOwners, sphPre, spPreNames])
      rw [sphPatch, ite_eq_right (by intro h; have := sph_ptrs_lo.2; omega), ← hbb]
      exact hp
    · rw [sphPatch, ite_eq_left ⟨h1, h2, h3, h4⟩]

end
end LeanVM.Guest.B1.Sig
