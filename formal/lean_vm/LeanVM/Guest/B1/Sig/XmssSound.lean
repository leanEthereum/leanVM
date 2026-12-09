/-
  LeanVM.Guest.B1.Sig.XmssSound

  `verify_lean_xmss`, inline in `main_loop2`, is sound: the pieces of its link assembled, and what
  its reference function checks.
-/

module

public import LeanVM.Guest.B1.Sig.XmssVerify
public import LeanVM.Guest.B1.Sig.XmssLinks
public import LeanVM.Guest.B1.Sig.InterfaceP
import LeanVM.Guest.B1.Sig.XmssLinks0
import LeanVM.Guest.B1.Sig.XmssLinks1
import LeanVM.Guest.B1.Sig.XmssLinks2
import LeanVM.Guest.B1.Sig.XmssLinks3
import LeanVM.Guest.B1.Sig.XmssLinksW0
import LeanVM.Guest.B1.Sig.XmssLinksW1
import LeanVM.Guest.B1.Sig.XmssLinksW2
import LeanVM.Guest.B1.Sig.XmssLinksW3
import LeanVM.Guest.B1.Sig.XmssLinksW4
import LeanVM.Guest.B1.Sig.XmssLinksR
import LeanVM.Guest.CoreLemmas

/-!
# `verify_lean_xmss` in `main_loop2`, sound

* `x_chain`: the link's pieces (`XmssLinks0` to `XmssLinksR`) together (`Map.Chain`);
* `xSigner`: the claim's pointer, `main_loop2`'s value before the check;
* `verify_lean_xmss_sound_Spec sigOf`, `verify_lean_xmss_sound_holds`: whenever the check `xSeg`
  holds of `σ` before `rest`, `rest` holds, and when the claim at `σ xSigner` holds canonical tail
  cells (`ClaimTailsAt`, which `main` pins), the claim verifies for the signature `xmssSigOf σ` read
  off the valuation (`lxSigOf` of the names' words, `Map.rho`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

@[expose] public section

/-- The claim's pointer `signer`. -/
def xSigner : V := .n lxSignerV

/-- **The signature the check's valuation holds.** -/
noncomputable def xmssSigOf (σ : Val) : LeanXmss.SignatureFields := lxSigOf (lxMap.rho σ)

private theorem x_piece {i : ℕ} (hi : i < 32) : xPiece i = true := by
  interval_cases i
  exacts [x_piece_0, x_piece_1, x_piece_2, x_piece_3, x_piece_4, x_piece_5, x_piece_6, x_piece_7,
    x_piece_8, x_piece_9, x_piece_10, x_piece_11, x_piece_12, x_piece_13, x_piece_14, x_piece_15,
    x_piece_16, x_piece_17, x_piece_18, x_piece_19, x_piece_20, x_piece_21, x_piece_22, x_piece_23,
    x_piece_24, x_piece_25, x_piece_26, x_piece_27, x_piece_28, x_piece_29, x_piece_30, x_piece_31]

/-- The pieces, together. -/
theorem x_chain : lxMap.Chain (xKs.map bitsOf) (cutAt xCuts xSeg) (cutAt lxRefCuts lxRef.body) :=
  Map.chain_of 32 _ _ _ (by rw [List.length_map]; rfl) (by rw [length_cutAt]; rfl)
    (by rw [length_cutAt]; rfl) fun i hi => by
      have e : ∀ j, (xKs.map bitsOf).getD j 0 = bitsOf (xKs.getD j []) := fun j => by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases xKs[j]? <;> rfl
      rw [e, e]
      exact x_piece hi

/-- **The check is sound**, for the signature `sigOf` reads off the valuation: whenever it holds of
`σ` before `rest`, `rest` holds, and when the claim at `σ xSigner` holds canonical tail cells, its
six words are a claim `sigOf σ` verifies. -/
def verify_lean_xmss_sound_Spec (sigOf : Val → LeanXmss.SignatureFields) : Prop :=
  ∀ (C : CallRel) (rd : Reader) (σ : Val) (rest : List Stmt) (next : Prop) (kret : List E → Prop),
    Stmt.HoldsList C rd σ (xSeg ++ rest) next kret →
      Stmt.HoldsList C rd σ rest next kret ∧
        (ClaimTailsAt rd (σ xSigner) → XmssOut rd (σ xSigner) (sigOf σ))

private theorem pre_eq {σ : Val}
    (h : ((List.range lxPreN).map V.n).map σ =
      (((List.range lxPreN).map V.n).map lxMap.h).map (Tm.eval (lxMap.rho σ))) :
    lxMap.rho σ (.pre lxSignerV) = σ xSigner := by
  have hp := Tm.eqbs_sound x_params.2
  rw [hp] at h
  have e := congrArg (fun l => l[lxSignerV]?) h
  simp only [List.map_map, List.getElem?_map, lxRef] at e
  rw [List.getElem?_range (by simp [lxSignerV, lxPreN])] at e
  simp only [Option.map_some, Option.some.injEq, Function.comp_apply, Tm.eval] at e
  exact e.symm

/-- **`verify_lean_xmss` is sound.** -/
theorem verify_lean_xmss_sound_holds : verify_lean_xmss_sound_Spec xmssSigOf := by
  intro C rd σ rest next kret h
  rw [holdsList_append] at h
  obtain ⟨hK, hpar⟩ := Map.uses_fwd (σ := σ) x_params.1
    ⟨fun _ _ => Map.rho_owner x_distinct σ, fun k hk => by simp at hk⟩
  have h0 : ∀ l : List (List ℕ), (l.map bitsOf).headD 0 = bitsOf (l.getD 0 []) := fun l => by
    cases l <;> rfl
  have hs := Map.chain_fwd (C := C) (rd := rd) (kret := kret) _ _ _ _ x_chain
    (by rw [h0]; exact hK) (by rw [flatten_cutAt]; exact h)
  rw [flatten_cutAt] at hs
  obtain ⟨hsat, hrest⟩ := hs
  refine ⟨hrest, fun htails => ?_⟩
  have hf := lxRef_sat hsat
  have hpre := pre_eq hpar
  have ld0 := hf.ld0
  have ld1 := hf.ld1
  have ld2 := hf.ld2
  have ld3 := hf.ld3
  have ld4 := hf.ld4
  have ld5 := hf.ld5
  rw [hpre] at ld0 ld1 ld2 ld3 ld4 ld5
  have hcan := htails _ _ _ _ ld0 ld1 ld2 ld3
  obtain ⟨hv, hroot⟩ := lxRef_verify hf (tail_canonical_iff.mp hcan.1.symm)
  exact ⟨_, _, _, _, _, _, ⟨ld0, ld1, ld2, ld3, ld4, ld5⟩, hcan.1,
    (tail_canonical_iff.mpr hroot).symm, hv⟩

end
end LeanVM.Guest.B1.Sig
