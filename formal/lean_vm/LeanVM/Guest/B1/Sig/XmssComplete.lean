/-
  LeanVM.Guest.B1.Sig.XmssComplete

  `verify_lean_xmss`, inline in `main_loop2`, is complete: on a claim whose signature verifies, the
  check holds of a valuation changing only its own values.
-/

module

public import LeanVM.Guest.B1.Sig.XmssSound
public import LeanVM.Guest.B1.Sig.XmssNb
public import LeanVM.Guest.B1.Sig.LxComplete
import LeanVM.Guest.B1.Sig.XmssHonestPath
import LeanVM.Guest.B1.Sig.XmssLinksR

/-!
# `verify_lean_xmss` in `main_loop2`, complete

`verify_lean_xmss_complete_Spec`, `verify_lean_xmss_complete_holds`: for a claim held at
`σ xSigner` in its canonical cells and a signature that verifies it, on a memory of at least `256`
words (the windows and the digit words are range checked below `g^255`), the check `xSeg` holds of
a valuation changing `σ` only on its own values (`lxPreN ..< xEndV`), under any call relation: the
honest names' words (`lxHonest`, `lxRef_complete`) through the link (`Map.chain_completes`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

@[expose] public section

/-- **The check is complete**: for a claim held at `σ xSigner` in its canonical cells and a
signature that verifies it, on a memory of at least `256` words, it holds of a valuation changing
`σ` only on its own values, under any call relation. -/
def verify_lean_xmss_complete_Spec : Prop :=
  ∀ (C : CallRel) (rd : Reader) (σ : Val) (pk : LeanXmss.PublicKeyFields) (m : HashSig.Message)
    (sig : LeanXmss.SignatureFields), MemOK rd 256 →
    ClaimAt rd (σ xSigner) (valueCellsOf pk.parameter).1 (valueCellsOf pk.parameter).2
      (valueCellsOf pk.root).1 (valueCellsOf pk.root).2 (msgLo m) (msgHi m) →
    LeanXmss.verifyWithKeccak pk.toPublicKey m sig.toSignature = true →
      Completes C rd lxPreN xEndV xSeg σ (fun _ => True)

/-- The values before the check take their own words under the honest names. -/
theorem lx_sig_pre (ρ : LxName → E) (σ : Val) (hρ : ∀ k, ρ (.pre k) = σ (.n k)) :
    ∀ k < lxPreN, lxMap.sig ρ (.n k) = σ (.n k) := by
  intro k hk
  have hp := Tm.eqbs_sound x_params.2
  have e := congrArg (fun l => l[k]?) hp
  simp only [List.map_map, List.getElem?_map, lxRef, List.getElem?_range hk, Option.map_some,
    Option.some.injEq, Function.comp_apply] at e
  show (lxMap.h (.n k)).eval ρ = _
  rw [e, Tm.eval, hρ]

/-- **`verify_lean_xmss` is complete.** -/
theorem verify_lean_xmss_complete_holds : verify_lean_xmss_complete_Spec := by
  intro C rd σ pk m sig hmem hclaim hv
  obtain ⟨hsat, hpre⟩ := lxRef_complete (fun k => σ (.n k)) pk m sig hmem hclaim hv
  have h := Map.chain_completes (C := C) x_chain (lo := lxPreN) (hi := xEndV)
    (by rw [flatten_cutAt]; exact x_nb) (σ := σ) (lx_sig_pre _ σ hpre)
    (by rw [flatten_cutAt]; exact hsat)
  rw [flatten_cutAt] at h
  exact h.mono le_rfl le_rfl fun _ _ => trivial

end
end LeanVM.Guest.B1.Sig
