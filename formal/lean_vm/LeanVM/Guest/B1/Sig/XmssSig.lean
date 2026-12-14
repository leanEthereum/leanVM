/-
  LeanVM.Guest.B1.Sig.XmssSig

  What `verify_lean_xmss`'s soundness establishes for a run of its statements.
-/

module

public import LeanVM.Guest.B1.Sig.XmssSound
public import LeanVM.Guest.Core

/-!
# `verify_lean_xmss`'s soundness, as a property of its statements

`verify_lean_xmss_sound_Spec seg signer clOf eOf sigOf`: whenever the statements `seg` hold of `σ`
before `rest`, `rest` holds, and the check established its claim `clOf σ` at the pointer `σ signer`,
verified by the signature `sigOf σ` at the leaf index `eOf σ` (`XmssOut`). The claim, the index and
the signature are read off the valuation (`xClaimOf`, `xIndexOf`, `xSigOf` of the names' words).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref LeanVM.Node

@[expose] public section

/-- **`verify_lean_xmss(signer)` is sound, inline in its loop as the statements `seg`**. -/
def verify_lean_xmss_sound_Spec (seg : List Stmt) (signer : V) (clOf : Val → LeanXmssClaim)
    (eOf : Val → LeanXmss.LeafIndex) (sigOf : Val → LeanXmss.Signature) : Prop :=
  ∀ (C : CallRel) (rd : Reader) (σ : Val) (rest : List Stmt) (next : Prop) (kret : List E → Prop),
    Stmt.HoldsList C rd σ (seg ++ rest) next kret →
      Stmt.HoldsList C rd σ rest next kret ∧ XmssOut rd (σ signer) (clOf σ) (eOf σ) (sigOf σ)

end
end LeanVM.Guest.B1.Sig
