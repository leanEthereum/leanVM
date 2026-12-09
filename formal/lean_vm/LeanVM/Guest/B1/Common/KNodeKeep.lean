/-
  LeanVM.Guest.B1.Common.KNodeKeep

  `KNode` of a node lemma whose data facts read a fixed list of values, none a token or a temporary.
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefKSpecFree

/-!
# Data facts on kept values

A node lemma's data facts (`P (L.map σ)`) read only the values `L`; when none of them is a token value or a
temporary, a re-choice of the tokens and temporaries keeps them, and `KNode.of_keep` gives `KNode` from the node
lemma.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory

@[expose] public section

variable {tk : FnId → V → Bool} {f : FnId} {σ : Val} {sp : V → KeccakState}

/-- **`KNode` from a node lemma whose data facts read the kept values `L`.** -/
theorem KNode.of_keep (hf : f ∉ freeFns) (L : List V)
    (hL : ∀ v ∈ L, tk f v = false ∧ v ∉ coreProgram.temps f) (P : List E → Prop) (hD : P (L.map σ))
    (hn : ∀ σ' (rdm rd : Reader) (fn : Fn) (es : List Ev) (vs : List V), coreProgram.find? f = some fn →
      walk σ' fn.body = .ret es vs → (∀ e ∈ es, e.Holds rdm σ') → P (L.map σ') →
      (∀ p, tk f p = true → (p ∈ fn.params ∨ ∃ e ∈ es, p ∈ e.uses) → rd.TokenOf (σ' p) (sp p)) →
      KeccakExactAt coreProgram rd f σ') :
    KNode coreProgram tk f σ sp [] :=
  KNode.of_exactAt hf (fun σ => P (L.map σ)) hD
    (fun σ' h hd => by rwa [List.map_congr_left fun v hv => h v (hL v hv).1 (hL v hv).2]) hn

end

end LeanVM.Guest.EndExec
