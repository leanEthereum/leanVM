/-
  LeanVM.Guest.B1.Common.KSpecLocalF

  A valid tree whose every node is decorated on its own by given states and entries is decorated by them, over every
  heap.
-/

module

public import LeanVM.Guest.B1.Common.KSpecOn

/-!
# A decoration given node by node

`KDec.at spF feF t`: the decoration of `t` whose node `f σ` has the states `spF f σ` and the entries `feF f σ`.
`NodeKF P tk f σ sp fe`: `NodeK` with the states `sp` and the entries `fe` given. `Tree.KSpec.of_localF`: a valid
tree whose every node is `NodeKF` at `spF`, `feF` is decorated by `KDec.at spF feF` over every heap, whatever the
states of its token parameters and returns.
-/

namespace LeanVM.Guest.Memory

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.EndExec

@[expose] public section

mutual
/-- **The decoration given node by node**: node `f σ` with the states `spF f σ` and the entries `feF f σ`. -/
def KDec.at (spF : FnId → Val → V → KeccakState) (feF : FnId → Val → List (List E)) : Tree → KDec
  | .node f σ _ kids => .node (spF f σ) (feF f σ) (KDec.atKids spF feF kids)
  | .phantom .. => KDec.none

/-- `KDec.at` of each callee. -/
def KDec.atKids (spF : FnId → Val → V → KeccakState) (feF : FnId → Val → List (List E)) : List Tree → List KDec
  | [] => []
  | k :: ks => KDec.at spF feF k :: KDec.atKids spF feF ks
end

/-- **A node decorated on its own by `sp` and `fe`**: `KNode` with them, no parameter, returned value or load
destination a token value, a copy of a token of its source's state. -/
def NodeKF (P : Core.Program) (tk : FnId → V → Bool) (f : FnId) (σ : Val) (sp : V → KeccakState)
    (fe : List (List E)) : Prop :=
  KNode P tk f σ sp fe ∧ ∀ fn es vs, P.find? f = some fn → walk σ fn.body = .ret es vs →
    (∀ p ∈ fn.params, tk f p = false) ∧ (∀ p ∈ vs, tk f p = false) ∧
    (∀ x y, Ev.atom (.copy x y) ∈ es → tk f x = true → sp x = sp y) ∧
    (∀ x p off, Ev.atom (.load x p off) ∈ es → tk f x = false)

variable {P : Core.Program} {tk : FnId → V → Bool} {rdm : Reader} {spF : FnId → Val → V → KeccakState}
  {feF : FnId → Val → List (List E)}

mutual
/-- **A valid tree whose nodes are decorated on their own by `spF`, `feF` is decorated by `KDec.at spF feF`**, over
every heap and from any states of its token parameters and returns. -/
theorem Tree.KSpec.of_localF : ∀ (t : Tree) {args rets : List E}, t.Valid P rdm args rets →
    t.Every (fun f σ => NodeKF P tk f σ (spF f σ) (feF f σ)) →
    ∀ H ins outs, t.KSpec P tk H (KDec.at spF feF t) ins outs
  | .node f σ b ks, _, _, ⟨fn, hf, _, es, vs, hw, _, _, hkv⟩, hE, H, ins, outs => by
    rw [Tree.every_node] at hE
    obtain ⟨⟨hn, hl⟩, hk⟩ := hE
    obtain ⟨hp, hr, hc, hld⟩ := hl fn es vs hf hw
    rw [KDec.at, Tree.KSpec]
    refine ⟨hn, fn, es, vs, hf, hw, fun i p hi ht => ?_, fun i p hi ht => ?_, hc, fun x p off hx ht => ?_,
      Tree.KSpec.of_localFKids (calls es) ks hkv hk H (spF f σ)⟩
    · rw [hp p (List.mem_of_getElem? hi)] at ht; cases ht
    · rw [hr p (List.mem_of_getElem? hi)] at ht; cases ht
    · rw [hld x p off hx] at ht; cases ht
  | .phantom .., _, _, hv, _, _, _, _ => hv.elim

/-- `Tree.KSpec.of_localF` of the callees, whatever their caller's states. -/
theorem Tree.KSpec.of_localFKids {σ : Val} : ∀ (cs : List Call) (ks : List Tree), Tree.KidsValid P rdm σ cs ks →
    Tree.EveryKids (fun f σ => NodeKF P tk f σ (spF f σ) (feF f σ)) ks → ∀ H sp,
      Tree.KSpecKids P tk H sp cs ks (KDec.atKids spF feF ks)
  | [], [], _, _, _, _ => by rw [KDec.atKids, Tree.KSpecKids]; trivial
  | c :: cs, k :: ks, ⟨_, hkv, hv⟩, hE, H, sp => by
    rw [Tree.EveryKids] at hE
    rw [KDec.atKids, Tree.KSpecKids]
    refine ⟨fun ht => ?_, Tree.KSpec.of_localFKids cs ks hv hE.2 H sp⟩
    simp only [ht, ↓reduceIte] at hkv
    exact Tree.KSpec.of_localF k hkv hE.1 H _ _
  | [], _ :: _, hv, _, _, _ => hv.elim
  | _ :: _, [], hv, _, _, _ => hv.elim
end

/-- **A valid tree whose nodes are decorated on their own by `spF`, `feF` has spec states on any cells**, with no
heap states. -/
theorem Tree.KSpecOn.of_localF {own : K → Prop} {t : Tree} {args rets : List E} (hv : t.Valid P rdm args rets)
    (hE : t.Every (fun f σ => NodeKF P tk f σ (spF f σ) (feF f σ))) : t.KSpecOn P tk own :=
  ⟨fun _ => none, fun _ h => by simp at h, fun H _ => ⟨KDec.at spF feF t, Tree.KSpec.of_localF t hv hE H⟩⟩

end

end LeanVM.Guest.Memory
