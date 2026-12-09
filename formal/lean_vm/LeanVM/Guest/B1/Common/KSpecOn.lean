/-
  LeanVM.Guest.B1.Common.KSpecOn

  A subtree's spec decoration over one total heap, from heap states on the cells it owns; its composition at a node
  without token values.
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefKSpecDefs
public import LeanVM.Guest.Memory.RetokOwner
public import LeanVM.Guest.B1.Common.KSpecLocal

/-!
# Spec states on owned cells

`Tree.KSpec` reads one total heap `H` (the state of each token cell). A subtree fixes `H` only at the token cells of
its own buffers: `Tree.KSpecOn P tk own t` gives heap states `Hp` supported on the cells `own` such that every total
heap extending them decorates `t`, whatever the states of its token parameters and returns (a subtree whose root
takes and returns no token). `KSpecOn.node`: a node without token values whose callees have spec states on pairwise
disjoint cells has them on their union, the callees' heaps merged (`mergeH`).
-/

namespace LeanVM.Guest.Memory

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.EndExec

@[expose] public section

/-- A partial heap below a total one. -/
def HExt (Hp : K → Option KeccakState) (H : K → KeccakState) : Prop := ∀ A s, Hp A = some s → H A = s

/-- **Spec states of `t` on the cells `own`.** -/
def Tree.KSpecOn (P : Core.Program) (tk : FnId → V → Bool) (own : K → Prop) (t : Tree) : Prop :=
  ∃ Hp : K → Option KeccakState, (∀ A, (Hp A).isSome = true → own A) ∧
    ∀ H : K → KeccakState, HExt Hp H → ∃ d, ∀ ins outs, t.KSpec P tk H d ins outs

variable {P : Core.Program} {tk : FnId → V → Bool}

theorem Tree.KSpecOn.mono {own own' : K → Prop} {t : Tree} (h : t.KSpecOn P tk own) (hs : ∀ A, own A → own' A) :
    t.KSpecOn P tk own' :=
  let ⟨Hp, hsup, hd⟩ := h
  ⟨Hp, fun A hA => hs A (hsup A hA), hd⟩

theorem Tree.KSpecOn.phantom {own : K → Prop} {f : FnId} {σ : Val} : (Tree.phantom f σ).KSpecOn P tk own :=
  ⟨fun _ => none, fun _ h => by simp at h, fun _ _ => ⟨KDec.none, fun _ _ => by rw [Tree.KSpec]; trivial⟩⟩

/-- A subtree decorated at every heap has spec states on any cells. -/
theorem Tree.KSpecAll.toOn {own : K → Prop} {t : Tree} (h : t.KSpecAll P tk) : t.KSpecOn P tk own :=
  ⟨fun _ => none, fun _ h => by simp at h, fun H _ => h H⟩

/-- Owned cells pairwise disjoint. -/
def OwnDisj (owns : List (K → Prop)) : Prop := owns.Pairwise fun o o' => ∀ A, o A → o' A → False

/-- **The callees' heaps and decorations**: their heaps supported on their cells, and every total heap extending all
of them decorates each callee entered, from any states of the caller's values. -/
theorem kidsKSpecOn {rd : Reader} {σ : Val} (sp : V → KeccakState) :
    ∀ (cs : List Call) (ks : List Tree) (owns : List (K → Prop)), Tree.KidsValid P rd σ cs ks →
      List.Forall₂ (fun k o => k.KSpecOn P tk o) ks owns →
      ∃ Hps : List (K → Option KeccakState), List.Forall₂ (fun Hp (o : K → Prop) => ∀ A, (Hp A).isSome = true → o A)
        Hps owns ∧ ∀ H : K → KeccakState, (∀ Hp ∈ Hps, HExt Hp H) → ∃ ds, Tree.KSpecKids P tk H sp cs ks ds
  | [], [], [], _, _ => ⟨[], .nil, fun _ _ => ⟨[], by rw [Tree.KSpecKids]; trivial⟩⟩
  | c :: cs, k :: ks, o :: os, ⟨_, _, hv⟩, .cons hk hks => by
    obtain ⟨Hp, hsup, hd⟩ := hk
    obtain ⟨Hps, hsups, hds⟩ := kidsKSpecOn sp cs ks os hv hks
    refine ⟨Hp :: Hps, .cons hsup hsups, fun H hH => ?_⟩
    obtain ⟨d, hd'⟩ := hd H (hH Hp List.mem_cons_self)
    obtain ⟨ds, hds'⟩ := hds H fun Hp' h => hH Hp' (List.mem_cons_of_mem _ h)
    exact ⟨d :: ds, by rw [Tree.KSpecKids]; exact ⟨fun _ => hd' _ _, hds'⟩⟩
  | [], _ :: _, _, hv, _ => hv.elim
  | _ :: _, [], _, hv, _ => hv.elim
  | [], [], _ :: _, _, h => nomatch h
  | _ :: _, _ :: _, [], _, h => nomatch h

theorem forall₂_mem_left {α β : Type} {R : α → β → Prop} : ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 →
    ∀ {a : α}, a ∈ l1 → ∃ b ∈ l2, R a b
  | _ :: _, b :: _, .cons h hs, _, hm => by
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨b, List.mem_cons_self, h⟩
    · obtain ⟨b', hb, h'⟩ := forall₂_mem_left hs hm
      exact ⟨b', List.mem_cons_of_mem _ hb, h'⟩

theorem mergeH_some {α : Type} : ∀ {Hs : List (K → Option α)} {A : K}, (mergeH Hs A).isSome = true →
    ∃ H ∈ Hs, (H A).isSome = true
  | [], _, h => by simp [mergeH] at h
  | H :: Hs, A, h => by
    cases hH : H A with
    | some a => exact ⟨H, List.mem_cons_self, by simp [hH]⟩
    | none =>
      simp only [mergeH, hH] at h
      obtain ⟨H', hm, h'⟩ := mergeH_some h
      exact ⟨H', List.mem_cons_of_mem _ hm, h'⟩

/-- Heaps supported on pairwise disjoint cells have pairwise disjoint supports. -/
theorem disj_of_supports : ∀ {Hps : List (K → Option KeccakState)} {owns : List (K → Prop)},
    List.Forall₂ (fun Hp (o : K → Prop) => ∀ A, (Hp A).isSome = true → o A) Hps owns → OwnDisj owns →
      Hps.Pairwise fun H H' => ∀ A, H A = none ∨ H' A = none
  | [], [], .nil, _ => .nil
  | Hp :: Hps, o :: os, .cons h hs, hd => by
    rw [OwnDisj, List.pairwise_cons] at hd
    refine List.pairwise_cons.mpr ⟨fun H' hH' A => ?_, disj_of_supports hs hd.2⟩
    obtain ⟨o', ho', hsup'⟩ := forall₂_mem_left hs hH'
    cases ha : Hp A with
    | none => exact Or.inl rfl
    | some _ =>
      right
      cases hb : H' A with
      | none => rfl
      | some _ => exact (hd.1 o' ho' A (h A (by simp [ha])) (hsup' A (by simp [hb]))).elim

/-- **Spec states of a node without token values** from its callees', on pairwise disjoint cells within `own`. -/
theorem Tree.KSpecOn.node {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} {rd : Reader} {args rets : List E}
    (hv : (Tree.node f σ bufs kids).Valid P rd args rets) (htk : ∀ v, tk f v = false)
    (hn : KNode P tk f σ (fun _ => zeroState) []) {own : K → Prop} (owns : List (K → Prop))
    (hk : List.Forall₂ (fun k o => k.KSpecOn P tk o) kids owns) (hdis : OwnDisj owns)
    (hsub : ∀ o ∈ owns, ∀ A, o A → own A) : (Tree.node f σ bufs kids).KSpecOn P tk own := by
  obtain ⟨fn, hf, -, es, vs, hw, -, -, hkv⟩ := hv
  obtain ⟨Hps, hsups, hds⟩ := kidsKSpecOn (fun _ => zeroState) (calls es) kids owns hkv hk
  have hpw := disj_of_supports hsups hdis
  refine ⟨mergeH Hps, fun A hA => ?_, fun H hH => ?_⟩
  · obtain ⟨Hp, hm, hs⟩ := mergeH_some hA
    obtain ⟨o, ho, hso⟩ := forall₂_mem_left hsups hm
    exact hsub o ho A (hso A hs)
  · obtain ⟨ds, hds'⟩ := hds H fun Hp hm A s hA => hH A s (mergeH_of_mem hpw hm hA)
    refine ⟨.node (fun _ => zeroState) [] ds, fun ins outs => ?_⟩
    rw [Tree.KSpec]
    refine ⟨hn, fn, es, vs, hf, hw, ?_, ?_, ?_, ?_, hds'⟩ <;> simp [htk]

end

end LeanVM.Guest.Memory
