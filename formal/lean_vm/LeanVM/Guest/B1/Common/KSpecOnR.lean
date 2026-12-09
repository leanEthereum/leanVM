/-
  LeanVM.Guest.B1.Common.KSpecOnR

  Spec states of a tree on given cells whose decoration also meets a property, composed at a node without token
  values from its callees'.
-/

module

public import LeanVM.Guest.B1.Common.KSpecOn

/-!
# Spec states with a property of the decoration

`Tree.KSpecOnR P tk own R t`: `Tree.KSpecOn`, the decoration at each extending heap also meeting `R` (for instance
that its free entries are the honest pushes). `Tree.KSpecOn.toR`: when every decoration of `t` meets `R`.
`Tree.KSpecOnR.node`: a node without token values, `KNode` without states, from its callees' on pairwise disjoint
cells: its decoration is `.node (fun _ => zeroState) [] ds`, each `ds` entry meeting its callee's property.
-/

namespace LeanVM.Guest.Memory

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.EndExec

@[expose] public section

/-- **Spec states of `t` on the cells `own`, the decoration meeting `R`.** -/
def Tree.KSpecOnR (P : Core.Program) (tk : FnId → V → Bool) (own : K → Prop) (R : KDec → Prop) (t : Tree) : Prop :=
  ∃ Hp : K → Option KeccakState, (∀ A, (Hp A).isSome = true → own A) ∧
    ∀ H : K → KeccakState, HExt Hp H → ∃ d, (∀ ins outs, t.KSpec P tk H d ins outs) ∧ R d

variable {P : Core.Program} {tk : FnId → V → Bool}

theorem Tree.KSpecOnR.toOn {own : K → Prop} {R : KDec → Prop} {t : Tree} (h : t.KSpecOnR P tk own R) :
    t.KSpecOn P tk own :=
  let ⟨Hp, hs, hd⟩ := h
  ⟨Hp, hs, fun H hH => let ⟨d, hd', _⟩ := hd H hH; ⟨d, hd'⟩⟩

/-- **Spec states with `R`, every decoration of the tree meeting `R`.** -/
theorem Tree.KSpecOn.toR {own : K → Prop} {R : KDec → Prop} {t : Tree} (h : t.KSpecOn P tk own)
    (hR : ∀ H d, (∀ ins outs, t.KSpec P tk H d ins outs) → R d) : t.KSpecOnR P tk own R :=
  let ⟨Hp, hs, hd⟩ := h
  ⟨Hp, hs, fun H hH => let ⟨d, hd'⟩ := hd H hH; ⟨d, hd', hR H d hd'⟩⟩

theorem Tree.KSpecOnR.mono {own own' : K → Prop} {R R' : KDec → Prop} {t : Tree} (h : t.KSpecOnR P tk own R)
    (hs : ∀ A, own A → own' A) (hR : ∀ d, R d → R' d) : t.KSpecOnR P tk own' R' :=
  let ⟨Hp, hsup, hd⟩ := h
  ⟨Hp, fun A hA => hs A (hsup A hA), fun H hH => let ⟨d, hd', hr⟩ := hd H hH; ⟨d, hd', hR d hr⟩⟩

/-- **The callees' heaps and decorations, each meeting its callee's property** (`ors`: each callee's cells and
property). -/
theorem kidsKSpecOnR {rd : Reader} {σ : Val} (sp : V → KeccakState) :
    ∀ (cs : List Call) (ks : List Tree) (ors : List ((K → Prop) × (KDec → Prop))), Tree.KidsValid P rd σ cs ks →
      List.Forall₂ (fun k o => k.KSpecOnR P tk o.1 o.2) ks ors →
      ∃ Hps : List (K → Option KeccakState),
        List.Forall₂ (fun Hp (o : K → Prop) => ∀ A, (Hp A).isSome = true → o A) Hps (ors.map Prod.fst) ∧
        ∀ H : K → KeccakState, (∀ Hp ∈ Hps, HExt Hp H) →
          ∃ ds, Tree.KSpecKids P tk H sp cs ks ds ∧ List.Forall₂ (fun o d => o.2 d) ors ds
  | [], [], [], _, _ => ⟨[], .nil, fun _ _ => ⟨[], by rw [Tree.KSpecKids]; trivial, .nil⟩⟩
  | c :: cs, k :: ks, o :: os, ⟨_, _, hv⟩, .cons hk hks => by
    obtain ⟨Hp, hsup, hd⟩ := hk
    obtain ⟨Hps, hsups, hds⟩ := kidsKSpecOnR sp cs ks os hv hks
    refine ⟨Hp :: Hps, .cons hsup hsups, fun H hH => ?_⟩
    obtain ⟨d, hd', hR⟩ := hd H (hH Hp List.mem_cons_self)
    obtain ⟨ds, hds', hRs⟩ := hds H fun Hp' h => hH Hp' (List.mem_cons_of_mem _ h)
    exact ⟨d :: ds, by rw [Tree.KSpecKids]; exact ⟨fun _ => hd' _ _, hds'⟩, .cons hR hRs⟩
  | [], _ :: _, _, hv, _ => hv.elim
  | _ :: _, [], _, hv, _ => hv.elim
  | [], [], _ :: _, _, h => nomatch h
  | _ :: _, _ :: _, [], _, h => nomatch h

/-- **Spec states with properties of a node without token values** from its callees', on pairwise disjoint cells
within `own`: the node's decoration has no states and no entries, its callees' meeting their properties. -/
theorem Tree.KSpecOnR.node {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} {rd : Reader} {args rets : List E}
    (hv : (Tree.node f σ bufs kids).Valid P rd args rets) (htk : ∀ v, tk f v = false)
    (hn : KNode P tk f σ (fun _ => zeroState) []) {own : K → Prop} (ors : List ((K → Prop) × (KDec → Prop)))
    (hk : List.Forall₂ (fun k o => k.KSpecOnR P tk o.1 o.2) kids ors) (hdis : OwnDisj (ors.map Prod.fst))
    (hsub : ∀ o ∈ ors, ∀ A, o.1 A → own A) :
    (Tree.node f σ bufs kids).KSpecOnR P tk own
      fun d => ∃ ds, d = .node (fun _ => zeroState) [] ds ∧ List.Forall₂ (fun o d => o.2 d) ors ds := by
  obtain ⟨fn, hf, -, es, vs, hw, -, -, hkv⟩ := hv
  obtain ⟨Hps, hsups, hds⟩ := kidsKSpecOnR (fun _ => zeroState) (calls es) kids ors hkv hk
  have hpw := disj_of_supports hsups hdis
  refine ⟨mergeH Hps, fun A hA => ?_, fun H hH => ?_⟩
  · obtain ⟨Hp, hm, hs⟩ := mergeH_some hA
    obtain ⟨o, ho, hso⟩ := forall₂_mem_left hsups hm
    obtain ⟨o', ho', rfl⟩ := List.mem_map.mp ho
    exact hsub o' ho' A (hso A hs)
  · obtain ⟨ds, hds', hRs⟩ := hds H fun Hp hm A s hA => hH A s (mergeH_of_mem hpw hm hA)
    refine ⟨.node (fun _ => zeroState) [] ds, fun ins outs => ?_, ds, rfl, hRs⟩
    rw [Tree.KSpec]
    refine ⟨hn, fn, es, vs, hf, hw, ?_, ?_, ?_, ?_, hds'⟩ <;> simp [htk]

end

end LeanVM.Guest.Memory
