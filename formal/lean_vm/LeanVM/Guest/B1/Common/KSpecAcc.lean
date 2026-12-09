/-
  LeanVM.Guest.B1.Common.KSpecAcc

  A subtree's spec decoration from heap states on its token accesses, at given states of its token parameters and
  returns; its composition at a node with token values but no token load of its own.
-/

module

public import LeanVM.Guest.B1.Common.KSpecOn
public import LeanVM.Guest.B1.Common.KSpecNode
public import LeanVM.Guest.Memory.RetokScope

/-!
# Spec states on a subtree's token accesses

`Tree.KSpecAcc P tk ins outs t`: heap states `Hp` at addresses `t` accesses as tokens (`Tree.accs`) such that every
total heap extending them decorates `t` with its token parameters of states `ins` and its returned tokens of states
`outs`. A callee entered with its caller's states of the call's values is what `Tree.KSpecKids` asks of it.

`Tree.KSpecAcc.nodeIO`: a node loading no token itself (`NoTokLoad`), `KNode` on a decoration `sp` whose clauses
hold at every pair of states `IO` allows, its entered callees `KSpecAcc` at its states of their calls' values, their
access sets pairwise apart: heap states on its accesses, the callees' merged (`mergeH`), one decoration for every
pair `IO` allows. `Tree.TokCover.nodeNoLoad`: such a node is covered when its entered callees are;
`Tree.TokCover.of_noLoad`: a valid tree no node of which loads a token (`NoTokLoadAt`; a `NodeK` node's,
`NodeK.noTokLoad`) is covered.
-/

namespace LeanVM.Guest.Memory

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.EndExec

@[expose] public section

/-- **Spec states of `t` on its token accesses**, at the states `ins` of its token parameters and `outs` of its
returned tokens. -/
def Tree.KSpecAcc (P : Core.Program) (tk : FnId → V → Bool) (ins outs : ℕ → KeccakState) (t : Tree) : Prop :=
  ∃ Hp : K → Option KeccakState, (∀ A, (Hp A).isSome = true → ∃ b, (b, A) ∈ t.accs P tk) ∧
    ∀ H : K → KeccakState, HExt Hp H → ∃ d, t.KSpec P tk H d ins outs

variable {P : Core.Program} {tk : FnId → V → Bool}

/-- A subtree decorated at every heap, whatever its states, has spec states on its accesses. -/
theorem Tree.KSpecAll.acc {t : Tree} (h : t.KSpecAll P tk) (ins outs : ℕ → KeccakState) :
    t.KSpecAcc P tk ins outs :=
  ⟨fun _ => none, fun _ h => by simp at h, fun H _ => let ⟨d, hd⟩ := h H; ⟨d, hd ins outs⟩⟩

/-- **The entered callees' heaps and decorations** at their caller's states of the calls' values. -/
theorem kidsKSpecAcc {rd : Reader} {σ : Val} (sp : V → KeccakState) :
    ∀ (cs : List Call) (ks : List Tree), Tree.KidsValid P rd σ cs ks →
      (∀ c k, (c, k) ∈ cs.zip ks → c.taken = true → k.KSpecAcc P tk (spAt sp c.args) (spAt sp c.rets)) →
      ∃ Hps : List (K → Option KeccakState),
        List.Forall₂ (fun Hp (k : Tree) => ∀ A, (Hp A).isSome = true → ∃ b, (b, A) ∈ k.accs P tk) Hps ks ∧
        ∀ H : K → KeccakState, (∀ Hp ∈ Hps, HExt Hp H) → ∃ ds, Tree.KSpecKids P tk H sp cs ks ds
  | [], [], _, _ => ⟨[], .nil, fun _ _ => ⟨[], by rw [Tree.KSpecKids]; trivial⟩⟩
  | c :: cs, k :: ks, ⟨_, hkv, hv⟩, hK => by
    obtain ⟨Hps, hsups, hds⟩ := kidsKSpecAcc sp cs ks hv fun c' k' h => hK c' k' (List.mem_cons_of_mem _ h)
    by_cases ht : c.taken = true
    · obtain ⟨Hp, hsup, hd⟩ := hK c k List.mem_cons_self ht
      refine ⟨Hp :: Hps, .cons hsup hsups, fun H hH => ?_⟩
      obtain ⟨d, hd'⟩ := hd H (hH Hp List.mem_cons_self)
      obtain ⟨ds, hds'⟩ := hds H fun Hp' h => hH Hp' (List.mem_cons_of_mem _ h)
      exact ⟨d :: ds, by rw [Tree.KSpecKids]; exact ⟨fun _ => hd', hds'⟩⟩
    · refine ⟨(fun _ => none) :: Hps, .cons (fun _ h => by simp at h) hsups, fun H hH => ?_⟩
      obtain ⟨ds, hds'⟩ := hds H fun Hp' h => hH Hp' (List.mem_cons_of_mem _ h)
      exact ⟨KDec.none :: ds, by rw [Tree.KSpecKids]; exact ⟨fun h => absurd h ht, hds'⟩⟩
  | [], _ :: _, hv, _ => hv.elim
  | _ :: _, [], hv, _ => hv.elim

/-- **Spec states of a node loading no token on its accesses**, its callees' merged, one decoration for every pair
of states `IO` allows. -/
theorem Tree.KSpecAcc.nodeIO {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} {rd : Reader}
    {args rets : List E} (hv : (Tree.node f σ bufs kids).Valid P rd args rets) {sp : V → KeccakState}
    (hn : KNode P tk f σ sp []) (IO : (ℕ → KeccakState) → (ℕ → KeccakState) → Prop)
    (hl : ∀ fn es vs, P.find? f = some fn → walk σ fn.body = .ret es vs →
      (∀ ins outs, IO ins outs → (∀ i p, fn.params[i]? = some p → tk f p = true → sp p = ins i) ∧
        (∀ i p, vs[i]? = some p → tk f p = true → sp p = outs i)) ∧
      (∀ x y, Ev.atom (.copy x y) ∈ es → tk f x = true → sp x = sp y) ∧
      (∀ x p off, Ev.atom (.load x p off) ∈ es → tk f x = false) ∧
      ∀ c k, (c, k) ∈ (calls es).zip kids → c.taken = true →
        k.KSpecAcc P tk (spAt sp c.args) (spAt sp c.rets))
    (hdis : (kids.map fun k (A : K) => ∃ b, (b, A) ∈ k.accs P tk).Pairwise
      fun o o' => ∀ A, o A → o' A → False) :
    ∃ Hp : K → Option KeccakState,
      (∀ A, (Hp A).isSome = true → ∃ b, (b, A) ∈ (Tree.node f σ bufs kids).accs P tk) ∧
      ∀ H : K → KeccakState, HExt Hp H → ∃ d, ∀ ins outs, IO ins outs →
        (Tree.node f σ bufs kids).KSpec P tk H d ins outs := by
  obtain ⟨fn, hf, -, es, vs, hw, -, -, hkv⟩ := id hv
  obtain ⟨hio, hc, hld, hk⟩ := hl fn es vs hf hw
  obtain ⟨Hps, hsups, hds⟩ := kidsKSpecAcc sp (calls es) kids hkv hk
  have hsups' : List.Forall₂ (fun Hp (o : K → Prop) => ∀ A, (Hp A).isSome = true → o A) Hps
      (kids.map fun k (A : K) => ∃ b, (b, A) ∈ k.accs P tk) := List.forall₂_map_right_iff.mpr hsups
  have hpw := disj_of_supports hsups' hdis
  have hacc : (Tree.node f σ bufs kids).accs P tk = (kids.map (Tree.accs P tk)).flatten := by
    refine accs_noLoad hv fun e he => ?_
    rw [events_node hf hw] at he
    cases e with
    | atom a =>
      cases a with
      | load d p off => exact hld d p off he
      | _ => trivial
    | _ => trivial
  refine ⟨mergeH Hps, fun A hA => ?_, fun H hH => ?_⟩
  · obtain ⟨Hp, hm, hs⟩ := mergeH_some hA
    obtain ⟨o, ho, hso⟩ := forall₂_mem_left hsups' hm
    obtain ⟨k, hk', rfl⟩ := List.mem_map.mp ho
    obtain ⟨b, hb⟩ := hso A hs
    exact ⟨b, by rw [hacc]; exact List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hk', hb⟩⟩
  · obtain ⟨ds, hds'⟩ := hds H fun Hp hm A s hA => hH A s (mergeH_of_mem hpw hm hA)
    refine ⟨.node sp [] ds, fun ins outs h => ?_⟩
    rw [Tree.KSpec]
    exact ⟨hn, fn, es, vs, hf, hw, (hio ins outs h).1, (hio ins outs h).2, hc,
      (fun x p off hx ht => by rw [hld x p off hx] at ht; cases ht), hds'⟩

/-- A callee of a valid node is paired with a call. -/
theorem kidsValid_zip_mem {rd : Reader} {σ : Val} : ∀ {cs : List Call} {ks : List Tree} {k : Tree},
    Tree.KidsValid P rd σ cs ks → k ∈ ks → ∃ c, (c, k) ∈ cs.zip ks
  | [], [], _, _, h => (List.not_mem_nil h).elim
  | c :: cs, k' :: ks, k, ⟨_, _, hv⟩, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨c, List.mem_cons_self⟩
    · obtain ⟨c', hc'⟩ := kidsValid_zip_mem hv h
      exact ⟨c', List.mem_cons_of_mem _ hc'⟩
  | [], _ :: _, _, hv, _ => hv.elim
  | _ :: _, [], _, hv, _ => hv.elim

/-- A callee of a call not taken is a phantom. -/
theorem kidsValid_zip_phantom {rd : Reader} {σ : Val} :
    ∀ {cs : List Call} {ks : List Tree} {c : Call} {k : Tree}, Tree.KidsValid P rd σ cs ks →
    (c, k) ∈ cs.zip ks → ¬ c.taken = true → ∃ g σ', k = .phantom g σ'
  | [], [], _, _, _, h, _ => by simp at h
  | c :: cs, k :: ks, c', k', ⟨_, hkv, hv⟩, h, ht => by
    rcases List.mem_cons.mp h with e | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      simp only [ht] at hkv
      exact hkv.1
    · exact kidsValid_zip_phantom hv h ht
  | [], _ :: _, _, _, hv, _, _ => hv.elim
  | _ :: _, [], _, _, hv, _, _ => hv.elim

/-- **A node loading no token is covered** when its entered callees are. -/
theorem Tree.TokCover.nodeNoLoad {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} {rd : Reader}
    {args rets : List E} (hv : (Tree.node f σ bufs kids).Valid P rd args rets)
    (hl : ∀ fn es vs, P.find? f = some fn → walk σ fn.body = .ret es vs →
      (∀ x p off, Ev.atom (.load x p off) ∈ es → tk f x = false) ∧
      ∀ c k, (c, k) ∈ (calls es).zip kids → c.taken = true → k.TokCover P tk) :
    (Tree.node f σ bufs kids).TokCover P tk := by
  obtain ⟨fn, hf, -, es, vs, hw, -, -, hkv⟩ := id hv
  obtain ⟨hld, hk⟩ := hl fn es vs hf hw
  refine tokCover_node.mpr (.inr ⟨fun e he => ?_, tokCoverKids_iff.mpr fun k hk' => ?_⟩)
  · rw [events_node hf hw] at he
    cases e with
    | atom a =>
      cases a with
      | load d p off => exact hld d p off he
      | _ => trivial
    | _ => trivial
  · obtain ⟨c, hc⟩ := kidsValid_zip_mem hkv hk'
    by_cases ht : c.taken = true
    · exact hk c k hc ht
    · obtain ⟨g, σ', rfl⟩ := kidsValid_zip_phantom hkv hc ht
      rw [Tree.TokCover]; trivial

/-- **A node loading no token**, on its path. -/
def NoTokLoadAt (P : Core.Program) (tk : FnId → V → Bool) (f : FnId) (σ : Val) : Prop :=
  ∀ fn es vs, P.find? f = some fn → walk σ fn.body = .ret es vs →
    ∀ x p off, Ev.atom (.load x p off) ∈ es → tk f x = false

theorem noTokLoad_of_path {f : FnId} {σ : Val} {fn : Fn} {es : List Ev} {vs : List V} (hf : P.find? f = some fn)
    (hw : walk σ fn.body = .ret es vs) (h : NoTokLoadAt P tk f σ) {bufs : List ℕ} {kids : List Tree} :
    ∀ e ∈ (Tree.node f σ bufs kids).events P, NoTokLoad (tk f) e := by
  intro e he
  rw [events_node hf hw] at he
  cases e with
  | atom a =>
    cases a with
    | load d p off => exact h fn es vs hf hw d p off he
    | _ => trivial
  | _ => trivial

/-- A node decorated on its own loads no token. -/
theorem NodeK.noTokLoad {f : FnId} {σ : Val} (h : NodeK P tk f σ) : NoTokLoadAt P tk f σ :=
  fun fn es vs hf hw x p off hx => let ⟨_, _, hl⟩ := h; (hl fn es vs hf hw).2.2.2 x p off hx

mutual
/-- **A valid tree no node of which loads a token is covered.** -/
theorem Tree.TokCover.of_noLoad {rd : Reader} : ∀ (t : Tree) {args rets : List E}, t.Valid P rd args rets →
    t.Every (NoTokLoadAt P tk) → t.TokCover P tk
  | .node f σ b ks, _, _, ⟨fn, hf, _, es, vs, hw, _, _, hkv⟩, hE => by
    rw [Tree.every_node] at hE
    exact tokCover_node.mpr
      (.inr ⟨noTokLoad_of_path hf hw hE.1, Tree.TokCover.of_noLoadKids (calls es) ks hkv hE.2⟩)
  | .phantom .., _, _, hv, _ => hv.elim

/-- `Tree.TokCover.of_noLoad` of the callees. -/
theorem Tree.TokCover.of_noLoadKids {rd : Reader} {σ : Val} : ∀ (cs : List Call) (ks : List Tree),
    Tree.KidsValid P rd σ cs ks → Tree.EveryKids (NoTokLoadAt P tk) ks → Tree.TokCoverKids P tk ks
  | [], [], _, _ => by rw [Tree.TokCoverKids]; trivial
  | c :: cs, k :: ks, ⟨_, hkv, hv⟩, hE => by
    rw [Tree.EveryKids] at hE
    rw [Tree.TokCoverKids]
    refine ⟨?_, Tree.TokCover.of_noLoadKids cs ks hv hE.2⟩
    by_cases ht : c.taken = true
    · simp only [ht, ↓reduceIte] at hkv
      exact Tree.TokCover.of_noLoad k hkv hE.1
    · simp only [ht] at hkv
      obtain ⟨⟨_, _, rfl⟩, -⟩ := hkv
      rw [Tree.TokCover]; trivial
  | [], _ :: _, hv, _ => hv.elim
  | _ :: _, [], hv, _ => hv.elim
end

end

end LeanVM.Guest.Memory
