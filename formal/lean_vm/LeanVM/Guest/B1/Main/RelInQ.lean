/-
  LeanVM.Guest.B1.Main.RelInQ

  `Program.RelIn` by a tree each of whose nodes satisfies a predicate, along a path, and the
  bounded completeness it gives a pure function with that predicate on its tree.
-/

module

public import LeanVM.Guest.Budget.Bounded
public import LeanVM.Guest.Exact.Every
public import LeanVM.Guest.Memory.Retemp
import LeanVM.Guest.Memory.LiftPure
import LeanVM.Guest.Memory.GuestFresh

/-!
# Loads by region, every node satisfying `Q`

`Program.RelInQ P rd R Q f args rets` is `Program.RelIn` by a tree with `t.Every Q`, built along a
path by `relInQ_of_walk` (the node's `Q` and its entered callees'). A predicate reading no
temporary survives the re-choice of temporaries (`every_retemp`), so a pure function loading the
caller's words is complete within its bound by such a tree (`completeAtDTB_of_relInQ`, the
predicate form of `completeAtDTB_of_relIn`).
-/

namespace LeanVM.Guest.Memory

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core

@[expose] public section

/-- **`Program.RelIn` by a tree every node of which satisfies `Q`.** -/
def _root_.LeanVM.Guest.Core.Program.RelInQ (P : Core.Program) (rd : Reader) (R : ℕ → Prop)
    (Q : FnId → Val → Prop) (f : FnId) (args rets : List E) : Prop :=
  ∃ t : Tree, t.name = f ∧ t.Valid P rd args rets ∧ t.BufsOk P ∧ t.LoadsR P R ∧ t.Every Q

variable {P : Core.Program} {rd : Reader} {σ : Val} {R : ℕ → Prop} {Q : FnId → Val → Prop}

theorem _root_.LeanVM.Guest.Core.Program.RelInQ.relIn {f : FnId} {args rets : List E}
    (h : P.RelInQ rd R Q f args rets) : P.RelIn rd R f args rets :=
  let ⟨t, hn, hv, hb, hl, _⟩ := h
  ⟨t, hn, hv, hb, hl⟩

/-- The callees of the frames `cs`, each entered `RelInQ`. -/
theorem kids_of_relInQ : ∀ cs : List Call,
    (∀ c ∈ cs, c.taken = false → P.Takes c.f c.args.length = true) →
    (∀ c ∈ cs, c.taken = true → P.RelInQ rd R Q c.f (c.args.map σ) (c.rets.map σ)) →
    ∃ ks, Tree.KidsValid P rd σ cs ks ∧ Tree.BufsOkKids P ks ∧ Tree.LoadsRKids P R ks ∧
      Tree.EveryKids Q ks
  | [], _, _ => ⟨[], by simp [Tree.KidsValid], by rw [Tree.BufsOkKids]; trivial,
      by rw [Tree.LoadsRKids]; trivial, by rw [Tree.EveryKids]; trivial⟩
  | c :: cs, hw, hc => by
      obtain ⟨ks, hv, hb, hl, he⟩ := kids_of_relInQ cs (fun c' h => hw c' (List.mem_cons_of_mem _ h))
        (fun c' h => hc c' (List.mem_cons_of_mem _ h))
      by_cases ht : c.taken = true
      · obtain ⟨k, hn, hkv, hkb, hkl, hke⟩ := hc c List.mem_cons_self ht
        refine ⟨k :: ks, ⟨hn, by rw [ite_eq_left ht]; exact hkv, hv⟩,
          by rw [Tree.BufsOkKids]; exact ⟨hkb, hb⟩, by rw [Tree.LoadsRKids]; exact ⟨hkl, hl⟩,
          by rw [Tree.EveryKids]; exact ⟨hke, he⟩⟩
      · obtain ⟨σ', hph⟩ := phantom_of_takes (P := P) (f := c.f) (ws := c.args.map σ)
          (by rw [List.length_map]; exact hw c List.mem_cons_self (by simpa using ht))
        refine ⟨.phantom c.f σ' :: ks, ⟨rfl, by rw [ite_eq_right ht]; exact ⟨⟨_, _, rfl⟩, hph⟩, hv⟩,
          by rw [Tree.BufsOkKids, Tree.BufsOk]; exact ⟨trivial, hb⟩,
          by rw [Tree.LoadsRKids, Tree.LoadsR]; exact ⟨trivial, hl⟩,
          by rw [Tree.EveryKids]; exact ⟨Tree.every_phantom, he⟩⟩

/-- **`RelInQ` along a path**: `relIn_of_walk` with the node's `Q` and its callees' trees'. -/
theorem relInQ_of_walk (hP : P.Wf) {f : FnId} {args rets : List E} {fn : Fn}
    {es : List Ev} {vs : List V} (hf : P.find? f = some fn) (hp : fn.params.map σ = args)
    (hw : walk σ fn.body = .ret es vs) (hr : vs.map σ = rets) (hes : ∀ e ∈ es, e.Holds rd σ)
    (hload : ∀ A ∈ loadAddrs σ es, ∃ i, A = addressOfIndex i ∧ R i) (hQ : Q f σ)
    (hk : ∀ c ∈ calls es, c.taken = true → P.RelInQ rd R Q c.f (c.args.map σ) (c.rets.map σ)) :
    P.RelInQ rd R Q f args rets := by
  obtain ⟨ks, hkv, hkb, hkl, hke⟩ := kids_of_relInQ (calls es)
    (takes_of_calls hP (List.mem_of_find?_eq_some hf) hw) hk
  refine ⟨.node f σ (allocs σ es) ks, rfl, ⟨fn, hf, hp, es, vs, hw, hr, hes, hkv⟩, ?_, ?_,
    Tree.every_node.mpr ⟨hQ, hke⟩⟩
  · rw [Tree.BufsOk, events_node hf hw]
    exact ⟨rfl, hkb⟩
  · rw [Tree.LoadsR, events_node hf hw]
    exact ⟨hload, hkl⟩

variable {fs : FnId → ℕ} {ν : ℕ → FnId → Val → V → E}

mutual
/-- **A predicate reading no temporary survives their re-choice.** -/
theorem every_retemp (hQ : ∀ f σ σ', (∀ v, v ∉ P.temps f → σ' v = σ v) → Q f σ → Q f σ') :
    ∀ (t : Tree) (pos : ℕ × ℕ), t.Every Q → (t.retemp P fs ν pos).Every Q
  | .node f σ bufs kids, pos, h => by
    rw [Tree.every_node] at h
    rw [retemp_node, Tree.every_node]
    exact ⟨hQ f σ _ (fun v hv => by rw [retempVal, ite_eq_right hv]) h.1,
      everyKids_retemp hQ _ kids h.2⟩
  | .phantom f σ, pos, _ => by rw [retemp_phantom]; exact Tree.every_phantom

/-- `every_retemp` for the callees. -/
theorem everyKids_retemp (hQ : ∀ f σ σ', (∀ v, v ∉ P.temps f → σ' v = σ v) → Q f σ → Q f σ') :
    ∀ (ps : List (ℕ × ℕ)) (ks : List Tree), Tree.EveryKids Q ks →
      Tree.EveryKids Q (Tree.retempKids P fs ν ps ks)
  | _, [], h => by rw [retempKids_nil]; exact h
  | [], k :: ks, h => by rw [Tree.retempKids]; exact h
  | p :: ps, k :: ks, h => by
    rw [Tree.EveryKids] at h
    rw [retempKids_cons, Tree.EveryKids]
    exact ⟨every_retemp hQ k p h.1, everyKids_retemp hQ ps ks h.2⟩
end

end
end LeanVM.Guest.Memory

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **`completeAtDTB_of_relIn` with a node predicate**: a pure function loading the caller's
words by trees every node of which satisfies `Q`, a predicate reading no temporary, is complete
within `B` by such a tree. -/
theorem completeAtDTB_of_relInQ {S : List FnId} (hS : coreProgram.PureIn S) {g : FnId}
    (hg : g ∈ S) {κ : ℕ} {Lin : Layout} {args rets : List E} {B : ℕ} {Q : FnId → Val → Prop}
    (hQ : ∀ f σ σ', (∀ v, v ∉ coreProgram.temps f → σ' v = σ v) → Q f σ → Q f σ')
    (hB : ∀ (rd : Reader) (t : Tree) (rets' : List E), t.name = g →
      t.Valid coreProgram rd args rets' → t.BufsOk coreProgram → t.total fs ≤ B)
    (h : ∀ rd, LowDef κ rd → MemL rd Lin → coreProgram.RelInQ rd (RegionL Lin) Q g args rets) :
    CompleteAtDTB fs cert κ g Lin args (Returns rets) (fun t => t.Every Q) B := by
  intro fp
  classical
  by_cases hex : ∃ rd1, LowDef κ rd1 ∧ MemL rd1 Lin
  swap
  · refine ⟨0, [], rets, [], Nat.zero_le _, ⟨rfl, rfl⟩, by simp [Within], disj_nil,
      fun rd hl hL => absurd ⟨rd, hl, ?_⟩ hex⟩
    simpa using hL
  obtain ⟨rd1, hl1, hL1⟩ := hex
  obtain ⟨t, hn, hv, hb, hlr, hQt⟩ := h _ (Lift.lowLin_low (Lin := Lin) hl1) (Lift.lowLin_memL hL1)
  refine ⟨t.total fs, [], rets, [], hB _ t rets hn hv hb, ⟨rfl, rfl⟩, by simp [Within], disj_nil,
    fun rd hl hL => ?_⟩
  have hL' : MemL rd Lin := by simpa using hL
  have hp := placed_of_pure (fs := fs) (cert := cert) hS t hv hb (hn ▸ hg)
    (fp, fp + t.block fs coreProgram.loop)
  have hdef : ∀ A, (Lift.lowLin rd1 κ Lin A).isSome → (rd A).isSome := by
    intro A hA
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hA
    obtain ⟨i, rfl, hi | hi⟩ := B1.Main.restrict_supp' rd1 _ _ _ hv
    · rw [B1.Main.memL_agree hL' hL1 i hi, ← B1.Main.restrict_of (rd := rd1)
        (S := fun i => RegionL Lin i ∨ i < 2 ^ κ) ⟨i, rfl, Or.inl hi⟩]
      exact Option.isSome_iff_exists.mpr ⟨v, hv⟩
    · exact hl i hi
  have hag : ∀ i, RegionL Lin i ∨ t.Data coreProgram fs cert (fp, fp + t.block fs coreProgram.loop) i →
      rd (addressOfIndex i) = Lift.lowLin rd1 κ Lin (addressOfIndex i) := by
    intro i hi
    refine hi.elim (fun hi => ?_) fun hd => (not_data_of_pure hS t hv hb (hn ▸ hg) _ i hd).elim
    rw [Lift.lowLin, B1.Main.restrict_of ⟨i, rfl, Or.inl hi⟩, B1.Main.memL_agree hL' hL1 i hi]
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := transfer (rd := rd) coreProgram_fresh
    (LowDef.table_eq hl (Lift.lowLin_low hl1) :) hdef hv hp
    (loadsIn_of_loadsR t _ _ hlr) hag
  refine ⟨_, ⟨h1.trans hn, h2, h3 hb, ?_, h5, ?_, fun i hi => ?_⟩,
    every_retemp hQ t _ hQt⟩ <;> rw [block_retemp]
  · exact h4
  · exact h6
  · obtain ⟨q, hq, _⟩ := hi; simp at hq

end
end LeanVM.Guest.B1
