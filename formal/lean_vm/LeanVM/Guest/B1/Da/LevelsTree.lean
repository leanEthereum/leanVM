/-
  LeanVM.Guest.B1.Da.LevelsTree

  `da_levels`' pair hashes at every node of a valid tree of it, on the tree's memory.
-/

module

public import LeanVM.Guest.B1.Da.LevelsKeccak
public import LeanVM.Guest.B1.Common.KSpecLocal
public import LeanVM.Guest.B1.Common.LoopEvery
public import LeanVM.Guest.B1.Tables.FlatAt

/-!
# `da_levels`' tree, node by node

A specialization's body (`dlTopOk`, by the kernel) is flat: its calls are its level loops `lvl < k`, each on `1`,
`g^(2^(k - lvl - 1))` and the tree. A level loop calls only itself (`dlLoopsOk`), so each of its iterations runs at a
counter `g^p`, `p < 2^(k - lvl - 1)`, on the tree (`loop_every`), where the tree's memory gives its pair hash's cells
(`da_levels_loop_pairM`). `dl_every`: every node of a valid tree of a specialization over the levels of a tree in
memory is one of its functions (`DlD`), a level loop writing its pair's digest.
-/

namespace LeanVM.Guest.B1.Da

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Guest.B1.Digest LeanVM.Protocol.Verifier

@[expose] public section

/-- A node of `da_levels`' trees: a specialization or a level loop, a loop's pair hash writing its digest. -/
def DlD (f : FnId) (σ : Val) : Prop :=
  (f ∈ dlTab.map (·.2.1) ∨ ∃ e ∈ dlMem, e.1 = f) ∧ ∀ k lvl b, (f, k, lvl, b) ∈ dlMem →
    HashesPair (σ (.n b)) (σ (.n (b + 1))) (σ (.n (b + 2))) (σ (.n (b + 3))) (σ (.n (b + 8))) (σ (.n (b + 9)))

/-- A specialization's calls: level `lvl`'s loop on `1`, `g^(2^(k - lvl - 1))` and the tree. -/
def dlTopCalls (k : ℕ) (loops : List FnId) : List (Option V × FnId × List V × List V) :=
  (List.range k).map fun l => (some (.n (5 * l + 3)), loops.getD l 0, [.n (5 * l + 4), .n (5 * l + 5), .n 0], [])

/-- A statement other than a dispatch. -/
def notDispatchB : Stmt → Bool
  | .dispatch .. => false
  | _ => true

/-- **A specialization's body, checked**: flat, its calls the level loops' (`dlTopCalls`), their constant arguments,
each loop the entry of its depth and level in `dlMem`. -/
noncomputable def dlTopOk (k : ℕ) : Bool :=
  match coreProgram.find? (daLevelsName k) with
  | some fn => match splitRet fn.body with
    | some (P, _) => P.all Core.Stmt.flat && P.all notDispatchB && decide (fn.params = [.n 0]) &&
      decide (P.filterMap Main.Stmt.callS = dlTopCalls k (dlEntry k).2.2.2) &&
      (List.range k).all fun l => (atomsIn P).any (isConstAt (.n (5 * l + 4)) 1 0) &&
        (atomsIn P).any (isConstPowAt (.n (5 * l + 5)) (2 ^ (k - l - 1))) &&
        dlMem.any fun e => e.1 == (dlEntry k).2.2.2.getD l 0 && e.2.1 == k && e.2.2.1 == l
    | none => false
  | none => false

theorem dl_top_ok : dlTopOk 5 = true ∧ dlTopOk 7 = true := by decide +kernel

/-- **The level loops, checked**: each of its shape, its block calling nothing, on three parameters. -/
noncomputable def dlLoopsOk : Bool :=
  dlMem.all fun e => match coreProgram.find? e.1 with
    | some fn => (loopShape fn none).isSome && (Stmt.blockCallees (loopBody fn)).isEmpty &&
      decide (fn.params = [.n 0, .n 1, .n 2])
    | none => false

theorem dl_loops_ok : dlLoopsOk = true := by decide +kernel

theorem dlMem_unique : dlMem.Pairwise fun a b => a.1 ≠ b.1 := by decide

theorem pairwise_fst_eq {α β : Type} : ∀ {L : List (α × β)}, L.Pairwise (fun a b => a.1 ≠ b.1) →
    ∀ {e e' : α × β}, e ∈ L → e' ∈ L → e.1 = e'.1 → e = e'
  | a :: l, hp, e, e', he, he', h => by
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.mp he with h1 | hm <;> rcases List.mem_cons.mp he' with h2 | hm'
    · rw [h1, h2]
    · rw [h1] at h; exact absurd h (hp.1 _ hm')
    · rw [h2] at h; exact absurd h.symm (hp.1 _ hm)
    · exact pairwise_fst_eq hp.2 hm hm' h

theorem dlMem_eq {e e' : FnId × ℕ × ℕ × ℕ} (he : e ∈ dlMem) (he' : e' ∈ dlMem) (h : e.1 = e'.1) : e = e' :=
  pairwise_fst_eq dlMem_unique he he' h

variable {rdm : Reader}

/-- **A level loop's iterations write their pairs' digests**, the loop of depth `k` and level `lvl`, entered on the
tree's memory. -/
theorem dl_loop_every {f : FnId} {k lvl b : ℕ} (he : (f, k, lvl, b) ∈ dlMem) {tree : E} {leaves : List (E × E)}
    (hlen : leaves.length = 2 ^ k) (hmem : TreeMem rdm tree k leaves) {t : Tree} {rets : List E}
    (hv : t.Valid coreProgram rdm [1, gen ^ 2 ^ (k - lvl - 1), tree] rets) (hn : t.name = f) : t.Every DlD := by
  have hl := List.all_eq_true.mp dl_loops_ok _ he
  simp only at hl
  rcases hf : coreProgram.find? f with _ | fn
  · rw [hf] at hl; cases hl
  rw [hf] at hl
  simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at hl
  obtain ⟨⟨hs, hnc⟩, hps⟩ := hl
  have hm : 0 < 2 ^ (k - lvl - 1) := Nat.two_pow_pos _
  have hL := loop_every (rd := rdm) hf (loopShape_body hs) hnc hps t hv hn 0 hm (by rw [pow_zero])
  refine ((hL.and (every_paths hv)).mono fun g σ hgσ => ?_)
  obtain ⟨⟨hg, q, hq, h0, -, h2⟩, hp⟩ := hgσ
  subst hg
  refine ⟨Or.inr ⟨_, he, rfl⟩, fun k' lvl' b' he' => ?_⟩
  obtain ⟨rfl, rfl, rfl⟩ : k' = k ∧ lvl' = lvl ∧ b' = b := by
    have := dlMem_eq he' he rfl
    simp only [Prod.mk.injEq] at this
    exact ⟨this.2.1, this.2.2.1, this.2.2.2⟩
  obtain ⟨es, vs, hw, hes⟩ := hp fn hf
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h2
  exact da_levels_loop_pairM he hf hw hes hlen (by rw [h2]; exact hmem) h0 hq

/-- **A specialization's tree writes its pairs' digests**: every node of a valid tree of `da_levels` at depth `k`
on the levels of a tree in memory at its argument. -/
theorem dl_every {k : ℕ} (hk : k = 5 ∨ k = 7) {tree : E} {leaves : List (E × E)} (hlen : leaves.length = 2 ^ k)
    (hmem : TreeMem rdm tree k leaves) {t : Tree} {rets : List E} (hv : t.Valid coreProgram rdm [tree] rets)
    (hn : t.name = daLevelsName k) : t.Every DlD := by
  have hok : dlTopOk k = true := by rcases hk with rfl | rfl; exacts [dl_top_ok.1, dl_top_ok.2]
  have hkt : (dlEntry k).2.1 = daLevelsName k := by rcases hk with rfl | rfl <;> rfl
  unfold dlTopOk at hok
  rcases hf : coreProgram.find? (daLevelsName k) with _ | fn
  · rw [hf] at hok; cases hok
  rw [hf] at hok
  simp only at hok
  rcases hsr : splitRet fn.body with _ | ⟨P, rv⟩
  · rw [hsr] at hok; cases hok
  rw [hsr] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hflat, hnd⟩, hps⟩, hcs⟩, hl⟩ := hok
  replace hl := fun l (h : l < k) => List.all_eq_true.mp hl l (List.mem_range.mpr h)
  simp only [Bool.and_eq_true] at hl
  match t, hv, hn with
  | .node g σ bufs kids, hv, hn =>
  simp only [Tree.name] at hn
  subst hn
  obtain ⟨fn', hf', hpm, es, vs, hw, -, hes, hkv⟩ := hv
  rw [hf] at hf'
  cases hf'
  rw [hps] at hpm
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hpm
  have hdo : ∀ s ∈ P, DispOk σ s := fun s hs => by
    have := List.all_eq_true.mp hnd s hs
    cases s <;> trivial
  rw [splitRet_eq hsr, walk_flat σ rv P hflat hdo, Out.ret.injEq] at hw
  obtain ⟨rfl, -⟩ := hw
  have hat : ∀ a ∈ atomsIn P, a.Holds rdm σ := fun a ha => by
    obtain ⟨s, hs, hsa⟩ := List.mem_filterMap.mp ha
    cases s with
    | atom a' =>
      simp only [Option.some.injEq] at hsa
      subst hsa
      exact hes (.atom a') (List.mem_flatMap.mpr ⟨_, hs, by simp [flEvs, Main.slEvs]⟩)
    | _ => simp at hsa
  have hcalls : calls (P.flatMap (flEvs σ)) = (dlTopCalls k (dlEntry k).2.2.2).map (Main.mkCall σ) := by
    rw [(flat_parts σ P hflat).2.2.2.1, ← hcs]
    congr 1
    refine List.filterMap_congr fun s hs => ?_
    have := List.all_eq_true.mp hnd s hs
    cases s <;> first | rfl | simp [notDispatchB] at this
  rw [hcalls] at hkv
  rw [Tree.every_node]
  refine ⟨⟨Or.inl (List.mem_map.mpr ⟨dlEntry k, ?_, hkt⟩), fun k' lvl b he => ?_⟩, ?_⟩
  · rcases hk with rfl | rfl <;> decide
  · have hne : ∀ e ∈ dlMem, e.1 ≠ daLevelsName k := by rcases hk with rfl | rfl <;> decide
    exact absurd rfl (hne _ he)
  · refine everyKids_of_calls _ kids hkv fun c hc ht k' rets' hkn hkv' => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
    obtain ⟨l, hlk, rfl⟩ := List.mem_map.mp hx
    rw [List.mem_range] at hlk
    obtain ⟨⟨h4, h5⟩, hm⟩ := hl l hlk
    obtain ⟨e, he, he'⟩ := List.any_eq_true.mp hm
    simp only [Bool.and_eq_true, beq_iff_eq] at he'
    obtain ⟨⟨h1, h2⟩, h3⟩ := he'
    obtain ⟨f', k'', lvl', b'⟩ := e
    simp only at h1 h2 h3
    rw [h2, h3] at he
    have e4 := const_sound h4 hat
    have e5 := constPow_sound h5 hat (by
      have : 2 ^ (k - l - 1) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega)
    simp only [Main.mkCall, List.map_cons, List.map_nil, e4, e5, hpm, word_one] at hkv'
    exact dl_loop_every he hlen hmem hkv' (by rw [hkn, h1]; rfl)

end
end LeanVM.Guest.B1.Da
