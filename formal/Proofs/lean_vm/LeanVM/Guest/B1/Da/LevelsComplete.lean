/-
  LeanVM.Guest.B1.Da.LevelsComplete

  `da_levels`, completely: a tree's levels in memory give each specialization's relation, its
  returns the root's cells.
-/

module

import LeanVM.Guest.B1.Da.LevelsCChk0
import LeanVM.Core.Value.Tower
import LeanVM.Guest.B1.Da.LevelsCChk1
import LeanVM.Guest.B1.Da.LevelsSound
public import LeanVM.Guest.B1.Digest.LoopComplete
import LeanVM.Guest.B1.Digest.PairComplete
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.da_levels__L
public import LeanVM.Guest.B1.Digest.Lists
public import LeanVM.Guest.B1.Digest.Steps
public import LeanVM.Guest.B1.Da.LevelsCDefs
import LeanVM.Guest.B1.Da.LevelsChk1
import LeanVM.Guest.B1.Da.LevelsChk0
import LeanVM.Guest.B1.Digest.Loops
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# `da_levels`, completely

* `lvl_block`: a level loop's block holds at every node of its level, on its evaluated valuation
  (`Fwd.ev`): its loads read the level's cells, its `KECCAK` writes the next level's node
  (`lvl_out`), and its three stores find that node in memory;
* `dl_complete`: a specialization holds, its guarded loops running to their ends
  (`guard_complete`), its returns the root's cells;
* `da_levels_complete : da_levels_complete_Spec`.
-/

namespace LeanVM.Guest.B1.Da

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest LeanVM.Guest.B1.Main LeanVM.Guest.B1.Fwd

open LeanVM.Guest.B1.LeanPcs (capPairCells)

@[expose] public section

variable {rd : Reader}

/-- `da_levels`' specializations, for a tree whose levels are in memory, hold in the core IR. -/
def da_levels_complete_Spec : Prop :=
  ∀ k, DlDepth k → ∀ (rd : Reader) (tree : E) (leaves : List LeanPcs.Digest320),
    leaves.length = 2 ^ k → TreeMem rd tree k leaves →
      coreProgram.Rel rd (daLevelsName k) [tree] (digestOdd (nodeRoot k leaves))

/-! ## A level loop -/

/-- A load among an evaluated block's atoms, no stores, reads the memory. -/
theorem good_load_of_any {S : List Atom} {w : ℕ → E} {σ : Val} {atoms : List Atom} {x p : V}
    {o : ℕ} (hS : S = []) (hg : ∀ a ∈ atoms, Good rd S w σ a) (h : atoms.any (isLoadAt x p o) = true) :
    σ x = rdAt rd (σ p) o := by
  obtain ⟨a, ha, hp⟩ := List.any_eq_true.mp h
  cases a <;> simp only [isLoadAt, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hp
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hp
  rcases (hg _ ha : Good rd S w σ (.load _ _ _)) with h | h
  · rw [hS] at h; exact absurd h (by simp)
  · exact h

theorem loopPre_mem {fn : Fn} {s : Stmt} (h : s ∈ loopPre fn) : s ∈ fn.body := by
  unfold loopPre at h
  cases hs : splitLoopF fn.body with
  | none => simp [hs] at h
  | some q =>
    obtain ⟨pre, c, g, args⟩ := q
    rw [hs] at h
    rw [(splitLoopF_eq hs).1]
    exact List.mem_append_left _ (by simpa using h)

/-- A `KECCAK` with its equations holds where its input exists and it writes its output run. -/
theorem keccak_of_good {S : List Atom} {w : ℕ → E} {σ : Val} {ins outs : List V} {f : KeccakFlags}
    {input : KeccakState} (g : Good rd S w σ (.keccak ins outs f))
    (hi : keccakInput f (cellsOf (ins.map σ)) = some input) (hp : f.place = none)
    (ho : outs.length = keccakOutCount f) : Atom.Holds rd σ (.keccak ins outs f) := by
  refine holds_of_good g ?_
  show KecSide rd σ ins outs f
  unfold KecSide
  rw [ite_eq_left ⟨Option.isSome_of_eq_some hi, hp⟩]
  exact ho

/-- **A level's atoms hold** where their equations do, the children and their node in memory. -/
theorem lvl_holds {S : List Atom} {w : ℕ → E} {σ : Val} {pa pb c0 : ℕ} (hpab : pa ≠ pb)
    (hg : ∀ a ∈ lvlAtoms pa pb c0, Good rd S w σ a) (hS : S = lvlStores pb c0)
    {l r : LeanPcs.Digest320} (hl : ReadsAt rd (σ (.n pa)) (digestOdd l))
    (hr : ReadsAt rd (σ (.n pa) * gen ^ 3) (digestOdd r))
    (hp : ReadsAt rd (σ (.n pb)) (digestOdd (nodeOf l r))) :
    ∀ a ∈ lvlAtoms pa pb c0, a.Holds rd σ := by
  obtain ⟨gld, ghint, gpure, -, gk, -⟩ := forall_lvlAtoms.mp hg
  have hpure : ∀ a ∈ lvlPure c0, a.Holds rd σ := fun a ha =>
    holds_of_pure ((by simp [lvlPure, pureB] : ∀ a ∈ lvlPure c0, pureB a = true) a ha)
      (gpure a ha)
  have left : ∀ i (hi : i < 3), LoadHolds rd (σ (.n pa)) i ((digestOdd l)[i]'hi) := fun i hi => hl i hi
  have right : ∀ i (hi : i < 3), LoadHolds rd (σ (.n pa)) (3 + i) ((digestOdd r)[i]'hi) := fun i hi =>
    (loadHolds_mul_gen_pow _ _ _ _ _).mp (hr i hi)
  -- the loads are no stores
  have hload : ∀ (d o : ℕ) (v : E), Good rd S w σ (.load (.n d) (.n pa) o) →
      LoadHolds rd (σ (.n pa)) o v → Atom.Holds rd σ (.load (.n d) (.n pa) o) := by
    intro d o v g h
    rcases (g : _ ∨ _) with g | g
    · rw [hS] at g
      simp [lvlStores, hpab] at g
    · show LoadHolds rd _ _ _
      rw [g, Digest.rdAt_of_load h]
      exact h
  have hld : ∀ a ∈ lvlLoads pa c0, a.Holds rd σ := by
    simp only [lvlLoads, List.forall_mem_cons] at gld ⊢
    obtain ⟨g0, g1, g2, g3, g4, g5, -⟩ := gld
    exact ⟨hload _ _ _ g0 (left 0 (by decide)), hload _ _ _ g1 (left 1 (by decide)),
      hload _ _ _ g2 (left 2 (by decide)), hload _ _ _ g3 (right 0 (by decide)),
      hload _ _ _ g4 (right 1 (by decide)), hload _ _ _ g5 (right 2 (by decide)), by simp⟩
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := lvl_loads hld hl hr
  -- the hinted limbs
  simp only [lvlHints, List.forall_mem_cons] at ghint
  obtain ⟨g4, g5, -⟩ := ghint
  have lo4 : σ (.n (c0 + 4)) = ofK ((σ (.n (c0 + 3))).limb 0) := g4 0 (by simp)
  have lo5 : σ (.n (c0 + 9)) = ofK ((σ (.n (c0 + 8))).limb 0) := g5 0 (by simp)
  have hpure' := hpure
  simp only [lvlPure, List.forall_mem_cons, Atom.Holds] at hpure'
  obtain ⟨e5, e6, e7, e10, e11, e12, -⟩ := hpure'
  have hass : ∀ a ∈ lvlAsserts c0, a.Holds rd σ := by
    have s4 := (split_iff (σ (.n (c0 + 3))) (σ (.n (c0 + 4)))).mpr ⟨by rw [h4]; rfl, lo4⟩
    have s5 := (split_iff (σ (.n (c0 + 8))) (σ (.n (c0 + 9)))).mpr ⟨by rw [h5]; rfl, lo5⟩
    simp only [lvlAsserts, List.forall_mem_cons, Atom.Holds]
    rw [e7, e5, e6, e12, e10, e11, word_y_inv]
    exact ⟨s4, s5, by simp⟩
  rw [h4] at lo4
  rw [h5] at lo5
  have hc := lvl_cells hpure h0 h1 h2 h3 h4 h5 lo4 lo5
  -- the `KECCAK`: its input exists
  have hk : (lvlKec c0).Holds rd σ := by
    have h := hpure
    simp only [lvlPure, List.forall_mem_cons, Atom.Holds] at h
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, e28, e29, -⟩ := h
    obtain ⟨input, hi⟩ := lvl_input hc (e28.trans word_zero) (e29.trans word_zero)
    unfold lvlKec at gk ⊢
    exact keccak_of_good gk hi rfl rfl
  have hout := lvl_out hk hc
  have hst : ∀ a ∈ lvlStores pb c0, a.Holds rd σ := by
    simp only [lvlStores, List.forall_mem_cons, Atom.Holds]
    rw [← hout] at hp
    obtain ⟨s0, s1, s2⟩ := readsAt_three.mp hp
    exact ⟨s0, s1, s2, by simp⟩
  exact forall_lvlAtoms.mpr ⟨hld, by simp [lvlHints, Atom.Holds], hpure, hass, hk, hst⟩

/-- **A level loop's block holds** at node `p` of its level. -/
theorem lvl_block {f : FnId} {fn : Fn} {k lvl : ℕ} (hl : lvl < k) (hk : k ≤ 10) {pa pb : ℕ}
    (hpab : pa ≠ pb) (hshape : loopShapeF fn f = true) (hplen : fn.params.length = 3)
    (hsub : ∀ a ∈ lvlAtoms pa pb (pb + 1), a ∈ atomsIn (loopPre fn))
    (hatoms : (loopPre fn).all (fun s => match s with | .atom _ => true | _ => false) = true)
    {c' : ℕ} (hchk : chk 3 fn.body = some c')
    (hneeds : (atomsIn (loopPre fn)).all (fun a => !needsSide a ||
      decide (a ∈ lvlAtoms pa pb (pb + 1))) = true)
    (hS : storesOf 3 fn.body = lvlStores pb (pb + 1))
    (hpa : ptrOk ((atomsIn (loopPre fn)).filter pureB) (.n pa) (.n 2) (.n 0) (off k lvl) 6 = true)
    (hpb : ptrOk ((atomsIn (loopPre fn)).filter pureB) (.n pb) (.n 2) (.n 0) (off k (lvl + 1)) 3 =
      true)
    {tree : E} {leaves : List LeanPcs.Digest320} (hlen : leaves.length = 2 ^ k)
    (hmem : TreeMem rd tree k leaves) {p : ℕ} (hp : p < 2 ^ (k - lvl - 1)) :
    LoopBlock rd fn (gen ^ p) (gen ^ 2 ^ (k - lvl - 1)) [tree] := by
  set A := atomsIn (loopPre fn) with hAdef
  set S := storesOf 3 fn.body
  let args : List E := [gen ^ p, gen ^ 2 ^ (k - lvl - 1), tree]
  let w : ℕ → E := fun _ => 0
  let σ : Val := B1.Val.ofArgs (ev rd w args fn.body)
  obtain ⟨-, -, hgs⟩ := ev_spec rd w fn.body args hchk
  have hg : ∀ a ∈ A, Good rd S w σ a := fun a ha =>
    hgs (.atom a) (loopPre_mem (Digest.atom_mem_of_atomsIn ha))
  have hpar : fn.params = [.n 0, .n 1, .n 2] := loopShapeF_params hshape hplen
  have e0 : σ (.n 0) = gen ^ p := ev_params rd _ (l := args) hchk (by simp [args])
  have e2 : σ (.n 2) = tree := ev_params rd _ (l := args) hchk (by simp [args])
  have hpure := pure_holds hg
  have hσa : σ (.n pa) = tree * gen ^ off k lvl * (gen ^ p) ^ 6 := by
    rw [ptr_sound hpa hpure (off_lt hk), e0, e2]
  have hσb : σ (.n pb) = tree * gen ^ off k (lvl + 1) * (gen ^ p) ^ 3 := by
    rw [ptr_sound hpb hpure (off_lt hk), e0, e2]
  -- the children and their node
  obtain ⟨hleft, hright⟩ := pair_reads (hmem lvl (by omega)) (pair_lt_length_treeLvl hlen hl hp)
  rw [← hσa] at hleft hright
  have hnode := (readsAt_treeCells _ _).mp (hmem (lvl + 1) (by omega)) p
    (by rw [length_treeLvl hlen _ (by omega), show k - (lvl + 1) = k - lvl - 1 by omega]; exact hp)
  rw [treeLvl_succ_getD hlen hl hp, show gen ^ (3 * p) = (gen ^ p) ^ 3 by rw [← pow_mul, mul_comm],
    ← hσb] at hnode
  have hlvl := lvl_holds hpab (w := w) (S := S) (σ := σ) (fun a ha => hg a (hsub a ha)) hS hleft hright
    hnode
  have hat : ∀ a ∈ A, a.Holds rd σ := atoms_holds hg fun a ha hns => by
    have := List.all_eq_true.mp hneeds a ha
    simp only [hns, Bool.not_true, Bool.false_or, decide_eq_true_eq] at this
    exact Or.inl (hlvl a this)
  refine ⟨σ, ?_, fun s hs => ?_⟩
  · rw [hpar]
    simp only [List.map_cons, List.map_nil]
    have e1 : σ (.n 1) = gen ^ 2 ^ (k - lvl - 1) := ev_params rd _ (l := args) hchk (by simp [args])
    rw [e0, e1, e2]
  · have := List.all_eq_true.mp hatoms s hs
    cases s <;> simp only [Bool.false_eq_true] at this
    rename_i a
    exact ⟨hat a (Digest.mem_atomsIn hs), trivial⟩

/-! ## A specialization -/

/-- **A checked specialization is complete.** -/
theorem dl_complete {k : ℕ} (hk : k ≤ 10) (hok : dlEntryOk k = true) (hcok : dlCEntryOk k = true)
    (rd : Reader) (tree : E) (leaves : List LeanPcs.Digest320) (hlen : leaves.length = 2 ^ k)
    (hmem : TreeMem rd tree k leaves) :
    coreProgram.Rel rd (daLevelsName k) [tree] (digestOdd (nodeRoot k leaves)) := by
  unfold dlEntryOk at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hok
  obtain ⟨⟨⟨⟨⟨-, hname⟩, hidx⟩, hlt⟩, hdl⟩, hloops⟩ := hok
  unfold dlCEntryOk at hcok
  simp only [Bool.and_eq_true, Option.isSome_iff_exists, List.isEmpty_iff, List.all_eq_true,
    List.mem_range] at hcok
  obtain ⟨⟨⟨⟨c', hchk⟩, hst⟩, hbody⟩, hcloops⟩ := hcok
  set e := dlEntry k
  set fn := coreProgram.getD e.2.2.1 default
  have hf := find_of_idx hlt
  rw [← hname, hidx]
  unfold dlOk at hdl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hdl
  obtain ⟨⟨hparams, -⟩, hdl⟩ := hdl
  split at hdl
  · rename_i P vs hsr
    rw [hsr] at hbody
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      Bool.or_eq_true] at hdl hbody
    obtain ⟨⟨⟨⟨⟨rfl, -⟩, hguards⟩, hr0⟩, hr1⟩, hr2⟩ := hdl
    obtain ⟨hneeds, hcalls⟩ := hbody
    have hb := splitRet_eq hsr
    let σ : Val := B1.Val.ofArgs (ev rd (fun _ => 0) [tree] fn.body)
    obtain ⟨-, -, hgs⟩ := ev_spec rd (fun _ => 0) fn.body [tree] hchk
    rw [show [tree].length = 1 from rfl, hst] at hgs
    have hg : ∀ a ∈ atomsIn P, Good rd [] (fun _ => 0) σ a := fun a ha =>
      hgs (.atom a) (by rw [hb]; exact List.mem_append_left _ (Digest.atom_mem_of_atomsIn ha))
    have e0 : σ (.n (valf% «da_levels» "tree")) = tree := ev_params rd _ (l := [tree]) hchk (by simp)
    have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    -- the root's cells
    have hroot := root_loads hlen (hmem k le_rfl)
    have hval : ∀ (x : V) (o i : ℕ) (hi : i < 3), o = 6 * 2 ^ k - 6 + i →
        (atomsIn P).any (isLoadAt x (.n (valf% «da_levels» "tree")) o) = true →
          σ x = (digestOdd (nodeRoot k leaves))[i]'hi := by
      intro x o i hi ho hx
      rw [good_load_of_any rfl hg hx, e0, ho, Digest.rdAt_of_load (hroot i hi)]
    have v0 := hval _ _ 0 (by decide) (by omega) hr0
    have v1 := hval _ _ 1 (by decide) (by omega) hr1
    have v2 := hval _ _ 2 (by decide) (by omega) hr2
    have hat : ∀ a ∈ atomsIn P, a.Holds rd σ := by
      refine atoms_holds hg fun a ha hns => ?_
      refine Or.inl ?_
      rcases hneeds a ha with ((h | h) | h) | h
      · rw [hns] at h; exact absurd h (by simp)
      all_goals
        cases a <;> simp only [isLoadAt, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq,
          beq_iff_eq] at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      · show LoadHolds rd (σ (.n (valf% «da_levels» "tree"))) _ (σ (.n (5 * k + 1)))
        rw [v0, e0, show 6 * 2 ^ k - 6 = 6 * 2 ^ k - 6 + 0 by omega]; exact hroot 0 (by decide)
      · show LoadHolds rd (σ (.n (valf% «da_levels» "tree"))) _ (σ (.n (5 * k + 2)))
        rw [v1, e0, show 6 * 2 ^ k - 5 = 6 * 2 ^ k - 6 + 1 by omega]; exact hroot 1 (by decide)
      · show LoadHolds rd (σ (.n (valf% «da_levels» "tree"))) _ (σ (.n (5 * k + 3)))
        rw [v2, e0, show 6 * 2 ^ k - 4 = 6 * 2 ^ k - 6 + 2 by omega]; exact hroot 2 (by decide)
    -- the guarded loops
    have hcall : ∀ lvl < k, SHolds (coreProgram.Rel rd) rd σ (lvlCall lvl (e.2.2.2.getD lvl 0)) := by
      intro lvl hl
      have hg' := hguards lvl hl
      have hlo := hloops lvl hl
      have hclo := hcloops lvl hl
      unfold loopOk at hlo
      unfold loopCOk at hclo
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hlo hclo
      obtain ⟨⟨hj, hjl⟩, hlok⟩ := hlo
      replace hclo := hclo.2
      have hfl : coreProgram.find? (e.2.2.2.getD lvl 0) = some (coreProgram.getD (dlLoopAt k lvl) default) := by
        rw [hj]; exact find_of_idx hjl
      simp only [guardPowOk, Bool.and_eq_true] at hg'
      obtain ⟨⟨⟨-, ha⟩, h1⟩, hN⟩ := hg'
      split at ha
      · rename_i pp qq hpq
        simp only [Bool.and_eq_true] at ha
        have hm : 2 ^ (k - lvl - 1) < 2 ^ 64 := by
          have : 2 ^ (k - lvl - 1) ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have hgc : σ (.n (5 * lvl + 3)) = 1 + gen ^ 2 ^ (k - lvl - 1) := by
          rw [addOf_sound hpq hat, const_sound ha.1 hat, word_one, constPow_sound ha.2 hat hm]
        have hone : σ (.n (5 * lvl + 4)) = 1 := by rw [const_sound h1 hat, word_one]
        have hNv : σ (.n (5 * lvl + 5)) = gen ^ 2 ^ (k - lvl - 1) := constPow_sound hN hat hm
        simp only [lvlOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hlok
        obtain ⟨⟨⟨⟨hshape, hplen⟩, -⟩, -⟩, hsub⟩ := hlok
        simp only [lvlCOk, Bool.and_eq_true, Option.isSome_iff_exists, decide_eq_true_eq] at hclo
        obtain ⟨⟨⟨⟨⟨⟨c2, hchk2⟩, hatoms⟩, hneeds2⟩, hS2⟩, hpa⟩, hpb⟩ := hclo
        have hgd := guard_complete hfl hshape (rest := [tree]) (m := 2 ^ (k - lvl - 1))
          (fun p hp => lvl_block hl hk (by split <;> decide) hshape hplen
            (fun a ha => by simpa using hsub a ha) hatoms hchk2 hneeds2 hS2 hpa hpb hlen hmem hp)
        show IsInK (σ (.n (5 * lvl + 3))) ∧ (σ (.n (5 * lvl + 3)) ≠ 0 →
          coreProgram.Rel rd (e.2.2.2.getD lvl 0) [σ (.n (5 * lvl + 4)), σ (.n (5 * lvl + 5)),
            σ (.n (valf% «da_levels» "tree"))] [])
        rw [hgc, hone, hNv, e0]
        exact hgd
      · exact absurd ha (by simp)
    refine (rel_iff_sem hf _ _).mpr ⟨σ, by rw [hparams]; simp [e0], ?_⟩
    rw [hb]
    refine holdsList_straight P _ _ _ (fun s hs => ?_) ?_
    · have := hcalls s hs
      cases s <;> simp only [Bool.false_eq_true] at this
      · exact hat _ (Digest.mem_atomsIn hs)
      · rename_i c g args
        obtain ⟨lvl, hl, heq⟩ := List.any_eq_true.mp this
        rw [stmtEqb_sound heq]
        exact hcall lvl (List.mem_range.mp hl)
    · show [σ (.n (5 * k + 1)), σ (.n (5 * k + 2)), σ (.n (5 * k + 3))] = _
      rw [v0, v1, v2]
      rfl
  · exact absurd hdl (by simp)

/-- **`da_levels` is complete.** -/
theorem da_levels_complete : da_levels_complete_Spec := by
  intro k hk
  unfold DlDepth at hk
  rcases hk with rfl | rfl
  · exact dl_complete (by omega) dl_ok5 dlc_ok5
  · exact dl_complete (by omega) dl_ok7 dlc_ok7

end
end LeanVM.Guest.B1.Da
