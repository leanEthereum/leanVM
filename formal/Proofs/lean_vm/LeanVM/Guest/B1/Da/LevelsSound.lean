/-
  LeanVM.Guest.B1.Da.LevelsSound

  `da_levels`' specializations compute their meanings.
-/

module

import LeanVM.Guest.B1.Da.LevelsChk0
import LeanVM.Guest.B1.Da.LevelsChk1
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.da_levels__L
public import LeanVM.Guest.B1.Da.LevelsTab
import Mathlib.Tactic.Ring

/-!
# `da_levels`, sound

`dl_sound`: a checked entry of `dlTab` computes `MeaningDaLevels k`: its level loops (`lvl_step`,
`loop_sound`) turn each level's cells in memory into the next level's (`pair_reads`,
`treeLvl_succ_getD`), so the root's loads are the root's cells (`root_loads`).
`da_levels_holds`: the entries, one per depth of `DlDepth`, are checked (`LevelsChk*`).
-/

namespace LeanVM.Guest.B1.Da

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest LeanVM.Guest.B1.Main

@[expose] public section

variable {rd : Reader}

theorem off_zero (k : ℕ) : off k 0 = 0 := by simp [off]

theorem off_self (k : ℕ) : off k k = 6 * 2 ^ k - 6 := by simp [off]

theorem off_lt {k lvl : ℕ} (hk : k ≤ 10) : off k lvl < 2 ^ 64 := by
  have : 2 ^ k ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) hk
  unfold off; omega

/-- **The root's cells**, at `tree·g^(6·2^k - 6)` where the last level is in memory. -/
theorem root_loads {tree : E} {k : ℕ} {leaves : List LeanPcs.Digest320} (h : leaves.length = 2 ^ k)
    (hr : ReadsAt rd (tree * gen ^ off k k) (treeCells (treeLvl leaves k))) (i : ℕ) (hi : i < 3) :
    LoadHolds rd tree (6 * 2 ^ k - 6 + i) ((digestCells1 (nodeRoot k leaves))[i]'hi) := by
  have h0 := (readsAt_treeCells _ _).mp hr 0 (by rw [length_treeLvl h k le_rfl]; exact Nat.two_pow_pos _)
  rw [mul_zero, pow_zero, mul_one, off_self] at h0
  rw [nodeRoot_treeLvl, List.headD_eq_getD]
  exact (loadHolds_mul_gen_pow _ _ _ _ _).mp (h0 i hi)

/-- **A checked specialization computes its meaning.** -/
theorem dl_sound {k : ℕ} (hk : k ≤ 10) (hok : dlEntryOk k = true) :
    ∀ (rd : Reader) (args rets : List E),
      coreProgram.Rel rd (daLevelsName k) args rets → MeaningDaLevels k rd args rets := by
  unfold dlEntryOk at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hok
  obtain ⟨⟨⟨⟨⟨-, hname⟩, hidx⟩, hlen⟩, hdl⟩, hloops⟩ := hok
  intro rd args rets hrel
  rw [← hname, hidx] at hrel
  obtain ⟨σ, hpar, hb⟩ := (rel_iff_sem (find_of_idx hlen) _ _).mp hrel
  unfold dlOk at hdl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hdl
  obtain ⟨⟨hparams, -⟩, hdl⟩ := hdl
  split at hdl
  · rename_i P vs hsr
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hdl
    obtain ⟨⟨⟨⟨⟨rfl, hflat⟩, hguards⟩, hr0⟩, hr1⟩, hr2⟩ := hdl
    rw [splitRet_eq hsr, holdsList_append] at hb
    obtain ⟨hall, hret⟩ := holdsList_flat P (List.all_eq_true.mpr hflat) _ _ hb
    simp only [Stmt.HoldsList, Stmt.Holds, List.map_cons, List.map_nil] at hret
    rw [hparams] at hpar
    subst hpar
    have hat := atoms_of_flat hall
    intro leaves hlv hreads
    have h2k : 2 ^ k ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) hk
    -- the levels
    have hlvl : ∀ lvl < k, ∀ p < 2 ^ (k - lvl - 1),
        LvlStep rd (σ (.n (valf% «da_levels» "tree"))) (off k lvl) (off k (lvl + 1)) (gen ^ p) := by
      intro lvl hl
      have hlo := hloops lvl hl
      unfold loopOk at hlo
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hlo
      obtain ⟨⟨hj, hjl⟩, hlok⟩ := hlo
      have hm : 2 ^ (k - lvl - 1) ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact loop_sound (ps := [gen ^ 2 ^ (k - lvl - 1), σ (.n (valf% «da_levels» "tree"))])
        (N := gen ^ 2 ^ (k - lvl - 1)) (m := 2 ^ (k - lvl - 1)) (by unfold ordG; omega) rfl
        (fun y hy => by
          obtain ⟨h1, h2⟩ := lvl_step hj hjl hlok (off_lt hk) (off_lt hk) hy
          exact ⟨h1 _ _ rfl, h2⟩)
        (fun hne => by simpa using guardPow_sound (hguards lvl hl) hall (by omega) hne)
    -- every level is in memory
    have hmem : ∀ l ≤ k, ReadsAt rd (σ (.n (valf% «da_levels» "tree")) * gen ^ off k l)
        (treeCells (treeLvl leaves l)) := by
      intro l
      induction l with
      | zero => intro _; simpa [off_zero, treeLvl] using hreads
      | succ l ih =>
        intro hl
        refine (readsAt_treeCells _ _).mpr fun p hp => ?_
        rw [length_treeLvl hlv _ hl, show k - (l + 1) = k - l - 1 by omega] at hp
        obtain ⟨hc0, hc1⟩ := pair_reads (ih (by omega)) (pair_lt_length_treeLvl hlv (by omega) hp)
        rw [treeLvl_succ_getD hlv (by omega) hp, show gen ^ (3 * p) = (gen ^ p) ^ 3 by rw [← pow_mul, mul_comm]]
        exact hlvl l (by omega) p hp _ _ hc0 hc1
    have hload : ∀ (x : V) (i : ℕ) (hi : i < 3),
        (atomsIn P).any (isLoadAt x (.n (valf% «da_levels» "tree")) (6 * 2 ^ k - 6 + i)) = true →
          σ x = (digestCells1 (nodeRoot k leaves))[i]'hi := fun x i hi h =>
      loadHolds_unique (load_sound h hat) (root_loads hlv (hmem k le_rfl) i hi)
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have v0 := hload _ 0 (by decide) hr0
    have v1 := hload _ 1 (by decide)
      (by rwa [show 6 * 2 ^ k - 6 + 1 = 6 * 2 ^ k - 5 by omega])
    have v2 := hload _ 2 (by decide)
      (by rwa [show 6 * 2 ^ k - 6 + 2 = 6 * 2 ^ k - 4 by omega])
    rw [← hret, v0, v1, v2]
    rfl
  · exact absurd hdl (by simp)

/-- **`da_levels`' specializations compute their meanings.** -/
theorem da_levels_holds : da_levels_sound_Spec := by
  intro k hk
  unfold DlDepth at hk
  rcases hk with rfl | rfl
  · exact dl_sound (by norm_num) dl_ok5
  · exact dl_sound (by norm_num) dl_ok7

end
end LeanVM.Guest.B1.Da
