/-
  Guest.Functions.Whir.Flatness

  The template's body is flat (atoms and calls) up to its final `ret`.
-/

module

public import Guest.Functions.Whir.FinishSplit
import Guest.Functions.Whir.SqLoop
import Guest.Functions.Whir.RoundSound
meta import Common.KernelRfl
public import Guest.Functions.Whir.Flat
import Mathlib.Logic.Equiv.PartialEquiv

/-!
# The body is flat

`osBodyA_flat`: every block of `osBodyA c` (`Whir/FinishSplit`) is atoms, calls, conditional
calls, dispatches and `level_rate`'s `match`es of atoms, so the body holds of a valuation exactly when each of its statements does and the `ret`'s
words are the returns (`Flat.holdsList_flat_ret`).
-/

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.Functions

@[expose] public section

/-- A list of statements is flat. -/
abbrev Flat (l : List Stmt) : Prop := l.all Stmt.flat = true

theorem flat_append {a b : List Stmt} (ha : Flat a) (hb : Flat b) : Flat (a ++ b) := by
  simp only [Flat, List.all_append, ha, hb, Bool.and_self]

theorem flat_cons {s : Stmt} {a : List Stmt} (hs : Stmt.flat s = true) (ha : Flat a) :
    Flat (s :: a) := by
  simp only [Flat, List.all_cons, hs, ha, Bool.true_and]

theorem flat_flatten {l : List (List Stmt)} (h : ∀ a ∈ l, Flat a) : Flat l.flatten := by
  simp only [Flat, List.all_flatten, List.all_eq_true] at h ⊢
  exact h

theorem osMatP_flat (P : List (ℕ × ℕ × ℕ)) (m : List OsMat) (b o k : ℕ) :
    Flat (osMatP P m b o k).1 := by
  unfold osMatP; split_ifs <;> rfl

theorem osMatS_flat (P : List (ℕ × ℕ × ℕ)) (b o : ℕ) (s : OsSt) : Flat (osMatS P b o s).1 :=
  osMatP_flat _ _ _ _ _

theorem osCurS_flat (s : OsSt) : Flat (osCurS s).1 := osMat_flat _ _ _

theorem osHeap_flat (e k : ℕ) : Flat (osHeap e k) := rfl

theorem osPad_flat (pad : Option ℕ) (k : ℕ) : Flat (osPad pad k).1 := by
  cases pad <;> rfl

theorem osStIn_flat (run : Bool) (sp b : ℕ) : Flat (osStIn run sp b) := by
  cases run <;> rfl

theorem osPtr_flat (s : OsSt) : Flat (osPtr s).1 := by
  unfold osPtr; split <;> rfl

theorem osRoundCore_flat (c : OsCfg) (b cb co claim i sp : ℕ) (run : Bool) (pad : Option ℕ) :
    Flat (osRoundCore c b cb co claim i sp run pad) := by
  unfold osRoundCore
  have hp := osPad_flat pad (b + 17)
  have hs := osStIn_flat run sp (b + 12)
  have hg := gcInlineT_flat foldGrind ((osPad pad (b + 17)).2.2 + 16 + 13)
    (.n ((osPad pad (b + 17)).2.2 + 16 + 1)) (.n osTabs)
  simp only [Flat] at hp hs hg
  simp [Flat, Stmt.flat, List.range_succ, hp, hs, hg, osPerm, permA]

theorem osRound_flat (c : OsCfg) (i : ℕ) (s : OsSt) : Flat (osRound c i s).1 :=
  osRoundCore_flat _ _ _ _ _ _ _ _ _

theorem osRounds_flat (c : OsCfg) : ∀ i n s, Flat (osRounds c i n s).1
  | _, 0, _ => rfl
  | i, n + 1, _ => flat_append (osRound_flat _ _ _) (osRounds_flat c (i + 1) n _)

theorem osFinalMsg_flat (c : OsCfg) (lv : OsLv) (s : OsSt) : Flat (osFinalMsg c lv s).1 :=
  flat_append (osPtr_flat _) (flat_append (osCurS_flat _) rfl)

theorem osCommit_flat (c : OsCfg) (lvl : ℕ) (lv : OsLv) (s : OsSt) : Flat (osCommit c lvl lv s).1 := by
  unfold osCommit
  simp only [Flat, List.all_append, List.all_cons, List.all_nil, Stmt.flat,
    osHeap_flat _ _, osPtr_flat _, osCurS_flat _, osMatS_flat _ _ _ _, gcInlineT_flat _ _ _ _,
    Bool.and_true, Bool.true_and, osPad_flat]
  simp [stLoadT, osPerm, permA, Stmt.flat]

theorem osPositions_flat (c : OsCfg) (lvl : ℕ) (s : OsSt) : Flat (osPositions c lvl s).1 :=
  flat_append (osPtr_flat _) rfl

theorem osQGrind_flat (s : OsSt) : Flat (osQGrind s).1 := gcInlineT_flat _ _ _ _

theorem osRates_flat (c : OsCfg) (lvl : ℕ) (s : OsSt) : Flat (osRates c lvl s).1 := by
  have hp := osPad_flat s.pad s.k
  simp only [Flat] at hp
  simp [osRates, Flat, Stmt.flat, Stmt.isAtom, osCst, osCp, osMul, hp]

theorem osLam_flat (s : OsSt) : Flat (osLam s).1 := by
  have hp := osPad_flat s.pad (s.k + 5)
  have hs := osStIn_flat s.run s.sp s.k
  simp only [Flat] at hp hs
  simp [osLam, Flat, Stmt.flat, hp, hs, osPerm, permA]

theorem osHsCoefs_flat (src dst : ℕ) (sc : ℕ → ℕ) (si di : ℕ) :
    ∀ n i k, Flat (osHsCoefs src dst sc si di n i k).1
  | 0, _, _ => rfl
  | n + 1, i, k => by
    refine flat_append ?_ (osHsCoefs_flat src dst sc si di n (i + 1) _)
    unfold osHsCoef; split_ifs <;> rfl

theorem osHsMid_flat (c : OsCfg) (lvl : ℕ) (lv : OsLv) (s : OsSt) : Flat (osHsMid c lvl lv s).1 :=
  osHsCoefs_flat _ _ _ _ _ _ _ _

theorem osHsFinal_flat (c : OsCfg) (lv : OsLv) (s : OsSt) : Flat (osHsFinal c lv s).1 :=
  flat_append (osHeap_flat _ _) (osHsCoefs_flat _ _ _ _ _ _ _ _)

theorem osQueries_flat (c : OsCfg) (lvl : ℕ) (lv : OsLv) (s : OsSt) : Flat (osQueries c lvl lv s).1 := by
  have hm : ∀ P b o (s : OsSt), (osMatS P b o s).1.all Stmt.flat = true := osMatS_flat
  unfold osQueries
  dsimp only
  split_ifs <;> simp only [Flat, List.all_append, hm, List.all_cons, List.all_nil, Stmt.flat,
    Bool.and_true]

theorem osGlue_flat (c : OsCfg) (lvl : ℕ) (s : OsSt) : Flat (osGlue c lvl s).1 := rfl

theorem osLevel_flat (c : OsCfg) (lvl : ℕ) (lv : OsLv) (s : OsSt) : Flat (osLevel c lvl lv s).1 := by
  unfold osLevel
  dsimp only
  refine flat_append (osRates_flat _ _ _) (flat_append (osRounds_flat _ _ _ _) (flat_append ?_
    (flat_append (osQGrind_flat _) (flat_append (osPositions_flat _ _ _) (flat_append ?_ (flat_append ?_
      (flat_append (osQueries_flat _ _ _ _) ?_)))))))
  · split_ifs
    · exact osFinalMsg_flat _ _ _
    · exact osCommit_flat _ _ _ _
  · split_ifs
    · rfl
    · exact osLam_flat _
  · split_ifs
    · exact osHsFinal_flat _ _ _
    · exact osHsMid_flat _ _ _ _
  · split_ifs
    · rfl
    · exact osGlue_flat _ _ _

theorem osLevels_flat (c : OsCfg) : ∀ lvl lvs s, Flat (osLevels c lvl lvs s).1
  | _, [], _ => rfl
  | lvl, _ :: rest, _ => flat_append (osLevel_flat _ _ _ _) (osLevels_flat c (lvl + 1) rest _)

theorem osLanes_flat (c : OsCfg) : Flat (osLanes c) := by
  unfold osLanes
  refine flat_append (flat_append rfl ?_) rfl
  simp [Flat, Stmt.flat]

theorem osHead_flat (c : OsCfg) : Flat (osHead c).1 := by
  have hl := osLanes_flat c
  unfold Flat at hl ⊢
  simp only [osHead, List.all_append, hl, Bool.true_and]
  simp [osHeap, osLanesChk, Stmt.flat, List.range_succ]

theorem osTailRounds_flat (tch : ℕ) : ∀ j n s, Flat (osTailRounds tch j n s).1
  | _, 0, _ => rfl
  | j, n + 1, _ => flat_append (flat_append (osPtr_flat _) (flat_append (osCurS_flat _) (by
      by_cases hj : j = 0 <;> simp [Flat, hj, Stmt.flat]))) (osTailRounds_flat tch (j + 1) n _)

theorem osTail_flat (c : OsCfg) (s : OsSt) : Flat (osTail c s).1 := by
  unfold osTail
  refine flat_append (osHeap_flat _ _) (flat_append (osTailRounds_flat _ _ _ _) ?_)
  refine flat_flatten fun a ha ↦ ?_
  simp only [List.mem_map, List.mem_range] at ha
  obtain ⟨i, -, rfl⟩ := ha
  rfl

theorem osPtBlks_flat (c : OsCfg) (pt pt1 tch : ℕ) : ∀ i n k, Flat (osPtBlks c pt pt1 tch i n k).1
  | _, 0, _ => rfl
  | i, n + 1, k => by
    refine flat_append ?_ (osPtBlks_flat c pt pt1 tch (i + 1) n _)
    unfold osPtBlk; split <;> rfl

theorem osAfterRow_flat : ∀ srcs prev k, Flat (osAfterRow srcs prev k).1
  | [], _, _ => rfl
  | _ :: rest, none, _ => flat_cons rfl (osAfterRow_flat rest _ _)
  | _ :: rest, some _, _ => flat_cons rfl (flat_cons rfl (osAfterRow_flat rest _ _))

theorem osBasisRow_flat (bd : ℕ) : ∀ cs sc z nz k, Flat (osBasisRow bd cs sc z nz k).1
  | [], _, _, _, _ => rfl
  | (slot, src, inv) :: rest, sc, z, nz, k => by
    refine flat_append ?_ (osBasisRow_flat bd rest _ _ _ _)
    unfold osBasisBlk
    dsimp only
    split_ifs <;> simp [Flat, Stmt.flat]

theorem osBasisLv_flat (c : OsCfg) (tch bd ls la lvl : ℕ) (lv : OsLv) (k : ℕ) :
    Flat (osBasisLv c tch bd ls la lvl lv k).1 :=
  flat_cons rfl (flat_append (osAfterRow_flat _ _ _) (flat_append rfl
    (flat_append (osBasisRow_flat _ _ _ _ _ _) rfl)))

theorem osBases_flat (c : OsCfg) (tch bd ls la : ℕ) : ∀ lvl lvs k, Flat (osBases c tch bd ls la lvl lvs k).1
  | _, [], _ => rfl
  | lvl, _ :: rest, _ => flat_append (osBasisLv_flat _ _ _ _ _ _ _ _)
      (osBases_flat c tch bd ls la (lvl + 1) rest _)

theorem osResidual_flat (c : OsCfg) (rts : List (List ℕ)) (tch ich bd ls la lvl : ℕ) (lv : OsLv)
    (mats : List OsMat) (k : ℕ) : Flat (osResidual c rts tch ich bd ls la lvl lv mats k).1 := by
  unfold osResidual
  simp only [Flat, List.all_append]
  have hm : ∀ P ms b o k, (osMatP P ms b o k).1.all Stmt.flat = true := by
    intro P ms b o k; unfold osMatP; split_ifs <;> rfl
  simp [hm, Stmt.flat]

theorem osResiduals_flat (c : OsCfg) (rts : List (List ℕ)) (tch ich bd ls la : ℕ) :
    ∀ lvl lvs mats k, Flat (osResiduals c rts tch ich bd ls la lvl lvs mats k).1
  | _, [], _, _ => rfl
  | lvl, _ :: rest, _, _ => flat_append (osResidual_flat _ _ _ _ _ _ _ _ _ _ _)
      (osResiduals_flat c rts tch ich bd ls la (lvl + 1) rest _ _)

theorem osOodFacs_flat (c : OsCfg) (sc : ℕ) : ∀ cs k, Flat (osOodFacs c sc cs k).1
  | [], _ => rfl
  | (_, _) :: rest, k => flat_append rfl (osOodFacs_flat c (k + 5) rest _)

theorem osOodWeight_flat (c : OsCfg) (tch prevCols ol : ℕ) (lv : OsLv) (k : ℕ) :
    Flat (osOodWeight c tch prevCols ol lv k).1 := flat_cons rfl (osOodFacs_flat _ _ _ _)

theorem osAcc_flat (acc : Option ℕ) (w k : ℕ) : Flat (osAcc acc w k).1 := by
  cases acc <;> rfl

theorem osOodWeights_flat (c : OsCfg) (tch : ℕ) :
    ∀ prevCols ol lvs acc k, Flat (osOodWeights c tch prevCols ol lvs acc k).1
  | _, _, [], _, _ => rfl
  | _, _, _ :: rest, _, _ => flat_append (osOodWeight_flat _ _ _ _ _ _)
      (flat_append (osAcc_flat _ _ _) (osOodWeights_flat c tch _ _ rest _ _))

theorem osFinishA_flat (c : OsCfg) (st : OsSt) (tch : ℕ) : Flat (osFinishA c st tch).1 := by
  unfold osFinishA
  dsimp only
  refine flat_append rfl (flat_append (osPtBlks_flat _ _ _ _ _ _ _) (flat_append (osHeap_flat _ _)
    (flat_append (osHeap_flat _ _) (flat_append (osHeap_flat _ _) (flat_append (osBases_flat _ _ _ _ _ _ _ _)
      (flat_append (osHeap_flat _ _) (flat_append rfl (flat_append (osResiduals_flat _ _ _ _ _ _ _ _ _ _ _)
        (flat_append (osOodWeights_flat _ _ _ _ _ _ _) rfl)))))))))

/-- **The body before its `ret` is flat.** -/
theorem osBodyA_flat (c : OsCfg) : (osBodyA c).all Stmt.flat = true :=
  flat_append (osHead_flat c) (flat_append (osLevels_flat _ _ _ _) (flat_append (osTail_flat _ _)
    (osFinishA_flat _ _ _)))

end
end LeanVM.Guest.Functions.Whir
