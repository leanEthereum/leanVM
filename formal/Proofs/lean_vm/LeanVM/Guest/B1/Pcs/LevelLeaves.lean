/-
  LeanVM.Guest.B1.Pcs.LevelLeaves

  The positions' arm of a leanPCS level, placed as a leaf of the level's shape.
-/

module

public import LeanVM.Guest.B1.Pcs.Placed
public import LeanVM.Guest.B1.Pcs.RoundsPlaced
public import LeanVM.Guest.B1.Pcs.LevelPartsC
public import LeanVM.Guest.B1.Place.ArmFinal
public import LeanVM.Guest.B2C.RunsFit
public import LeanVM.Guest.B2C.RunsConsec
public import LeanVM.Guest.B2C.Cells
import LeanVM.Guest.B1.Whir.TableKeysLp

/-!
# The positions' arm, placed

A level's positions are `level_positions` at the pair of its tree's depth and its cap's
(`Place/Lp.lean`). Its caller's words depend on its own frame pointer: the query records hold the
pointers to its decoders' runs. So its placed statement is `CompleteAtFBT`: at level `i` of `2^n`
words, any level, the arm is complete by a tree that is the leaf of the level's shape, pops
nothing and is exact at every node, within the leaf's bound.

* `positionsArms_eq`: the dispatch's arms are the shape's.
* `levelPos_fit`: a level's squeezes' positions fit the records' first region.
* **`pcs_positions_placed`**: the arm, placed, with the helper's loop `loop`: it returns its last
  row's pointer (`lpLast`) and hands back its decoders' and its loop's runs (`lpRuns`).
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Guest.Memory LeanVM.Guest.Budget LeanVM.Guest.Count
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Protocol.Compile (challengeOf)
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.Whir (lpTable lpKey lp_names)
open LeanPcs

@[expose] public section

/-- The positions' dispatch's arms are the shape's. -/
theorem positionsArms_eq : pcsPositionsArms = positionsArms := by decide +kernel

/-- **Every level's squeezes' positions fit the records' first region**, one kernel check. -/
theorem levelPos_fit_all : (List.range' 16 17).all (fun n ↦
    (List.range (levelCount n)).all fun i ↦
      decide (levelSqueezes n i * (192 / levelDepth n i) ≤ qWins)) = true := by
  decide +kernel

theorem levelPos_fit {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hi : i < levelCount n) :
    levelSqueezes n i * (192 / levelDepth n i) ≤ qWins :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp levelPos_fit_all n
    (List.mem_range'_1.mpr ⟨h16, by omega⟩)) i (List.mem_range.mpr hi))

/-- **The positions' arm, placed**, at level `i` of `2^n` words, within the bound `v` of its leaf
in the level's shape: with `loop` the helper's loop, from the sponge `S0` behind `t0`, the squeezed
words `w` (word `j ≥ 1` the challenge of the squeeze state `j`), on caller's words that hold the
window table, the sponge's capacity and, in the records at `eq`, the positions and the pointers to
the decoders' runs, the arm returns its last row's pointer and hands back its decoders' and its
loop's runs, by a tree that is the leaf, pops nothing and is exact at every node. -/
theorem pcs_positions_placed {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hi : i < levelCount n)
    {v : ℕ}
    (hv : (armShp pcsPositionsArms (levelPair n i) [(4, levelSqueezes n i)]).eval true wcertOf
      LeanVM.Guest.B2C.fs = some v) :
    ∃ loop : FnId, ∀ (w : ℕ → E) (t0 : E) (S0 : KeccakState) (eq : ℕ) (tabs : E)
      (Lin : ℕ → Layout),
      (∀ t < levelSqueezes n i - 1, w (1 + t) = challengeOf (sqStates S0 (t + 1))) →
      (∀ fp, ∀ k < levelSqueezes n i * (192 / levelDepth n i),
        RegionL (Lin fp) (eq + k) ∧ RegionL (Lin fp) (eq + (qWins + k))) →
      (∀ fp, ∀ t < 256, ∃ j, tabs.limb 0 * addressOfIndex t = addressOfIndex j ∧
        RegionL (Lin fp) j) →
      (∀ fp, ∀ o, 8 ≤ o → o < 13 → ∃ j, t0.limb 0 * addressOfIndex o = addressOfIndex j ∧
        RegionL (Lin fp) j) →
      (∀ fp rd, LowDef 16 rd → MemL rd (Lin fp) → PtrAt rd t0 S0 ∧
        LpMem LeanVM.Guest.B2C.cert (levelSqueezes n i) (levelDepth n i) (levelCapDepth n i)
          (lpDecPos LeanVM.Guest.B2C.fs (pcsPositionsArms.getD (levelPair n i) 0) loop
            (levelSqueezes n i) (levelDepth n i) (levelCapDepth n i) fp) w
          (ofK (addressOfIndex eq)) tabs rd) →
      CompleteAtFBT LeanVM.Guest.B2C.fs LeanVM.Guest.B2C.cert 16
        (pcsPositionsArms.getD (levelPair n i) 0) Lin
        [w 0, t0, ofK (addressOfIndex eq), tabs, gen ^ levelSqueezes n i]
        (fun fp rets Lout ↦
          rets = [lpLast LeanVM.Guest.B2C.fs LeanVM.Guest.B2C.cert
            (pcsPositionsArms.getD (levelPair n i) 0) loop (levelSqueezes n i) (levelDepth n i)
            (levelCapDepth n i) fp t0] ∧
          Lout = lpRuns LeanVM.Guest.B2C.fs LeanVM.Guest.B2C.cert
            (pcsPositionsArms.getD (levelPair n i) 0) loop (levelSqueezes n i) (levelDepth n i)
            (levelCapDepth n i) S0 w fp)
        (PlacedT (armShp pcsPositionsArms (levelPair n i) [(4, levelSqueezes n i)]) []) v := by
  obtain ⟨-, -, -, -, hPlt, hPD, hPC, -⟩ := levelTables h16 h32 hi
  have hchk := List.all_eq_true.mp pairCheck_all _ (List.mem_range.mpr hPlt)
  simp only [pairCheck, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem, beq_iff_eq,
    Nat.ble_eq] at hchk
  obtain ⟨⟨⟨hmem, -⟩, -⟩, -⟩ := hchk
  obtain ⟨e, he, hed⟩ := List.mem_map.mp hmem
  obtain ⟨-, hname⟩ := lp_names e he
  have hd : e.2.2.1 = levelDepth n i := (congrArg Prod.fst hed).trans hPD
  have hcd : e.2.2.2 = levelCapDepth n i := (congrArg Prod.snd hed).trans hPC
  have harm : pcsPositionsArms.getD (levelPair n i) 0 = e.1 := by
    rw [hname, lpKey, show e.2.2 = (pairDepth (levelPair n i), pairCap (levelPair n i)) from hed,
      positionsArms_eq, List.getD_eq_getElem _ _ (by rw [length_positionsArms]; exact hPlt)]
    simp only [positionsArms, List.getElem_map, List.getElem_range]
  have hS2 := levelSqueezes_two h16 h32 hi
  have hSlt := levelSqueezes_lt h16 h32 hi
  have hcap : guest_const% PCS_SQZ_CAP ≤ 64 := by decide
  have hfit := levelPos_fit h16 h32 hi
  rw [armShp, harm] at hv
  have hT : Memory.TotalLeOn coreProgram LeanVM.Guest.B2C.fs e.1
      (fun a ↦ a.getD 4 0 = ofK (addressOfIndex (levelSqueezes n i))) (fun _ ↦ v) :=
    fun rd t args rets hn hpre hvd hb ↦
      Shp.leaf_total_le LeanVM.Guest.B2C.fs_tailKey_le w_checked w_handOk hv hn hvd hb
        fun q hq ↦ by rw [List.mem_singleton.mp hq]; exact hpre
  have hlp := level_positions_completeAtBE LeanVM.Guest.B2C.fs LeanVM.Guest.B2C.cert 16
    LeanVM.Guest.B2C.runsFit LeanVM.Guest.B2C.runsConsec (by norm_num)
    (fun f ↦ lt_trans (LeanVM.Guest.B2C.fs_lt f) (by norm_num)) e he (levelSqueezes n i)
    (by omega) (by omega) (by rw [hd]; exact hfit) v hT
  rw [hd, hcd] at hlp
  rw [harm]
  refine ⟨e.2.1, fun w t0 S0 eq tabs Lin hw hreg htab ht0 hM fp ↦ ?_⟩
  obtain ⟨m, Lown, hwi, hdj, hB, hr⟩ := hlp w t0 S0 eq tabs Lin hw hreg htab ht0 hM fp
  refine ⟨m, Lown, _, _, hB v rfl, ⟨rfl, rfl⟩, hwi, hdj, fun rd hl hm ↦ ?_⟩
  obtain ⟨t, ht, hp, hex⟩ := hr rd hl hm
  refine ⟨t, ht, ⟨⟨ht.1.trans harm.symm, ArgsAt.of_valid ht.2.1 fun q hq ↦ ?_⟩, ?_⟩, hex⟩
  · rw [List.mem_singleton.mp hq]
    exact gen_pow_eq_ofK _
  · rw [hp]
    exact SameStreams.refl _

end
end LeanVM.Guest.B1.Pcs
