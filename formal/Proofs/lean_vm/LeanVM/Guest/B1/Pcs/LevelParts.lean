/-
  LeanVM.Guest.B1.Pcs.LevelParts

  What a leanPCS level's dispatches and its root's pin establish, for the level before the final
  one and the final one alike.
-/

module

public import LeanVM.Guest.B1.Pcs.LevelBody
public import LeanVM.Guest.B1.Pcs.Roles
public import LeanVM.Guest.B1.Pcs.Witness
public import LeanVM.Guest.B1.Whir.LpSound
public import LeanVM.Guest.B1.Whir.HelperTables
import LeanVM.Guest.B1.Whir.TableKeysLp
import LeanVM.Guest.B1.Whir.HelperAll
import LeanVM.Guest.B1.Bits.QueryWindowsAll
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Value.FieldBits
import LeanVM.Guest.Value.Tower

/-!
# The parts a level and the final level share

`pcs_level` and `pcs_final` (`guests/lean_ethereum.py`) both dispatch the fold rounds on the
grind's bits and the positions on the pair of the tree's depth and its cap's, and both pin the
root their tree returns to the one in the level's record.

* `dispatch_arm`: a dispatch on `g^k` calls its arm `k`.
* `foldDispatch_sound`: the fold rounds' dispatch at `g^bits` gives `FoldRoundsOut bits`.
* `pairCheck_all`: every pair of the guest's `PCS_PAIR_*` tables is a deployed
  `level_positions`, one kernel check; `positionsDispatch_sound`: the positions' dispatch at
  `g^p` gives `MeaningLevelPositions` at the pair's depths.
* `levelQueries_pos`: every level has a query, one kernel check of the ladder.
* `root_pin`: a root's node, pinned to the record's two scalars, is the record's root;
  `rootScalars_rootOfScalars`: two scalars read as a root are its scalars.
* `MeaningPcsTreeAt n i rd phase`: what a level asks of its tree's call, the phase it opens given:
  the witness reads that phase off the call's frame (`pcsPhaseOf`), so the tree's package proves
  it of that phase and the level's `d.phase` is the witness's.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Whir (FnIs osParams lpTable lpTable_ok lp_names lpKey lp_sound
  MeaningLevelPositions dqwName digitsVal osPowDigits)
open LeanPcs

@[expose] public section

variable {rd : Reader}

/-! ## A dispatch's arm -/

/-- **A dispatch on `g^k` calls its arm `k`.** -/
theorem dispatch_arm {C : CallRel} {arms : List FnId} {x : E} {args rets : List E} {k : ℕ}
    (h : ∃ (j : ℕ) (hj : j < arms.length), x = ofK (addressOfIndex j) ∧ C arms[j] args rets)
    (hx : x = gen ^ k) (hk : k < 2 ^ 64 - 1) (hl : arms.length < 2 ^ 64 - 1) :
    ∃ hk' : k < arms.length, C arms[k] args rets := by
  obtain ⟨j, hj, e, hc⟩ := h
  have e' : gen ^ k = gen ^ j := by rw [← hx, e, gen_pow_eq_ofK]
  obtain rfl := gen_pow_inj hk (by omega) e'
  exact ⟨hj, hc⟩

/-! ## The fold rounds -/

/-- The fold rounds' table lists the grinds in order. -/
theorem foldRoundsTable_idx :
    ∀ j (hj : j < foldRoundsTable.length), foldRoundsTable[j].1 = j := by decide

theorem length_foldArms : foldArms.length = pcsGrindArms := rfl

/-- **The fold rounds' dispatch**, at the grind `g^bits`: on a memory image, through a pointer
naming `S`, on the window table, at `g^n` rounds, what `pcs_fold_rounds__L{bits}` establishes. -/
theorem foldDispatch_sound {C : CallRel} (hle : CallRel.Le C (coreProgram.Rel rd)) {κ : ℕ}
    (L : MemoryImage κ) (hκ : κ ≤ 32) (hκ11 : 11 ≤ κ)
    (hrd : rd = L.read) {x fs0 cur claim alphas tabs : E} {rets : List E} {S : KeccakState}
    {bits n : ℕ}
    (h : ∃ (j : ℕ) (hj : j < foldArms.length), x = ofK (addressOfIndex j) ∧
      C foldArms[j] [fs0, cur, claim, alphas, tabs, gen ^ n] rets)
    (hx : x = gen ^ bits) (hb : bits < pcsGrindArms) (hn : n < ordG) (hS : PtrOf rd fs0 S)
    (ht : WinTabs rd tabs) : FoldRoundsOut bits n rd S cur claim alphas rets := by
  have hb' : bits < 17 := hb
  obtain ⟨hk, hc⟩ := dispatch_arm h hx (by omega) (by rw [length_foldArms]; decide)
  have hlt : bits < foldRoundsTable.length := by simpa [foldArms] using hk
  simp only [foldArms, List.getElem_map] at hc
  have := pcs_fold_rounds_sound _ (List.getElem_mem hlt) L hκ hκ11 rd hrd hn hS (fun _ ↦ ht)
    (hle _ _ _ hc)
  rwa [foldRoundsTable_idx bits hlt] at this

/-! ## The positions -/

/-- Whether the pair `p` is a deployed `level_positions` on a deployed `decode_query_windows`,
with a position a squeezed word. -/
def pairCheck (p : ℕ) : Bool :=
  decide ((pairDepth p, pairCap p) ∈ lpTable.map (·.2.2)) &&
    queryWindowsShapes.contains (dqwName (pairDepth p) (pairCap p), pairDepth p, pairCap p) &&
    (digitsVal (osPowDigits (192 / pairDepth p)) 1 == 192 / pairDepth p) &&
    Nat.ble 1 (192 / pairDepth p)

/-- **Every pair of the guest's tables is deployed.** -/
theorem pairCheck_all : (List.range pcsPairs).all pairCheck = true := by decide +kernel

/-- A pair's depth leaves a position a squeezed word. -/
theorem pairDepth_pos {p : ℕ} (hp : p < pcsPairs) : 1 ≤ 192 / pairDepth p := by
  have h := List.all_eq_true.mp pairCheck_all p (List.mem_range.mpr hp)
  simp only [pairCheck, Bool.and_eq_true, Nat.ble_eq] at h
  exact h.2

theorem length_positionsArms : positionsArms.length = pcsPairs := by simp [positionsArms]

/-- **The positions' dispatch**, at the pair `g^p`: on a memory image and the window table, at
`g^S` squeezes, `1 ≤ S` below the order of `g`, what `level_positions` establishes at the pair's
depths. -/
theorem positionsDispatch_sound {C : CallRel} (hle : CallRel.Le C (coreProgram.Rel rd)) {κ : ℕ}
    (L : MemoryImage κ) (hκ : κ ≤ 32) (hrd : rd = L.read)
    {x : E} {args rets : List E} {p S : ℕ}
    (h : ∃ (j : ℕ) (hj : j < positionsArms.length), x = ofK (addressOfIndex j) ∧
      C positionsArms[j] args rets)
    (hx : x = gen ^ p) (hp : p < pcsPairs) (hS1 : 1 ≤ S) (hSo : S < ordG)
    (hwt : WinTabs rd (args.getD 3 0)) (hSg : args.getD 4 0 = gen ^ S) :
    MeaningLevelPositions S (pairDepth p) (pairCap p) rd args rets := by
  have hp' : p < 20 := hp
  obtain ⟨hk, hc⟩ := dispatch_arm h hx (by omega) (by rw [length_positionsArms]; decide)
  simp only [positionsArms, List.getElem_map, List.getElem_range] at hc
  have hchk := List.all_eq_true.mp pairCheck_all p (List.mem_range.mpr hp)
  simp only [pairCheck, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem, beq_iff_eq,
    Nat.ble_eq] at hchk
  obtain ⟨⟨⟨hmem, hshape⟩, hpw⟩, -⟩ := hchk
  obtain ⟨e, he, hed⟩ := List.mem_map.mp hmem
  obtain ⟨-, hname⟩ := lp_names e he
  have hkey : lpKey e.2 = [pairDepth p, pairCap p] := by
    rw [lpKey, show e.2.2 = (pairDepth p, pairCap p) from hed]
  rw [hkey] at hname
  rw [← hname] at hc
  have hc := hle _ _ _ hc
  obtain ⟨hf, hl⟩ := lpTable_ok e he
  rw [show e.2.2.1 = pairDepth p from congrArg Prod.fst hed,
    show e.2.2.2 = pairCap p from congrArg Prod.snd hed] at hf hl
  exact lp_sound hf hl hpw hS1 hSo
    (fun a r ha hc ↦ hrd ▸ decode_query_windows_all_holds _ hshape hκ L rd hrd a r (hrd ▸ ha) hc)
    hwt hSg hc

/-! ## The queries -/

/-- **Every level has a query.** -/
theorem levelQueries_pos_all : (List.range' 16 17).all (fun n ↦
    (List.range (levelCount n)).all fun i ↦ decide (0 < levelQueries n i)) = true := by
  decide +kernel

theorem levelQueries_pos {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hi : i < levelCount n) :
    0 < levelQueries n i :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp levelQueries_pos_all n
    (List.mem_range'_1.mpr ⟨h16, by omega⟩)) i (List.mem_range.mpr hi))

/-! ## The root's pin -/

/-- **A node's three cells are its root's two scalars**: the first times `y⁻¹` plus the second
times `y`, and the third. -/
theorem digestOdd_scalars (d : Digest320) {r0 r1 r2 : E} (h : [r0, r1, r2] = digestOdd d) :
    r0 * y⁻¹ + r1 * y = (rootScalars d).1 ∧ r2 = (rootScalars d).2 := by
  simp only [digestOdd, List.cons.injEq, and_true] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  refine ⟨?_, rfl⟩
  rw [ofLimbs_mul_y_inv, ofLimbs_mul_y, add_limbs, rootScalars]
  simp

/-- **The root a tree returns, pinned to the level's record, is the record's root**: the node's
cells, as the two scalars, are the cells `LV_ROOT_LO` and `LV_ROOT_HI`. -/
theorem root_pin {lv : E} {st : LevelStart} (hst : LevelStartAt rd lv st) {root : Digest320}
    {r0 r1 r2 a b : E} (hr : [r0, r1, r2] = digestOdd root) (la : LoadHolds rd lv lvRootLo a)
    (ha : a + (r0 * y⁻¹ + r1 * y) = 0) (lb : LoadHolds rd lv lvRootHi b) (hb : b + r2 = 0) :
    root = st.root := by
  obtain ⟨-, -, -, tLo, tHi⟩ := hst
  obtain ⟨h1, h2⟩ := digestOdd_scalars root hr
  have e1 : (rootScalars root).1 = (rootScalars st.root).1 := by
    rw [← h1, ← e_add_eq_zero_iff.mp ha, loadHolds_unique la tLo]
  have e2 : (rootScalars root).2 = (rootScalars st.root).2 := by
    rw [← h2, ← e_add_eq_zero_iff.mp hb, loadHolds_unique lb tHi]
  rw [← rootOfScalars_rootScalars root, ← rootOfScalars_rootScalars st.root, Prod.ext e1 e2]

/-- **Two scalars read as a root are its scalars**, the last word of the second zero. -/
theorem rootScalars_rootOfScalars (x0 x1 : E) (h : x1.c2 = 0) :
    rootScalars (rootOfScalars (x0, x1)) = (x0, x1) := by
  rw [rootScalars]
  refine Prod.ext rfl ?_
  show E.ofLimbs x1.c0 x1.c1 0 = x1
  rw [← h]

/-! ## The tree's call -/

/-- **What a level asks of its tree's call**, level `i` of `2^n` words, the phase `phase` it opens
given: on the level's counts as the shape record holds them (`treeShapeArgs`), a memory image and
the tables, for the level's fold challenges at `alphas` and query records at `queries` that hold
the positions `positions`, each below the tree's leaves with its windows behind its pointer, the
three returned words are a root's node and `phase` opens the tree against it at the positions
(`TreeOpens`). -/
def MeaningPcsTreeAt (n i : ℕ) (rd : Reader) (phase : List LeanPcs.Opening) :
    List E → List E → Prop
  | queries :: alphas :: tabs :: rest, rets =>
      rest = treeShapeArgs n i → GrindImage rd → WinTabs rd tabs → SplitTabs rd tabs →
        ∀ (as : List E) (positions : List ℕ), as.length = levelFold i → ReadsAt rd alphas as →
          positions.length = levelQueries n i →
          (∀ j (hj : j < positions.length),
            LoadHolds rd queries j (eOfNat positions[j]) ∧ positions[j] < 2 ^ levelDepth n i ∧
              ∃ bp, LoadHolds rd queries (qWins + j) bp ∧
                FrameRun rd bp (qwN (levelDepth n i) (levelCapDepth n i)) fun k ↦
                  gen ^ qwVal (levelDepth n i) (levelCapDepth n i) positions[j] k) →
          ∃ root : Digest320, rets = digestOdd root ∧
            TreeOpens rd queries (levelBase i) as root (levelDepth n i) (levelWidth i) positions
              phase
  | _, _ => False

end
end LeanVM.Guest.B1.Pcs
