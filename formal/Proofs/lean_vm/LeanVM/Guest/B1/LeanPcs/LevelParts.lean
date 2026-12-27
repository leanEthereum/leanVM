/-
  LeanVM.Guest.B1.LeanPcs.LevelParts

  What a leanPCS level's dispatches and its root's pin establish, for the level before the final
  one and the final one alike.
-/

module

public import LeanVM.Guest.B1.LeanPcs.LevelBody
public import LeanVM.Guest.B1.LeanPcs.Roles
public import LeanVM.Guest.B1.LeanPcs.TreeAt
public import LeanVM.Guest.B1.Whir.LpSound
public import LeanVM.Guest.B1.Whir.Level
public import LeanVM.Guest.B1.Whir.HelperTables
import LeanVM.Guest.B1.Whir.TableKeysLp
import LeanVM.Guest.B1.Whir.HelperAll
import LeanVM.Guest.B1.Bits.QueryWindowsAll
import LeanVM.Core.Value.Bits
import LeanVM.Core.Value.FieldBits
import LeanVM.Core.Value.Tower

/-!
# The parts a level and the final level share

`lean_pcs_level` and `lean_pcs_final` (`LeanVM/Guest/Program/`) both dispatch the fold rounds on the
grind's bits and the positions on the pair of the tree's depth and its cap's, and both pin the
root their tree returns to the one in the level's record.

* `dispatch_arm`: a dispatch on `g^k` calls its arm `k`.
* `foldDispatch_sound`: the fold rounds' dispatch at `g^bits` gives `FoldRoundsOut bits`.
* `pairCheck_all`: every pair of the guest's `LEAN_PCS_PAIR_*` tables is a deployed
  `level_positions`, one kernel check; `positionsDispatch_sound`: the positions' dispatch at
  `g^p` gives `MeaningLevelPositions` at the pair's depths.
* `levelQueries_pos`, `levelSqueezes_two`: every level has a query and squeezes two words at
  least, one kernel check each; `level_positions_recs`: the query records `level_positions`
  leaves, from its relation alone.
* `holds_pinT`, `root_pin`: a root's node, pinned to the record's two scalars (`pinT`), is the
  record's root;
  `rootScalars_rootOfScalars`: two scalars read as a root are its scalars.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Core.Value LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Whir (FnIs osParams lpTable lpTable_ok lp_names lpKey lp_sound
  MeaningLevelPositions dqwName digitsVal osPowDigits sq_positions AllOk StmtOk allOk_cons allOk_nil
  holdsList_flat)
open _root_.LeanPcs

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

theorem length_foldArms : foldArms.length = leanPcsGrindArms := rfl

/-- **The fold rounds' dispatch**, at the grind `g^bits`: on a memory image, through a pointer
naming `S`, on the window table, at `g^n` rounds, what `lean_pcs_fold_rounds__L{bits}` establishes. -/
theorem foldDispatch_sound {C : CallRel} (hle : CallRel.Le C (coreProgram.Rel rd)) {κ : ℕ}
    (L : MemoryImage κ) (hκ : κ ≤ 32) (hκ8 : 8 ≤ κ) (hrd : rd = L.read)
    {x fs0 cur claim alphas tabs : E} {rets : List E} {S : KeccakState} {bits n : ℕ}
    (h : ∃ (j : ℕ) (hj : j < foldArms.length), x = ofK (addressOfIndex j) ∧
      C foldArms[j] [fs0, cur, claim, alphas, tabs, gen ^ n] rets) (hx : x = gen ^ bits)
    (hb : bits < leanPcsGrindArms) (hn : n < ordG) (hS : PtrOf rd fs0 S) (ht : WinTabs rd tabs) : FoldRoundsOut bits n rd S cur claim alphas rets := by
  have hb' : bits < 17 := hb
  obtain ⟨hk, hc⟩ := dispatch_arm h hx (by omega) (by rw [length_foldArms]; decide)
  have hlt : bits < foldRoundsTable.length := by simpa [foldArms] using hk
  simp only [foldArms, List.getElem_map] at hc
  have := lean_pcs_fold_rounds_sound _ (List.getElem_mem hlt) L hκ hκ8 rd hrd hn hS (fun _ ↦ ht)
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
theorem pairCheck_all : (List.range leanPcsPairs).all pairCheck = true := by decide +kernel

/-- A pair's depth leaves a position a squeezed word. -/
theorem pairDepth_pos {p : ℕ} (hp : p < leanPcsPairs) : 1 ≤ 192 / pairDepth p := by
  have h := List.all_eq_true.mp pairCheck_all p (List.mem_range.mpr hp)
  simp only [pairCheck, Bool.and_eq_true, Nat.ble_eq] at h
  exact h.2

theorem length_positionsArms : positionsArms.length = leanPcsPairs := by simp [positionsArms]

/-- **`level_positions` at a pair's depths**: on a memory image and the window table, at `g^S`
squeezes, `1 ≤ S` below the order of `g`, the relation of the pair's specialization is its
meaning. -/
theorem positions_meaning {κ : ℕ} (L : MemoryImage κ) (hκ : κ ≤ 32) (hrd : rd = L.read) {p S : ℕ}
    (hp : p < leanPcsPairs) (hS1 : 1 ≤ S) (hSo : S < ordG) {args rets : List E}
    (hwt : WinTabs rd (args.getD 3 0)) (hSg : args.getD 4 0 = gen ^ S)
    (hc : coreProgram.Rel rd (specId levelPositionsS [pairDepth p, pairCap p]) args rets) :
    MeaningLevelPositions S (pairDepth p) (pairCap p) rd args rets := by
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
  obtain ⟨hf, hl⟩ := lpTable_ok e he
  rw [show e.2.2.1 = pairDepth p from congrArg Prod.fst hed,
    show e.2.2.2 = pairCap p from congrArg Prod.snd hed] at hf hl
  exact lp_sound hf hl hpw hS1 hSo
    (fun a r ha hc ↦ hrd ▸ decode_query_windows_all_holds _ hshape hκ L rd hrd a r (hrd ▸ ha) hc)
    hwt hSg hc

/-- **The positions' dispatch**, at the pair `g^p`: on a memory image and the window table, at
`g^S` squeezes, `1 ≤ S` below the order of `g`, what `level_positions` establishes at the pair's
depths. -/
theorem positionsDispatch_sound {C : CallRel} (hle : CallRel.Le C (coreProgram.Rel rd)) {κ : ℕ}
    (L : MemoryImage κ) (hκ : κ ≤ 32) (hrd : rd = L.read) {x : E} {args rets : List E} {p S : ℕ}
    (h : ∃ (j : ℕ) (hj : j < positionsArms.length), x = ofK (addressOfIndex j) ∧
      C positionsArms[j] args rets) (hx : x = gen ^ p) (hp : p < leanPcsPairs) (hS1 : 1 ≤ S)
    (hSo : S < ordG) (hwt : WinTabs rd (args.getD 3 0)) (hSg : args.getD 4 0 = gen ^ S) :
    MeaningLevelPositions S (pairDepth p) (pairCap p) rd args rets := by
  have hp' : p < 20 := hp
  obtain ⟨hk, hc⟩ := dispatch_arm h hx (by omega) (by rw [length_positionsArms]; decide)
  simp only [positionsArms, List.getElem_map, List.getElem_range] at hc
  exact positions_meaning L hκ hrd hp hS1 hSo hwt hSg (hle _ _ _ hc)

/-! ## The queries -/

/-- **Every level has a query.** -/
theorem levelQueries_pos_all : sizes.all (fun n ↦
    (List.range (levelCount n)).all fun i ↦ decide (0 < levelQueries n i)) = true := by
  decide +kernel

theorem levelQueries_pos {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hi : i < levelCount n) :
    0 < levelQueries n i :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp levelQueries_pos_all n
    (mem_sizes h16 h32)) i (List.mem_range.mpr hi))

/-- **Every level squeezes two words at least.** -/
theorem levelSqueezes_two_all : sizes.all (fun n ↦
    (List.range (levelCount n)).all fun i ↦ decide (2 ≤ levelSqueezes n i)) = true := by
  decide +kernel

theorem levelSqueezes_two {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hi : i < levelCount n) :
    2 ≤ levelSqueezes n i :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp levelSqueezes_two_all n
    (mem_sizes h16 h32)) i (List.mem_range.mpr hi))

/-- A level squeezes fewer words than the order of `g`. -/
theorem levelSqueezes_lt_ordG {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hi : i < levelCount n) :
    levelSqueezes n i < ordG := by
  have hq : levelQueries n i < 2 ^ 9 := (levelTables h16 h32 hi).queries_lt
  have h1 : levelSqueezes n i ≤ levelQueries n i + 192 / levelDepth n i - 1 := Nat.div_le_self _ _
  have h2 : 192 / levelDepth n i ≤ 192 := Nat.div_le_self _ _
  unfold ordG
  omega

/-- **The query records `level_positions` leaves**, level `i` of `2^n` words: from the relation of
the level's specialization at its squeezes alone, on a memory image and the window table, every
query's record holds a position below the tree's leaves, with its windows behind its pointer
(`QueryRecsOk`). -/
theorem level_positions_recs {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hi : i < levelCount n) {κ : ℕ}
    (L : MemoryImage κ) (hκ : κ ≤ 32) (hrd : rd = L.read) {word0 fs0 queries tabs : E}
    {rets : List E} (hwt : WinTabs rd tabs)
    (hrel : coreProgram.Rel rd (specId levelPositionsS [levelDepth n i, levelCapDepth n i])
      [word0, fs0, queries, tabs, gen ^ levelSqueezes n i] rets) :
    QueryRecsOk rd queries (levelQueries n i) (levelDepth n i) (levelCapDepth n i) := by
  have hrow := levelTables h16 h32 hi
  have hPlt := hrow.pair_lt
  have hPD := hrow.pairDepth_eq
  have hPC := hrow.pairCap_eq
  have hdP : pairDepth (levelPair n i) = levelDepth n i := hPD
  have hcP : pairCap (levelPair n i) = levelCapDepth n i := hPC
  have hP1 : 1 ≤ 192 / levelDepth n i := hdP ▸ pairDepth_pos hPlt
  rw [← hdP, ← hcP] at hrel
  have hm := positions_meaning L hκ hrd hPlt (le_trans (by decide) (levelSqueezes_two h16 h32 hi))
    (levelSqueezes_lt_ordG h16 h32 hi) (by simpa using hwt) (by simp) hrel
  rw [hdP, hcP] at hm
  obtain ⟨rs, t', -, hdec, -⟩ := hm
  have hpos := sq_positions (po := 0) (Q := levelQueries n i)
    (w := fun j ↦ (word0 :: rs).getD j 0) hP1
    (rfl : levelSqueezes n i = Whir.sqCount _ _) (by simpa using hdec)
  simp only [pow_zero, mul_one] at hpos
  intro j hj bp hbp
  obtain ⟨hl, hlt, bp', hbp', hfr⟩ := hpos j hj
  rw [loadHolds_unique hbp hbp']
  exact ⟨_, hlt, hl, hfr⟩

/-! ## The root's pin -/

/-- The pin before `next`, as a flat block. -/
theorem holds_pinT {C : CallRel} {σ : Val} (lv r0 r1 r2 b : ℕ) (next : Prop)
    (kret : List E → Prop) :
    Stmt.HoldsList C rd σ (pinT lv r0 r1 r2 b) next kret ↔
      AllOk C rd σ (pinT lv r0 r1 r2 b) ∧ next :=
  holdsList_flat _ rfl next kret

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
theorem root_pin {C : CallRel} {σ : Val} {lv r0 r1 r2 b : ℕ} {st : LevelStart}
    (hst : LevelStartAt rd (σ (.n lv)) st) {root : Digest320}
    (hr : [σ (.n r0), σ (.n r1), σ (.n r2)] = digestOdd root)
    (h : AllOk C rd σ (pinT lv r0 r1 r2 b)) : root = st.root := by
  simp only [pinT, allOk_cons, allOk_nil, and_true, StmtOk, Atom.Holds] at h
  obtain ⟨la, cYInv, mLo, cY, mHi, aRoot, ha, lb, hb⟩ := h
  rw [aRoot, mLo, cYInv, mHi, cY, word_y_inv, word_y] at ha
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

end
end LeanVM.Guest.B1.LeanPcs
