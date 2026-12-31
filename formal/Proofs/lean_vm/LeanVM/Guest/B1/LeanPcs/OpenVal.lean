/-
  LeanVM.Guest.B1.LeanPcs.OpenVal

  `lean_pcs_open`'s body at a generic honest valuation: the valuation from its free words, and the
  body holding on it under the side conditions its loads, range checks and sponge ask.
-/

module

public import LeanVM.Guest.B1.LeanPcs.OpenNode
public import LeanVM.Guest.B1.LeanPcs.LevelPartsC
import LeanVM.Guest.B1.LeanPcs.OpenSound
import LeanVM.Guest.B1.KeccakGkr.Lib
import LeanVM.Core.Lemmas
import LeanVM.Core.Value.Bits
import LeanVM.Core.Value.FieldBits
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«lean_pcs_open»
import Mathlib.Tactic.Ring

/-!
# `lean_pcs_open`'s body at a valuation

`open_holds`: the body holds at `openVal I` under `OpenSide rd I`, whatever its callees are. Most of
the body's values are the constant, the product or the sum their atom writes, and `openVal` writes
them so: those atoms hold by `rfl`. The others are free (`OpenIn`): the parameters, the buffers'
pointers, the range checks' hinted words, the callees' results, the loaded words and the frame
pointer's word.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Protocol.Compile (challengeOf)
open LeanVM.Guest.B1.VerifySub (ptr ptr_add)
open LeanVM.Guest.B1.Whir (FnIs osParams)
open _root_.LeanPcs
open LeanVM.Core.Value.Keccak (cellsOfState)

@[expose] public section

/-! ## The free words -/

/-- **The free words of `lean_pcs_open`'s valuation**, each named for what it holds, in the body's
order. -/
structure OpenIn where
  /-- The parameters: the size's selector, the claim's record, its point and the tables. -/
  nsel : E
  crec : E
  point : E
  tabs : E
  /-- The seven buffers' pointers. -/
  shape : E
  stream : E
  pt : E
  pt1 : E
  chain : E
  acc : E
  eqc : E
  /-- The hinted words of the range check of the size's selector: its complement to the bound,
  and the words loaded at the two. -/
  selComp : E
  selWord : E
  selCompWord : E
  /-- What `lean_pcs_shape` returns. -/
  shapeRet : E
  /-- The seed's three cells, loaded from the claim's record. -/
  seed0 : E
  seed1 : E
  seed2 : E
  /-- The frame pointer to the seed's permutation's run. -/
  fs : E
  /-- The claim's value. -/
  value : E
  /-- The commitment's root's five lanes. -/
  root0 : E
  root1 : E
  root2 : E
  root3 : E
  root4 : E
  /-- The shape record's `SH_MID`: the counter of the level before the last. -/
  mid : E
  /-- The hinted words of the range check of the last level's counter, likewise. -/
  lastComp : E
  lastWord : E
  lastCompWord : E
  /-- The shape record's `SH_YR`. -/
  yr : E
  /-- What `lean_pcs_final` returns: the closing claim and the final polynomial's value. -/
  closing : E
  finalValue : E
  /-- What `plus_one_run` returns. -/
  plusOneRet : E
  /-- The shape record's `SH_REST`. -/
  rest : E
  /-- The first eq chain's last cell: the claim's point's weight over its first coordinates. -/
  pointMid : E
  /-- The glued weights' total, the second eq chain's last cell (the point's weight) and the running
  claim after the levels. -/
  glued : E
  pointEq : E
  lastClaim : E

namespace OpenIn

/-- The seed's permutation's state: from the seed's three cells, then zeros. -/
def S1 (I : OpenIn) : KeccakState :=
  permOf [I.seed0, I.seed1, I.seed2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The last level's counter: `shape[SH_MID] · g`. -/
abbrev last (I : OpenIn) : E := I.mid * word 2 0

/-- The last level's counter to the fifth power. -/
abbrev last5 (I : OpenIn) : E := I.last * I.last * (I.last * I.last) * I.last

/-- The stride between two eq chains: `g^(LEAN_PCS_MAX_VARIABLES + 1)`. -/
abbrev eqStride : E := word (2 ^ (leanPcsMaxVars + 1)) 0

end OpenIn

/-! ## The valuation -/

/-- **`lean_pcs_open`'s valuation from its free words**: every value that is not free is the
constant, the product or the sum its atom writes, and the two permutations' runs are their states'
cells. -/
noncomputable def openVal (I : OpenIn) : Val := fun v ↦
  [-- 0: the parameters
    I.nsel, I.crec, I.point, I.tabs,
    -- 4: the buffers
    I.shape, I.stream, I.pt, I.pt1, I.chain, I.acc, I.eqc,
    -- 11: the range check of the size's selector, the shape record's result
    rcBound leanPcsNSizes, I.selComp, I.selWord, I.selCompWord, I.shapeRet,
    -- 16: the seed's cells, one and the zero run
    I.seed0, I.seed1, I.seed2, word 1 0, 0, 0, 0, 0,
    -- 24: the seed's permutation's run
    cellsOfState I.S1 false 0, cellsOfState I.S1 false 1, cellsOfState I.S1 false 2,
    cellsOfState I.S1 false 3, cellsOfState I.S1 false 4, cellsOfState I.S1 false 5,
    cellsOfState I.S1 false 6, cellsOfState I.S1 false 7, cellsOfState I.S1 false 8,
    cellsOfState I.S1 false 9, cellsOfState I.S1 false 10, cellsOfState I.S1 false 11,
    cellsOfState I.S1 false 12,
    -- 37: the sponge's pointer, level `0`'s claim
    I.fs, I.value,
    -- 39: the root's low scalar
    I.root0, word 0 1, I.root1, word 0 1 * I.root1, I.root0 + word 0 1 * I.root1, word 0 0 1,
    I.root2, word 0 0 1 * I.root2, I.root0 + word 0 1 * I.root1 + word 0 0 1 * I.root2,
    -- 48: the root's high scalar
    I.root3, word 0 1, I.root4, word 0 1 * I.root4, I.root3 + word 0 1 * I.root4,
    -- 53: the last level's counter and its range check
    I.mid, word 2 0, I.last, rcBound leanPcsMaxLevels, I.lastComp, I.lastWord, I.lastCompWord,
    -- 60: level `0`'s shape, the loop over the levels
    word (2 ^ leanPcsHead) 0, I.shape * word (2 ^ leanPcsHead) 0,
    word 2 0, word 2 0 + I.last, word 2 0, word (2 ^ leanPcsHead) 0, I.shape * word (2 ^ leanPcsHead) 0,
    -- 67: the final level's record
    I.last * I.last, I.last * I.last * (I.last * I.last), I.last5, I.last5 * I.last5,
    I.chain * (I.last5 * I.last5),
    -- 72: the final level's shape
    word (2 ^ leanPcsHead) 0, I.shape * word (2 ^ leanPcsHead) 0, I.last * I.last,
    I.last * I.last * (I.last * I.last), I.last5, I.last5 * I.last5,
    I.shape * word (2 ^ leanPcsHead) 0 * (I.last5 * I.last5),
    -- 79: the final level's place in the point
    word 2 0, I.pt * word 2 0, I.last * I.last, I.last * I.last * (I.last * I.last), I.last5,
    I.pt * word 2 0 * I.last5,
    -- 85: the final level and the closing point's `1 +`
    I.yr, I.closing, I.finalValue, I.plusOneRet,
    -- 89: the glued weights
    0, word 1 0, word 1 0 + I.last, word 1 0, word (2 ^ leanPcsHead) 0,
    I.shape * word (2 ^ leanPcsHead) 0, I.last * I.last, I.acc * (I.last * I.last),
    -- 97: the first eq chain
    I.rest, word 1 0, word (2 ^ leanPcsFold0) 0, I.pt1 * word (2 ^ leanPcsFold0) 0,
    -- 101: the second
    OpenIn.eqStride, I.eqc * OpenIn.eqStride, I.eqc * I.rest, I.pointMid, I.point * I.rest,
    word (2 ^ leanPcsFold0) 0,
    -- 107: the terminal's check
    I.glued, I.pointEq, I.glued + I.pointEq, (I.glued + I.pointEq) * I.finalValue,
    I.lastClaim].getD v.idx 0

/-! ## What the body asks beyond its own writes -/

/-- **What `lean_pcs_open`'s body asks of the memory and of the free words**: one field for each
atom that does not hold by what the valuation writes. A load is named for the word it loads
(`OpenIn`'s field), a store `…Stored`. -/
structure OpenSide (rd : Reader) (I : OpenIn) : Prop where
  /-- The size's selector names an arm of the two dispatches. -/
  sel : ∃ j < leanPcsNSizes, I.nsel = gen ^ j
  /-- The range check of the size's selector. -/
  selRange : LoadHolds rd I.nsel 0 I.selWord ∧ rcBound leanPcsNSizes = I.nsel * I.selComp ∧
    LoadHolds rd I.selComp 0 I.selCompWord
  /-- The seed's three cells, at the claim's record, each a `KECCAK` cell. -/
  seed0 : LoadHolds rd I.crec 6 I.seed0
  seed1 : LoadHolds rd I.crec 7 I.seed1
  seed2 : LoadHolds rd I.crec 8 I.seed2
  seedTop0 : I.seed0.limb 2 = 0
  seedTop1 : I.seed1.limb 2 = 0
  seedTop2 : I.seed2.limb 2 = 0
  /-- The frame pointer names the seed's permutation's run. -/
  fsAt : StateAt rd I.fs I.S1
  /-- Level `0`'s start, stored at the chain. -/
  fsStored : LoadHolds rd I.chain lvFs I.fs
  streamStored : LoadHolds rd I.chain lvCursor I.stream
  value : LoadHolds rd I.crec 5 I.value
  claimStored : LoadHolds rd I.chain lvClaim I.value
  root0 : LoadHolds rd I.crec 0 I.root0
  root1 : LoadHolds rd I.crec 1 I.root1
  root2 : LoadHolds rd I.crec 2 I.root2
  rootLoStored :
    LoadHolds rd I.chain lvRootLo (I.root0 + word 0 1 * I.root1 + word 0 0 1 * I.root2)
  root3 : LoadHolds rd I.crec 3 I.root3
  root4 : LoadHolds rd I.crec 4 I.root4
  rootHiStored : LoadHolds rd I.chain lvRootHi (I.root3 + word 0 1 * I.root4)
  /-- The shape record's three head cells. -/
  mid : LoadHolds rd I.shape shMid I.mid
  yr : LoadHolds rd I.shape shYr I.yr
  rest : LoadHolds rd I.shape shRest I.rest
  /-- The counter of the level before the last is a word of `K`: the two loops' conditions are. -/
  midInK : IsInK I.mid
  /-- The range check of the last level's counter. -/
  lastRange : LoadHolds rd I.last 0 I.lastWord ∧ rcBound leanPcsMaxLevels = I.last * I.lastComp ∧
    LoadHolds rd I.lastComp 0 I.lastCompWord
  /-- The running weight `0` and the closing claim, stored at `acc`. -/
  accZero : LoadHolds rd I.acc 0 0
  closingStored : LoadHolds rd I.acc 1 I.closing
  /-- The first eq chain's last cell. -/
  pointMid : LoadHolds rd (I.eqc * I.rest) 0 I.pointMid
  /-- The glued weights' total and the running claim, at `acc · last²`. -/
  glued : LoadHolds rd (I.acc * (I.last * I.last)) 0 I.glued
  lastClaim : LoadHolds rd (I.acc * (I.last * I.last)) 1 I.lastClaim
  /-- The second eq chain's last cell. -/
  pointEq : LoadHolds rd I.eqc (leanPcsMaxVars + 1 + leanPcsFold0) I.pointEq
  /-- The terminal's equation. -/
  fin : (I.glued + I.pointEq) * I.finalValue = I.lastClaim

/-! ## The valuation's words -/

section Words

variable (I : OpenIn)

/-- The parameters' words. -/
theorem openVal_params :
    (osParams 4).map (openVal I) = [I.nsel, I.crec, I.point, I.tabs] := rfl

theorem openVal_sel : openVal I oNsel = I.nsel := rfl

/-- The condition of the loop over the levels after the first. -/
theorem openVal_levelsCond :
    openVal I oLevelsCond = word 2 0 + I.last := rfl

/-- The seed's permutation's run holds its state's cells. -/
theorem openVal_run1 (k : ℕ) (hk : k < 13) :
    openVal I (.n (val% «lean_pcs_open» "sp" + k)) = cellsOfState I.S1 false ⟨k, hk⟩ := by
  interval_cases k <;> rfl

/-- The words the seed's permutation reads. -/
theorem openVal_seedIns : openSeedIns.map (openVal I) =
    [I.seed0, I.seed1, I.seed2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := rfl

/-- **The seed's state**, where the three cells loaded are a seed's. -/
theorem OpenIn.S1_seed {seed : Digest320} (h : [I.seed0, I.seed1, I.seed2] = digestEven seed) :
    I.S1 = keccakF1600 (Compile.seedInput #v[seed[0], seed[1], seed[2], seed[3]]
      #v[seed[4], 0, 0, 0]) := by
  rw [← permOf_seed, ← h]
  rfl

/-- **The eight frames' words**: each call's function, argument words, result words and whether it
is entered, at the arm `i` of the two dispatches. -/
theorem openVal_calls (i : ℕ) :
    (openCalls i (openVal I)).map
        (fun c ↦ (c.f, c.args.map (openVal I), c.rets.map (openVal I), c.taken)) =
      [(shapeFns.getD i 0, [I.shape], [I.shapeRet], true),
        (fn_idx% «lean_pcs_level__L1_L6», [I.chain, I.shape * word (2 ^ leanPcsHead) 0, I.pt, I.tabs], [],
          true),
        (fn_idx% «lean_pcs_open_loop0»,
          [word 2 0, I.last, I.chain, I.shape * word (2 ^ leanPcsHead) 0, I.pt, I.tabs], [],
          decide (word 2 0 + I.last ≠ 0)),
        (fn_idx% «lean_pcs_final»,
          [I.chain * (I.last5 * I.last5), I.shape * word (2 ^ leanPcsHead) 0 * (I.last5 * I.last5),
            I.pt * word 2 0 * I.last5, I.tabs, I.yr], [I.closing, I.finalValue], true),
        (plusOneArms.getD i 0, [I.pt1, I.pt], [I.plusOneRet], true),
        (fn_idx% «lean_pcs_open_loop1»,
          [word 1 0, I.last, I.chain, I.shape * word (2 ^ leanPcsHead) 0, I.pt, I.pt1, I.acc], [],
          decide (word 1 0 + I.last ≠ 0)),
        (fn_idx% «eq_prefix_chain»,
          [I.eqc, word 1 0, I.point, I.pt1 * word (2 ^ leanPcsFold0) 0, I.rest], [], true),
        (fn_idx% «eq_prefix_chain»,
          [I.eqc * OpenIn.eqStride, I.pointMid, I.point * I.rest, I.pt1, word (2 ^ leanPcsFold0) 0], [],
          true)] := rfl

/-- The buffers' pointers, as the body's `HeapBuf`s bind them. -/
theorem openVal_allocs : ((openPre.filterMap Main.Stmt.allocSz).map Prod.fst).map (openVal I) =
    [I.shape, I.stream, I.pt, I.pt1, I.chain, I.acc, I.eqc] := by
  rw [openPre_allocs]
  rfl

/-- **The loads' pointer words and offsets**, the stores among them, in order. -/
theorem openVal_loadPtrs : (openPre.filterMap Stmt.loadS).map (fun q ↦ (openVal I q.1, q.2)) =
    [(I.crec, 6), (I.crec, 7), (I.crec, 8), (I.chain, lvFs), (I.chain, lvCursor), (I.crec, 5),
      (I.chain, lvClaim), (I.crec, 0), (I.crec, 1), (I.crec, 2),
      (I.chain, lvRootLo), (I.crec, 3), (I.crec, 4), (I.chain, lvRootHi), (I.shape, shMid),
      (I.shape, shYr), (I.acc, 0), (I.acc, 1), (I.shape, shRest), (I.eqc * I.rest, 0),
      (I.acc * (I.last * I.last), 0), (I.eqc, leanPcsMaxVars + 1 + leanPcsFold0),
      (I.acc * (I.last * I.last), 1)] := by
  rw [openPre_loads]
  rfl

end Words

/-! ## The words at pointers -/

/-- **The buffers and the point at pointers**, each at `g` to its address, and the shape record's
counters of `L` levels and of `r` coordinates after level `0`'s folds. -/
structure OpenIn.Ptrs (I : OpenIn) (b ptE pt1E chainE accE eqcE pointE L r : ℕ) :
    Prop where
  shape : I.shape = ptr b
  pt : I.pt = ptr ptE
  pt1 : I.pt1 = ptr pt1E
  chain : I.chain = ptr chainE
  acc : I.acc = ptr accE
  eqc : I.eqc = ptr eqcE
  point : I.point = ptr pointE
  mid : I.mid = gen ^ (L - 2)
  rest : I.rest = gen ^ r
  two_le : 2 ≤ L
  le_six : L ≤ 6

namespace OpenIn.Ptrs

variable {I : OpenIn} {b ptE pt1E chainE accE eqcE pointE L r : ℕ}

section

variable (h : I.Ptrs b ptE pt1E chainE accE eqcE pointE L r)
include h

/-- The last level's counter. -/
theorem last : I.last = gen ^ (L - 1) := by
  have e : L - 2 + 1 = L - 1 := by have := h.two_le; omega
  rw [OpenIn.last, h.mid, word_gen, ← pow_succ, e]

theorem last2 : I.last * I.last = gen ^ (2 * (L - 1)) := by
  rw [h.last]
  ring

theorem last5 : I.last5 = gen ^ (5 * (L - 1)) := by
  rw [OpenIn.last5, h.last]
  ring

theorem last10 : I.last5 * I.last5 = gen ^ (10 * (L - 1)) := by
  rw [h.last5]
  ring

/-- **The loop over the levels after the first is entered unless there are two levels.** -/
theorem levelsCond : word 2 0 + I.last ≠ 0 ↔ L ≠ 2 := by
  have h2 := h.two_le
  have h6 := h.le_six
  rw [h.last, word_gen]
  constructor
  · intro hne hL
    apply hne
    rw [hL]
    show gen + gen ^ 1 = 0
    rw [pow_one]
    exact e_add_self _
  · intro hne heq
    have := gen_pow_inj (a := 1) (b := L - 1) (by omega) (by omega)
      (by rw [pow_one]; exact e_add_eq_zero_iff.mp heq)
    omega

/-- **The loop over the glued weights is entered.** -/
theorem gluedCond : word 1 0 + I.last ≠ 0 := by
  have h2 := h.two_le
  have h6 := h.le_six
  rw [h.last, word_one]
  intro heq
  have := gen_pow_inj (a := 0) (b := L - 1) (by omega) (by omega)
    (by rw [pow_zero]; exact e_add_eq_zero_iff.mp heq)
  omega

theorem levelsTaken : decide (word 2 0 + I.last ≠ 0) = decide (L ≠ 2) :=
  decide_eq_decide.mpr h.levelsCond

theorem gluedTaken : decide (word 1 0 + I.last ≠ 0) = true := decide_eq_true h.gluedCond

/-- The levels' shapes: the shape record after its head. -/
theorem levelShape : I.shape * word (2 ^ leanPcsHead) 0 = ptr (b + leanPcsHead) := by
  rw [h.shape, word_two_pow (a := leanPcsHead) (by decide)]
  exact (ptr_add _ _).symm

/-- The final level's record. -/
theorem finalRec : I.chain * (I.last5 * I.last5) = ptr (chainE + leanPcsLv * (L - 1)) := by
  rw [h.chain, h.last10]
  exact (ptr_add _ _).symm

/-- The final level's shape. -/
theorem finalShape : I.shape * word (2 ^ leanPcsHead) 0 * (I.last5 * I.last5) =
    ptr (b + leanPcsHead + leanPcsLs * (L - 1)) := by
  rw [h.levelShape, h.last10]
  exact (ptr_add _ _).symm

/-- The final level's place in the closing point. -/
theorem finalPt : I.pt * word 2 0 * I.last5 = ptr (ptE + (1 + leanPcsFold * (L - 1))) := by
  rw [h.pt, h.last5, word_gen,
    show ptE + (1 + leanPcsFold * (L - 1)) = ptE + 1 + 5 * (L - 1) from (Nat.add_assoc _ _ _).symm,
    ptr_add, ptr_add, pow_one]

/-- The glued weights' total and the running claim: the cells of `acc` after the levels'. -/
theorem accEnd : I.acc * (I.last * I.last) = ptr (accE + 2 * (L - 1)) := by
  rw [h.acc, h.last2]
  exact (ptr_add _ _).symm

/-- The closing point's `1 +` after level `0`'s folds. -/
theorem pt1Fold : I.pt1 * word (2 ^ leanPcsFold0) 0 = ptr (pt1E + leanPcsFold0) := by
  rw [h.pt1, word_two_pow (a := leanPcsFold0) (by decide)]
  exact (ptr_add _ _).symm

theorem eqc1 : I.eqc * OpenIn.eqStride = ptr (eqcE + (leanPcsMaxVars + 1)) := by
  rw [h.eqc, show OpenIn.eqStride = gen ^ (leanPcsMaxVars + 1) from word_two_pow (by decide)]
  exact (ptr_add _ _).symm

/-- The first eq chain's last cell's pointer. -/
theorem eqcRest : I.eqc * I.rest = ptr (eqcE + r) := by
  rw [h.eqc, h.rest]
  exact (ptr_add _ _).symm

theorem pointRest : I.point * I.rest = ptr (pointE + r) := by
  rw [h.point, h.rest]
  exact (ptr_add _ _).symm

/-- **The eight frames' words, as pointers**: each call's function, argument words, result words and
whether it is entered, at the arm `i` of the two dispatches. -/
theorem calls (i : ℕ) :
    (openCalls i (openVal I)).map
        (fun c ↦ (c.f, c.args.map (openVal I), c.rets.map (openVal I), c.taken)) =
      [(shapeFns.getD i 0, [ptr b], [I.shapeRet], true),
        (fn_idx% «lean_pcs_level__L1_L6», [ptr (chainE + leanPcsLv * 0), ptr (b + leanPcsHead), ptr ptE, I.tabs],
          [], true),
        (fn_idx% «lean_pcs_open_loop0»,
          [gen ^ 1, gen ^ (L - 1), ptr chainE, ptr (b + leanPcsHead), ptr ptE, I.tabs], [],
          decide (L ≠ 2)),
        (fn_idx% «lean_pcs_final»,
          [ptr (chainE + leanPcsLv * (L - 1)), ptr (b + leanPcsHead + leanPcsLs * (L - 1)),
            ptr (ptE + (1 + leanPcsFold * (L - 1))), I.tabs, I.yr], [I.closing, I.finalValue], true),
        (plusOneArms.getD i 0, [ptr pt1E, ptr ptE], [I.plusOneRet], true),
        (fn_idx% «lean_pcs_open_loop1»,
          [gen ^ 0, gen ^ (L - 1), ptr chainE, ptr (b + leanPcsHead), ptr ptE, ptr pt1E, ptr accE],
          [], true),
        (fn_idx% «eq_prefix_chain»,
          [ptr eqcE, 1, ptr pointE, ptr (pt1E + leanPcsFold0), gen ^ r], [], true),
        (fn_idx% «eq_prefix_chain»,
          [ptr (eqcE + (leanPcsMaxVars + 1)), I.pointMid, ptr (pointE + r), ptr pt1E, gen ^ leanPcsFold0],
          [], true)] := by
  rw [show chainE + leanPcsLv * 0 = chainE from rfl, openVal_calls, h.levelsTaken, h.gluedTaken,
    h.finalShape, h.finalRec, h.finalPt, h.levelShape, h.pt1Fold, h.eqc1, h.pointRest, h.last,
    h.shape, h.chain, h.pt, h.pt1, h.acc, h.eqc, h.point, h.rest, word_gen, word_one,
    word_two_pow (a := leanPcsFold0) (by decide), pow_zero, pow_one]

end

end OpenIn.Ptrs

/-! ## The body's parts -/

section Parts

variable {rd : Reader} {I : OpenIn}

private theorem isInK_word' (n : ℕ) : IsInK (word n 0) := ofK_isInK (K.ofBits n)

/-- A dispatch on the size's selector holds, whatever its callees are. -/
private theorem open_disp (h : OpenSide rd I) {fs : List FnId} (hl : fs.length = leanPcsNSizes) :
    ∃ j, ∃ (_ : j < fs.length), openVal I oNsel = ofK (addressOfIndex j) ∧ True := by
  obtain ⟨j, hj, hx⟩ := h.sel
  exact ⟨j, by rw [hl]; exact hj, by rw [openVal_sel, hx, gen_pow_eq_ofK], trivial⟩

/-- The seed's permutation. -/
private theorem open_perm1 (h : OpenSide rd I) :
    (Atom.keccak (openSeedIns ++ zeroSlots (val% «lean_pcs_open» "zero"))
      (vRun (val% «lean_pcs_open» "sp") 13) fsFlags).Holds rd (openVal I) := by
  refine (holds_keccak_permA rfl (length_vRun (val% «lean_pcs_open» "sp") 13) ⟨rfl, rfl⟩).mpr
    ⟨fun k ↦ ?_, fun c ↦ ?_⟩
  · have e : ∀ j (hj : j < 13), (openVal I (openSeedIns[j]'hj)).limb 2 = 0 := by
      intro j hj
      interval_cases j <;> first | exact h.seedTop0 | exact h.seedTop1 | exact h.seedTop2 | rfl
    exact e k.val k.isLt
  · rw [getElem_vRun, openVal_seedIns]
    exact openVal_run1 I c.val c.isLt

/-- The frame pointer to the seed's permutation's run. -/
private theorem open_addr (h : OpenSide rd I) :
    (Atom.frameAddr oSpPtr (vRun (val% «lean_pcs_open» "sp") 13)).Holds rd (openVal I) :=
  addrT_holds_of (p := I.fs) rfl h.fsAt (runOf_of_cells fun k hk ↦ openVal_run1 I k hk)

private theorem open_levelsCondK (h : OpenSide rd I) :
    IsInK (openVal I oLevelsCond) :=
  isInK_add (isInK_word' 2) (isInK_mul h.midInK (isInK_word' 2))

private theorem open_gluedCondK (h : OpenSide rd I) :
    IsInK (openVal I oGluedCond) :=
  isInK_add (isInK_word' 1) (isInK_mul h.midInK (isInK_word' 2))

private theorem open_fin (h : OpenSide rd I) : openVal I oLhs + openVal I oRhs = 0 := by
  show (I.glued + I.pointEq) * I.finalValue + I.lastClaim = 0
  rw [h.fin]
  exact e_add_self _

/-- The head holds: the buffers, the range check of the size's selector, the shape record and the
scalars' hint. -/
theorem openHead_holds (h : OpenSide rd I) {next : Prop} (hn : next) {kret : List E → Prop} :
    Stmt.HoldsList (fun _ _ _ ↦ True) rd (openVal I) openHead next kret := by
  rw [openHead, holdsList_append, holdsList_append]
  simp only [rcT, Stmt.HoldsList, Stmt.Holds, Atom.Holds]
  exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, rfl, h.selRange,
    open_disp h rfl, trivial, hn⟩

/-- The sponge holds: the seed's cells, the permutation and the frame pointer. -/
theorem openSeed_holds (h : OpenSide rd I) {next : Prop} (hn : next) {kret : List E → Prop} :
    Stmt.HoldsList (fun _ _ _ ↦ True) rd (openVal I) openSeed next kret := by
  simp only [openSeed, permA, addrT, Stmt.HoldsList, Stmt.Holds]
  exact ⟨h.seed0, h.seed1, h.seed2, rfl, rfl, rfl, rfl, rfl, open_perm1 h, open_addr h, hn⟩

/-- Level `0`'s start is stored at the chain. -/
theorem openRecord_holds (h : OpenSide rd I) {next : Prop} (hn : next) {kret : List E → Prop} :
    Stmt.HoldsList (fun _ _ _ ↦ True) rd (openVal I) openRecord next kret := by
  simp only [openRecord, Stmt.HoldsList, Stmt.Holds, Atom.Holds]
  exact ⟨h.fsStored, h.streamStored, h.value, h.claimStored, h.root0, rfl,
    h.root1, rfl, rfl, rfl, h.root2, rfl, rfl, h.rootLoStored, h.root3, rfl, h.root4, rfl, rfl,
    h.rootHiStored, hn⟩

/-- The levels hold, whatever their callees are. -/
theorem openLevels_holds (h : OpenSide rd I) {next : Prop} (hn : next) {kret : List E → Prop} :
    Stmt.HoldsList (fun _ _ _ ↦ True) rd (openVal I) openLevels next kret := by
  rw [openLevels, holdsList_append, holdsList_append]
  simp only [rcT, Stmt.HoldsList, Stmt.Holds, Atom.Holds]
  exact ⟨h.mid, rfl, rfl, rfl, h.lastRange, rfl, rfl, trivial, rfl, rfl, rfl, rfl, rfl,
    open_levelsCondK h, fun _ ↦ trivial, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, h.yr, trivial, open_disp h rfl, hn⟩

/-- The glued weights hold, whatever their callee is. -/
theorem openGlued_holds (h : OpenSide rd I) {next : Prop} (hn : next) {kret : List E → Prop} :
    Stmt.HoldsList (fun _ _ _ ↦ True) rd (openVal I) openGlued next kret := by
  simp only [openGlued, Stmt.HoldsList, Stmt.Holds, Atom.Holds]
  exact ⟨rfl, h.accZero, h.closingStored, rfl, rfl, rfl, rfl, rfl, open_gluedCondK h,
    fun _ ↦ trivial, rfl, rfl, hn⟩

/-- The terminal's check holds, whatever the eq chains are. -/
theorem openClose_holds (h : OpenSide rd I) :
    Stmt.HoldsList (fun _ _ _ ↦ True) rd (openVal I) openClose False (fun r ↦ r = []) := by
  simp only [openClose, Stmt.HoldsList, Stmt.Holds, Atom.Holds]
  exact ⟨h.rest, rfl, rfl, rfl, trivial, rfl, rfl, rfl, h.pointMid, rfl, rfl, trivial, h.glued,
    h.pointEq, rfl, rfl, h.lastClaim, open_fin h, rfl⟩

end Parts

/-! ## The body -/

/-- **`lean_pcs_open`'s body holds at the valuation of its free words**, whatever its callees are,
under the side conditions `OpenSide`. -/
theorem open_holds (rd : Reader) (I : OpenIn) (h : OpenSide rd I) :
    Stmt.HoldsList (fun _ _ _ ↦ True) rd (openVal I) openBody False (fun r ↦ r = []) := by
  rw [openBody, holdsList_append, holdsList_append, holdsList_append, holdsList_append,
    holdsList_append]
  exact openHead_holds h (openSeed_holds h (openRecord_holds h (openLevels_holds h
    (openGlued_holds h (openClose_holds h)))))

end
end LeanVM.Guest.B1.LeanPcs
