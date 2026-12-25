/-
  LeanVM.Guest.B1.Pcs.OpenVal

  `pcs_open`'s body at a generic honest valuation: the valuation from its free words, and the
  body holding on it under the side conditions its loads, range checks and sponge ask.
-/

module

public import LeanVM.Guest.B1.Pcs.OpenNode
public import LeanVM.Guest.B1.Pcs.LevelPartsC
import LeanVM.Guest.B1.Pcs.OpenSound
import LeanVM.Guest.B1.KeccakGkr.Lib
import LeanVM.Core.Lemmas
import LeanVM.Core.Value.Bits
import LeanVM.Core.Value.FieldBits
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«pcs_open»
import Mathlib.Tactic.Ring

/-!
# `pcs_open`'s body at a valuation

`pcs_open`'s body binds 144 values. Most are the constant, the product or the sum their atom
writes. The others are free: the parameters, the buffers' pointers, the range checks' hinted
words, the callees' results, the loaded words and the frame pointer's word. The two permutations'
runs are the cells of the seed's state and of the first squeeze's.

* `OpenIn`: the free words; `OpenIn.S1`, `OpenIn.S2`, `OpenIn.eps`, `OpenIn.last`: the two
  sponge states, the batching challenge and the last level's counter, as the body computes them.
* `openVal`: the valuation, a list; every value that is not free is literally what its atom
  writes, so those atoms hold by `rfl`.
* `OpenSide`: what the other atoms ask of the memory and of the free words: the loads and the
  stores, the two range checks, the size's selector, the seed's cells, the frame pointer and the
  terminal's equation.
* **`open_holds`**: the body holds at `openVal I` under `OpenSide rd I`, whatever its callees
  are.
* `openVal_params`, `openVal_calls`, `openVal_eps`,
  `openVal_loadPtrs`: the valuation's words that a caller of `open_holds` matches against its
  callees and its memory.
* `OpenIn.Ptrs`: the buffers and the two points at pointers, the shape record's two counters at
  powers of `g`; `OpenIn.Ptrs.calls`: the ten frames' words then, as pointers.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Protocol.Compile (challengeOf)
open LeanVM.Guest.B1.VerifySub (ptr ptr_add)
open LeanVM.Guest.B1.Whir (FnIs osParams)
open LeanPcs

@[expose] public section

/-! ## The free words -/

/-- **The free words of `pcs_open`'s valuation**, each named for what it holds, in the body's
order. -/
structure OpenIn where
  /-- The parameters: the size's selector, the claim's record, its point, the out-of-domain point
  and the tables. -/
  nsel : E
  crec : E
  point : E
  oodp : E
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
  /-- What `pcs_shape` returns. -/
  shapeRet : E
  /-- The seed's three cells, loaded from the claim's record. -/
  seed0 : E
  seed1 : E
  seed2 : E
  /-- The frame pointer to the first squeeze's run. -/
  fs : E
  /-- The claim's value and the commitment's out-of-domain value. -/
  value : E
  oodValue : E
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
  /-- What `pcs_final` returns: the closing claim and the final polynomial's value. -/
  closing : E
  finalValue : E
  /-- What `plus_one_run` returns. -/
  plusOneRet : E
  /-- The shape record's `SH_REST`. -/
  rest : E
  /-- The first and the third eq chains' last cells: the claim's point's and the out-of-domain
  point's weights over their first coordinates. -/
  pointMid : E
  oodMid : E
  /-- The glued weights' total, the second and the fourth eq chains' last cells (the two points'
  weights) and the running claim after the levels. -/
  glued : E
  pointEq : E
  oodEq : E
  lastClaim : E

namespace OpenIn

/-- The seed's permutation's state: from the seed's three cells, then zeros. -/
def S1 (I : OpenIn) : KeccakState :=
  permOf [I.seed0, I.seed1, I.seed2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The first squeeze's state. -/
def S2 (I : OpenIn) : KeccakState := (⟨I.S1, []⟩ : Fs).perm

/-- The batching challenge, as `challenge_from_state` computes it. -/
abbrev eps (I : OpenIn) : E :=
  cellsOfState I.S2 false 0 + word 0 0 1 * cellsOfState I.S2 false 1

/-- The last level's counter: `shape[SH_MID] · g`. -/
abbrev last (I : OpenIn) : E := I.mid * word 2 0

/-- The last level's counter to the fifth power. -/
abbrev last5 (I : OpenIn) : E := I.last * I.last * (I.last * I.last) * I.last

/-- The stride between two eq chains: `g^(PCS_MAX_VARS + 1)`. -/
abbrev eqStride : E := word (2 ^ (pcsMaxVars + 1)) 0

end OpenIn

/-! ## The valuation -/

/-- **`pcs_open`'s valuation from its free words**: every value that is not free is the constant,
the product or the sum its atom writes, and the two permutations' runs are their states' cells. -/
noncomputable def openVal (I : OpenIn) : Val := fun v ↦
  [-- 0: the parameters
    I.nsel, I.crec, I.point, I.oodp, I.tabs,
    -- 5: the buffers
    I.shape, I.stream, I.pt, I.pt1, I.chain, I.acc, I.eqc,
    -- 12: the range check of the size's selector, the shape record's result
    rcBound pcsNSizes, I.selComp, I.selWord, I.selCompWord, I.shapeRet,
    -- 17: the seed's cells, one and the zero run
    I.seed0, I.seed1, I.seed2, word 1 0, 0, 0, 0, 0,
    -- 25: the seed's permutation's run
    cellsOfState I.S1 false 0, cellsOfState I.S1 false 1, cellsOfState I.S1 false 2,
    cellsOfState I.S1 false 3, cellsOfState I.S1 false 4, cellsOfState I.S1 false 5,
    cellsOfState I.S1 false 6, cellsOfState I.S1 false 7, cellsOfState I.S1 false 8,
    cellsOfState I.S1 false 9, cellsOfState I.S1 false 10, cellsOfState I.S1 false 11,
    cellsOfState I.S1 false 12,
    -- 38: the first squeeze's run
    cellsOfState I.S2 false 0, cellsOfState I.S2 false 1, cellsOfState I.S2 false 2,
    cellsOfState I.S2 false 3, cellsOfState I.S2 false 4, cellsOfState I.S2 false 5,
    cellsOfState I.S2 false 6, cellsOfState I.S2 false 7, cellsOfState I.S2 false 8,
    cellsOfState I.S2 false 9, cellsOfState I.S2 false 10, cellsOfState I.S2 false 11,
    cellsOfState I.S2 false 12,
    -- 51: the batching challenge and the sponge's pointer
    word 0 0 1, word 0 0 1 * cellsOfState I.S2 false 1, I.eps, I.fs,
    -- 55: level `0`'s claim
    I.value, I.oodValue, I.eps * I.oodValue, I.value + I.eps * I.oodValue,
    -- 59: the root's low scalar
    I.root0, word 0 1, I.root1, word 0 1 * I.root1, I.root0 + word 0 1 * I.root1, word 0 0 1,
    I.root2, word 0 0 1 * I.root2, I.root0 + word 0 1 * I.root1 + word 0 0 1 * I.root2,
    -- 68: the root's high scalar
    I.root3, word 0 1, I.root4, word 0 1 * I.root4, I.root3 + word 0 1 * I.root4,
    -- 73: the last level's counter and its range check
    I.mid, word 2 0, I.last, rcBound pcsMaxLevels, I.lastComp, I.lastWord, I.lastCompWord,
    -- 80: level `0`'s shape, the loop over the levels
    word (2 ^ pcsHead) 0, I.shape * word (2 ^ pcsHead) 0,
    word 2 0, word 2 0 + I.last, word 2 0, word (2 ^ pcsHead) 0, I.shape * word (2 ^ pcsHead) 0,
    -- 87: the final level's record
    I.last * I.last, I.last * I.last * (I.last * I.last), I.last5, I.last5 * I.last5,
    I.chain * (I.last5 * I.last5),
    -- 92: the final level's shape
    word (2 ^ pcsHead) 0, I.shape * word (2 ^ pcsHead) 0, I.last * I.last,
    I.last * I.last * (I.last * I.last), I.last5, I.last5 * I.last5,
    I.shape * word (2 ^ pcsHead) 0 * (I.last5 * I.last5),
    -- 99: the final level's place in the point
    word 2 0, I.pt * word 2 0, I.last * I.last, I.last * I.last * (I.last * I.last), I.last5,
    I.pt * word 2 0 * I.last5,
    -- 105: the final level and the closing point's `1 +`
    I.yr, I.closing, I.finalValue, I.plusOneRet,
    -- 109: the glued weights
    0, word 1 0, word 1 0 + I.last, word 1 0, word (2 ^ pcsHead) 0,
    I.shape * word (2 ^ pcsHead) 0, I.last * I.last, I.acc * (I.last * I.last),
    -- 117: the first eq chain
    I.rest, word 1 0, word (2 ^ pcsFold0) 0, I.pt1 * word (2 ^ pcsFold0) 0,
    -- 121: the second
    OpenIn.eqStride, I.eqc * OpenIn.eqStride, I.eqc * I.rest, I.pointMid, I.point * I.rest,
    word (2 ^ pcsFold0) 0,
    -- 127: the third
    OpenIn.eqStride, I.eqc * OpenIn.eqStride * OpenIn.eqStride, word (2 ^ pcsFold0) 0,
    I.pt1 * word (2 ^ pcsFold0) 0,
    -- 131: the fourth
    OpenIn.eqStride, I.eqc * OpenIn.eqStride * OpenIn.eqStride * OpenIn.eqStride,
    I.eqc * I.rest, I.oodMid, I.oodp * I.rest, word (2 ^ pcsFold0) 0,
    -- 137: the terminal's check
    I.glued, I.pointEq, I.glued + I.pointEq, I.oodEq, I.glued + I.pointEq + I.oodEq,
    (I.glued + I.pointEq + I.oodEq) * I.finalValue, I.lastClaim].getD v.idx 0

/-! ## What the body asks beyond its own writes -/

/-- **What `pcs_open`'s body asks of the memory and of the free words**: one field for each atom
that does not hold by what the valuation writes. A load is named for the word it loads
(`OpenIn`'s field), a store `…Stored`. -/
structure OpenSide (rd : Reader) (I : OpenIn) : Prop where
  /-- The size's selector names an arm of the two dispatches. -/
  sel : ∃ j < pcsNSizes, I.nsel = gen ^ j
  /-- The range check of the size's selector. -/
  selRange : LoadHolds rd I.nsel 0 I.selWord ∧ rcBound pcsNSizes = I.nsel * I.selComp ∧
    LoadHolds rd I.selComp 0 I.selCompWord
  /-- The seed's three cells, at the claim's record, each a `KECCAK` cell. -/
  seed0 : LoadHolds rd I.crec 7 I.seed0
  seed1 : LoadHolds rd I.crec 8 I.seed1
  seed2 : LoadHolds rd I.crec 9 I.seed2
  seedTop0 : I.seed0.limb 2 = 0
  seedTop1 : I.seed1.limb 2 = 0
  seedTop2 : I.seed2.limb 2 = 0
  /-- The frame pointer names the first squeeze's run. -/
  fsAt : StateAt rd I.fs I.S2
  /-- Level `0`'s start, stored at the chain. -/
  fsStored : LoadHolds rd I.chain lvFs I.fs
  streamStored : LoadHolds rd I.chain lvCursor I.stream
  value : LoadHolds rd I.crec 6 I.value
  oodValue : LoadHolds rd I.crec 5 I.oodValue
  claimStored : LoadHolds rd I.chain lvClaim (I.value + I.eps * I.oodValue)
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
  lastRange : LoadHolds rd I.last 0 I.lastWord ∧ rcBound pcsMaxLevels = I.last * I.lastComp ∧
    LoadHolds rd I.lastComp 0 I.lastCompWord
  /-- The running weight `0` and the closing claim, stored at `acc`. -/
  accZero : LoadHolds rd I.acc 0 0
  closingStored : LoadHolds rd I.acc 1 I.closing
  /-- The first and the third eq chains' last cells. -/
  pointMid : LoadHolds rd (I.eqc * I.rest) 0 I.pointMid
  oodMid : LoadHolds rd (I.eqc * I.rest) (2 * (pcsMaxVars + 1)) I.oodMid
  /-- The glued weights' total and the running claim, at `acc · last²`. -/
  glued : LoadHolds rd (I.acc * (I.last * I.last)) 0 I.glued
  lastClaim : LoadHolds rd (I.acc * (I.last * I.last)) 1 I.lastClaim
  /-- The second and the fourth eq chains' last cells. -/
  pointEq : LoadHolds rd I.eqc (pcsMaxVars + 1 + pcsFold0) I.pointEq
  oodEq : LoadHolds rd I.eqc (3 * (pcsMaxVars + 1) + pcsFold0) I.oodEq
  /-- The terminal's equation. -/
  fin : (I.glued + I.pointEq + I.oodEq) * I.finalValue = I.lastClaim

/-! ## The valuation's words -/

section Words

variable (I : OpenIn)

/-- The parameters' words. -/
theorem openVal_params :
    (osParams 5).map (openVal I) = [I.nsel, I.crec, I.point, I.oodp, I.tabs] := rfl

theorem openVal_sel : openVal I (.n (val% «pcs_open» "nsel")) = I.nsel := rfl

/-- The condition of the loop over the levels after the first. -/
theorem openVal_levelsCond :
    openVal I (.n (val% «pcs_open» "levels_cond")) = word 2 0 + I.last := rfl

/-- The seed's permutation's run holds its state's cells. -/
theorem openVal_run1 (k : ℕ) (hk : k < 13) :
    openVal I (.n (val% «pcs_open» "sp" + k)) = cellsOfState I.S1 false ⟨k, hk⟩ := by
  interval_cases k <;> rfl

/-- The first squeeze's run holds its state's cells. -/
theorem openVal_run2 (k : ℕ) (hk : k < 13) :
    openVal I (.n (val% «pcs_open» "se" + k)) = cellsOfState I.S2 false ⟨k, hk⟩ := by
  interval_cases k <;> rfl

/-- The words the seed's permutation reads. -/
theorem openVal_seedIns : openSeedIns.map (openVal I) =
    [I.seed0, I.seed1, I.seed2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := rfl

/-- **The batching challenge is the first squeeze's state's.** -/
theorem openVal_eps : openVal I (.n (val% «pcs_open» "eps")) = challengeOf I.S2 :=
  challengeT_value (σ := openVal I) (s0 := .n (val% «pcs_open» "se")) (s1 := .n 39) (b
    := val% «pcs_open» "eps~2") ⟨rfl, rfl, rfl⟩ rfl rfl

theorem OpenIn.eps_eq : I.eps = challengeOf I.S2 := openVal_eps I

/-- The first squeeze of the sponge at the seed's state: the batching challenge, then the state the
frame pointer names. -/
theorem OpenIn.squeeze : (⟨I.S1, []⟩ : Fs).squeeze = (I.eps, ⟨I.S2, []⟩) := by
  rw [OpenIn.eps_eq]
  rfl

/-- **The seed's state**, where the three cells loaded are a seed's. -/
theorem OpenIn.S1_seed {seed : Digest320} (h : [I.seed0, I.seed1, I.seed2] = digestEven seed) :
    I.S1 = keccakF1600 (Compile.seedInput #v[seed[0], seed[1], seed[2], seed[3]]
      #v[seed[4], 0, 0, 0]) := by
  rw [← permOf_seed, ← h]
  rfl

/-- **The ten frames' words**: each call's function, argument words, result words and whether it
is entered, at the arm `i` of the two dispatches. -/
theorem openVal_calls (i : ℕ) :
    (openCalls i (openVal I)).map
        (fun c ↦ (c.f, c.args.map (openVal I), c.rets.map (openVal I), c.taken)) =
      [(shapeFns.getD i 0, [I.shape], [I.shapeRet], true),
        (fn_idx% «pcs_level__L1_L6», [I.chain, I.shape * word (2 ^ pcsHead) 0, I.pt, I.tabs], [],
          true),
        (fn_idx% «pcs_open_loop0»,
          [word 2 0, I.last, I.chain, I.shape * word (2 ^ pcsHead) 0, I.pt, I.tabs], [],
          decide (word 2 0 + I.last ≠ 0)),
        (fn_idx% «pcs_final»,
          [I.chain * (I.last5 * I.last5), I.shape * word (2 ^ pcsHead) 0 * (I.last5 * I.last5),
            I.pt * word 2 0 * I.last5, I.tabs, I.yr], [I.closing, I.finalValue], true),
        (plusOneArms.getD i 0, [I.pt1, I.pt], [I.plusOneRet], true),
        (fn_idx% «pcs_open_loop1»,
          [word 1 0, I.last, I.chain, I.shape * word (2 ^ pcsHead) 0, I.pt, I.pt1, I.acc], [],
          decide (word 1 0 + I.last ≠ 0)),
        (fn_idx% «eq_prefix_chain»,
          [I.eqc, word 1 0, I.point, I.pt1 * word (2 ^ pcsFold0) 0, I.rest], [], true),
        (fn_idx% «eq_prefix_chain»,
          [I.eqc * OpenIn.eqStride, I.pointMid, I.point * I.rest, I.pt1, word (2 ^ pcsFold0) 0], [],
          true),
        (fn_idx% «eq_prefix_chain»,
          [I.eqc * OpenIn.eqStride * OpenIn.eqStride, I.eps, I.oodp,
            I.pt1 * word (2 ^ pcsFold0) 0, I.rest], [], true),
        (fn_idx% «eq_prefix_chain»,
          [I.eqc * OpenIn.eqStride * OpenIn.eqStride * OpenIn.eqStride, I.oodMid, I.oodp * I.rest,
            I.pt1, word (2 ^ pcsFold0) 0], [], true)] := rfl

/-- The buffers' pointers, as the body's `HeapBuf`s bind them. -/
theorem openVal_allocs : ((openPre.filterMap Main.Stmt.allocSz).map Prod.fst).map (openVal I) =
    [I.shape, I.stream, I.pt, I.pt1, I.chain, I.acc, I.eqc] := by
  rw [openPre_allocs]
  rfl

/-- **The loads' pointer words and offsets**, the stores among them, in order. -/
theorem openVal_loadPtrs : (openPre.filterMap Stmt.loadS).map (fun q ↦ (openVal I q.1, q.2)) =
    [(I.crec, 7), (I.crec, 8), (I.crec, 9), (I.chain, lvFs), (I.chain, lvCursor), (I.crec, 6),
      (I.crec, 5), (I.chain, lvClaim), (I.crec, 0), (I.crec, 1), (I.crec, 2),
      (I.chain, lvRootLo), (I.crec, 3), (I.crec, 4), (I.chain, lvRootHi), (I.shape, shMid),
      (I.shape, shYr), (I.acc, 0), (I.acc, 1), (I.shape, shRest), (I.eqc * I.rest, 0),
      (I.eqc * I.rest, 2 * (pcsMaxVars + 1)), (I.acc * (I.last * I.last), 0),
      (I.eqc, pcsMaxVars + 1 + pcsFold0), (I.eqc, 3 * (pcsMaxVars + 1) + pcsFold0),
      (I.acc * (I.last * I.last), 1)] := by
  rw [openPre_loads]
  rfl

end Words

/-! ## The words at pointers -/

/-- **The buffers and the two points at pointers**: the shape record at `g^b`, the closing point
and its `1 +` at `g^ptE` and `g^pt1E`, the levels' records, the running claims and the eq chains
at `g^chainE`, `g^accE` and `g^eqcE`, the claim's point and the out-of-domain point at `g^pointE`
and `g^oodpE`; the shape record's counters of `L` levels and of `r` coordinates after level `0`'s
folds. -/
structure OpenIn.Ptrs (I : OpenIn) (b ptE pt1E chainE accE eqcE pointE oodpE L r : ℕ) :
    Prop where
  shape : I.shape = ptr b
  pt : I.pt = ptr ptE
  pt1 : I.pt1 = ptr pt1E
  chain : I.chain = ptr chainE
  acc : I.acc = ptr accE
  eqc : I.eqc = ptr eqcE
  point : I.point = ptr pointE
  oodp : I.oodp = ptr oodpE
  mid : I.mid = gen ^ (L - 2)
  rest : I.rest = gen ^ r
  two_le : 2 ≤ L
  le_six : L ≤ 6

namespace OpenIn.Ptrs

variable {I : OpenIn} {b ptE pt1E chainE accE eqcE pointE oodpE L r : ℕ}

theorem word_one : word 1 0 = 1 := by
  have h := word_two_pow (a := 0) (by omega)
  rw [pow_zero] at h
  exact h

theorem eqStride_eq : OpenIn.eqStride = gen ^ (pcsMaxVars + 1) := word_two_pow (by decide)

section

variable (h : I.Ptrs b ptE pt1E chainE accE eqcE pointE oodpE L r)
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
theorem levelShape : I.shape * word (2 ^ pcsHead) 0 = ptr (b + pcsHead) := by
  rw [h.shape, word_two_pow (a := pcsHead) (by decide)]
  exact (ptr_add _ _).symm

/-- The final level's record. -/
theorem finalRec : I.chain * (I.last5 * I.last5) = ptr (chainE + pcsLv * (L - 1)) := by
  rw [h.chain, h.last10]
  exact (ptr_add _ _).symm

/-- The final level's shape. -/
theorem finalShape : I.shape * word (2 ^ pcsHead) 0 * (I.last5 * I.last5) =
    ptr (b + pcsHead + pcsLs * (L - 1)) := by
  rw [h.levelShape, h.last10]
  exact (ptr_add _ _).symm

/-- The final level's place in the closing point. -/
theorem finalPt : I.pt * word 2 0 * I.last5 = ptr (ptE + (1 + pcsFold * (L - 1))) := by
  rw [h.pt, h.last5, word_gen,
    show ptE + (1 + pcsFold * (L - 1)) = ptE + 1 + 5 * (L - 1) from (Nat.add_assoc _ _ _).symm,
    ptr_add, ptr_add, pow_one]

/-- The glued weights' total and the running claim: the cells of `acc` after the levels'. -/
theorem accEnd : I.acc * (I.last * I.last) = ptr (accE + 2 * (L - 1)) := by
  rw [h.acc, h.last2]
  exact (ptr_add _ _).symm

/-- The closing point's `1 +` after level `0`'s folds. -/
theorem pt1Fold : I.pt1 * word (2 ^ pcsFold0) 0 = ptr (pt1E + pcsFold0) := by
  rw [h.pt1, word_two_pow (a := pcsFold0) (by decide)]
  exact (ptr_add _ _).symm

theorem eqc1 : I.eqc * OpenIn.eqStride = ptr (eqcE + (pcsMaxVars + 1)) := by
  rw [h.eqc, eqStride_eq]
  exact (ptr_add _ _).symm

theorem eqc2 : I.eqc * OpenIn.eqStride * OpenIn.eqStride = ptr (eqcE + 2 * (pcsMaxVars + 1)) := by
  rw [h.eqc1, eqStride_eq, ← ptr_add]
  exact congrArg ptr (by omega)

theorem eqc3 : I.eqc * OpenIn.eqStride * OpenIn.eqStride * OpenIn.eqStride =
    ptr (eqcE + 3 * (pcsMaxVars + 1)) := by
  rw [h.eqc2, eqStride_eq, ← ptr_add]
  exact congrArg ptr (by omega)

/-- The first and the third eq chains' last cells' pointer. -/
theorem eqcRest : I.eqc * I.rest = ptr (eqcE + r) := by
  rw [h.eqc, h.rest]
  exact (ptr_add _ _).symm

theorem pointRest : I.point * I.rest = ptr (pointE + r) := by
  rw [h.point, h.rest]
  exact (ptr_add _ _).symm

theorem oodpRest : I.oodp * I.rest = ptr (oodpE + r) := by
  rw [h.oodp, h.rest]
  exact (ptr_add _ _).symm

/-- **The ten frames' words, as pointers**: each call's function, argument words, result words and
whether it is entered, at the arm `i` of the two dispatches. -/
theorem calls (i : ℕ) :
    (openCalls i (openVal I)).map
        (fun c ↦ (c.f, c.args.map (openVal I), c.rets.map (openVal I), c.taken)) =
      [(shapeFns.getD i 0, [ptr b], [I.shapeRet], true),
        (fn_idx% «pcs_level__L1_L6», [ptr (chainE + pcsLv * 0), ptr (b + pcsHead), ptr ptE, I.tabs],
          [], true),
        (fn_idx% «pcs_open_loop0»,
          [gen ^ 1, gen ^ (L - 1), ptr chainE, ptr (b + pcsHead), ptr ptE, I.tabs], [],
          decide (L ≠ 2)),
        (fn_idx% «pcs_final»,
          [ptr (chainE + pcsLv * (L - 1)), ptr (b + pcsHead + pcsLs * (L - 1)),
            ptr (ptE + (1 + pcsFold * (L - 1))), I.tabs, I.yr], [I.closing, I.finalValue], true),
        (plusOneArms.getD i 0, [ptr pt1E, ptr ptE], [I.plusOneRet], true),
        (fn_idx% «pcs_open_loop1»,
          [gen ^ 0, gen ^ (L - 1), ptr chainE, ptr (b + pcsHead), ptr ptE, ptr pt1E, ptr accE],
          [], true),
        (fn_idx% «eq_prefix_chain»,
          [ptr eqcE, 1, ptr pointE, ptr (pt1E + pcsFold0), gen ^ r], [], true),
        (fn_idx% «eq_prefix_chain»,
          [ptr (eqcE + (pcsMaxVars + 1)), I.pointMid, ptr (pointE + r), ptr pt1E, gen ^ pcsFold0],
          [], true),
        (fn_idx% «eq_prefix_chain»,
          [ptr (eqcE + 2 * (pcsMaxVars + 1)), I.eps, ptr oodpE, ptr (pt1E + pcsFold0), gen ^ r],
          [], true),
        (fn_idx% «eq_prefix_chain»,
          [ptr (eqcE + 3 * (pcsMaxVars + 1)), I.oodMid, ptr (oodpE + r), ptr pt1E, gen ^ pcsFold0],
          [], true)] := by
  rw [show chainE + pcsLv * 0 = chainE from rfl, openVal_calls, h.levelsTaken, h.gluedTaken,
    h.finalShape, h.finalRec, h.finalPt, h.levelShape, h.pt1Fold, h.eqc3, h.eqc2, h.eqc1,
    h.pointRest, h.oodpRest, h.last, h.shape, h.chain, h.pt, h.pt1, h.acc, h.eqc, h.point, h.oodp,
    h.rest, word_gen, word_one, word_two_pow (a := pcsFold0) (by decide), pow_zero, pow_one]

end

end OpenIn.Ptrs

/-! ## The body's parts -/

section Parts

variable {rd : Reader} {I : OpenIn}

private theorem isInK_word' (n : ℕ) : IsInK (word n 0) := ofK_isInK (K.ofBits n)

/-- A dispatch on the size's selector holds, whatever its callees are. -/
private theorem open_disp (h : OpenSide rd I) {fs : List FnId} (hl : fs.length = pcsNSizes) :
    ∃ j, ∃ (_ : j < fs.length), openVal I (.n (val% «pcs_open» "nsel")) = ofK (addressOfIndex j) ∧
      True := by
  obtain ⟨j, hj, hx⟩ := h.sel
  exact ⟨j, by rw [hl]; exact hj, by rw [openVal_sel, hx, gen_pow_eq_ofK], trivial⟩

/-- The seed's permutation. -/
private theorem open_perm1 (h : OpenSide rd I) :
    (Atom.keccak (openSeedIns ++ zeroSlots 21) (vRun (val% «pcs_open» "sp") 13) fsFlags).Holds rd
      (openVal I) := by
  refine (holds_keccak_permA rfl (length_vRun (val% «pcs_open» "sp") 13) ⟨rfl, rfl⟩).mpr ⟨fun k ↦
    ?_, fun c ↦ ?_⟩
  · have e : ∀ j (hj : j < 13), (openVal I (openSeedIns[j]'hj)).limb 2 = 0 := by
      intro j hj
      interval_cases j <;> first | exact h.seedTop0 | exact h.seedTop1 | exact h.seedTop2 | rfl
    exact e k.val k.isLt
  · rw [getElem_vRun, openVal_seedIns]
    exact openVal_run1 I c.val c.isLt

/-- The first squeeze's permutation. -/
private theorem open_perm2 :
    (Atom.keccak (([.n (val% «pcs_open» "zero"), .n (val% «pcs_open» "zero"),
      .n (val% «pcs_open» "zero"), .n (val% «pcs_open» "zero"), .n (val% «pcs_open» "zero"),
      .n (val% «pcs_open» "zero@2"), .n (val% «pcs_open» "zero@3"), .n (val% «pcs_open» "zero@4")]
      ++ vRun (val% «pcs_open» "sp" + 8) 5) ++
      zeroSlots 21) (vRun (val% «pcs_open» "se") 13) fsFlags).Holds rd (openVal I) :=
  permA_holds_of (S := I.S1) (pend := []) rfl (length_vRun (val% «pcs_open» "se") 13) ⟨rfl, rfl⟩
    (by rw [VerifySub.rateOf_nil]; rfl) (runOf_of_cells fun k hk ↦ openVal_run2 I k hk)

/-- The frame pointer to the first squeeze's run. -/
private theorem open_addr (h : OpenSide rd I) :
    (Atom.frameAddr (.n (val% «pcs_open» "se.ptr")) (vRun (val% «pcs_open» "se") 13)).Holds rd
      (openVal I) :=
  addrT_holds_of (p := I.fs) rfl h.fsAt (runOf_of_cells fun k hk ↦ openVal_run2 I k hk)

private theorem open_levelsCondK (h : OpenSide rd I) :
    IsInK (openVal I (.n (val% «pcs_open» "levels_cond"))) :=
  isInK_add (isInK_word' 2) (isInK_mul h.midInK (isInK_word' 2))

private theorem open_gluedCondK (h : OpenSide rd I) :
    IsInK (openVal I (.n (val% «pcs_open» "glued_cond"))) :=
  isInK_add (isInK_word' 1) (isInK_mul h.midInK (isInK_word' 2))

private theorem open_fin (h : OpenSide rd I) : openVal I (.n (val% «pcs_open» "lhs")) + openVal I
  (.n (val% «pcs_open» "rhs")) = 0 := by
  show (I.glued + I.pointEq + I.oodEq) * I.finalValue + I.lastClaim = 0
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

/-- The sponge holds: the seed's cells, the two permutations, the batching challenge and the frame
pointer. -/
theorem openSeed_holds (h : OpenSide rd I) {next : Prop} (hn : next) {kret : List E → Prop} :
    Stmt.HoldsList (fun _ _ _ ↦ True) rd (openVal I) openSeed next kret := by
  rw [openSeed, holdsList_append, holdsList_append]
  simp only [holds_challengeT, permA, addrT, Stmt.HoldsList, Stmt.Holds]
  exact ⟨h.seed0, h.seed1, h.seed2, rfl, rfl, rfl, rfl, rfl, open_perm1 h, open_perm2,
    ⟨rfl, rfl, rfl⟩, open_addr h, hn⟩

/-- Level `0`'s start is stored at the chain. -/
theorem openRecord_holds (h : OpenSide rd I) {next : Prop} (hn : next) {kret : List E → Prop} :
    Stmt.HoldsList (fun _ _ _ ↦ True) rd (openVal I) openRecord next kret := by
  simp only [openRecord, Stmt.HoldsList, Stmt.Holds, Atom.Holds]
  exact ⟨h.fsStored, h.streamStored, h.value, h.oodValue, rfl, rfl, h.claimStored, h.root0, rfl,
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
  exact ⟨h.rest, rfl, rfl, rfl, trivial, rfl, rfl, rfl, h.pointMid, rfl, rfl, trivial, rfl, rfl,
    rfl, rfl, trivial, rfl, rfl, rfl, h.oodMid, rfl, rfl, trivial, h.glued, h.pointEq, rfl,
    h.oodEq, rfl, rfl, h.lastClaim, open_fin h, rfl⟩

end Parts

/-! ## The body -/

/-- **`pcs_open`'s body holds at the valuation of its free words**, whatever its callees are,
under the side conditions `OpenSide`. -/
theorem open_holds (rd : Reader) (I : OpenIn) (h : OpenSide rd I) :
    Stmt.HoldsList (fun _ _ _ ↦ True) rd (openVal I) openBody False (fun r ↦ r = []) := by
  rw [openBody, holdsList_append, holdsList_append, holdsList_append, holdsList_append,
    holdsList_append]
  exact openHead_holds h (openSeed_holds h (openRecord_holds h (openLevels_holds h
    (openGlued_holds h (openClose_holds h)))))

end
end LeanVM.Guest.B1.Pcs
