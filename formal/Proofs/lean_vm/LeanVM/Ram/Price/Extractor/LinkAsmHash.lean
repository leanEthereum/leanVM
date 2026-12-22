module

public import LeanVM.Ram.Extractor.CompiledHash
public import LeanVM.Ram.Price.Extractor.LinkAsmSponge
public import LeanVM.Ram.Price.Extractor.LinkTranscript
import LeanVM.Ram.Price.Extractor.LinkKeys

/-!
# Compiled prices: the seed's walk among the replay's paths

The compiled prices of `AS/Fast/SeedPath.lean` (`Ram/Extractor/CompiledHash.lean`) on a dictionary
whose values the transcript's replay bounds (`Tr.Vals`):

* **`pathStepD_price_le`**: a step of the walk within `absorbBlockM`, a block's lanes, the path's
  state, the input, its index read, the parent checked;
* **`walkD_price_le`**, **`evalD_price_le`**: the walk within `absorbWithM`, the evaluation within
  `keccak256M` and a digest read;
* **`seedPD_price_le`**: the seed within `seedM_le`'s bound and a digest read.
-/

namespace LeanVM.Ram.Price.Ext

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Auto LeanVM.Ram.Extractor
open LeanVM.Ram.Lang (PrimitiveOperation)
open LeanVM.CostMachine (limbs)
open LeanVM.Extraction.AS.Direct LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Sound Common
open LeanVM.Ram.Price.Ext.Tr (tr_atoms packLanes_state_le stateKey_le nodeKey_price_le
  dictGet_node_le Vals)

set_option exponentiation.threshold 2048

@[expose] public section

/-! ## The walk -/

variable {d : Dict} {m : ℕ}

/-- A step of the walk names a path of the replay. -/
theorem pathStepD_le (hv : Vals d m) {cur : ℕ} {block : List UInt8} {j : ℕ}
    (h : pathStepD d cur block = some j) : j < m := by
  unfold pathStepD at h
  dsimp only at h
  split_ifs at h with h0 h1
  cases h
  have := hv.tag (t := tagInp) (by native_decide) (by native_decide) (by native_decide)
    (packState (blockInput (unpackState (d.get (nodeKey cur 0)))
      fun i ↦ (blockLanes 17 block).toArray.getD i 0))
  omega

/-- **A step of the walk**: the block's lanes, the path's state, the input, its index read, the
parent checked. -/
theorem pathStepD_price_le (hv : Vals d m) (hm : m < 2 ^ 188) {cur : ℕ} (hc : cur < 2 ^ 188)
    (block : List UInt8) : pathStepD.c0.price d cur block ≤ absorbBlockM := by
  have := blockLanes_price_le 17 block (by norm_num)
  have := nodeKey_price_le (j := cur) (f := 0) hc (by omega)
  have := dictGet_node_le (j := cur) (f := 0) hc (by omega)
  have := unpackState_price_le (hv.nodeState cur (f := 0) (by omega))
  have := blockInput_price_le (unpackState (d.get (nodeKey cur 0)))
    (fun i ↦ (blockLanes 17 block).toArray.getD i 0)
    (plane := fun i ↦ pathStepD.c0.lam0.price (blockLanes 17 block).toArray i + capture 1)
    fun i ↦ by rw [pathStepD.c0.lam0.price_eq]; price_omega
  generalize hx : blockInput (unpackState (d.get (nodeKey cur 0)))
    (fun i ↦ (blockLanes 17 block).toArray.getD i 0) = x
  have := packLanes_state_le x
  have := stateKey_le tagInp (by native_decide) x
  have hval := hv.tag (t := tagInp) (by native_decide) (by native_decide) (by native_decide) (packState x)
  generalize hvv : d.get (tagKey tagInp (packState x)) = v at hval
  have := op_eq_le (k := 3) (a := v) (b := 0) (by norm_num) (by omega) (by positivity)
  have := op_le_lin (o := .truncatedSubtract) (k := 3) (a := v) (b := 1) (by norm_num)
    (by omega) (by norm_num) (by simp)
  have := nodeKey_price_le (j := v - 1) (f := 2) (by omega) (by omega)
  have := dictGet_node_le (j := v - 1) (f := 2) (by omega) (by omega)
  have := hv.node (v - 1) (f := 2) (by omega) (by omega)
  have := op_eq_le (k := 3) (a := d.get (nodeKey (v - 1) 2)) (b := cur) (by norm_num)
    (by omega) (by omega)
  have : arrOfList 17 = 459 := rfl
  have : arrToList 25 = 829 := rfl
  rw [pathStepD.c0.price_eq, blockLanes_length, sponge_eq.2.1]
  simp only [hx, hvv]
  split_ifs <;> kit_omega [tr_atoms]

/-- **The walk**: within `absorbWithM`, the data shorter than `136·(k + 1)`. -/
theorem walkD_price_le (hv : Vals d m) (hm : m < 2 ^ 188) : ∀ (k cur : ℕ) (data : List UInt8),
    k < 2 ^ 64 → cur < 2 ^ 188 → data.length < 136 * (k + 1) →
      walkDC.price d k cur data ≤ absorbWithM k
  | 0, cur, data, _, hc, hl => by
    have := padBlock_price_le (rem := data) (by omega)
    have := pathStepD_price_le hv hm hc (KeccakHash.padBlock data)
    have := op_eq0_le_word (a := 0) (by norm_num)
    have := keccak_loops
    rw [walkDC.price_eq, absorbWithM]
    simp only [Nat.rec_zero]
    price_omega
  | k + 1, cur, data, hk, hc, hl => by
    have := op_eq0_le_word hk
    have := op_le_word (o := .truncatedSubtract) hk (b := 1) (by native_decide)
    have := drop_le KeccakHash.rate data (by unfold KeccakHash.rate; norm_num)
    have := pathStepD_price_le hv hm hc data
    have := keccak_loops
    rw [walkDC.price_eq, absorbWithM]
    simp only [Nat.lt_add_one, ↓reduceIte]
    rcases hs : pathStepD d cur data with _ | j
    · dsimp only
      unfold KeccakHash.rate at *
      simp only [opt, natCase] at *
      price_omega
    · have := walkD_price_le hv hm k j (data.drop KeccakHash.rate) (by omega)
        (by have := pathStepD_le hv hs; omega) (by
        rw [List.length_drop]; unfold KeccakHash.rate; omega)
      dsimp only
      unfold KeccakHash.rate at *
      simp only [opt, natCase] at *
      price_omega

/-- The walk names a path of the replay. -/
theorem walkD_le (hv : Vals d m) : ∀ (k cur : ℕ) (data : List UInt8) {j : ℕ},
    walkD d k cur data = some j → j < m
  | 0, cur, data, j, h => pathStepD_le hv h
  | k + 1, cur, data, j, h => by
    rw [walkD] at h
    split at h
    · exact walkD_le hv k _ _ h
    · cases h

/-- A path's digest: its state read, four lanes. -/
theorem digestAtD_price_le (hv : Vals d m) {j : ℕ} (hj : j < 2 ^ 188) :
    digestAtD.c0.price d j ≤ 2000 := by
  have hs := hv.nodeState j (f := 0) (by omega)
  have := nodeKey_price_le (j := j) (f := 0) hj (by omega)
  have := dictGet_node_le (j := j) (f := 0) hj (by omega)
  have := Tr.laneOf_price_le (i := 0) hs (by omega)
  have := Tr.laneOf_price_le (i := 1) hs (by omega)
  have := Tr.laneOf_price_le (i := 2) hs (by omega)
  have := Tr.laneOf_price_le (i := 3) hs (by omega)
  rw [digestAtD.c0.price_eq]
  kit_omega [tr_atoms]

/-- **The bytes' evaluation among the paths**: within `keccak256M` and a digest read. -/
theorem evalD_price_le (hv : Vals d m) (hm : m < 2 ^ 188) {data : List UInt8}
    (hl : data.length < 2 ^ 64) : evalD.c0.price d data ≤ keccak256M data.length + 2000 := by
  have := length_le data hl
  have : loop data.length 0 ≤ nth data.length := loop_mono (by omega) le_rfl
  have := op_le_word (o := .divide) hl (b := KeccakHash.rate) (by unfold KeccakHash.rate; norm_num)
  have := walkD_price_le hv hm (data.length / KeccakHash.rate) 0 data
    (lt_of_le_of_lt (Nat.div_le_self _ _) hl) (by omega) (by unfold KeccakHash.rate; omega)
  have := keccak_loops
  rw [evalD.c0.price_eq]
  unfold keccak256M
  rcases hw : walkD d (data.length / KeccakHash.rate) 0 data with _ | j
  · dsimp only
    unfold KeccakHash.rate at *
    simp only [opt, num, laneM, get] at *
    price_omega
  · have := digestAtD_price_le hv (j := j) (by have := walkD_le hv _ _ _ hw; omega)
    dsimp only
    unfold KeccakHash.rate at *
    simp only [opt, num, laneM, get] at *
    price_omega

/-- **The seed**: within `seedM_le`'s bound and a digest read, on a dictionary whose table
`tagFwd` holds packed states and whose values the replay bounds. -/
theorem seedPD_price_le (hd : FwdOK d) (hv : Vals d m) (hm : m < 2 ^ 188) (prog : LeanIsaProgram)
    (pd : Digest256) :
    seedPDC.price d (bytecodeWordsF prog) pd ≤ 2 ^ prog.logSize * seedPerM + seedBaseM + 2000 := by
  refine le_trans ?_ (Nat.add_le_add_right (seedM_le prog.logSize) 2000)
  have hN := bytecodeWordsF_length prog
  have hℓ' := prog.logSize_le
  unfold maxLogBytecode at hℓ'
  have hℓ : 2 ^ prog.logSize ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hℓ'
  have hdl := seedLen_eq prog
  rw [seedPDC.price_eq]
  refine le_trans (b := ctor 2 + ctor 2 + ctor 2 + ctor 2 + ctor 2 + ctor 2 + ctor 2 + ctor 2 +
    ctor 2 + closure 0 + loop (16 * 2 ^ prog.logSize) 7719 + call 2 +
    (loop (128 * 2 ^ prog.logSize) 0 + loop (16 * 2 ^ prog.logSize) stop) + call 1 + loop 9 0 +
    call 2 + (keccak256M (seedLen prog.logSize) + 2000) + call 2 + 36311 + LeanVM.Ram.Price.case +
      body)
    ?_ ?_
  · gcongr
    · refine (map_le _ _ _ fun a _ ↦ ?_).trans_eq (by rw [hN])
      rw [seedPDC.lam0.price_eq]
      have := wordBytes_price_le a.lane
      price_omega
    · refine (flatten_le _).trans (Nat.add_le_add (loop_mono ?_ le_rfl) (loop_mono ?_ le_rfl))
      · refine (flatten_map_length_le _ (k := 8) (fun a ↦ ?_) _).trans (by rw [hN]; omega)
        simp [K.toBytes, KeccakHash.wordBytes]
      · simp [hN]
    · exact (append_le _ _).trans_eq (by rw [versionTag_eq]; rfl)
    · exact (evalD_price_le hv hm (by
        rw [hdl, seedLen, pow_add, show (2 : ℕ) ^ 7 = 128 from rfl]; omega)).trans_eq (by rw [hdl])
    · refine optCases_le fun iv ↦ ?_
      have := seedInput_price_le iv pd
      have := fwdD_price_le hd (seedInput iv pd)
      price_omega
  · have := seedWords_le (2 ^ prog.logSize)
    have : nth 9 = loop 10 0 := rfl
    have : loop 9 0 = 4200 := rfl
    have : loop 10 0 = 4639 := rfl
    have : seedInputM = 16628 := rfl
    unfold seedM
    simp only [opt, gVersion, gFwd] at *
    price_omega

end

end LeanVM.Ram.Price.Ext
