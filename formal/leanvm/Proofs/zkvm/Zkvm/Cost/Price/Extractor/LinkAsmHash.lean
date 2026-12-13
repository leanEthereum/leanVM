module

public import Zkvm.Cost.Extractor.CompiledHash
public import Zkvm.Cost.Price.Extractor.LinkAsmSponge
public import Zkvm.Cost.Price.Extractor.LinkTranscript
import Zkvm.Cost.Price.Extractor.LinkKeys

/-!
# Compiled prices: the bytecode's hash on its own table

The compiled prices of `AgreementSet/Fast/HashIndex.lean` (`Cost/Extractor/CompiledHash.lean`), on a
dictionary whose table `tagHash` holds packed states plus one (`FwdHOK`, as `FwdOK` for `tagFwd`):

* **`fwdHStepD_price_le`**, **`fwdHIndexD_price_le`**: a query into the table and the
  transcript's queries (`fwdHIndexD`), `22537` a query;
* **`seedHD_price_le`**: the seed within `seedM_le`'s bound; `fwdHD`, `absorbBlockHD`,
  `absorbWithHD` and `keccak256HD` within their models (`AsmSponge.lean`);
* `FwdHOK` from the empty dictionary, kept by `fwdHStepD` and `fwdHIndexD`; they keep the
  transcript's values (`vals_fwdHStepD`, `vals_fwdHIndexD`).
-/

namespace LeanVM.Ram.Price.Ext

open Cost.Ram Cost.Ram.Price Cost.Ram.Price.Ext
open LeanVM.Ram LeanVM.Ram.Price Cost.Ram.Auto LeanVM.Ram.Extractor
open Cost.Ram.Lang (PrimitiveOperation)
open Cost.Machine (limbs)
open Common.Parameters
open LeanVM.Extraction.AgreementSet.Direct LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Sound Common
open LeanVM.Ram.Price.Ext.Tr (tr_atoms packLanes_state_le stateKey_le)

set_option exponentiation.threshold 2048

@[expose] public section

/-! ## The table -/

/-- The table `tagHash` holds packed states plus one, or nothing. -/
def FwdHOK (d : Dict) : Prop := ∀ k, d.get (tagKey tagHash k) ≤ 2 ^ (64 * 25)

theorem fwdHOK_empty : FwdHOK Dict.empty := fun _ ↦ by rw [Dict.get_empty]; exact Nat.zero_le _

/-- A function that keeps the table keeps `FwdHOK`. -/
theorem FwdHOK.keeps {d d' : Dict} (h : FwdHOK d) {ts : List ℕ}
    (hk : LeanVM.Extraction.AgreementSet.Direct.Keeps ts d d')
    (hn : tagHash ∉ ts) : FwdHOK d' := fun k ↦ (hk tagHash (by decide) hn k).trans_le (h k)

theorem fwdHOK_fwdHStepD {d : Dict} (h : FwdHOK d)
    (q : PermutationQuery KeccakState × KeccakState) : FwdHOK (fwdHStepD d q) := fun k ↦ by
  obtain ⟨q, y⟩ := q
  cases q with
  | inverse z => exact h k
  | forward z =>
    simp only [fwdHStepD]
    split_ifs
    · rw [get_set_tagKey d (by decide) (by decide)]
      split_ifs
      · exact packState_lt y
      · exact h k
    · exact h k

theorem fwdHOK_fwdHIndexD : ∀ (qs : List (PermutationQuery KeccakState × KeccakState))
    {d : Dict}, FwdHOK d → FwdHOK (fwdHIndexD qs d)
  | [], _, h => h
  | q :: qs, _, h => fwdHOK_fwdHIndexD qs (fwdHOK_fwdHStepD h q)

/-- `fwdHStepD` keeps the transcript's values: its table is none of theirs. -/
theorem vals_fwdHStepD {d : Dict} {m : ℕ} (hv : Tr.Vals d m)
    (q : PermutationQuery KeccakState × KeccakState) : Tr.Vals (fwdHStepD d q) m := by
  obtain ⟨q, y⟩ := q
  cases q with
  | inverse x => exact hv
  | forward x =>
    simp only [fwdHStepD]
    split
    · exact hv.set (by decide) (fun e ↦ absurd e (by decide)) (fun e ↦ absurd e.1 (by decide))
        fun _ e ↦ absurd rfl e
    · exact hv

theorem vals_fwdHIndexD {m : ℕ} : ∀ (qs : List (PermutationQuery KeccakState × KeccakState))
    {d : Dict}, Tr.Vals d m → Tr.Vals (fwdHIndexD qs d) m
  | [], _, h => h
  | q :: qs, _, h => vals_fwdHIndexD qs (vals_fwdHStepD h q)

/-- **`fwdHStepD d q`**: a forward query's input's key, the entry tested, the answer packed and
set. -/
theorem fwdHStepD_price_le {d : Dict} (hh : FwdHOK d)
    (q : PermutationQuery KeccakState × KeccakState) : fwdHStepDC.price d q ≤ 22369 := by
  obtain ⟨q, y⟩ := q
  rw [fwdHStepDC.price_eq]
  cases q with
  | inverse x => dsimp only; kit_omega [tr_atoms]
  | forward x =>
    dsimp only
    have := packLanes_state_le x
    have := packLanes_state_le y
    have := stateKey_le tagHash (by decide) x
    have := op_eq_le (k := 26) (by omega) (lt_pow_of_le (hh (packState x)) (by omega))
      (b := 0) (by positivity)
    have := op_le_lin (o := .add) (k := 26) (a := packState y) (b := 1) (by omega)
      (lt_pow (packState_lt y) (by omega)) (by norm_num)
      (.inl ⟨rfl, lt_pow_of_le (packState_lt y) (by omega)⟩)
    split_ifs <;> kit_omega [tr_atoms]

/-- **The table's index**: `22537` a query. -/
theorem fwdHIndexD_price_le : ∀ (qs : List (PermutationQuery KeccakState × KeccakState))
    {d : Dict}, FwdHOK d → fwdHIndexD.c0.price qs d ≤ 22537 * qs.length + 54
  | [], d, _ => by
    rw [fwdHIndexD.c0.price_eq]
    dsimp only
    kit_omega [tr_atoms]
  | q :: qs, d, h => by
    have ih := fwdHIndexD_price_le qs (fwdHOK_fwdHStepD h q)
    have := fwdHStepD_price_le h q
    rw [fwdHIndexD.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
    kit_omega [tr_atoms]

/-- **`fwdHD d x`**: the state packed, its key, the entry read, the answer unpacked. -/
theorem fwdHD_price_le {d : Dict} (hh : FwdHOK d) (x : KeccakState) :
    fwdHD.c0.price d x ≤ 22000 := by
  have hx := packState_lt x
  have hp := packLanes_price_le x.toList (by simp)
  have ht := sponge_tagKey_price_le (t := tagHash) (by decide) hx
  have hg := dictGet_le (k := tagKey tagHash (packState x))
    (lt_pow_of_le (tagKey_succ_le (by decide) hx) (by norm_num [keyLimbs]))
  have hv : d.get (tagKey tagHash (packState x)) < 2 ^ (64 * 26) :=
    lt_pow_of_le (hh (packState x)) (by norm_num)
  have l1 := limbs_le (by omega) hv
  have l2 := limbs_le (by omega) (lt_of_le_of_lt (Nat.sub_le _ 1) hv)
  have l3 := limbs_le (m := 26) (by omega)
    (show d.get (tagKey tagHash (packState x)) ^^^ 0 < _ by rw [Nat.xor_zero]; exact hv)
  have : limbs 0 = 1 := limbs_eq_one (by decide)
  have : limbs 1 = 1 := limbs_eq_one (by decide)
  have e1 : op .equal (d.get (tagKey tagHash (packState x))) 0 ≤ 47 := by
    simp only [op, opBody, Cost.Machine.Op.price, Cost.Machine.Op.eval, fetch, put, A]; omega
  have e2 : op .truncatedSubtract (d.get (tagKey tagHash (packState x))) 1 ≤ 44 := by
    simp only [op, opBody, Cost.Machine.Op.price, Cost.Machine.Op.eval, fetch, put, A]; omega
  rw [fwdHD.c0.price_eq]
  simp only [Vector.length_toList] at hp
  split_ifs with h0
  · kit_omega [sponge_atoms]
  · have := unpackState_price_le (n := d.get (tagKey tagHash (packState x)) - 1) (by
      have := hh (packState x); omega)
    kit_omega [sponge_atoms]

/-! ## Keccak-256 and the seed -/

/-- **`absorbBlockHD d state block`**: within `absorbBlockM`. -/
theorem absorbBlockHD_price_le {d : Dict} (hh : FwdHOK d) (state : KeccakState)
    (block : List UInt8) : absorbBlockHD.c0.price d state block ≤ absorbBlockM := by
  have := blockLanes_price_le 17 block (by norm_num)
  have := blockInput_price_le state (fun i ↦ (blockLanes 17 block).toArray.getD i 0)
    (plane := fun i ↦ absorbBlockHD.c0.lam0.price (blockLanes 17 block).toArray i + capture 1)
    fun i ↦ by rw [absorbBlockHD.c0.lam0.price_eq]; price_omega
  have := fwdHD_price_le hh (blockInput state fun i ↦ (blockLanes 17 block).toArray.getD i 0)
  rw [absorbBlockHD.c0.price_eq, blockLanes_length, sponge_eq.2.1]
  price_omega

/-- **`absorbWithHD`**: within `absorbWithM`, the data shorter than `136·(n + 1)`. -/
theorem absorbWithHD_price_le {d : Dict} (hh : FwdHOK d) : ∀ (n : ℕ) (st : KeccakState)
    (data : List UInt8), n < 2 ^ 64 → data.length < 136 * (n + 1) →
      absorbWithHD.c0.price d n st data ≤ absorbWithM n
  | 0, st, data, _, hl => by
    have := padBlock_price_le (rem := data) (by omega)
    have := absorbBlockHD_price_le hh st (KeccakHash.padBlock data)
    have := op_eq0_le_word (a := 0) (by norm_num)
    have := keccak_loops
    rw [absorbWithHD.c0.price_eq, absorbWithM]
    simp only [Nat.rec_zero]
    price_omega
  | n + 1, st, data, hn, hl => by
    have := op_eq0_le_word hn
    have := op_le_word (o := .truncatedSubtract) hn (b := 1) (by decide)
    have := drop_le KeccakHash.rate data (by unfold KeccakHash.rate; norm_num)
    have := absorbBlockHD_price_le hh st data
    have := keccak_loops
    rw [absorbWithHD.c0.price_eq, absorbWithM]
    simp only [Nat.lt_add_one, ↓reduceIte]
    rcases absorbBlockHD d st data with _ | v
    · dsimp only
      unfold KeccakHash.rate at *
      simp only [opt, natCase] at *
      price_omega
    · have := absorbWithHD_price_le hh n v (data.drop KeccakHash.rate) (by omega) (by
        rw [List.length_drop]; unfold KeccakHash.rate; omega)
      dsimp only
      unfold KeccakHash.rate at *
      simp only [opt, natCase] at *
      price_omega

/-- **`keccak256HD d data`**: within `keccak256M`. -/
theorem keccak256HD_price_le {d : Dict} (hh : FwdHOK d) {data : List UInt8}
    (hl : data.length < 2 ^ 64) : keccak256HD.c0.price d data ≤ keccak256M data.length := by
  have := length_le data hl
  have : loop data.length 0 ≤ nth data.length := loop_mono (by omega) le_rfl
  have := op_le_word (o := .divide) hl (b := KeccakHash.rate) (by unfold KeccakHash.rate; norm_num)
  have := absorbWithHD_price_le hh (data.length / KeccakHash.rate) (Vector.replicate 25 0) data
    (lt_of_le_of_lt (Nat.div_le_self _ _) hl) (by unfold KeccakHash.rate; omega)
  have := optCases_le (o := absorbWithHD d (data.length / KeccakHash.rate) (Vector.replicate 25 0)
    data) (c := 483) (f := fun _ ↦ arrGet + arrGet + arrGet + arrGet + ctor 2 + ctor 2 + ctor 2 +
      ctor 2 + arrOfList 4 + ctor 1 + Cost.Ram.Price.fields 1) (fun _ ↦ by price_omega)
  have := keccak_loops
  rw [keccak256HD.c0.price_eq]
  unfold keccak256M
  unfold KeccakHash.rate at *
  simp only [opt, num, laneM, Ext.get] at *
  price_omega

/-- **The seed**: within `seedM_le`'s bound, on every dictionary whose tables `tagFwd` and
`tagHash` hold packed states. -/
theorem seedHD_price_le {d : Dict} (hd : FwdOK d) (hh : FwdHOK d) (prog : LeanIsaProgram)
    (pd : Digest256) :
    seedHDC.price d (bytecodeWordsF prog) pd ≤ 2 ^ prog.logSize * seedPerM + seedBaseM := by
  refine le_trans ?_ (seedM_le prog.logSize)
  have hN := bytecodeWordsF_length prog
  have hℓ' := prog.logSize_le
  unfold maxLogBytecode at hℓ'
  have hℓ : 2 ^ prog.logSize ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hℓ'
  have hdl := seedLen_eq prog
  rw [seedHDC.price_eq]
  refine le_trans (b := ctor 2 + ctor 2 + ctor 2 + ctor 2 + ctor 2 + ctor 2 + ctor 2 + ctor 2 +
    ctor 2 + closure 0 + loop (16 * 2 ^ prog.logSize) 7719 + call 2 +
    (loop (128 * 2 ^ prog.logSize) 0 + loop (16 * 2 ^ prog.logSize) stop) + call 1 + loop 9 0 +
    call 2 + keccak256M (seedLen prog.logSize) + call 2 + 36311 + Cost.Ram.Price.case + body)
    ?_ ?_
  · gcongr
    · refine (map_le _ _ _ fun a _ ↦ ?_).trans_eq (by rw [hN])
      rw [seedHDC.lam0.price_eq]
      have := wordBytes_price_le a.lane
      price_omega
    · refine (flatten_le _).trans (Nat.add_le_add (loop_mono ?_ le_rfl) (loop_mono ?_ le_rfl))
      · refine (flatten_map_length_le _ (k := 8) (fun a ↦ ?_) _).trans (by rw [hN]; omega)
        simp [K.toBytes, KeccakHash.wordBytes]
      · simp [hN]
    · exact (append_le _ _).trans_eq (by rw [versionTag_eq]; rfl)
    · exact (keccak256HD_price_le hh (by
        rw [hdl, seedLen, pow_add, show (2 : ℕ) ^ 7 = 128 from rfl]; omega)).trans_eq (by rw [hdl])
    · refine optCases_le fun iv ↦ ?_
      have := seedInput_price_le iv pd
      have := fwdD_price_le hd (Common.Transcript.seedInput iv pd)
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
