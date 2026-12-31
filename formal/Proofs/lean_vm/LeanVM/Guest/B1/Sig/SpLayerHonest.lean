/-
  LeanVM.Guest.B1.Sig.SpLayerHonest

  `sp_layer`'s commands hold at the honest words of a call.
-/

module

public import LeanVM.Guest.B1.Sig.SpLayerMeaning
public import LeanVM.Guest.B1.Sig.InterfaceP
public import LeanVM.Guest.B1.Sig.KeyStreamHonest
public import LeanVM.Guest.B1.Sig.SharedSph
public import LeanVM.Guest.B1.Sig.SpValues
import LeanVM.Core.Value.Bits
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# `sp_layer`, honestly

The converse of `sl_sound` (`B1/Sig/SpLayerMeaning`): the words an honest call gives `sp_layer`'s
names (`slHonest`) satisfy every command of `spLayerRef.body` (`sl_honest`), on a memory holding its
first `256` words.

An honest call's data (`SlData`) is what `Prover.sphincsLayer` reads: the parameter `P`, the index,
the layer, the layer's part of the signature and the value it signs. Its words:

* the digits `d i`, below `16`, their range checks and the product `g^(d 0 + … + d i)` they chain
  (`sl_ranges`, `slProdW`), ending at the target sum;
* digit `i`'s arm: chain `i`'s words are its values' step by step, its last step writing the end where
  the key's stream holds it (`sl_chain`), the arm's encoding word is `slEncW d i` (`sl_digits`);
* the encoding's row hashes the signed value and the counter into the word that spells the digits'
  nibbles (`sl_enc`, `sl_enc_value`);
* the key's stream is the hinted one, its blocks' states those of its input.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref
open LeanVM.Protocol.Verifier LeanVM.Core.Value LeanVM.Core.Value.Keccak LeanVM.Protocol.KeccakHash

@[expose] public section

theorem gpow_addr (a : ℕ) : gpow a = ofK (addressOfIndex a) := Value.gen_pow_eq_ofK a

/-! ## The bounds -/

theorem bound16W_gpow : bound16W = gpow 15 := by
  rw [gpow_addr, ← sl_word_pow 15 (by norm_num)]
  rfl

theorem spTargetW_gpow : spTargetW = gpow Sphincs.targetSum :=
  spTargetW_eq_addr.trans (gpow_addr _).symm

/-! ## The digits' range checks -/

section Words

variable {rd : Reader} {ρ : LName → E}

/-- **The digits' range checks and the product's chain**: each digit `d i < 16` hinted as `g^(d i)`,
its witnesses from memory, and each product after the first the previous times the digit. -/
theorem sl_ranges (hm : MemOK rd 256) {d : ℕ → ℕ} (hd : ∀ i < spV, d i < 16)
    (hdig : ∀ i < spV, ρ (.dig i) = gpow (d i)) (hrc : ∀ i < spV, ∀ k < 3, ρ (.rc i k) = shRcWord rd 15 (d i) k)
    (hp : ∀ i < spV, i ≠ 0 → ρ (.prod i) = (slProdTerm i).eval ρ) :
    Cmd.SatList rd ρ slRanges := by
  rw [slRanges, Cmd.satList_unroll]
  intro i _ hi
  have hr : Cmd.Sat rd ρ (.range (lv (.dig i)) (lv (.rc i 0)) (lv (.rc i 1)) (lv (.rc i 2))
      (.const bound16W)) :=
    sh_range_rc hm (by have := hd i hi; omega) (by decide) (hdig i hi) (hrc i hi 0 (by decide))
      (hrc i hi 1 (by decide)) (hrc i hi 2 (by decide)) bound16W_gpow
  by_cases h0 : i = 0
  · subst h0
    simp only [↓reduceIte]
    exact ⟨hr, trivial⟩
  · simp only [h0, ↓reduceIte]
    exact ⟨hr, hp i hi h0, trivial⟩

end Words

/-! ## The product and the encoding -/

section Fold

variable (d : ℕ → ℕ)

/-- The digit product after digit `i`: `g^(d 0 + … + d i)`. -/
noncomputable def slProdW (i : ℕ) : E := gen ^ ∑ j ∈ Finset.range (i + 1), d j

/-- The encoding's word after digit `i`, as `slEncTerm` folds it: each digit's constant added to the
sum so far, digit `0`'s starting it. -/
def slEncW : ℕ → E
  | 0 => wordN (slEncConst 0 (d 0))
  | i + 1 => if d (i + 1) = 0 then slEncW i else slEncW i + wordN (slEncConst (i + 1) (d (i + 1)))

variable {d} {rd : Reader} {ρ : LName → E}

/-- **The product's chain**: at the honest products and digits, each product after the first is
the previous times the digit. -/
theorem sl_prod (hdig : ∀ i < spV, ρ (.dig i) = gpow (d i)) (hp : ∀ j, ρ (.prod j) = slProdW d j) :
    ∀ i < spV, i ≠ 0 → ρ (.prod i) = (slProdTerm i).eval ρ := by
  intro i hi h0
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hj : j < spV := by omega
  rw [hp]
  simp only [slProdTerm, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Tm.eval]
  rw [hdig (j + 1) hi]
  by_cases hj0 : j = 0
  · subst hj0
    simp only [↓reduceIte, Tm.eval, hdig 0 hj, slProdW, gpow]
    rw [Finset.sum_range_succ, Finset.sum_range_one, pow_add]
  · have hj1 : ¬ j + 1 = 1 := by omega
    simp only [hj1, ↓reduceIte, Tm.eval, hp, slProdW, gpow]
    rw [Finset.sum_range_succ _ (j + 1), pow_add]

/-- **The encoding's fold**: at the honest words, digit `i`'s arm writes `slEncW d i`. -/
theorem sl_encd (he : ∀ j, ρ (.encd j) = slEncW d j) (i : ℕ) :
    ρ (.encd i) = (slEncTerm i (d i)).eval ρ := by
  rw [he]
  cases i with
  | zero => simp [slEncW, slEncTerm, Tm.eval]
  | succ i =>
    simp only [slEncW, slEncTerm, Nat.add_sub_cancel, Nat.add_one_ne_zero, ↓reduceIte]
    split_ifs <;> simp [Tm.eval, he]

/-- **The target sum**: the digits summing to it make the last product its word. -/
theorem sl_target (hp : ∀ j, ρ (.prod j) = slProdW d j) (hsum : ∑ j ∈ Finset.range spV, d j = Sphincs.targetSum) :
    Cmd.Sat rd ρ (.eq (lv (.prod (spV - 1))) (.const spTargetW)) := by
  show ρ (.prod (spV - 1)) = spTargetW
  rw [hp, slProdW, show spV - 1 + 1 = spV from rfl, hsum, spTargetW_gpow]
  rfl

end Fold

/-! ## The encoding's row -/

/-- **The counter's word and the padding**: the counter's four bytes, `0x01`, zeros. -/
theorem sl_counter_word {cb : List UInt8} (hcb : cb.length = 4) :
    WordHolds 20 (Prover.lowBytesWord cb + word (2 ^ 32) 0) ∧
      wordValue (Prover.lowBytesWord cb + word (2 ^ 32) 0) = cb ++ 1 :: List.replicate 15 0 := by
  have hlt := leNat_lt cb
  rw [hcb, show (256 : ℕ) ^ 4 = 2 ^ 32 by norm_num] at hlt
  have e : Prover.lowBytesWord cb + word (2 ^ 32) 0 = eOfNat192 (leNat (cb ++ 1 :: List.replicate 15 0)) := by
    rw [lowBytesWord_eq_leNat, List.take_of_length_le (by omega), word_eq0 (by omega), word_eq0 (by norm_num),
      ← eOfNat192_xor, xor_pow hlt, leNat_append, hcb,
      show leNat (1 :: List.replicate 15 0) = 1 by decide]
    norm_num
  rw [e]
  have h := word_of_leNat (B := cb ++ 1 :: List.replicate 15 0) (by simp [hcb])
  rwa [show (cb ++ 1 :: List.replicate 15 (0 : UInt8)).length = 20 by simp [hcb]] at h

/-! ## A chain's rows -/

/-- **Chain `i`'s rows hold** when its words are its walk's values (`kWalk`), each a step over its address's
prefix, and the key's stream holds its end. A digit at the top has no row. -/
theorem sl_chain {rd : Reader} {ρ : LName → E} {i d : ℕ} {pre : ℕ → List UInt8} {v : List UInt8} (hv : v.length = 20)
    (hpre : ∀ j < spSteps, ThHolds (ρ .c0) (ρ .t) (wordN (adrsW i j)) ∧
      thPre (ρ .c0) (ρ .t) (wordN (adrsW i j)) = pre j)
    (hval : ∀ k, (slVal i d k).eval ρ = valueWord (kWalk pre d k v))
    (hend : (streamCells (fun k => lv (.st k)) i).map (Tm.eval ρ) =
      cutWords (streamCut i) (kWalk pre d (spSteps - d) v)) :
    Cmd.SatList rd ρ (slChain i d) := by
  by_cases hd : d < spSteps
  · obtain ⟨h0, hv0⟩ := (eq_valueWord_iff hv).mp rfl
    have e0 : (slVal i d 0).eval ρ = valueWord v := hval 0
    have h := (wotsChain_iff (rd := rd) (ρ := ρ) (c0 := lv .c0) (tc := lv .t) (val := slVal i d)
      (st := fun k => lv (.st k)) (i := i) hd (fun j hj => (hpre j hj).1) fun j hj => (hpre j hj).2).mpr
    rw [e0, hv0] at h
    exact h ⟨h0, fun k _ _ => hval k, hend⟩
  · unfold slChain wotsChain
    rw [Nat.sub_eq_zero_of_le (not_lt.mp hd)]
    trivial

/-! ## An honest call's data -/

/-- **An honest call's data**, as `Prover.sphincsLayer` reads it: the parameter `P`, the index,
the layer, the layer's part of the signature and the value it signs. -/
structure SlData where
  P : List UInt8
  index : ℕ
  layer : ℕ
  sig : List UInt8
  signed : List UInt8

namespace SlData

/-- The bytes of a WOTS+C signature: the counter's, then the chains' values'. -/
abbrev wotsBytes : ℕ := 4 + Sphincs.chainCount * HashSig.valueBytes

variable (D : SlData)

/-- The layer's key's tree and leaf. -/
def tree : ℕ := (Sphincs.position D.index D.layer).1
def leaf : ℕ := (Sphincs.position D.index D.layer).2

/-- The WOTS+C signature: the counter's four bytes, then the chains' values. -/
def wots : List UInt8 := D.sig.take wotsBytes

/-- The counter's bytes. -/
def ctr : List UInt8 := D.wots.take 4

/-- The digits of what the key signs under the counter. -/
def digits : List ℕ :=
  Id.run (Sphincs.OverPermutation.digits (m := Id) keccakF1600 D.P D.layer D.tree D.leaf D.signed D.ctr)

/-- Digit `i`. -/
def d (i : ℕ) : ℕ := D.digits.getD i 0

/-- The chains' values. -/
def values : List (List UInt8) := Sphincs.OverPermutation.chunks (D.wots.drop 4) HashSig.valueBytes

/-- Chain `i`'s value after `k` steps from its digit. -/
def chainAt (i k : ℕ) : List UInt8 :=
  Id.run (Sphincs.OverPermutation.chain (m := Id) keccakF1600 D.P D.layer D.tree D.leaf i (D.values.getD i [])
    (D.d i) (D.d i + k))

/-- Chain `i`'s end, the value the key reads. -/
def endAt (i : ℕ) : List UInt8 := D.chainAt i (spSteps - D.d i)

/-- The chains' ends, as `Prover.sphincsLayer` computes them. -/
def ends : List (List UInt8) :=
  D.values.zipIdx.map fun (v, i) => Id.run (Sphincs.OverPermutation.chain (m := Id) keccakF1600 D.P D.layer D.tree
    D.leaf i v (D.digits.getD i 0) (Sphincs.chainLength - 1))

/-- The key's input: `P`, the key's address and the ends. -/
def keyInput : List UInt8 :=
  D.P ++ HashSig.address D.layer D.tree Sphincs.OverPermutation.AddressType.wotsPublicKey D.leaf ++ D.ends.flatten

/-- The key the layer reaches: the truncated hash of its input. -/
def key : List UInt8 := kHash D.keyInput

end SlData

/-! ## An honest call's data, facts -/

namespace SlData

variable {D : SlData}

theorem wots_length (hsig : wotsBytes ≤ D.sig.length) : D.wots.length = wotsBytes := by
  rw [wots, List.length_take, min_eq_left hsig]

theorem ctr_length (hsig : wotsBytes ≤ D.sig.length) : D.ctr.length = 4 := by
  simp [ctr, wots_length hsig, wotsBytes]

theorem values_eq (hsig : wotsBytes ≤ D.sig.length) :
    D.values = (List.range 40).map fun i => ((D.wots.drop 4).drop (20 * i)).take 20 := by
  simp only [values, Sphincs.OverPermutation.chunks, HashSig.valueBytes, List.length_drop, wots_length hsig,
    wotsBytes, Sphincs.chainCount]

theorem value_length (hsig : wotsBytes ≤ D.sig.length) {i : ℕ} (hi : i < 40) : (D.values.getD i []).length = 20 := by
  rw [values_eq hsig, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  simp [wots_length hsig, wotsBytes, Sphincs.chainCount, HashSig.valueBytes]; omega

theorem digits_eq : D.digits = (List.range 40).map fun i =>
    HashSig.ofBigEndian (Id.run (Sphincs.OverPermutation.keccak (m := Id) keccakF1600 (D.P ++
      HashSig.address D.layer D.tree Sphincs.OverPermutation.AddressType.encoding D.leaf ++ D.signed ++ D.ctr))) /
      2 ^ (256 - 4 * (i + 1)) % 16 := rfl

theorem d_lt (i : ℕ) : D.d i < 16 := by
  rw [d, digits_eq, List.getD_eq_getElem?_getD]
  by_cases hi : i < 40
  · rw [List.getElem?_map, List.getElem?_range hi]; exact Nat.mod_lt _ (by decide)
  · rw [List.getElem?_eq_none (by simp; omega)]; decide

theorem chainAt_walk (hP : D.P.length = 20) (hsig : wotsBytes ≤ D.sig.length) {i : ℕ} (hi : i < 40) (k : ℕ) :
    D.chainAt i k = kWalk (fun j => D.P ++ HashSig.address D.layer D.tree
      Sphincs.OverPermutation.AddressType.chain D.leaf i j) (D.d i) k (D.values.getD i []) :=
  sp_chain_kWalk hP _ _ _ _ k _ _ (value_length hsig hi)

theorem chainAt_length (hP : D.P.length = 20) (hsig : wotsBytes ≤ D.sig.length) {i : ℕ} (hi : i < 40) (k : ℕ) :
    (D.chainAt i k).length = 20 := by
  rw [chainAt_walk hP hsig hi]
  cases k with
  | zero => exact value_length hsig hi
  | succ k => rw [kWalk_succ]; exact sp_length_outputValue _

theorem chainAt_zero (hP : D.P.length = 20) (hsig : wotsBytes ≤ D.sig.length) {i : ℕ} (hi : i < 40) :
    D.chainAt i 0 = D.values.getD i [] := by
  rw [chainAt_walk hP hsig hi]
  rfl

theorem ends_eq (hsig : wotsBytes ≤ D.sig.length) : D.ends = (List.range 40).map D.endAt := by
  have hv : D.values = (List.range 40).map fun i => D.values.getD i [] := by
    conv_lhs => rw [values_eq hsig]
    rw [values_eq hsig]
    refine List.map_congr_left fun i hi => ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (List.mem_range.mp hi)]
    rfl
  rw [ends, hv, zipIdx_map_range, List.map_map]
  refine List.map_congr_left fun i hi => ?_
  have h16 := d_lt (D := D) i
  simp only [Function.comp, chainAt, endAt, d]
  simp only [d] at h16
  rw [show Sphincs.chainLength - 1 = D.digits.getD i 0 + (spSteps - D.digits.getD i 0) by
    simp only [Sphincs.chainLength, spSteps]; omega]

theorem endAt_length (hP : D.P.length = 20) (hsig : wotsBytes ≤ D.sig.length) {i : ℕ} (hi : i < 40) :
    (D.endAt i).length = 20 :=
  chainAt_length hP hsig hi _

end SlData

/-! ## The digits' dispatches -/

section Digits

variable {rd : Reader} {ρ : LName → E}

/-- **The digits' dispatches and what follows them**: each digit's arm at the digit `d i < 16`, its
chain's rows holding, the encoding's words at their honest ones. -/
theorem sl_digits (D : SlData) (hd : ∀ i < spV, D.d i < 16)
    (hdig : ∀ i < spV, ρ (.dig i) = Prover.count (D.d i))
    (hchain : ∀ i < spV, Cmd.SatList rd ρ (slChain i (D.d i)))
    (he : ∀ j, ρ (.encd j) = slEncW D.d j) (he0 : ρ .enc = slEncW D.d (spV - 1)) :
    Cmd.SatList rd ρ slDigits := by
  rw [slDigits, Cmd.satList_append, Cmd.satList_unroll]
  refine ⟨fun i _ hi => ⟨?_, trivial⟩, ?_, trivial⟩
  · refine (Cmd.satArms_iff 0 _).mpr ⟨D.d i, by simpa using hd i hi, ?_, ?_⟩
    · show ρ (.dig i) = _
      rw [hdig i hi, Nat.zero_add]
      exact gpow_addr _
    · simp only [List.getElem_map, List.getElem_range, slDigit, Cmd.satList_append, Cmd.satList_cons,
        Cmd.satList_nil, and_true]
      exact ⟨hchain i hi, sl_encd he i⟩
  · show ρ .enc = ρ (.encd (spV - 1))
    rw [he0, he]

end Digits

/-! ## The encoding's value -/

/-- **The encoding's word spells the value whose nibbles the digits are.** -/
theorem sl_enc_value {ρ : LName → E} {d : ℕ → ℕ} (he : ∀ j, ρ (.encd j) = slEncW d j) {o : List UInt8}
    (ho : o.length = 20) (hdig : ∀ i < spV, d i = nibble o i) : ρ (.encd (spV - 1)) = valueWord o := by
  have hd : ∀ i < spV, d i < 16 := fun i hi => by
    rw [hdig i hi, nibble]; split <;> [have := (o.getD (i / 2) 0).toNat_lt; skip] <;> omega
  rw [sl_enc_bytes hd fun i _ => sl_encd he i]
  congr 1
  refine List.ext_getElem (by simp [ho]) fun j h1 h2 => ?_
  simp only [List.length_map, List.length_range] at h1
  simp only [List.getElem_map, List.getElem_range]
  rw [hdig _ (by show 2 * j < 40; omega), hdig _ (by show 2 * j + 1 < 40; omega), nibble, nibble,
    ite_eq_left (by omega), ite_eq_right (by omega), show 2 * j / 2 = j by omega, show (2 * j + 1) / 2 = j by omega,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
  apply UInt8.toNat_inj.mp
  have := (o[j]).toNat_lt
  rw [UInt8.toNat_ofNat']
  omega

/-! ## The honest words -/

/-- **The honest words of a call's names**: the call's words `args`, the digits in the exponent with
their range checks' witnesses, the key's stream (`Prover.keyStream`), each chain's values in its digit's
arm, the products, the encoding's words, the key's states and the leaf. -/
noncomputable def slHonest (rd : Reader) (D : SlData) (args : List E) : LName → E
  | .c0 => args.getD 0 0
  | .t => args.getD 1 0
  | .m => args.getD 2 0
  | .ctr => args.getD 3 0
  | .enc => slEncW D.d (spV - 1)
  | .st k => (Prover.keyStream D.ends).getD k 0
  | .dig i => Prover.count (D.d i)
  | .rc i k => shRcWord rd 15 (D.d i) k
  | .start i => valueWord (D.values.getD i [])
  | .cv i v u => if v = D.d i then valueWord (D.chainAt i u) else 0
  | .prod i => slProdW D.d i
  | .encd i => slEncW D.d i
  | .state j => streamState D.keyInput (j / 13 + 1) (j % 13)
  | .leaf => valueWord D.key

theorem slh_list_sum_range (f : ℕ → ℕ) : ∀ n, ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, slh_list_sum_range f n,
      Finset.sum_range_succ]
    simp

/-! ## An honest call -/

/-- **An honest call's commands hold**: on a memory holding its first `256` words, with the call's words
layer `l`'s at `(tree, leaf)` under `P`, the signed value's and its counter's, the layer's signature whole
and its digits summing to the target, every command of `sp_layer` holds at the honest words. It is the
converse of `sl_sound`. -/
theorem sl_honest {rd : Reader} {D : SlData} {args : List E} (hm : MemOK rd 256)
    (hsig : SlData.wotsBytes ≤ D.sig.length) (hP : D.P.length = 20) (hl : D.layer < 256) (htr : D.tree < 2 ^ 32)
    (hc0 : args.getD 0 0 = eOfNat192 (leNat D.P % 2 ^ 128))
    (ht : args.getD 1 0 = eOfNat192 (addrWord1 (leNat D.P / 2 ^ 128) D.layer D.tree 0 D.leaf))
    (hM : args.getD 2 0 = valueWord D.signed) (hMl : D.signed.length = 20)
    (hct : args.getD 3 0 = Prover.lowBytesWord D.ctr) (hsum : D.digits.sum = Sphincs.targetSum) :
    Cmd.SatList rd (slHonest rd D args) spLayerRef.body := by
  set ρ := slHonest rd D args with hρ
  have hp4 := leNat_high_lt hP
  have hctr := SlData.ctr_length hsig
  have hd := SlData.d_lt (D := D)
  -- the prefixes
  have hty : ∀ ty < 256, ρ .t + wordN (ty * 2 ^ 104) =
      eOfNat192 (addrWord1 (leNat D.P / 2 ^ 128) D.layer D.tree ty D.leaf) := fun ty hty => by
    show args.getD 1 0 + _ = _
    rw [ht, addType hp4 hl hty]
  -- the encoding's value
  have hXlen : (D.P ++ HashSig.address D.layer D.tree Sphincs.OverPermutation.AddressType.encoding D.leaf ++ D.signed ++
      D.ctr).length < 136 := by simp [hP, hMl, hctr, HashSig.address, HashSig.bigEndian]
  set o := kstep (D.P ++ HashSig.address D.layer D.tree Sphincs.OverPermutation.AddressType.encoding D.leaf)
    (D.signed ++ D.ctr) with ho
  have hdig : ∀ i < spV, D.d i = nibble o i := by
    intro i hi
    have hn := sp_digits_nibbles (P := D.P) D.layer D.tree D.leaf (M := D.signed) (counter := D.ctr) hXlen
    have hoe : o = outputValue (keccakF1600 (xorRate zeroState (padBlock (D.P ++ HashSig.address D.layer D.tree
        Sphincs.OverPermutation.AddressType.encoding D.leaf ++ D.signed ++ D.ctr)))) := by
      simp only [ho, kstep, List.append_assoc]
    rw [SlData.d, SlData.digits, hn, ← hoe, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (show i < Sphincs.chainCount from hi)]
    rfl
  have hol : o.length = 20 := sp_length_outputValue _
  have henc : ρ .enc = valueWord o := sl_enc_value (ρ := ρ) (d := D.d) (fun _ => rfl) hol hdig
  -- the stream
  have hends := D.ends_eq hsig
  have hst : ∀ k, ((lv (.st k) : Tm LName).eval ρ) = (Prover.keyStream D.ends).getD k 0 := fun _ => rfl
  have hel : ∀ v ∈ D.ends, v.length = 20 := by
    rw [hends]
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
    exact D.endAt_length hP hsig (List.mem_range.mp hi)
  have hel40 : D.ends.length = 40 := by rw [hends]; simp
  have hcells : ∀ i < 40, (streamCells (fun k => (lv (.st k) : Tm LName)) i).map (Tm.eval ρ) =
      cutWords (streamCut i) (D.endAt i) := fun i hi => by
    refine (streamCells_hinted hel hst (hel40.symm ▸ hi)).trans ?_
    simp only [hends, List.getElem_map, List.getElem_range]
  -- the chains
  have hchain : ∀ i < spV, Cmd.SatList rd ρ (slChain i (D.d i)) := by
    intro i hi
    have hi40 : i < 40 := hi
    refine sl_chain (v := D.values.getD i []) (pre := fun j => D.P ++ HashSig.address D.layer D.tree
      Sphincs.OverPermutation.AddressType.chain D.leaf i j) (SlData.value_length hsig hi40)
      (fun j _ => ?_) (fun k => ?_)
      ((hcells i hi40).trans (by rw [SlData.endAt, D.chainAt_walk hP hsig hi40]))
    · exact thPre_adr hP hl htr (by decide) (by omega) hc0 ht rfl
    · rw [← D.chainAt_walk hP hsig hi40]
      unfold slVal
      split_ifs with h0
      · subst h0
        rw [D.chainAt_zero hP hsig hi40]
        rfl
      · exact ite_eq_left rfl
  -- the key
  have hkey : Cmd.SatList rd ρ slKey :=
    streamHash_hinted streamOk_40 hel40 hel
      (thPre_adr hP hl htr (type := Sphincs.OverPermutation.AddressType.wotsPublicKey) (by decide) (by norm_num) hc0
        (hty Sphincs.OverPermutation.AddressType.wotsPublicKey (by decide)) wordN_zero)
      hst (fun _ => rfl) rfl
  -- the body
  have hprod : ∀ j, ρ (.prod j) = slProdW D.d j := fun _ => rfl
  have e40 : D.digits = (List.range 40).map D.d := by
    rw [SlData.digits_eq]
    refine List.map_congr_left fun i hi => ?_
    rw [SlData.d, SlData.digits_eq, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (List.mem_range.mp hi)]
    rfl
  have hs : ∑ j ∈ Finset.range spV, D.d j = Sphincs.targetSum := by
    rw [← slh_list_sum_range, ← hsum, e40]
  simp only [spLayerRef, Cmd.satList_append, Cmd.satList_cons, Cmd.satList_nil, and_true]
  refine ⟨⟨⟨⟨?_, sl_ranges hm (fun i _ => hd i) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (sl_prod (fun _ _ => rfl) hprod)⟩,
    sl_target hprod hs⟩, sl_digits D (fun i _ => hd i) (fun _ _ => rfl) hchain (fun _ => rfl) rfl⟩, hkey⟩
  -- the encoding's row
  obtain ⟨hy, hyv⟩ := sl_counter_word hctr
  obtain ⟨hth, hpre⟩ := thPre_adr (a := (0 : E)) (w2 := 0) (w3 := 0) hP hl htr
    (type := Sphincs.OverPermutation.AddressType.encoding) (by decide) (by norm_num) hc0
    (hty Sphincs.OverPermutation.AddressType.encoding (by decide)) wordN_zero
  obtain ⟨hw, hwv⟩ := (eq_valueWord_iff hMl).mp rfl
  have hx : (lv .m : Tm LName).eval ρ = valueWord D.signed := hM
  have hyc : (Tm.add (lv .ctr) (kn (2 ^ 32)) : Tm LName).eval ρ = Prover.lowBytesWord D.ctr + word (2 ^ 32) 0 := by
    show args.getD 3 0 + _ = _
    rw [hct]
    rfl
  refine (thEnc_iff hctr (by rw [hyc]; exact hyv)).mpr ⟨hth, ⟨by rw [hx]; exact hw, by rw [hyc]; exact hy⟩, ?_⟩
  rw [hx, hwv]
  exact henc.trans (by rw [ho, ← hpre]; rfl)

end
end LeanVM.Guest.B1.Sig
