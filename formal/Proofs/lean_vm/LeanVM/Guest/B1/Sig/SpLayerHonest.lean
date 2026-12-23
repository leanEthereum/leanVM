/-
  LeanVM.Guest.B1.Sig.SpLayerHonest

  `sp_layer`'s commands hold at the honest words of a call.
-/

module

public import LeanVM.Guest.B1.Sig.SpLayerMeaning
public import LeanVM.Guest.B1.Sig.InterfaceP
public import LeanVM.Guest.B1.Sig.RowHonest
public import LeanVM.Guest.B1.Sig.KeyStreamComplete
public import LeanVM.Guest.B1.Sig.XmssHonestCells
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Value.Tower
import Std.Tactic.BVDecide
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# `sp_layer`, honestly

The converse of `sl_sound` (`B1/Sig/SpLayerMeaning`): the words an honest call gives `sp_layer`'s
names (`slHonest`) satisfy every command of `spLayerRef.body` (`sl_honest`), on a memory holding its
first `256` words and the byte table at the call's `byte_bits`.

An honest call's data (`SlData`) is what `Prover.sphincsLayer` reads: the parameter `P`, the index,
the layer, the layer's part of the signature and the value it signs. Its words:

* the counter's bytes in the exponent, their range checks' witnesses from memory (`rcWord`) and
  their byte table reads (`sl_bytes`);
* the digits `d i`, below `16`, their range checks and the product `g^(d 0 + … + d i)` they chain
  (`sl_ranges`, `slProdW`), ending at the target sum;
* digit `i`'s arm: chain `i`'s slots hold its values step by step (`sl_chain`), the arm's
  encoding cell is `slEncW d i` (`sl_digits`), and the encoding's row hashes the signed slot and the
  counter slot into the cells that spell the digits' nibbles (`sl_enc`, `sl_enc_value`);
* the key's stream: its input `P ‖ ADRS ‖ ends` after the prefix and the first two values is the
  hinted grid (`slIn`), whose last cell is made of the two edge words, and its blocks' states are
  those of the absorbed input (`sl_key_holds`).

The grid's value `i` is chain `i`'s end (`slh_gridValue`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Protocol.Verifier LeanVM.Guest.Value.Keccak LeanVM.Protocol.KeccakHash

@[expose] public section

/-! ## Memory -/

/-- The words of a range check of `g^a` below `g^n`: the complement, then the two words read. -/
def rcWord (rd : Reader) (n a : ℕ) : ℕ → E
  | 0 => gpow (n - a)
  | 1 => memWord rd a
  | _ => memWord rd (n - a)

theorem gpow_addr (a : ℕ) : gpow a = ofK (addressOfIndex a) := Value.gen_pow_eq_ofK a

/-- **A range check of `g^a` below `g^n`**, `a ≤ n < 256`, on a memory holding its first `256`
words, its witnesses `rcWord`. -/
theorem range_rc {X : Type} {rd : Reader} {ρ : X → E} (hm : MemOK rd 256) {a n : ℕ} (ha : a ≤ n)
    (hn : n < 256) {x y t1 t2 : X} {k : Tm X} (hx : ρ x = gpow a) (hy : ρ y = rcWord rd n a 0)
    (h1 : ρ t1 = rcWord rd n a 1) (h2 : ρ t2 = rcWord rd n a 2) (hk : k.eval ρ = gpow n) :
    Cmd.Sat rd ρ (.range (.v x) (.v y) (.v t1) (.v t2) k) := by
  simp only [rcWord] at hy h1 h2
  exact range_honest ha (hm a (by omega)) (hm _ (by omega)) (by rw [Tm.eval, hx, gpow_addr])
    (by rw [Tm.eval, hy, gpow_addr]) h1 h2 (by rw [hk, gpow_addr])

/-! ## The bounds -/

theorem bound256W_gpow : bound256W = gpow 255 := by
  rw [gpow_addr]
  native_decide

theorem bound16W_gpow : bound16W = gpow 15 := by
  rw [gpow_addr, ← sl_word_pow 15 (by norm_num)]
  rfl

theorem spTargetW_gpow : spTargetW = gpow 375 := spTargetW_eq_addr.trans (gpow_addr 375).symm

/-! ## The counter's bytes and the digits' range checks -/

section Words

variable {rd : Reader} {ρ : LName → E}

/-- **The counter's bytes**: each `c j < 256` hinted as `g^(c j)`, its range check's witnesses from
memory, its byte table word `c j`. -/
theorem sl_bytes (hm : MemOK rd 256) (hbb : ByteBits rd (ρ .bb)) {c : ℕ → ℕ} (hc : ∀ j < 4, c j < 256)
    (hctr : ∀ j < 4, ρ (.ctr j) = gpow (c j)) (hrc : ∀ j < 4, ∀ k < 3, ρ (.rcc j k) = rcWord rd 255 (c j) k)
    (hb : ∀ j < 4, ρ (.cbyte j) = word (c j) 0) :
    Cmd.SatList rd ρ (unroll 0 4 slByte) := by
  rw [Cmd.satList_unroll]
  intro j _ hj
  refine ⟨range_rc hm (by have := hc j hj; omega) (by native_decide) (hctr j hj) (hrc j hj 0 (by native_decide))
    (hrc j hj 1 (by native_decide)) (hrc j hj 2 (by native_decide)) bound256W_gpow, ?_, trivial⟩
  show LoadHolds rd (ρ .bb * ρ (.ctr j)) 0 (ρ (.cbyte j))
  rw [hctr j hj, hb j hj, gpow_addr]
  exact loadHolds_mul_gen (hbb _ (hc j hj))

/-- **The digits' range checks and the product's chain**: each digit `d i < 16` hinted as `g^(d i)`,
its witnesses from memory, and each product after the first the previous times the digit. -/
theorem sl_ranges (hm : MemOK rd 256) {d : ℕ → ℕ} (hd : ∀ i < spV, d i < 16)
    (hdig : ∀ i < spV, ρ (.dig i) = gpow (d i)) (hrc : ∀ i < spV, ∀ k < 3, ρ (.rc i k) = rcWord rd 15 (d i) k)
    (hp : ∀ i < spV, i ≠ 0 → ρ (.prod i) = (slProdTerm i).eval ρ) :
    Cmd.SatList rd ρ slRanges := by
  rw [slRanges, Cmd.satList_unroll]
  intro i _ hi
  have hr : Cmd.Sat rd ρ (.range (lv (.dig i)) (lv (.rc i 0)) (lv (.rc i 1)) (lv (.rc i 2))
      (.const bound16W)) :=
    range_rc hm (by have := hd i hi; omega) (by native_decide) (hdig i hi) (hrc i hi 0 (by native_decide))
      (hrc i hi 1 (by native_decide)) (hrc i hi 2 (by native_decide)) bound16W_gpow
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

/-- The encoding's cell after digit `i`, as `slEncTerm` folds it: digit `i`'s constant added to the
cell's sum so far, a cell's first digit starting it. -/
def slEncW : ℕ → E
  | 0 => wordN (slEncConst 0 (d 0))
  | i + 1 =>
    if slEncFirst (i + 1) then wordN (slEncConst (i + 1) (d (i + 1)))
    else if d (i + 1) = 0 then slEncW i
    else slEncW i + wordN (slEncConst (i + 1) (d (i + 1)))

theorem limb2_wordN' (n : ℕ) : (wordN n).limb 2 = 0 := rfl

/-- An encoding cell's top limb is zero. -/
theorem slEncW_limb2 (i : ℕ) : (slEncW d i).limb 2 = 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [slEncW]
    split_ifs
    · rfl
    · exact ih
    · rw [limb_add, ih, zero_add]
      rfl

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

/-- **The encoding's fold**: at the honest cells, digit `i`'s arm writes `slEncW d i`. -/
theorem sl_encd (he : ∀ j, ρ (.encd j) = slEncW d j) (i : ℕ) :
    ρ (.encd i) = (slEncTerm i (d i)).eval ρ := by
  rw [he]
  cases i with
  | zero => simp [slEncW, slEncTerm, slEncFirst, Tm.eval]
  | succ i =>
    simp only [slEncW, slEncTerm, Nat.add_sub_cancel]
    split_ifs <;> simp [Tm.eval, he]

/-- **The target sum**: the digits summing to it make the last product its word. -/
theorem sl_target (hp : ∀ j, ρ (.prod j) = slProdW d j) (hsum : ∑ j ∈ Finset.range spV, d j = 375) :
    Cmd.Sat rd ρ (.eq (lv (.prod (spV - 1))) (.const spTargetW)) := by
  show ρ (.prod (spV - 1)) = spTargetW
  rw [hp, slProdW, show spV - 1 + 1 = spV from rfl, hsum, spTargetW_gpow]
  rfl

end Fold

/-! ## The encoding's row -/

/-- The words of the counter slot's first cell: the counter's four bytes `cb` and the padding. -/
theorem sl_counter_cb {ρ : LName → E} {cb : List UInt8} (hcb : cb.length = 4)
    (hb : ∀ j < 4, ρ (.cbyte j) = word (cb.getD j 0).toNat 0) :
    slotValue (slCounter.eval ρ + word (2 ^ 32) 0) (word 0 0) = cb ++ 1 :: List.replicate 15 0 := by
  simp only [slCounter, Tm.eval, hb 0 (by native_decide), hb 1 (by native_decide), hb 2 (by native_decide),
    hb 3 (by native_decide), gk]
  rw [spl_counter_slot (UInt8.toNat_lt _) (UInt8.toNat_lt _) (UInt8.toNat_lt _) (UInt8.toNat_lt _)]
  match cb, hcb with
  | [b0, b1, b2, b3], _ => simp [UInt8.ofNat_toNat]

theorem word_ofK' (n : ℕ) : word n 0 = ofK (K.ofBits n) := by
  rw [ofK_eq_ofLimbs]
  rfl

/-- **The encoding's row** holds when the counter's bytes `cb` are read in the byte table, the
signed slot is canonical, the key pair's cell is below `2^80` and the encoding's cells hold the step
over the row's prefix of the signed value and `cb`. -/
theorem sl_enc {rd : Reader} {ρ : LName → E} {cb : List UInt8} (hcb : cb.length = 4)
    (hb : ∀ j < 4, ρ (.cbyte j) = word (cb.getD j 0).toNat 0) (hm : SlotTail (ρ (.m 1)))
    (he : placedBytes 0 [ρ (.enc 0), ρ (.enc 1)] =
      kstep (thPre (ρ .c0) ((slT spEncType).eval ρ) (ρ .kp)) (slotValue (ρ (.m 0)) (ρ (.m 1)) ++ cb))
    (hkp1 : ((ρ .kp).limb 1).lane >>> 16 = 0) (hc0 : (ρ .c0).limb 2 = 0)
    (htT : ((slT spEncType).eval ρ).limb 2 = 0) (hkp : (ρ .kp).limb 2 = 0)
    (hm0 : (ρ (.m 0)).limb 2 = 0) (hm1 : (ρ (.m 1)).limb 2 = 0) (he0 : (ρ (.enc 0)).limb 2 = 0)
    (he1 : (ρ (.enc 1)).limb 2 = 0) : Cmd.Sat rd ρ slEncCmd := by
  have hy0 : ((Tm.add slCounter (kn (2 ^ 32)) : Tm LName).eval ρ).limb 2 = 0 := by
    simp only [Tm.eval, slCounter, lv, gk, hb 0 (by native_decide), hb 1 (by native_decide), hb 2 (by native_decide),
      hb 3 (by native_decide), word_ofK', ← ofK_mul, ← ofK_add]
    rfl
  have hyv := sl_counter_cb hcb hb
  refine ⟨rfl, by rw [List.length_map]; native_decide, th_enc_holds (c := 0) hcb hyv hkp1 hm slotTail_zero ?_ ?_ he⟩
  · exact thWords_tops hc0 htT hkp rfl rfl rfl hm0 hm1 hy0 rfl
  · intro x hx
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact he0
    · exact he1

/-! ## A chain's rows -/

section Chain

variable {rd : Reader} {ρ : LName → E} {i d : ℕ}

/-- **A chain step's address cell** has a zero top limb and a high limb below `2^16`, when the key
pair's cell does. -/
theorem sl_addr_top {i j : ℕ} (hi : i < 256) (hj : j < 256) (hkp : (ρ .kp).limb 2 = 0) :
    ((slAddr i j).eval ρ).limb 2 = 0 := by
  rw [slAddr_eval ρ hi hj, limb_add, hkp, limb2_wordN', add_zero]

theorem sl_addr_shr16 {i j : ℕ} (hi : i < 256) (hj : j < 256) (hkp1 : ((ρ .kp).limb 1).lane >>> 16 = 0) :
    (((slAddr i j).eval ρ).limb 1).lane >>> 16 = 0 := by
  have h := wordN_limb1_shr16 (n := adrsW i j) (by rw [adrsW_small hj]; omega)
  rw [slAddr_eval ρ hi hj, limb_add, Parameters.K.lane_add]
  generalize ((ρ .kp).limb 1).lane = a at hkp1 ⊢
  generalize ((wordN (adrsW i j)).limb 1).lane = b at h ⊢
  have hx : (a ^^^ b) >>> 16 = (a >>> 16) ^^^ (b >>> 16) := by
    apply UInt64.toBitVec_inj.mp
    simp [BitVec.ushiftRight_xor_distrib]
  rw [hx, hkp1, h, UInt64.xor_self]

/-- The cells a chain's last step writes have zero top limbs. -/
theorem chainEndCells_limb2 (hv : ∀ j, (ρ (.vals j)).limb 2 = 0) (hst : ∀ k, ((slSt k).eval ρ).limb 2 = 0)
    (i : ℕ) : ∀ x ∈ (chainEndCells (fun k => lv (.vals k)) slSt i).map (Tm.eval ρ), x.limb 2 = 0 := by
  intro x hx
  unfold chainEndCells at hx
  split_ifs at hx
  · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact hv _
  · simp only [List.map_map, List.mem_map, List.mem_range] at hx
    obtain ⟨k, _, rfl⟩ := hx
    exact hst _

theorem slh_placed0 : placedCells (0 : Fin 8) = 2 := by native_decide

theorem chainEndCells_length (i : ℕ) :
    (chainEndCells (fun k => lv (.vals k)) slSt i).length = placedCells (placeAt (chainEndAt i)) := by
  unfold chainEndCells chainEndAt
  by_cases h : i / 2 = 0
  · simp only [h, ↓reduceIte, placeAt_zero, slh_placed0]
    rfl
  · simp only [h, ↓reduceIte, List.length_map, List.length_range]
    have : placeAt ((42 + 20 * i) % 16) = gridPlace i := by
      apply Fin.ext
      simp only [placeAt, gridPlace]
      omega
    rw [this]

/-- **A step's row holds** (the converse of `slStep_out`): the slot it reads is canonical, and the
cells it writes hold the step over its prefix of the slot's value: the next slot's or, at the last
step, the chain's end. -/
theorem slStep_holds {k : ℕ} (hi : i < 256) (hk : d + k < spSteps)
    (hc0 : (ρ .c0).limb 2 = 0) (htc : ((slT 0).eval ρ).limb 2 = 0) (hkp : (ρ .kp).limb 2 = 0)
    (hkp1 : ((ρ .kp).limb 1).lane >>> 16 = 0) (hslot : ∀ u, ((slSlot i d u).eval ρ).limb 2 = 0)
    (hv : ∀ j, (ρ (.vals j)).limb 2 = 0) (hst : ∀ k, ((slSt k).eval ρ).limb 2 = 0)
    (htail : SlotTail ((slSlot i d (2 * k + 1)).eval ρ))
    (hout : (if d + k + 1 = spSteps then slEnd ρ i else slotAt ρ i d (2 * k + 2)) =
      kstep (thPre (ρ .c0) ((slT 0).eval ρ) ((slAddr i (d + k)).eval ρ)) (slotAt ρ i d (2 * k))) :
    (slStep i d (d + k)).Sat rd ρ := by
  have h15 : spSteps = 15 := rfl
  have hj : d + k < 256 := by omega
  have hA1 := sl_addr_shr16 (ρ := ρ) hi hj hkp1
  have hA2 := sl_addr_top (ρ := ρ) hi hj hkp
  unfold slStep
  dsimp only
  rw [show d + k - d = k by omega]
  by_cases hl : d + k + 1 = spSteps
  · rw [ite_eq_left hl] at hout ⊢
    refine thValue_sat_of hA1 htail (chainEndCells_length i) ?_ ?_ (chainEndCells_limb2 hv hst i)
    · rw [slEnd_cells]
      exact hout
    · exact thWords_tops hc0 htc hA2 rfl rfl rfl (hslot _) (hslot _) rfl rfl
  · rw [ite_eq_right hl] at hout ⊢
    refine thValue_sat_of hA1 htail (by rw [placeAt_zero, slh_placed0]; rfl) ?_ ?_ ?_
    · rw [placeAt_zero]
      exact hout
    · exact thWords_tops hc0 htc hA2 rfl rfl rfl (hslot _) (hslot _) rfl rfl
    · intro x hx
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> exact hslot _

end Chain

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

variable (D : SlData)

/-- The layer's key's tree and leaf. -/
def tree : ℕ := (Sphincs.position D.index D.layer).1
def leaf : ℕ := (Sphincs.position D.index D.layer).2

/-- The WOTS+C signature: the counter's four bytes, then the chains' values. -/
def wots : List UInt8 := D.sig.take (4 + Sphincs.chainCount * HashSig.valueBytes)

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
def ends : List UInt8 :=
  (D.values.zipIdx.map fun (v, i) => Id.run (Sphincs.OverPermutation.chain (m := Id) keccakF1600 D.P D.layer D.tree D.leaf i v
    (D.digits.getD i 0) (Sphincs.chainLength - 1))).flatten

/-- The key the layer reaches: the truncated hash of `P`, the key's address and the ends. -/
def key : List UInt8 :=
  kHash (D.P ++ HashSig.address D.layer D.tree Sphincs.OverPermutation.AddressType.wotsPublicKey D.leaf ++ D.ends)

end SlData

/-! ## An honest call's data, facts -/

theorem slh_length_flatMap {f : ℕ → List UInt8} {k : ℕ} :
    ∀ n, (∀ j < n, (f j).length = k) → ((List.range n).flatMap f).length = k * n
  | 0, _ => rfl
  | n + 1, h => by
    rw [List.range_succ, List.flatMap_append, List.length_append,
      slh_length_flatMap n fun j hj => h j (by omega), List.flatMap_singleton, h n (by omega)]
    ring

namespace SlData

variable {D : SlData}

theorem wots_length (hsig : 804 ≤ D.sig.length) : D.wots.length = 804 := by
  simp [wots, Sphincs.chainCount, HashSig.valueBytes]; omega

theorem ctr_length (hsig : 804 ≤ D.sig.length) : D.ctr.length = 4 := by
  simp [ctr, wots_length hsig]

theorem values_eq (hsig : 804 ≤ D.sig.length) :
    D.values = (List.range 40).map fun i => ((D.wots.drop 4).drop (20 * i)).take 20 := by
  simp only [values, Sphincs.OverPermutation.chunks, HashSig.valueBytes, List.length_drop, wots_length hsig]

theorem value_length (hsig : 804 ≤ D.sig.length) {i : ℕ} (hi : i < 40) : (D.values.getD i []).length = 20 := by
  rw [values_eq hsig, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  simp [wots_length hsig]; omega

theorem digits_eq : D.digits = (List.range 40).map fun i =>
    HashSig.ofBigEndian (Id.run (Sphincs.OverPermutation.keccak (m := Id) keccakF1600 (D.P ++
      HashSig.address D.layer D.tree Sphincs.OverPermutation.AddressType.encoding D.leaf ++ D.signed ++ D.ctr))) /
      2 ^ (256 - 4 * (i + 1)) % 16 := rfl

theorem d_lt (i : ℕ) : D.d i < 16 := by
  rw [d, digits_eq, List.getD_eq_getElem?_getD]
  by_cases hi : i < 40
  · rw [List.getElem?_map, List.getElem?_range hi]; exact Nat.mod_lt _ (by native_decide)
  · rw [List.getElem?_eq_none (by simp; omega)]; native_decide

theorem chainAt_walk (hP : D.P.length = 20) (hsig : 804 ≤ D.sig.length) {i : ℕ} (hi : i < 40) (k : ℕ) :
    D.chainAt i k = kWalk (fun j => D.P ++ HashSig.address D.layer D.tree
      Sphincs.OverPermutation.AddressType.chain D.leaf i j) (D.d i) k (D.values.getD i []) :=
  sp_chain_kWalk hP _ _ _ _ k _ _ (value_length hsig hi)

theorem chainAt_length (hP : D.P.length = 20) (hsig : 804 ≤ D.sig.length) {i : ℕ} (hi : i < 40) (k : ℕ) :
    (D.chainAt i k).length = 20 := by
  rw [chainAt_walk hP hsig hi]
  cases k with
  | zero => exact value_length hsig hi
  | succ k => rw [kWalk_succ]; exact sp_length_outputValue _

theorem chainAt_zero (hP : D.P.length = 20) (hsig : 804 ≤ D.sig.length) {i : ℕ} (hi : i < 40) :
    D.chainAt i 0 = D.values.getD i [] := by
  rw [chainAt_walk hP hsig hi]
  rfl

theorem ends_eq (hsig : 804 ≤ D.sig.length) :
    D.ends = (List.range 40).flatMap D.endAt := by
  have hv : D.values = (List.range 40).map fun i => D.values.getD i [] := by
    conv_lhs => rw [values_eq hsig]
    rw [values_eq hsig]
    refine List.map_congr_left fun i hi => ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (List.mem_range.mp hi)]
    rfl
  rw [ends, hv, zipIdx_map_range, List.map_map, List.flatMap_def]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  have h16 := d_lt (D := D) i
  simp only [Function.comp, chainAt, endAt, d]
  simp only [d] at h16
  rw [show Sphincs.chainLength - 1 = D.digits.getD i 0 + (spSteps - D.digits.getD i 0) by
    simp only [Sphincs.chainLength, spSteps]; omega]

theorem endAt_length (hP : D.P.length = 20) (hsig : 804 ≤ D.sig.length) {i : ℕ} (hi : i < 40) :
    (D.endAt i).length = 20 :=
  chainAt_length hP hsig hi _

theorem length_ends (hP : D.P.length = 20) (hsig : 804 ≤ D.sig.length) : D.ends.length = 800 := by
  rw [ends_eq hsig, slh_length_flatMap 40 fun j hj => endAt_length hP hsig hj]

end SlData

/-- A value's two cells hold it. -/
theorem slh_slot {v : List UInt8} (hv : v.length = 20) :
    slotValue ((Prover.bytesCells v).getD 0 0) ((Prover.bytesCells v).getD 1 0) = v :=
  placedBytes_bytesCells hv

/-! ## The digits' dispatches -/

section Digits

variable {rd : Reader} {ρ : LName → E}

/-- **Chain `i`'s rows, honestly**: at its digit `d i`, each slot holds the chain's value so far,
the chain's end is the value the key reads, every step's prefix is `P ‖ ADRS(chain i, step j)`, and
the cells the rows read and write have zero top limbs. -/
theorem sl_chain (D : SlData) {i : ℕ} (hi : i < spV) (hP : D.P.length = 20)
    (hsig : 804 ≤ D.sig.length) (hd : D.d i < 16)
    (hpre : ∀ j < spSteps, thPre (ρ .c0) ((slT 0).eval ρ) ((slAddr i j).eval ρ) =
      D.P ++ HashSig.address D.layer D.tree Sphincs.OverPermutation.AddressType.chain D.leaf i j)
    (hcv : ∀ u, (slSlot i (D.d i) u).eval ρ = (Prover.bytesCells (D.chainAt i (u / 2))).getD (u % 2) 0)
    (hend : slEnd ρ i = D.endAt i)
    (hvals : i / 2 = 0 → ∀ u < 2, ρ (.vals (2 * i + u)) = (Prover.bytesCells (D.endAt i)).getD u 0)
    (hc0 : (ρ .c0).limb 2 = 0) (htc : ((slT 0).eval ρ).limb 2 = 0) (hkp : (ρ .kp).limb 2 = 0)
    (hkp1 : ((ρ .kp).limb 1).lane >>> 16 = 0) (hv : ∀ j, (ρ (.vals j)).limb 2 = 0)
    (hst : ∀ k, ((slSt k).eval ρ).limb 2 = 0) :
    Cmd.SatList rd ρ (slChain i (D.d i)) := by
  have hi40 : i < 40 := hi
  have h15 : spSteps = 15 := rfl
  have hw := D.chainAt_walk hP hsig hi40
  have hlen := D.chainAt_length hP hsig hi40
  have hslot : ∀ k, slotAt ρ i (D.d i) (2 * k) = D.chainAt i k ∧
      SlotTail ((slSlot i (D.d i) (2 * k + 1)).eval ρ) := by
    intro k
    simp only [slotAt, hcv, show 2 * k / 2 = k by omega, show (2 * k + 1) / 2 = k by omega,
      show 2 * k % 2 = 0 by omega, show (2 * k + 1) % 2 = 1 by omega]
    exact ⟨slh_slot (hlen k), slotTail_bytesCells _⟩
  have hs2 : ∀ u, ((slSlot i (D.d i) u).eval ρ).limb 2 = 0 := fun u => by
    rw [hcv]; exact bytesCells_limb2' _ _
  by_cases h15' : D.d i = spSteps
  · rw [slChain]
    unfold wotsChain
    rw [ite_eq_left h15']
    by_cases h2 : i / 2 = 0
    · rw [ite_eq_left h2]
      have e0 := hvals h2 0 (by native_decide)
      have e1 := hvals h2 1 (by native_decide)
      have c0 := hcv 0
      have c1 := hcv 1
      have hz : D.endAt i = D.chainAt i 0 := by simp only [SlData.endAt, h15', Nat.sub_self]
      refine ⟨?_, ?_, trivial⟩
      · show ρ (.vals (2 * i)) = (slSlot i (D.d i) 0).eval ρ
        rw [c0]
        simpa [hz] using e0
      · show ρ (.vals (2 * i + 1)) = (slSlot i (D.d i) 1).eval ρ
        rw [c1]
        simpa [hz] using e1
    · rw [ite_eq_right h2]
      trivial
  · have hlt : D.d i < spSteps := by omega
    rw [slChain_eq h15', spl_satList_map]
    intro j hj
    obtain ⟨hj1, hj2⟩ := List.mem_range'_1.mp hj
    obtain ⟨k, rfl⟩ : ∃ k, j = D.d i + k := ⟨j - D.d i, by omega⟩
    have hk : D.d i + k < spSteps := by omega
    have hstep : D.chainAt i (k + 1) = kstep (D.P ++ HashSig.address D.layer D.tree
        Sphincs.OverPermutation.AddressType.chain D.leaf i (D.d i + k)) (D.chainAt i k) := by
      rw [hw, hw, kWalk_succ]
    refine slStep_holds (by omega) hk hc0 htc hkp hkp1 hs2 hv hst (hslot k).2 ?_
    rw [(hslot k).1, hpre _ hk, ← hstep]
    split_ifs with hl
    · rw [hend, SlData.endAt, show spSteps - D.d i = k + 1 by omega]
    · rw [show 2 * k + 2 = 2 * (k + 1) by omega, (hslot (k + 1)).1]

/-- **The digits' dispatches and what follows them**: each digit's arm at the digit `d i < 16`, its
chain's rows holding (`sl_chain`, for every chain), the encoding's cells at their honest words. -/
theorem sl_digits (D : SlData) (hd : ∀ i < spV, D.d i < 16)
    (hdig : ∀ i < spV, ρ (.dig i) = Prover.count (D.d i))
    (hchain : ∀ i < spV, Cmd.SatList rd ρ (slChain i (D.d i)))
    (he : ∀ j, ρ (.encd j) = slEncW D.d j)
    (he0 : ρ (.enc 0) = slEncW D.d (spLoDigits - 1)) (he1 : ρ (.enc 1) = slEncW D.d (spV - 1)) :
    Cmd.SatList rd ρ slDigits := by
  rw [slDigits, Cmd.satList_append, Cmd.satList_unroll]
  refine ⟨fun i _ hi => ⟨?_, trivial⟩, ?_⟩
  · refine (Cmd.satArms_iff 0 _).mpr ⟨D.d i, by simpa using hd i hi, ?_, ?_⟩
    · show ρ (.dig i) = _
      rw [hdig i hi, Nat.zero_add]
      exact gpow_addr _
    · simp only [List.getElem_map, List.getElem_range, slDigit, Cmd.satList_append, Cmd.satList_cons,
        Cmd.satList_nil, and_true]
      exact ⟨hchain i hi, sl_encd he i⟩
  · refine ⟨?_, ?_, trivial⟩
    · show ρ (.enc 0) = ρ (.encd (spLoDigits - 1))
      rw [he0, he]
    · show ρ (.enc 1) = ρ (.encd (spV - 1))
      rw [he1, he]

end Digits

/-! ## The encoding's value -/

/-- **The encoding's cells spell the value whose nibbles the digits are.** -/
theorem sl_enc_value {ρ : LName → E} {d : ℕ → ℕ} (he : ∀ j, ρ (.encd j) = slEncW d j) {o : List UInt8}
    (ho : o.length = 20) (hdig : ∀ i < spV, d i = nibble o i) :
    slotValue (ρ (.encd 31)) (ρ (.encd 39)) = o := by
  have hd : ∀ i < spV, d i < 16 := fun i hi => by
    rw [hdig i hi, nibble]; split <;> [have := (o.getD (i / 2) 0).toNat_lt; skip] <;> omega
  rw [sl_enc_bytes hd fun i _ => sl_encd he i]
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

/-! ## The key's stream -/

/-- The stream's input past the prefix: zeros where the prefix and the first two values read from
slots, then the values from the third's. -/
def slIn (v : List UInt8) : List UInt8 := List.replicate 82 0 ++ v.drop 40

theorem length_slIn {v : List UInt8} (hv : v.length = 800) : (slIn v).length = 842 := by
  simp [slIn, hv]

theorem slh_keyStream_cells {v : List UInt8} (hv : v.length = 800) :
    (Prover.keyStream v).1 =
      (List.range 47).map fun k ↦ Prover.cellOfBytes ((slIn v).drop (16 * (5 + k))) := by
  simp only [Prover.keyStream, hv, Prover.grid0, slIn]
  rw [show (42 + 800 - 1) / 16 - 5 = 47 by norm_num, List.range'_eq_map_range, List.map_map]
  rfl

theorem slh_keyStream_edges {v : List UInt8} (hv : v.length = 800) :
    (Prover.keyStream v).2 = [Prover.lowBytesWord (((slIn v).drop 832).take 8),
      Prover.lowBytesWord (((slIn v).drop 840).take 8)] := by
  simp only [Prover.keyStream, hv, slIn]

/-- Consecutive cells of bytes are their bytes. -/
theorem slh_cellsBytes_range (b : List UInt8) (s : ℕ) :
    ∀ n, 16 * (s + n) ≤ b.length →
      cellsBytes ((List.range n).map fun k ↦ Prover.cellOfBytes (b.drop (16 * (s + k)))) =
        (b.drop (16 * s)).take (16 * n)
  | 0, _ => by simp [cellsBytes]
  | n + 1, h => by
    rw [List.range_succ, List.map_append, cellsBytes_append, slh_cellsBytes_range b s n (by omega)]
    simp only [List.map_cons, List.map_nil, cellsBytes_cons, cellsBytes_nil, List.append_nil,
      cellBytes_cellOfBytes]
    rw [padN_eq_take (by simp; omega), show 16 * (n + 1) = 16 * n + 16 by ring, List.take_add,
      List.drop_drop, show 16 * s + 16 * n = 16 * (s + n) by ring]

/-- A word of bytes whose first two are zero has its low sixteen bits zero. -/
theorem slh_leLane_and_zero {c : List UInt8} (h0 : c.getD 0 0 = 0) (h1 : c.getD 1 0 = 0) :
    littleEndianLane c 0 &&& 0xFFFF = 0 := by
  apply eq_of_bytes
  intro k hk
  rw [List.getD_eq_getElem?_getD] at h0 h1
  rw [byteOf_and, byteOf_lane c 0 hk, byteOf_zero]
  interval_cases k <;> simp [h0, h1, byteOf]

theorem slh_flatten_chunk : ∀ (L : List (List UInt8)), (∀ l ∈ L, l.length = 20) →
    ∀ (i : ℕ) (hi : i < L.length), ((L.flatten.drop (20 * i)).take 20) = L[i]
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | a :: L, h, 0, _ => by
    simp [h a (by simp)]
  | a :: L, h, i + 1, hi => by
    have ha := h a (by simp)
    rw [List.flatten_cons, show 20 * (i + 1) = a.length + 20 * i by omega, ← List.drop_drop,
      List.drop_left' rfl]
    exact slh_flatten_chunk L (fun l hl => h l (List.mem_cons_of_mem _ hl)) i (by simpa using hi)

/-- The chunks of `f 0 .. f (n - 1)`. -/
theorem slh_flatMap_chunk {f : ℕ → List UInt8} {n i : ℕ} (hf : ∀ j < n, (f j).length = 20)
    (hi : i < n) : (((List.range n).flatMap f).drop (20 * i)).take 20 = f i := by
  have := slh_flatten_chunk ((List.range n).map f) (by simpa using hf) i (by simpa using hi)
  simpa [List.flatMap_def] using this

section Stream

variable {ρ : LName → E} {v : List UInt8}

/-- The grid's cells but the first and the last are the hinted ones. -/
theorem slh_slSt_ne {k : ℕ} (hk0 : k ≠ 0) (hk : k ≠ 48) : (slSt k).eval ρ = ρ (.st k) := by
  have : k ≠ spLast - gridStart := by
    show k ≠ 52 - 4
    omega
  simp [slSt, this, hk0, Tm.eval]

/-- **The grid's last cell**: `lo + y (lw + x^16)`. -/
theorem slh_slSt_last {g0 g1 : ℕ} (hg1 : g1 < 2 ^ 16) (h0 : ρ .lo = word g0 0)
    (h1 : ρ .lw = word g1 0) : (slSt 48).eval ρ = cellOf g0 (g1 + 2 ^ 16) := by
  have e : (slSt 48).eval ρ = ρ .lo + word 0 1 * (ρ .lw + word (2 ^ 16) 0) := by
    simp only [slSt, show (48 : ℕ) = spLast - gridStart from rfl, ↓reduceIte]
    rfl
  rw [e, h0, h1]
  simp only [word_add_word, Nat.xor_zero]
  have hxor : g1 ^^^ 2 ^ 16 = g1 + 2 ^ 16 := by
    rw [Nat.xor_comm, show (2 : ℕ) ^ 16 = 2 ^ 16 * 1 by norm_num, Value.two_pow_mul_xor hg1, Nat.add_comm]
  rw [← y_word, hxor, pack_y]

/-- **The edge words**: the numbers whose bytes are the stream's last two cells' pieces. -/
theorem slh_edges (hv : v.length = 800)
    (hlo : ρ .lo = Prover.lowBytesWord (((slIn v).drop 832).take 8))
    (hlw : ρ .lw = Prover.lowBytesWord (((slIn v).drop 840).take 8)) :
    ∃ g0 g1 : ℕ, ρ .lo = word g0 0 ∧ ρ .lw = word g1 0 ∧ g0 < 2 ^ 64 ∧ g1 < 2 ^ 16 ∧
      leBytes g0 8 = ((slIn v).drop 832).take 8 ∧ leBytes g1 2 = ((slIn v).drop 840).take 8 := by
  have hI : (slIn v).length = 842 := length_slIn hv
  have hc0 : (((slIn v).drop 832).take 8).length = 8 := by simp [hI]
  have hc1 : (((slIn v).drop 840).take 8).length = 2 := by simp [hI]
  obtain ⟨hw0, hn0, hb0⟩ := lowBytesWord_eq (c := ((slIn v).drop 832).take 8) (by omega)
  obtain ⟨hw1, hn1, hb1⟩ := lowBytesWord_eq (c := ((slIn v).drop 840).take 8) (by omega)
  rw [hc0] at hn0 hb0
  rw [hc1] at hn1 hb1
  exact ⟨_, _, hlo.trans hw0, hlw.trans hw1, by norm_num at hn0; exact hn0,
    by norm_num at hn1; exact hn1, hb0, hb1⟩

/-- **The grid's cells have zero top limbs.** -/
theorem slh_slSt_top (hv : v.length = 800) (hst : ∀ k, 1 ≤ k → ρ (.st k) = Prover.cellOfBytes ((slIn v).drop (16 * (4 + k))))
    (hlo : ρ .lo = Prover.lowBytesWord (((slIn v).drop 832).take 8))
    (hlw : ρ .lw = Prover.lowBytesWord (((slIn v).drop 840).take 8)) (k : ℕ) :
    ((slSt k).eval ρ).limb 2 = 0 := by
  by_cases h0 : k = 0
  · subst h0
    rfl
  · by_cases h48 : k = 48
    · subst h48
      obtain ⟨g0, g1, e0, e1, -, hg1, -, -⟩ := slh_edges hv hlo hlw
      rw [slh_slSt_last hg1 e0 e1]
      rfl
    · rw [slh_slSt_ne h0 h48, hst k (by omega)]
      rfl

/-- **The grid's bytes** from byte `18` are the key's values from the third, `0x01` and five
zeros. -/
theorem slh_grid_bytes (hv : v.length = 800)
    (hst : ∀ k, 1 ≤ k → ρ (.st k) = Prover.cellOfBytes ((slIn v).drop (16 * (4 + k))))
    (hlo : ρ .lo = Prover.lowBytesWord (((slIn v).drop 832).take 8))
    (hlw : ρ .lw = Prover.lowBytesWord (((slIn v).drop 840).take 8)) :
    (cellsBytes (streamGrid ρ slSt 52)).drop 18 = v.drop 40 ++ 1 :: List.replicate 5 0 := by
  have hI : (slIn v).length = 842 := length_slIn hv
  obtain ⟨g0, g1, e0, e1, hn0', hn1', hb0, hb1⟩ := slh_edges hv hlo hlw
  set I := slIn v with hIdef
  have hlast := slh_slSt_last (ρ := ρ) hn1' e0 e1
  have hlb : leBytes (g1 + 2 ^ 16) 8 = (I.drop 840).take 8 ++ leBytes 1 6 := by
    have := leBytes_add_mul g1 1 2 6 (by norm_num at hn1' ⊢; omega)
    rw [hb1] at this
    simpa using this
  have hlcell : cellBytes ((slSt 48).eval ρ) = I.drop 832 ++ 1 :: List.replicate 5 0 := by
    rw [hlast, cellBytes_cellOf hn0' (by omega), hb0, hlb]
    have h8 : (I.drop 832).take 8 ++ (I.drop 840).take 8 = I.drop 832 := by
      rw [List.take_of_length_le (l := I.drop 840) (by simp [hI]),
        show I.drop 840 = (I.drop 832).drop 8 by rw [List.drop_drop], List.take_append_drop]
    rw [← List.append_assoc, h8]
    rfl
  have hfirst : (List.range 47).map (fun k ↦ (slSt (k + 1)).eval ρ) =
      (List.range 47).map fun k ↦ Prover.cellOfBytes (I.drop (16 * (5 + k))) :=
    List.map_congr_left fun k hk ↦ by
      have hk := List.mem_range.mp hk
      rw [slh_slSt_ne (by omega) (by omega), hst _ (by omega), show 4 + (k + 1) = 5 + k by omega]
  have hG : streamGrid ρ slSt 52 = (slSt 0).eval ρ ::
      ((List.range 47).map (fun k ↦ Prover.cellOfBytes (I.drop (16 * (5 + k)))) ++
        [(slSt 48).eval ρ]) := by
    unfold streamGrid
    rw [show 52 + 1 - gridStart = 47 + 1 + 1 by rfl, List.range_succ, List.map_append,
      List.range_succ_eq_map, List.map_cons, List.map_map, ← hfirst]
    rfl
  have hc0 : cellBytes ((slSt 0).eval ρ) = (I.drop 64).take 16 := by
    have : (slSt 0).eval ρ = 0 := rfl
    rw [this, show cellBytes _ = List.replicate 16 0 from rfl, hIdef, slIn,
      List.drop_append_of_le_length (by simp), List.take_append_of_le_length (by simp)]
    simp
  rw [hG, cellsBytes_cons, cellsBytes_append, slh_cellsBytes_range I 5 47 (by omega)]
  simp only [cellsBytes_cons, cellsBytes_nil, List.append_nil, hlcell, hc0]
  have hJ : (I.drop 64).take 16 ++ (I.drop 80).take (16 * 47) ++ I.drop 832 = I.drop 64 := by
    rw [List.append_assoc, show I.drop 832 = (I.drop 80).drop (16 * 47) by rw [List.drop_drop],
      List.take_append_drop, show I.drop 80 = (I.drop 64).drop 16 by rw [List.drop_drop],
      List.take_append_drop]
  simp only [← List.append_assoc]
  rw [hJ]
  have : (I.drop 64).drop 18 = v.drop 40 := by
    rw [List.drop_drop, hIdef, slIn, show 64 + 18 = 82 from rfl]
    exact List.drop_left' (by simp)
  rw [List.drop_append_of_le_length (by simp [hI]), this]

/-- **The grid's value `i`** is the key's value `i`, for `2 ≤ i < 40`. -/
theorem slh_gridValue (hv : v.length = 800)
    (hst : ∀ k, 1 ≤ k → ρ (.st k) = Prover.cellOfBytes ((slIn v).drop (16 * (4 + k))))
    (hlo : ρ .lo = Prover.lowBytesWord (((slIn v).drop 832).take 8))
    (hlw : ρ .lw = Prover.lowBytesWord (((slIn v).drop 840).take 8)) {i : ℕ} (hi2 : 2 ≤ i)
    (hi : i < 40) : gridValue (fun k ↦ (slSt k).eval ρ) i = (v.drop (20 * i)).take 20 := by
  have hG : ∀ k < 49, (streamGrid ρ slSt 52).getD k 0 = (slSt k).eval ρ := fun k hk ↦ by
    simp [streamGrid, gridStart, List.getD_eq_getElem?_getD, hk]
  have hcnt : placedCells (gridPlace i) = (2 * ((42 + 20 * i) % 16 / 2) + 20 + 15) / 16 := rfl
  have hlen : (streamGrid ρ slSt 52).length = 49 := length_streamGrid (by norm_num)
  have h1 : gridValue (fun k ↦ (slSt k).eval ρ) i =
      gridValue (fun k ↦ (streamGrid ρ slSt 52).getD k 0) i := by
    unfold gridValue
    congr 1
    refine List.map_congr_left fun k hk ↦ ?_
    have := List.mem_range.mp hk
    exact (hG _ (by rw [hcnt] at this; simp only [gridStart]; omega)).symm
  rw [h1, gridValue_bytes _ hi2 (by rw [hcnt, hlen]; simp only [gridStart]; omega)]
  have hb := slh_grid_bytes hv hst hlo hlw
  have e1 : (cellsBytes (streamGrid ρ slSt 52)).drop (42 + 20 * i - 64) =
      (v.drop 40 ++ 1 :: List.replicate 5 0).drop (20 * i - 40) := by
    rw [← hb, List.drop_drop]
    congr 1
    omega
  rw [e1, List.drop_append_of_le_length (by simp [hv]; omega),
    List.take_append_of_le_length (by simp [hv]; omega), List.drop_drop,
    show 40 + (20 * i - 40) = 20 * i by omega]

end Stream

/-! ## The key's rows -/

/-- **The key's rows, honestly**: at the words whose stream is the hinted grid of the key's input
`P ‖ ADRS ‖ v`, whose states are those of the absorbed input and whose leaf slot is the truncated
hash of the input, `stream_hash`'s commands hold. -/
theorem sl_key_holds {rd : Reader} {ρ : LName → E} {v a b ky : List UInt8} (hv : v.length = 800)
    (hst : ∀ k, 1 ≤ k → ρ (.st k) = Prover.cellOfBytes ((slIn v).drop (16 * (4 + k))))
    (hlo : ρ .lo = Prover.lowBytesWord (((slIn v).drop 832).take 8))
    (hlw : ρ .lw = Prover.lowBytesWord (((slIn v).drop 840).take 8))
    (hc0 : (ρ .c0).limb 2 = 0) (htpk : ((slT spPkType).eval ρ).limb 2 = 0) (hkp : (ρ .kp).limb 2 = 0)
    (hkp1 : ((ρ .kp).limb 1).lane >>> 16 = 0) (ha : a.length = 20) (hb : b.length = 20)
    (hab : a ++ b ++ v.drop 40 = v)
    (hv0 : ρ (.vals 0) = (Prover.bytesCells a).getD 0 0) (hv1 : ρ (.vals 1) = (Prover.bytesCells a).getD 1 0)
    (hv2 : ρ (.vals 2) = (Prover.bytesCells b).getD 0 0) (hv3 : ρ (.vals 3) = (Prover.bytesCells b).getD 1 0)
    (hstate : ∀ j, j < 13 * (spBlocks - 1) → ρ (.state j) =
      cellsOfState (absorbChunks (j / 13 + 1) zeroState (cellsBytes (streamCells ρ (lv .c0)
        (slT spPkType) (lv .kp) (fun k => lv (.vals k)) slSt spLast spBlocks))) (inLayout (j / 13 + 1))
        ⟨j % 13, Nat.mod_lt _ (by native_decide)⟩)
    (hleaf : ∀ j, ρ (.leaf j) = (Prover.bytesCells ky).getD j 0)
    (hK : ky = kHash (thPre (ρ .c0) ((slT spPkType).eval ρ) (ρ .kp) ++ v)) :
    Cmd.SatList rd ρ slKey := by
  have hKl : ky.length = 20 := by rw [hK, kHash]; simp [length_digestBytes]
  have hgz := slh_slSt_top hv hst hlo hlw (ρ := ρ)
  have hG := slh_grid_bytes hv hst hlo hlw
  have hs : SlotTail ((lv (.vals 1) : Tm LName).eval ρ) := by
    show SlotTail (ρ (.vals 1))
    rw [hv1]
    exact slotTail_bytesCells a
  have hu : SlotTail ((lv (.vals 3) : Tm LName).eval ρ) := by
    show SlotTail (ρ (.vals 3))
    rw [hv3]
    exact slotTail_bytesCells b
  have h5 : ((((slSt 1).eval ρ)).limb 0).lane &&& 0xFFFF = 0 := by
    rw [slh_slSt_ne (by norm_num) (by norm_num), hst 1 le_rfl]
    show (K.ofLane (littleEndianLane _ 0)).lane &&& 0xFFFF = 0
    rw [lane_ofLane]
    exact slh_leLane_and_zero (by simp [slIn, List.getD_eq_getElem?_getD])
      (by simp [slIn, List.getD_eq_getElem?_getD])
  have hpad := keyInput_pad (ρ := ρ) (c0 := lv .c0) (t := slT spPkType) (kp := lv .kp)
    (vals := fun k => lv (.vals k)) (grid := slSt) (last := 52) (B := 7) (by norm_num) (by norm_num)
    (by norm_num) hkp1 h5 hs hu (vb := v.drop 40) (n := 40) (z := 5) hG (by simp [hv])
    (by norm_num) (by norm_num)
  have hin : thPre ((lv .c0 : Tm LName).eval ρ) ((slT spPkType).eval ρ) ((lv .kp : Tm LName).eval ρ) ++
      slotValue ((lv (.vals 0) : Tm LName).eval ρ) ((lv (.vals 1) : Tm LName).eval ρ) ++
      slotValue ((lv (.vals 2) : Tm LName).eval ρ) ((lv (.vals 3) : Tm LName).eval ρ) ++ v.drop 40 =
      thPre (ρ .c0) ((slT spPkType).eval ρ) (ρ .kp) ++ v := by
    have s0 : slotValue (ρ (.vals 0)) (ρ (.vals 1)) = a := by rw [hv0, hv1]; exact slh_slot ha
    have s1 : slotValue (ρ (.vals 2)) (ρ (.vals 3)) = b := by rw [hv2, hv3]; exact slh_slot hb
    show thPre (ρ .c0) ((slT spPkType).eval ρ) (ρ .kp) ++ slotValue (ρ (.vals 0)) (ρ (.vals 1)) ++
      slotValue (ρ (.vals 2)) (ρ (.vals 3)) ++ v.drop 40 = _
    rw [s0, s1]
    conv_rhs => rw [← hab]
    simp only [List.append_assoc]
  have hkey := keyHash (input := thPre ((lv .c0 : Tm LName).eval ρ) ((slT spPkType).eval ρ)
      ((lv .kp : Tm LName).eval ρ) ++ slotValue ((lv (.vals 0) : Tm LName).eval ρ)
      ((lv (.vals 1) : Tm LName).eval ρ) ++ slotValue ((lv (.vals 2) : Tm LName).eval ρ)
      ((lv (.vals 3) : Tm LName).eval ρ) ++ v.drop 40) hpad (by
    simp only [List.length_append, length_thPre, length_slotValue, List.length_drop, hv, rate])
  have hvz : ∀ j < 4, ((lv (.vals j) : Tm LName).eval ρ).limb 2 = 0 := by
    intro j hj
    show (ρ (.vals j)).limb 2 = 0
    interval_cases j
    · rw [hv0]; exact bytesCells_limb2' _ _
    · rw [hv1]; exact bytesCells_limb2' _ _
    · rw [hv2]; exact bytesCells_limb2' _ _
    · rw [hv3]; exact bytesCells_limb2' _ _
  show Cmd.SatList rd ρ (streamHash (lv .c0) (slT spPkType) (lv .kp) (fun k => lv (.vals k)) slSt
    (fun j => lv (.state j)) [lv (.leaf 0), lv (.leaf 1)] 52 7)
  refine streamHash_complete_honest (by norm_num) (by norm_num) (by norm_num) (by native_decide)
    (streamCells_limb2 hc0 htpk hgz) (valWords_tops hc0 htpk hkp (hgz 1) (hgz 2) (hgz 3) (hgz 4)
      (hvz 0 (by norm_num)) (hvz 1 (by norm_num)) (hvz 2 (by norm_num)) (hvz 3 (by norm_num))) rfl
    hkp1 h5 hs hu (fun j hj => hstate j hj) ?_ ?_
  · have hl : (([lv (.leaf 0), lv (.leaf 1)] : List (Tm LName)).map (Tm.eval ρ)) = Prover.bytesCells ky := by
      simp only [List.map_cons, List.map_nil, Tm.eval]
      rw [hleaf 0, hleaf 1]
      rfl
    rw [hl, placedBytes_bytesCells hKl]
    refine hK.trans ?_
    rw [← hin]
    exact hkey.symm
  · intro x hx
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · show (ρ (.leaf 0)).limb 2 = 0
      rw [hleaf]; exact bytesCells_limb2' _ _
    · show (ρ (.leaf 1)).limb 2 = 0
      rw [hleaf]; exact bytesCells_limb2' _ _

/-! ## The honest words -/

/-- The state cells an honest run of a key's blocks writes, from the stream's cells `P`: state cell
`k` is cell `k mod 13` of the state after `k / 13 + 1` blocks, in the next block's layout. -/
def slKeyStates (P : List E) (k : ℕ) : E :=
  cellsOfState (absorbChunks (k / 13 + 1) zeroState (cellsBytes P)) (inLayout (k / 13 + 1))
    ⟨k % 13, Nat.mod_lt _ (by native_decide)⟩

/-- **The honest words of a call's names but the key's states**: the call's words `args`, the
counter's bytes and the digits in the exponent with their range checks' witnesses and byte table
words, the encoding's cells, the hinted grid, each chain's slots in its digit's arm, the products and
the leaf's slot. -/
noncomputable def slBase (rd : Reader) (D : SlData) (args : List E) : LName → E
  | .c0 => args.getD 0 0
  | .t => args.getD 1 0
  | .kp => args.getD 2 0
  | .m j => args.getD (3 + j) 0
  | .bb => args.getD 5 0
  | .lo => args.getD 6 0
  | .lw => args.getD 7 0
  | .ctr j => Prover.count (D.ctr.getD j 0).toNat
  | .rcc j k => rcWord rd 255 (D.ctr.getD j 0).toNat k
  | .cbyte j => word (D.ctr.getD j 0).toNat 0
  | .enc 0 => slEncW D.d (spLoDigits - 1)
  | .enc (_ + 1) => slEncW D.d (spV - 1)
  | .st k => Prover.cellOfBytes ((slIn D.ends).drop (16 * (4 + k)))
  | .dig i => Prover.count (D.d i)
  | .rc i k => rcWord rd 15 (D.d i) k
  | .start k => (Prover.bytesCells (D.values.getD (k / 2) [])).getD (k % 2) 0
  | .vals j => (Prover.bytesCells (D.endAt (j / 2))).getD (j % 2) 0
  | .cv i v u => if v = D.d i then (Prover.bytesCells (D.chainAt i (u / 2))).getD (u % 2) 0 else 0
  | .prod i => slProdW D.d i
  | .encd i => slEncW D.d i
  | .leaf j => (Prover.bytesCells D.key).getD j 0
  | _ => 0

/-- **The honest words of a call's names**: `slBase`'s, and the key's states, those of the absorbed
stream (`slKeyStates`). -/
noncomputable def slHonest (rd : Reader) (D : SlData) (args : List E) : LName → E
  | .state k => slKeyStates (streamCells (slBase rd D args) (lv .c0) (slT spPkType) (lv .kp)
      (fun k => lv (.vals k)) slSt spLast spBlocks) k
  | x => slBase rd D args x

/-- The stream's cells are those of `slBase`'s words: the states are no cell of the stream. -/
theorem slh_streamCells (rd : Reader) (D : SlData) (args : List E) :
    streamCells (slHonest rd D args) (lv .c0) (slT spPkType) (lv .kp) (fun k => lv (.vals k)) slSt
        spLast spBlocks =
      streamCells (slBase rd D args) (lv .c0) (slT spPkType) (lv .kp) (fun k => lv (.vals k)) slSt
        spLast spBlocks := by
  have hg : ∀ k, (slSt k).eval (slHonest rd D args) = (slSt k).eval (slBase rd D args) := fun k => by
    unfold slSt
    split_ifs <;> rfl
  have hT : (slT spPkType).eval (slHonest rd D args) = (slT spPkType).eval (slBase rd D args) := by
    unfold slT
    split_ifs <;> rfl
  have hv : ∀ j, (lv (.vals j) : Tm LName).eval (slHonest rd D args) =
      (lv (.vals j) : Tm LName).eval (slBase rd D args) := fun _ => rfl
  have h0 : (lv .c0 : Tm LName).eval (slHonest rd D args) = (lv .c0 : Tm LName).eval (slBase rd D args) :=
    rfl
  have hk : (lv .kp : Tm LName).eval (slHonest rd D args) = (lv .kp : Tm LName).eval (slBase rd D args) :=
    rfl
  unfold streamCells streamTail
  simp only [hg, hT, hv, h0, hk]

theorem slh_list_sum_range (f : ℕ → ℕ) : ∀ n, ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, slh_list_sum_range f n,
      Finset.sum_range_succ]
    simp

theorem slh_chunk (D : SlData) (hP : D.P.length = 20) (hsig : 804 ≤ D.sig.length) {i : ℕ}
    (hi : i < 40) : (D.ends.drop (20 * i)).take 20 = D.endAt i := by
  rw [D.ends_eq hsig]
  exact slh_flatMap_chunk (fun j hj => D.endAt_length hP hsig hj) hi

/-! ## An honest call -/

/-- **An honest call's commands hold**: on a memory holding its first `256` words and the byte
table at the call's `byte_bits`, with the call's cells layer `l`'s at `(tree, leaf)` under `P`, the
signed slot canonical and holding the signed value, the layer's signature whole and its digits
summing to the target, the key pair's cell below `2^80` and the edge words the hinted ones
(`Prover.keyStream`), every command of `sp_layer` holds at the honest words. It is the converse of
`sl_sound`. -/
theorem sl_honest {rd : Reader} {D : SlData} {args : List E} (hm : MemOK rd 256)
    (hbb : ByteBits rd (args.getD 5 0)) (hsig : 804 ≤ D.sig.length)
    (hc : SpLayerCells (slHonest rd D args) D.P D.layer D.tree D.leaf)
    (hM : slotValue (args.getD 3 0) (args.getD 4 0) = D.signed) (hMt : SlotTail (args.getD 4 0))
    (hsum : D.digits.sum = Sphincs.targetSum) (hz : ∀ j < 5, (args.getD j 0).limb 2 = 0)
    (hkp1 : ((args.getD 2 0).limb 1).lane >>> 16 = 0)
    (hlo : args.getD 6 0 = (Prover.keyStream D.ends).2.getD 0 0)
    (hlw : args.getD 7 0 = (Prover.keyStream D.ends).2.getD 1 0) :
    Cmd.SatList rd (slHonest rd D args) spLayerRef.body := by
  have hP := hc.len
  set ρ := slHonest rd D args with hρ
  have hc0 : (ρ .c0).limb 2 = 0 := hz 0 (by native_decide)
  have hkp : (ρ .kp).limb 2 = 0 := hz 2 (by native_decide)
  have htT : ∀ ty, ((slT ty).eval ρ).limb 2 = 0 := fun ty => by
    unfold slT
    split_ifs
    · exact hz 1 (by native_decide)
    · show ((args.getD 1 0) + wordN ty).limb 2 = 0
      rw [limb_add, hz 1 (by native_decide), limb2_wordN', add_zero]
  have hlenM : D.signed.length = 20 := by rw [← hM]; exact length_slotValue _ _
  have hctr := SlData.ctr_length hsig
  have hd := SlData.d_lt (D := D)
  have hlenE : D.ends.length = 800 := D.length_ends hP hsig
  -- the stream
  have hst : ∀ k, 1 ≤ k → ρ (.st k) = Prover.cellOfBytes ((slIn D.ends).drop (16 * (4 + k))) :=
    fun _ _ => rfl
  have hlo' : ρ .lo = Prover.lowBytesWord (((slIn D.ends).drop 832).take 8) := by
    show args.getD 6 0 = _
    rw [hlo, slh_keyStream_edges hlenE]
    rfl
  have hlw' : ρ .lw = Prover.lowBytesWord (((slIn D.ends).drop 840).take 8) := by
    show args.getD 7 0 = _
    rw [hlw, slh_keyStream_edges hlenE]
    rfl
  have hgrid : ∀ k, ((slSt k).eval ρ).limb 2 = 0 := slh_slSt_top hlenE hst hlo' hlw'
  have hvz : ∀ j, (ρ (.vals j)).limb 2 = 0 := fun j => bytesCells_limb2' _ _
  have hend : ∀ i < 40, slEnd ρ i = D.endAt i := by
    intro i hi
    unfold slEnd
    by_cases h2 : i / 2 = 0
    · rw [ite_eq_left h2]
      have e0 : ρ (.vals (2 * i)) = (Prover.bytesCells (D.endAt i)).getD 0 0 := by
        show (Prover.bytesCells (D.endAt (2 * i / 2))).getD (2 * i % 2) 0 = _
        rw [show 2 * i / 2 = i by omega, show 2 * i % 2 = 0 by omega]
      have e1 : ρ (.vals (2 * i + 1)) = (Prover.bytesCells (D.endAt i)).getD 1 0 := by
        show (Prover.bytesCells (D.endAt ((2 * i + 1) / 2))).getD ((2 * i + 1) % 2) 0 = _
        rw [show (2 * i + 1) / 2 = i by omega, show (2 * i + 1) % 2 = 1 by omega]
      rw [e0, e1]
      exact slh_slot (D.endAt_length hP hsig hi)
    · rw [ite_eq_right h2]
      rw [slh_gridValue hlenE hst hlo' hlw' (by omega) hi]
      exact slh_chunk D hP hsig hi
  -- the encoding's value
  have hpreE : thPre (ρ .c0) ((slT spEncType).eval ρ) (ρ .kp) =
      D.P ++ HashSig.address D.layer D.tree Sphincs.OverPermutation.AddressType.encoding D.leaf := sl_preE hc
  have hXlen : (D.P ++ HashSig.address D.layer D.tree Sphincs.OverPermutation.AddressType.encoding D.leaf ++ D.signed ++
      D.ctr).length < 136 := by simp [hP, hlenM, hctr, HashSig.address, HashSig.bigEndian]
  set o := kstep (D.P ++ HashSig.address D.layer D.tree Sphincs.OverPermutation.AddressType.encoding D.leaf)
    (D.signed ++ D.ctr) with ho
  have hdig : ∀ i < spV, D.d i = nibble o i := by
    intro i hi
    have hn := sp_digits_nibbles (P := D.P) D.layer D.tree D.leaf (M := D.signed) (counter := D.ctr) hXlen
    have hoe : o = outputValue (keccakF1600 (xorRate zeroState (padBlock (D.P ++
        HashSig.address D.layer D.tree Sphincs.OverPermutation.AddressType.encoding D.leaf ++ D.signed ++ D.ctr)))) := by
      simp only [ho, kstep, List.append_assoc]
    rw [SlData.d, SlData.digits, hn, ← hoe, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (show i < Sphincs.chainCount from hi)]
    rfl
  have hol : o.length = 20 := sp_length_outputValue _
  have henc : slotValue (ρ (.encd 31)) (ρ (.encd 39)) = o :=
    sl_enc_value (ρ := ρ) (d := D.d) (fun _ => rfl) hol hdig
  -- the chains
  have hchain : ∀ i < spV, Cmd.SatList rd ρ (slChain i (D.d i)) := by
    intro i hi
    refine sl_chain D hi hP hsig (hd i) (fun j hj => sl_preC hc (lt_of_lt_of_le hi (by native_decide)) (lt_of_lt_of_le hj (by native_decide)))
      (fun u => ?_) (hend i hi) (fun h2 u hu => ?_) hc0 (htT 0) hkp hkp1 hvz hgrid
    · unfold slSlot
      split_ifs with hu
      · show (Prover.bytesCells (D.values.getD ((2 * i + u) / 2) [])).getD ((2 * i + u) % 2) 0 = _
        rw [show (2 * i + u) / 2 = i by omega, show (2 * i + u) % 2 = u by omega,
          show u / 2 = 0 by omega, show u % 2 = u by omega, D.chainAt_zero hP hsig hi]
      · show (if D.d i = D.d i then _ else _) = _
        rw [ite_eq_left rfl]
    · show (Prover.bytesCells (D.endAt ((2 * i + u) / 2))).getD ((2 * i + u) % 2) 0 = _
      rw [show (2 * i + u) / 2 = i by omega, show (2 * i + u) % 2 = u by omega]
  -- the key
  have hkey : Cmd.SatList rd ρ slKey := by
    have hc' : ∀ i < 40, (D.ends.drop (20 * i)).take 20 = D.endAt i := fun i hi => slh_chunk D hP hsig hi
    have htake : D.ends.take 40 = D.endAt 0 ++ D.endAt 1 := by
      have := take_eq_flatMap_values D.ends 2
      rw [show List.range 2 = [0, 1] from rfl] at this
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at this
      rw [show (40 : ℕ) = 20 * 2 from rfl, this, hc' 0 (by norm_num), hc' 1 (by norm_num)]
    have hpk : thPre (ρ .c0) ((slT spPkType).eval ρ) (ρ .kp) =
        D.P ++ HashSig.address D.layer D.tree Sphincs.OverPermutation.AddressType.wotsPublicKey D.leaf := sl_prePk hc
    refine sl_key_holds (v := D.ends) (a := D.endAt 0) (b := D.endAt 1) (ky := D.key) hlenE hst hlo' hlw' hc0
      (htT _) hkp hkp1 (D.endAt_length hP hsig (by norm_num)) (D.endAt_length hP hsig (by norm_num))
      (by rw [← htake, List.take_append_drop]) rfl rfl rfl rfl (fun j _ => ?_) (fun _ => rfl) ?_
    · show slKeyStates (streamCells (slBase rd D args) (lv .c0) (slT spPkType) (lv .kp)
        (fun k => lv (.vals k)) slSt spLast spBlocks) j = _
      rw [← slh_streamCells]
      rfl
    · rw [hpk, SlData.key]
  -- the body
  have hdigW : ∀ i < spV, ρ (.dig i) = Prover.count (D.d i) := fun _ _ => rfl
  have hprod : ∀ j, ρ (.prod j) = slProdW D.d j := fun _ => rfl
  have hencd : ∀ j, ρ (.encd j) = slEncW D.d j := fun _ => rfl
  have e40 : D.digits = (List.range 40).map D.d := by
    rw [SlData.digits_eq]
    refine List.map_congr_left fun i hi => ?_
    rw [SlData.d, SlData.digits_eq, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (List.mem_range.mp hi)]
    rfl
  have hs375 : ∑ j ∈ Finset.range spV, D.d j = 375 := by
    rw [← slh_list_sum_range, ← e40, hsum]
    rfl
  simp only [spLayerRef, Cmd.satList_append, Cmd.satList_cons, Cmd.satList_nil, and_true]
  refine ⟨⟨⟨⟨⟨sl_bytes hm hbb (c := fun j => (D.ctr.getD j 0).toNat) (fun j _ => (D.ctr.getD j 0).toNat_lt)
    (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => rfl), ?_⟩,
    sl_ranges hm (fun i _ => hd i) hdigW (fun _ _ _ _ => rfl) (sl_prod hdigW hprod)⟩,
    sl_target hprod hs375⟩, sl_digits D (fun i _ => hd i) hdigW hchain hencd rfl rfl⟩, hkey⟩
  refine sl_enc (cb := D.ctr) hctr (fun _ _ => rfl) hMt ?_ hkp1 hc0 (htT _) hkp (hz 3 (by native_decide))
    (hz 4 (by native_decide)) (slEncW_limb2 _ _) (slEncW_limb2 _ _)
  rw [hpreE, show slotValue (ρ (.m 0)) (ρ (.m 1)) = D.signed from hM]
  exact henc

end
end LeanVM.Guest.B1.Sig
