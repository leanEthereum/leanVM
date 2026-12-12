/-
  LeanVM.Guest.B1.Sig.SpLayerHonest

  `sp_layer`'s commands hold at the honest words of a call.
-/

module

public import LeanVM.Guest.B1.Sig.SpLayerRef
public import LeanVM.Guest.B1.Sig.InterfaceP
public import LeanVM.Guest.B1.Sig.RowHonest
public import LeanVM.Guest.B1.Sig.ThRow
public import LeanVM.Guest.B1.Sig.WotsChain
public import LeanVM.Guest.B1.Sig.SpRows
public import LeanVM.Guest.B1.Sig.SpLayerMeaning
public import LeanVM.Guest.B1.Sig.KeyGrid
public import LeanVM.Guest.B1.Sig.KeyHonest
import LeanVM.Guest.B1.Sig.SphincsVerify
import LeanVM.Protocol.KeccakHash
import LeanVM.Guest.B1.Sig.SpValues
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Value.Tower
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases

/-!
# `sp_layer`, honestly

The words an honest call gives `sp_layer`'s names (`spLayerRef`), command by command, on a memory
holding its first `256` words and the byte table at the call's `byte_bits`:

* the counter's bytes `c j`, hinted in the exponent, their range checks' witnesses from memory
  (`rcWord`, `range_rc`) and their byte table reads (`sl_bytes`);
* the digits `d i`, below `16`, their range checks (`sl_ranges`);
* the grid's edge lane in `K` (`sl_lane`);
* in digit `i`'s arm, the product `g^(d 0 + … + d i)` (`slProdW`) and the encoding's cell
  `slEncW d i`, as the arm folds them (`sl_prod`, `sl_encd`), and after the dispatches the encoding's
  cells and the target sum (`sl_digits_tail`);
* the encoding's row, its counter slot the counter's bytes and the padding (`sl_enc`).

A layer that verifies has digits summing to the target (`digits_sum_of_verifyLayer`).

An honest call's data (`SlData`) is what `Prover.sphincsLayer` reads: the parameter `P`, the
index, the layer, the layer's part of the signature and the value it signs. Chain `i`'s rows hold
in its digit's arm when its slots hold its values step by step (`SlData.chainAt`, `sl_chain`); the
digits' dispatches hold at the digits (`sl_digits`); the encoding's cells spell the value whose
nibbles the digits are (`sl_enc_value`); the key's rows hold at the honest states (`sl_key_holds`).

**An honest call** (`sl_honest`): at the honest words (`slHonest`, the grid `honestGrid` of the
chains' ends, the key's states `keyStates`, the leaf `SlData.key`), every command of `sp_layer`
holds, given the call's cells layer `l`'s at `(tree, leaf)` (`SpLayerCells`), the signed slot, the
signature's length and its digits summing to the target.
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

theorem gpow_eq (a : ℕ) : gpow a = ofK (addressOfIndex a) := Value.gen_pow_eq_ofK a

/-- **A range check of `g^a` below `g^n`**, `a ≤ n < 256`, on a memory holding its first `256`
words, its witnesses `rcWord`. -/
theorem range_rc {X : Type} {rd : Reader} {ρ : X → E} (hm : MemOK rd 256) {a n : ℕ} (ha : a ≤ n)
    (hn : n < 256) {x y t1 t2 : X} {k : Tm X} (hx : ρ x = gpow a) (hy : ρ y = rcWord rd n a 0)
    (h1 : ρ t1 = rcWord rd n a 1) (h2 : ρ t2 = rcWord rd n a 2) (hk : k.eval ρ = gpow n) :
    Cmd.Sat rd ρ (.range (.v x) (.v y) (.v t1) (.v t2) k) := by
  simp only [rcWord] at hy h1 h2
  exact range_honest ha (hm a (by omega)) (hm _ (by omega)) (by rw [Tm.eval, hx, gpow_eq])
    (by rw [Tm.eval, hy, gpow_eq]) h1 h2 (by rw [hk, gpow_eq])

/-! ## The bounds -/

theorem bound256W_gpow : bound256W = gpow 255 := bound256W_eq.trans (gpow_eq 255).symm

theorem bound16W_eq : bound16W = gpow 15 := (gen_pow_word (by decide)).symm

theorem spTargetW_eq : spTargetW = gpow 340 := by
  rw [gpow_eq]; decide +kernel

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
  refine ⟨range_rc hm (by have := hc j hj; omega) (by decide) (hctr j hj) (hrc j hj 0 (by decide))
    (hrc j hj 1 (by decide)) (hrc j hj 2 (by decide)) bound256W_gpow, ?_, trivial⟩
  show LoadHolds rd (ρ .bb * ρ (.ctr j)) 0 (ρ (.cbyte j))
  rw [hctr j hj, hb j hj, gpow_eq]
  exact loadHolds_mul_gen (hbb _ (hc j hj))

/-- **The digits' range checks**: each digit `d i < 16` hinted as `g^(d i)`, its witnesses from
memory. -/
theorem sl_ranges (hm : MemOK rd 256) {d : ℕ → ℕ} (hd : ∀ i < spV, d i < 16)
    (hdig : ∀ i < spV, ρ (.dig i) = gpow (d i)) (hrc : ∀ i < spV, ∀ k < 3, ρ (.rc i k) = rcWord rd 15 (d i) k) :
    Cmd.SatList rd ρ slRanges := by
  rw [slRanges, Cmd.satList_unroll]
  intro i _ hi
  exact ⟨range_rc hm (by have := hd i hi; omega) (by decide) (hdig i hi) (hrc i hi 0 (by decide))
    (hrc i hi 1 (by decide)) (hrc i hi 2 (by decide)) bound16W_eq, trivial⟩

/-- **The grid's edge lane is in `K`.** -/
theorem sl_lane {a : K} (h : ρ .lane = ofK a) : Cmd.Sat rd ρ (.inK (lv .lane) (lv .lane)) := by
  show IsInK (ρ .lane) ∧ IsInK (ρ .lane)
  rw [h]
  exact ⟨Value.ofK_isInK a, Value.ofK_isInK a⟩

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

theorem word_ofK (n : ℕ) : word n 0 = ofK (K.ofBits n) := by
  rw [ofK_eq_ofLimbs]
  rfl

variable {d} {ρ : LName → E}

/-- **The product's fold**: at the honest products, digit `i`'s arm at `d i < 16` writes
`slProdW d i`. -/
theorem sl_prod (hp : ∀ j, ρ (.prod j) = slProdW d j) {i : ℕ} (hd : d i < 16) :
    ρ (.prod i) = (slProdTerm i (d i)).eval ρ := by
  rw [hp]
  cases i with
  | zero =>
    simp [slProdW, slProdTerm, Tm.eval, gk, gen_pow_word (show d 0 < 64 by omega)]
  | succ i =>
    simp only [slProdTerm, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, slProdW,
      Finset.sum_range_succ _ (i + 1)]
    split_ifs with h0
    · simp [Tm.eval, hp, slProdW, h0]
    · simp only [Tm.eval, hp, slProdW]
      rw [← gen_pow_word (show d (i + 1) < 64 by omega), pow_add]

/-- **The encoding's fold**: at the honest cells, digit `i`'s arm writes `slEncW d i`. -/
theorem sl_encd (he : ∀ j, ρ (.encd j) = slEncW d j) (i : ℕ) :
    ρ (.encd i) = (slEncTerm i (d i)).eval ρ := by
  rw [he]
  cases i with
  | zero => simp [slEncW, slEncTerm, slEncFirst, Tm.eval]
  | succ i =>
    simp only [slEncW, slEncTerm, Nat.add_sub_cancel]
    split_ifs <;> simp [Tm.eval, he]

/-- **After the dispatches**: the encoding's cells are the cells' last sums, and the digits summing
to the target sum make the product its word. -/
theorem sl_digits_tail {rd : Reader} (hp : ∀ j, ρ (.prod j) = slProdW d j)
    (he0 : ρ (.enc 0) = ρ (.encd (spLoDigits - 1))) (he1 : ρ (.enc 1) = ρ (.encd (spV - 1)))
    (hsum : ∑ j ∈ Finset.range spV, d j = 340) :
    Cmd.SatList rd ρ [.eq (lv (.enc 0)) (lv (.encd (spLoDigits - 1))), .eq (lv (.enc 1)) (lv (.encd (spV - 1))),
      .eq (lv (.prod (spV - 1))) (.const spTargetW)] := by
  refine ⟨he0, he1, ?_, trivial⟩
  show ρ (.prod (spV - 1)) = spTargetW
  rw [hp, slProdW, show spV - 1 + 1 = spV from rfl, hsum, spTargetW_eq]
  rfl

end Fold

/-! ## The encoding's row -/

/-- **The encoding's row** holds when the counter's bytes `cb` are read in the byte table, the
signed slot is canonical and the encoding's cells hold the first `18` bytes of Keccak-256 of the
row's prefix, the signed value and `cb`. -/
theorem sl_enc {rd : Reader} {ρ : LName → E} {cb : List UInt8} (hcb : cb.length = 4)
    (hb : ∀ j < 4, ρ (.cbyte j) = word (cb.getD j 0).toNat 0) (hm : SlotTail (ρ (.m 1)))
    (he : placedBytes 0 (ρ (.enc 0)) (ρ (.enc 1)) =
      kHash (thPre (ρ .c0) ((slT spEncType).eval ρ) (word 0 0) ++ slotValue (ρ (.m 0)) (ρ (.m 1)) ++ cb))
    (hc0 : (ρ .c0).limb 2 = 0) (htT : ((slT spEncType).eval ρ).limb 2 = 0) (hm0 : (ρ (.m 0)).limb 2 = 0)
    (hm1 : (ρ (.m 1)).limb 2 = 0) (he0 : (ρ (.enc 0)).limb 2 = 0) (he1 : (ρ (.enc 1)).limb 2 = 0) :
    Cmd.Sat rd ρ slEncCmd := by
  have hy0 : ((Tm.add slCounter (kn (2 ^ 32))).eval ρ).limb 2 = 0 := by
    simp only [Tm.eval, slCounter, lv, gk, hb 0 (by decide), hb 1 (by decide), hb 2 (by decide),
      hb 3 (by decide), word_ofK, ← ofK_mul, ← ofK_add]
    rfl
  have hy : slotValue ((Tm.add slCounter (kn (2 ^ 32))).eval ρ) ((kn 0 : Tm LName).eval ρ) =
      cb ++ 1 :: List.replicate 13 0 := by
    simp only [Tm.eval, slCounter, lv, gk, hb 0 (by decide), hb 1 (by decide), hb 2 (by decide),
      hb 3 (by decide)]
    exact counter_slot cb hcb
  refine th_enc_sat_of (c := 0) hcb hy hm slotTail_zero ?_
    (thWords_tops hc0 htT rfl rfl rfl rfl rfl hm0 hm1 hy0 rfl) he0 he1
  rw [kstep_eq_kHash (by simp [hcb]), ← List.append_assoc]
  exact he

/-! ## A verified layer's digits -/

/-- **A layer that verifies has digits summing to the target**: its counter encodes what it signs. -/
theorem digits_sum_of_verifyLayer {P M sig : List UInt8} {index layer : ℕ}
    (h : (Id.run (Sphincs.verifyLayer (m := Id) keccakF1600 P index layer M sig)).isSome) :
    (Id.run (Sphincs.digits (m := Id) keccakF1600 P layer (Sphincs.position index layer).1
      (Sphincs.position index layer).2 M (sig.take 4))).sum = Sphincs.targetSum := by
  by_contra hne
  simp only [Sphincs.verifyLayer, Sphincs.wotsPublicKeyFromSignature, List.take_take,
    show min 4 (4 + Sphincs.chainCount * Sphincs.valueBytes) = 4 from rfl] at h
  simp [hne] at h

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
def wots : List UInt8 := D.sig.take (4 + Sphincs.chainCount * Sphincs.valueBytes)

/-- The counter's bytes. -/
def ctr : List UInt8 := D.wots.take 4

/-- The digits of what the key signs under the counter. -/
def digits : List ℕ :=
  Id.run (Sphincs.digits (m := Id) keccakF1600 D.P D.layer D.tree D.leaf D.signed D.ctr)

/-- Digit `i`. -/
def d (i : ℕ) : ℕ := D.digits.getD i 0

/-- The chains' values. -/
def values : List (List UInt8) := Sphincs.chunks (D.wots.drop 4) Sphincs.valueBytes

/-- Chain `i`'s value after `k` steps from its digit. -/
def chainAt (i k : ℕ) : List UInt8 :=
  Id.run (Sphincs.chain (m := Id) keccakF1600 D.P D.layer D.tree D.leaf i (D.values.getD i [])
    (D.d i) (D.d i + k))

end SlData

/-- A value's slot cells: a canonical slot holding it. -/
theorem bytesCells_slot {v : List UInt8} (hv : v.length = 18) :
    slotValue ((Prover.bytesCells v).getD 0 0) ((Prover.bytesCells v).getD 1 0) = v ∧
      SlotTail ((Prover.bytesCells v).getD 1 0) := by
  have e : Prover.bytesCells v = Prover.cellsOfBytes (v ++ List.replicate 14 0) := by
    rw [Prover.bytesCells, List.take_of_length_le (by omega), hv]
  rw [e]
  exact cellsOfBytes_slot hv

/-- **Chain `i`'s rows, honestly**: at its digit `d i`, each slot holding the chain's value so far,
the grid's value `i` its end, every step's prefix `P` and the chain step's address. -/
theorem sl_chain {rd : Reader} {ρ : LName → E} (D : SlData) {i : ℕ} (hP : D.P.length = 18)
    (hv : (D.values.getD i []).length = 18)
    (hpre : ∀ j < spSteps, chainPre (ρ .c0) ((slT 0).eval ρ) i j =
      D.P ++ HashSig.address D.layer D.tree Sphincs.AddressType.chain D.leaf i j)
    (hcv : ∀ u, (slSlot i (D.d i) u).eval ρ = (Prover.bytesCells (D.chainAt i (u / 2))).getD (u % 2) 0)
    (hend : D.d i < spSteps → gridAt slSt ρ i = D.chainAt i (spSteps - D.d i))
    (hc0 : (ρ .c0).limb 2 = 0) (htc : ((slT 0).eval ρ).limb 2 = 0) (hst : ∀ k, ((slSt k).eval ρ).limb 2 = 0) :
    Cmd.SatList rd ρ (wotsChain (lv .c0) (slT 0) (slSlot i (D.d i)) slSt i (D.d i) spSteps) := by
  have hw : ∀ k, D.chainAt i k = kWalk (fun j => D.P ++ HashSig.address D.layer D.tree
      Sphincs.AddressType.chain D.leaf i j) (D.d i) k (D.values.getD i []) := fun k =>
    sp_chain_kWalk hP _ _ _ _ k _ _ hv
  have hlen : ∀ k, (D.chainAt i k).length = 18 := by
    intro k
    cases k with
    | zero => rw [hw, kWalk]; exact hv
    | succ k => rw [hw, kWalk_succ]; exact sp_length_outputValue _
  have hslot : ∀ k, slotAt (slSlot i (D.d i)) ρ (2 * k) = D.chainAt i k ∧
      SlotTail ((slSlot i (D.d i) (2 * k + 1)).eval ρ) := by
    intro k
    simp only [slotAt, hcv, show 2 * k / 2 = k by omega, show (2 * k + 1) / 2 = k by omega,
      show 2 * k % 2 = 0 by omega, show (2 * k + 1) % 2 = 1 by omega]
    exact bytesCells_slot (hlen k)
  refine wotsChain_honest hc0 htc (fun u => by rw [hcv]; exact bytesCells_limb2 _ _) hst
    (fun k _ => (hslot k).2) fun k hk => ?_
  have hs := kWalk_succ (fun j => D.P ++ HashSig.address D.layer D.tree Sphincs.AddressType.chain D.leaf i j)
    (D.d i) k (D.values.getD i [])
  rw [(hslot k).1, show (lv LName.c0 : Tm LName).eval ρ = ρ .c0 from rfl, hpre _ hk, hw, ← hs, ← hw]
  split_ifs with hl
  · rw [hend (by omega), show spSteps - D.d i = k + 1 by omega]
  · rw [show 2 * k + 2 = 2 * (k + 1) by omega, (hslot (k + 1)).1]

/-! ## The digits' dispatches -/

/-- **The digits' dispatches and what follows them**: each digit's arm at the digit `d i < 16`,
its chain's rows holding (`sl_chain`'s hypotheses, for every chain), the products and the encoding's
cells at their honest words, the digits summing to the target. -/
theorem sl_digits {rd : Reader} {ρ : LName → E} (D : SlData) (hd : ∀ i < spV, D.d i < 16)
    (hdig : ∀ i < spV, ρ (.dig i) = Prover.count (D.d i))
    (hchain : ∀ i < spV, Cmd.SatList rd ρ
      (wotsChain (lv .c0) (slT 0) (slSlot i (D.d i)) slSt i (D.d i) spSteps))
    (hp : ∀ j, ρ (.prod j) = slProdW D.d j) (he : ∀ j, ρ (.encd j) = slEncW D.d j)
    (he0 : ρ (.enc 0) = slEncW D.d (spLoDigits - 1)) (he1 : ρ (.enc 1) = slEncW D.d (spV - 1))
    (hsum : ∑ j ∈ Finset.range spV, D.d j = 340) :
    Cmd.SatList rd ρ slDigits := by
  rw [slDigits, Cmd.satList_append, Cmd.satList_unroll]
  refine ⟨fun i _ hi => ⟨?_, trivial⟩, sl_digits_tail hp (by rw [he0, he]) (by rw [he1, he]) hsum⟩
  refine (Cmd.satArms_iff 0 _).mpr ⟨D.d i, by simpa using hd i hi, ?_, ?_⟩
  · show ρ (.dig i) = _
    rw [hdig i hi, Nat.zero_add]
    exact gpow_eq _
  · simp only [List.getElem_map, List.getElem_range, slDigit, Cmd.satList_append, Cmd.satList_cons,
      Cmd.satList_nil, and_true]
    exact ⟨hchain i hi, sl_encd he i, sl_prod hp (hd i hi)⟩

/-! ## The encoding's value -/

/-- **The encoding's cells spell the value whose nibbles the digits are.** -/
theorem sl_enc_value {ρ : LName → E} {d : ℕ → ℕ} (he : ∀ j, ρ (.encd j) = slEncW d j) {o : List UInt8}
    (ho : o.length = 18) (hdig : ∀ i < spV, d i = nibble o i) :
    slotValue (ρ (.encd 31)) (ρ (.encd 35)) = o := by
  have hd : ∀ i < spV, d i < 16 := fun i hi => by
    rw [hdig i hi, nibble]; split <;> [have := (o.getD (i / 2) 0).toNat_lt; skip] <;> omega
  rw [sl_enc_bytes hd fun i _ => sl_encd he i]
  refine List.ext_getElem (by simp [ho]) fun j h1 h2 => ?_
  simp only [List.length_map, List.length_range] at h1
  simp only [List.getElem_map, List.getElem_range]
  rw [hdig _ (by show 2 * j < 36; omega), hdig _ (by show 2 * j + 1 < 36; omega), nibble, nibble,
    ite_eq_left (by omega), ite_eq_right (by omega), show 2 * j / 2 = j by omega, show (2 * j + 1) / 2 = j by omega,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
  apply UInt8.toNat_inj.mp
  have := (o[j]).toNat_lt
  rw [UInt8.toNat_ofNat']
  omega

/-! ## The key's rows -/

/-- **The key's rows, honestly**: with the grid's lane in `K`, the state cells the honest states of
the key's input `[c0, tpk] ‖ grid ‖ padding` and the leaf's slot the truncated hash of the key row's
prefix and the grid's 36 values, `key_blocks`' rows and the last hold. -/
theorem sl_key_holds {rd : Reader} {ρ : LName → E} (hlane : IsInK (ρ .lane))
    (hst : ∀ k < 13 * (spBlocks - 1), ρ (.state k) =
      keyStates (ρ .c0 :: (slT spPkType).eval ρ :: otsKeyCells fun k => (slSt k).eval ρ) k)
    (hleaf : placedBytes 0 (ρ (.leaf 0)) (ρ (.leaf 1)) =
      kHash (thPre (ρ .c0) ((slT spPkType).eval ρ) (word 0 0) ++
        (List.range spV).flatMap (gridValue fun k => (slSt k).eval ρ)))
    (hc0 : (ρ .c0).limb 2 = 0) (htT : ((slT spPkType).eval ρ).limb 2 = 0) (hst' : ∀ k, ((slSt k).eval ρ).limb 2 = 0)
    (hl0 : (ρ (.leaf 0)).limb 2 = 0) (hl1 : (ρ (.leaf 1)).limb 2 = 0) :
    Cmd.SatList rd ρ slKey := by
  have h41 : spStreamCells = 41 := rfl
  have e : keyBlocks (lv .c0) (slT spPkType) slSt slS (spBlocks - 1) =
      keyBlocks (lv .c0) (slT spPkType) slKeyGrid slS (spBlocks - 1) :=
    keyBlocks_congr fun k hk => by rw [slKeyGrid, ite_eq_left (by simp only [spBlocks] at hk; omega)]
  set st : ℕ → E := fun k => (slSt k).eval ρ with hstd
  have hG : ∀ k < 17 * (spBlocks - 1) / 2 + 7, (otsKeyCells st).getD k 0 = (slKeyGrid k).eval ρ := by
    intro k hk
    unfold slKeyGrid otsKeyCells
    by_cases hk41 : k < spStreamCells
    · rw [ite_eq_left hk41, List.getD_append _ _ _ _ (by simp; omega), getD_map_range st (by omega)]
    · rw [ite_eq_right hk41, List.getD_append_right _ _ _ _ (by simp; omega)]
      simp only [List.length_map, List.length_range, h41]
      rfl
  have hLin : KeyIns ((lv .c0).eval ρ :: (slT spPkType).eval ρ :: otsKeyCells st)
      (fun c => (slS (13 * (spBlocks - 1 - 1) + c)).eval ρ) (spBlocks - 1) (slKeyLastIns.map (Tm.eval ρ)) := by
    refine ⟨fun c hc => ?_, fun c hc => ?_, fun j => ?_⟩
    · rcases c with ⟨c, hc13⟩
      simp only at hc
      interval_cases c <;> first | rfl | exact add_comm _ _ | exact (zero_add _).symm
    · rcases c with ⟨c, hc13⟩
      simp only at hc
      interval_cases c <;> rfl
    · fin_cases j <;> rfl
  have hpre : thPre ((lv .c0).eval ρ) ((slT spPkType).eval ρ) (st 0) =
      thPre (ρ .c0) ((slT spPkType).eval ρ) (word 0 0) := by
    unfold thPre
    rw [slSt_zero_limb hlane]
    rfl
  have hB : (thPre ((lv .c0).eval ρ) ((slT spPkType).eval ρ) (st 0) ++
      (List.range 36).flatMap (gridValue st)).length / rate + 1 = 6 := by
    rw [List.length_append, length_thPre, length_flatMap_range (length_gridValue st)]
    rfl
  have hlast : placedBytes 0 (ρ (.leaf 0)) (ρ (.leaf 1)) =
      outputValue (absorbChunks (spBlocks - 1 + 1) zeroState
        (cellsBytes ((lv .c0).eval ρ :: (slT spPkType).eval ρ :: otsKeyCells st))) := by
    rw [show spBlocks - 1 + 1 = 6 from rfl, keyHash (otsKey_input _ _ st) hB, hpre, hleaf]
  obtain ⟨hblocks, hL⟩ := keyRows_holds (rd := rd) (ρ := ρ) (c0 := lv .c0) (t := slT spPkType) (grid := slKeyGrid)
    (state := slS) (G := otsKeyCells st) (n := spBlocks - 1) (by decide) hG hc0 htT
    (cellsPad_limb2 hst' otsPad_limb2 41) (fun k hk => hst k hk)
    (fl := .mk { odd := true, outTwo := true, place := some 0 }) (insL := slKeyLastIns.map (Tm.eval ρ))
    (o0 := ρ (.leaf 0)) (o1 := ρ (.leaf 1)) rfl rfl rfl hLin hl0 hl1 hlast
  rw [slKey_eq, e, Cmd.satList_append]
  exact ⟨hblocks, keccak_sat (by rfl) (by rfl) hL, trivial⟩

/-! ## The honest words -/

namespace SlData

variable (D : SlData)

/-- The chains' ends, as `Prover.sphincsLayer` computes them. -/
def ends : List UInt8 :=
  (D.values.zipIdx.map fun (v, i) => Id.run (Sphincs.chain (m := Id) keccakF1600 D.P D.layer D.tree D.leaf i v
    (D.digits.getD i 0) (Sphincs.chainLength - 1))).flatten

/-- The grid's edge lane (`sp_stream_lane`). -/
def lane : E := (Prover.keyGrid D.ends).2.getD 0 0

/-- The key the layer reaches: the truncated hash of `P`, the key's address and the ends. -/
def key : List UInt8 :=
  kHash (D.P ++ HashSig.address D.layer D.tree Sphincs.AddressType.wotsPublicKey D.leaf ++ D.ends)

end SlData

/-- The T cell `ep1 + y (key + t)` at the call's words. -/
def slTW (args : List E) (t : ℕ) : E := args.getD 1 0 + yW * (if t = 0 then args.getD 2 0 else args.getD 2 0 + word t 0)

/-- **The honest words of a call's names**: the call's words `args`, the counter's bytes and the
digits in the exponent with their range checks' witnesses and byte table words, the grid and its
lane (`honestGrid`), each chain's slots in its digit's arm, the product and the encoding's cells, the
key's states (`keyStates`) and the leaf's slot. -/
noncomputable def slHonest (rd : Reader) (D : SlData) (args : List E) : LName → E
  | .c0 => args.getD 0 0
  | .ep1 => args.getD 1 0
  | .key => args.getD 2 0
  | .m j => args.getD (3 + j) 0
  | .bb => args.getD 5 0
  | .ctr j => Prover.count (D.ctr.getD j 0).toNat
  | .rcc j k => rcWord rd 255 (D.ctr.getD j 0).toNat k
  | .cbyte j => word (D.ctr.getD j 0).toNat 0
  | .enc j => if j = 0 then slEncW D.d 31 else slEncW D.d 35
  | .st k => honestGrid D.ends k
  | .lane => D.lane
  | .dig i => Prover.count (D.d i)
  | .rc i k => rcWord rd 15 (D.d i) k
  | .start k => (Prover.bytesCells (D.chainAt (k / 2) 0)).getD (k % 2) 0
  | .cv i v u => if v = D.d i then (Prover.bytesCells (D.chainAt i (u / 2))).getD (u % 2) 0 else 0
  | .prod i => slProdW D.d i
  | .encd i => slEncW D.d i
  | .state k => keyStates (args.getD 0 0 :: slTW args spPkType :: otsKeyCells (honestGrid D.ends)) k
  | .leaf j => (Prover.bytesCells D.key).getD j 0
  | _ => 0

/-! ## An honest call's data, facts -/

namespace SlData

variable {D : SlData}

theorem wots_length (hsig : 652 ≤ D.sig.length) : D.wots.length = 652 := by
  simp [wots, Sphincs.chainCount, Sphincs.valueBytes]; omega

theorem ctr_length (hsig : 652 ≤ D.sig.length) : D.ctr.length = 4 := by
  simp [ctr, wots_length hsig]

theorem values_eq (hsig : 652 ≤ D.sig.length) :
    D.values = (List.range 36).map fun i => ((D.wots.drop 4).drop (18 * i)).take 18 := by
  simp only [values, Sphincs.chunks, Sphincs.valueBytes, List.length_drop, wots_length hsig]

theorem value_length (hsig : 652 ≤ D.sig.length) {i : ℕ} (hi : i < 36) : (D.values.getD i []).length = 18 := by
  rw [values_eq hsig, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  simp [wots_length hsig]; omega

theorem digits_eq : D.digits = (List.range 36).map fun i =>
    Sphincs.toNat (Id.run (Sphincs.keccak (m := Id) keccakF1600 (D.P ++
      HashSig.address D.layer D.tree Sphincs.AddressType.encoding D.leaf ++ D.signed ++ D.ctr))) /
      2 ^ (256 - 4 * (i + 1)) % 16 := rfl

theorem d_lt (i : ℕ) : D.d i < 16 := by
  rw [d, digits_eq, List.getD_eq_getElem?_getD]
  by_cases hi : i < 36
  · rw [List.getElem?_map, List.getElem?_range hi]; exact Nat.mod_lt _ (by decide)
  · rw [List.getElem?_eq_none (by simp; omega)]; decide

theorem chainAt_length (hP : D.P.length = 18) (hsig : 652 ≤ D.sig.length) {i : ℕ} (hi : i < 36) (k : ℕ) :
    (D.chainAt i k).length = 18 := by
  rw [chainAt, show D.d i + k = D.d i + k from rfl, sp_chain_kWalk hP _ _ _ _ k _ _ (value_length hsig hi)]
  cases k with
  | zero => exact value_length hsig hi
  | succ k => rw [kWalk_succ]; exact sp_length_outputValue _

theorem ends_eq (hsig : 652 ≤ D.sig.length) :
    D.ends = (List.range 36).flatMap fun i => D.chainAt i (15 - D.d i) := by
  have hv : D.values = (List.range 36).map fun i => D.values.getD i [] := by
    conv_lhs => rw [values_eq hsig]
    rw [values_eq hsig]
    refine List.map_congr_left fun i hi => ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (List.mem_range.mp hi)]
    rfl
  rw [ends, hv, zipIdx_map_range, List.map_map, List.flatMap_def]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  have h16 := d_lt (D := D) i
  simp only [Function.comp, chainAt, d]
  simp only [d] at h16
  rw [show Sphincs.chainLength - 1 = D.digits.getD i 0 + (15 - D.digits.getD i 0) by
    simp only [Sphincs.chainLength]; omega]

end SlData

/-! ## An honest call -/

theorem list_sum_range (f : ℕ → ℕ) : ∀ n, ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i
  | 0 => rfl
  | n + 1 => by rw [List.range_succ, List.map_append, List.sum_append, list_sum_range f n, Finset.sum_range_succ]; simp

theorem y_mul_ofK (a : K) : yW * ofK a = E.ofLimbs 0 a 0 := by
  rw [ofK_eq_ofLimbs, show yW = word 0 1 from rfl, y_mul_ofLimbs]

/-- `y` times a word of `K` has a zero top limb. -/
theorem yW_mul_limb2 {a : E} (ha : IsInK a) : (yW * a).limb 2 = 0 := by
  rw [eq_ofK_limb ha, y_mul_ofK]
  rfl

theorem SlData.lane_eq (D : SlData) :
    D.lane = ofK (K.ofLane (littleEndianLane D.ends 0)) := by
  simp [SlData.lane, Prover.keyGrid]

/-- The grid's cells as the call forms them: `y·lane`, then the hinted cells: the honest grid. -/
theorem slSt_honest {rd : Reader} {D : SlData} {args : List E} (k : ℕ) (hl : 8 ≤ D.ends.length) :
    (slSt k).eval (slHonest rd D args) = honestGrid D.ends k := by
  unfold slSt
  split
  · rename_i h; subst h
    show yW * D.lane = _
    rw [D.lane_eq, y_mul_ofK, honestGrid_zero hl]
    simp [Prover.keyGrid]
  · rfl

/-- **An honest call's commands hold**: on a memory holding its first `256` words and the byte
table at the call's `byte_bits`, with the call's cells layer `l`'s at `(tree, leaf)` under `P`, the
signed slot canonical and holding the signed value, the layer's signature whole and its digits
summing to the target, every command of `sp_layer` holds at the honest words. -/
theorem sl_honest {rd : Reader} {D : SlData} {args : List E} (hm : MemOK rd 256)
    (hbb : ByteBits rd (args.getD 5 0)) (hP : D.P.length = 18) (hsig : 652 ≤ D.sig.length)
    (hsl : D.signed.length = 18) (hc : SpLayerCells (slHonest rd D args) D.P D.layer D.tree D.leaf)
    (hM : slotValue (args.getD 3 0) (args.getD 4 0) = D.signed) (hMt : SlotTail (args.getD 4 0))
    (hsum : D.digits.sum = Sphincs.targetSum) (hz : ∀ j < 5, (args.getD j 0).limb 2 = 0) :
    Cmd.SatList rd (slHonest rd D args) spLayerRef.body := by
  set ρ := slHonest rd D args with hρ
  have hc0 : (ρ .c0).limb 2 = 0 := hz 0 (by decide)
  have htT : ∀ t, ((slT t).eval ρ).limb 2 = 0 := slT_limb2 (hz 1 (by decide)) hc.key
  have h36 : spV = 36 := rfl
  have h15 : spSteps = 15 := rfl
  -- the ends, piece by piece
  set e : ℕ → List UInt8 := fun i => if i < 36 then D.chainAt i (15 - D.d i) else List.replicate 18 0 with he
  have hel : ∀ i, (e i).length = 18 := fun i => by
    simp only [he]; split
    · exact SlData.chainAt_length hP hsig (by assumption) _
    · simp
  have hends : D.ends = (List.range 36).flatMap e := by
    rw [SlData.ends_eq hsig]
    exact List.flatMap_congr fun i hi => by simp only [he, ite_eq_left (List.mem_range.mp hi)]
  have hlen : D.ends.length = 18 * 36 := by rw [hends, length_flatMap_range hel]
  have hgrid : ∀ k, (slSt k).eval ρ = honestGrid D.ends k := fun k ↦ slSt_honest k (by rw [hlen]; norm_num)
  have hgridF : (fun k => (slSt k).eval ρ) = honestGrid D.ends := funext hgrid
  have hst : ∀ k, ((slSt k).eval ρ).limb 2 = 0 := fun k => by rw [hgrid]; rfl
  have hctr := SlData.ctr_length hsig
  have hd := SlData.d_lt (D := D)
  -- the encoding's value
  have hpreE := sl_preE hc
  set o := kHash (thPre (ρ .c0) ((slT spEncType).eval ρ) (word 0 0) ++ slotValue (ρ (.m 0)) (ρ (.m 1)) ++ D.ctr)
    with ho
  have hX : thPre (ρ .c0) ((slT spEncType).eval ρ) (word 0 0) ++ slotValue (ρ (.m 0)) (ρ (.m 1)) ++ D.ctr =
      D.P ++ HashSig.address D.layer D.tree Sphincs.AddressType.encoding D.leaf ++ D.signed ++ D.ctr := by
    rw [hpreE, show slotValue (ρ (.m 0)) (ρ (.m 1)) = D.signed from hM]
  have hXlen : (D.P ++ HashSig.address D.layer D.tree Sphincs.AddressType.encoding D.leaf ++ D.signed ++
      D.ctr).length < 136 := by simp [hP, hsl, hctr, HashSig.address, HashSig.bigEndian]
  have hdig : ∀ i < spV, D.d i = nibble o i := by
    intro i hi
    have hn := sp_digits_nibbles (P := D.P) D.layer D.tree D.leaf (M := D.signed) (counter := D.ctr) hXlen
    rw [SlData.d, SlData.digits, hn, ho, hX, ← kstep_eq_kHash (by simpa using hXlen)]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (show i < Sphincs.chainCount from hi)]
    rfl
  have hol : o.length = 18 := by
    rw [ho, hX, ← kstep_eq_kHash (by simpa using hXlen)]; exact sp_length_outputValue _
  have henc : placedBytes 0 (ρ (.enc 0)) (ρ (.enc 1)) = o :=
    sl_enc_value (ρ := ρ) (d := D.d) (fun _ => rfl) hol hdig
  -- the chains
  have hchain : ∀ i < spV, Cmd.SatList rd ρ
      (wotsChain (lv .c0) (slT 0) (slSlot i (D.d i)) slSt i (D.d i) spSteps) := by
    intro i hi
    refine sl_chain D hP (SlData.value_length hsig hi) (fun j hj => sl_preC hc (by omega) (by omega))
      (fun u => by
        unfold slSlot
        split
        · simp [ρ, slHonest, Tm.eval, show (2 * i + u) / 2 = i by omega, show u / 2 = 0 by omega,
            show (2 * i + u) % 2 = u % 2 by omega]
        · simp [ρ, slHonest, Tm.eval]) (fun _ => ?_) hc0 (htT 0) hst
    show gridValue (fun k => (slSt k).eval ρ) i = _
    rw [hgridF, gridValue_honest hlen hi, hends, drop_take_flatMap hel 36 i hi]
    simp only [he, ite_eq_left (show i < 36 by omega)]
  -- the key
  have htpk : (slT spPkType).eval ρ = slTW args spPkType := by
    simp [slT, slTW, Tm.eval, ρ, slHonest, show spPkType ≠ 0 by decide]
  have hkey : placedBytes 0 (ρ (.leaf 0)) (ρ (.leaf 1)) =
      kHash (thPre (ρ .c0) ((slT spPkType).eval ρ) (word 0 0) ++
        (List.range spV).flatMap (gridValue fun k => (slSt k).eval ρ)) := by
    rw [sl_prePk hc, hgridF, gridValues_honest hlen]
    have hk : D.key.length = 18 := by
      rw [SlData.key, kHash]; simp [digestBytes_length]
    exact (bytesCells_slot hk).1
  have hkeyRows : Cmd.SatList rd ρ slKey := by
    refine sl_key_holds (by rw [show ρ .lane = D.lane from rfl, D.lane_eq]; exact Value.ofK_isInK _)
      (fun k _ => ?_) hkey hc0 (htT _) hst (bytesCells_limb2 _ _) (bytesCells_limb2 _ _)
    rw [htpk, hgridF]
    rfl
  -- the body
  simp only [spLayerRef, Cmd.satList_append, Cmd.satList_cons, Cmd.satList_nil, and_true]
  refine ⟨⟨⟨⟨sl_bytes hm hbb (c := fun j => (D.ctr.getD j 0).toNat) (fun j _ => (D.ctr.getD j 0).toNat_lt)
    (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => rfl), sl_enc hctr (fun _ _ => rfl)
    (by rw [show ρ (.m 1) = args.getD 4 0 from rfl]; exact hMt) (henc.trans rfl) hc0 (htT _) (hz 3 (by decide))
    (hz 4 (by decide)) (slEncW_limb2 D.d 31) (slEncW_limb2 D.d 35),
    sl_lane (a := K.ofLane (littleEndianLane D.ends 0)) D.lane_eq⟩,
    sl_ranges hm (fun i _ => hd i) (fun _ _ => rfl) (fun _ _ _ _ => rfl)⟩,
    sl_digits D (fun i _ => hd i) (fun _ _ => rfl) hchain (fun _ => rfl) (fun _ => rfl) rfl rfl ?_⟩, hkeyRows⟩
  have e36 : D.digits = (List.range 36).map D.d := by
    rw [SlData.digits_eq]
    refine List.map_congr_left fun i hi => ?_
    rw [SlData.d, SlData.digits_eq, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (List.mem_range.mp hi)]
    rfl
  rw [← list_sum_range, ← e36, hsum]
  rfl

end
end LeanVM.Guest.B1.Sig
