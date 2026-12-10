/-
  LeanVM.Guest.B1.Sig.XmssHonest

  `verify_lean_xmss`'s commands at the honest words: an honest run's names satisfy them, its hinted
  values fit their rows.
-/

module

public import LeanVM.Guest.B1.Sig.XmssMeaning
public import LeanVM.Guest.B1.Sig.RowHonest
public import Statement.LeanVmGuestProver
public import LeanVM.Guest.Value.Tower
import LeanVM.Guest.B1.Common.Basic
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Word
import LeanXmss.Codec
import Common.Codec
import LeanVM.ToMathlib.List
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.BigOperators.Fin

/-!
# `verify_lean_xmss`, honestly

`xHonest` gives each name the word an honest run writes for a key, a message and a signature: the
hints' words, the range checks' witnesses from memory, the dispatches' products and encodings, and
each `KECCAK`'s written words its output's cells: the chains' slots on the arm the digest takes
(`xhCv`), the key's states (`keyO` of the honest stream), the path's slots (`xhNodeO`). The
digest's cells are the encodings, which hold the digest's bytes as its row's output cells do
(`SlotOf.cells_eq`). On a memory holding its first `256` words and the claim, `xmssRef_honest`:
when the signature verifies, the commands hold and the signature's values fit their rows
(`xhVals`). The root the top node writes is the claim's because the honest path folds the leaf
(`xh_fold`), the leaf from soundness's `xLeaf_sound`, into the key's root.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value LeanVM.Guest.Value.Keccak LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier

@[expose] public section

/-! ## The honest words -/

/-- An 18-byte value's bytes as a hinted value. -/
def le18Vec (d : HashSig.Digest) : Vector UInt8 18 :=
  ⟨(HashSig.littleEndianBytes 18 d).toArray, by simp [HashSig.littleEndianBytes]⟩

@[simp] theorem toList_le18Vec (d : HashSig.Digest) : (le18Vec d).toList = HashSig.littleEndianBytes 18 d := by
  simp [le18Vec, Vector.toList]

/-- The value's bytes read one by one, the form a pushed value's cells give (`hintedValue`). -/
theorem le18Vec_eq_ofFn (d : HashSig.Digest) :
    le18Vec d = Vector.ofFn fun i : Fin 18 => (HashSig.littleEndianBytes 18 d).getD i.val 0 := by
  ext i hi
  simp only [le18Vec, Vector.getElem_ofFn, Vector.getElem_mk, List.getElem_toArray]
  rw [List.getD_eq_getElem _ _ (by simp [HashSig.littleEndianBytes]; omega)]

/-- **The signature's hinted values**: the randomizer, each chain's value, each sibling. -/
def xhVals (sig : LeanXmss.SignatureFields) : XSlot → Vector UInt8 18
  | .rand => le18Vec sig.randomizer
  | .chain i => if h : i < 72 then le18Vec (sig.chainValues ⟨i, h⟩) else le18Vec 0
  | .sib z => if h : z < 32 then le18Vec (sig.authenticationPath ⟨z, h⟩) else le18Vec 0

section Honest

variable (pk : LeanXmss.PublicKeyFields) (m : HashSig.Message) (sig : LeanXmss.SignatureFields)

/-- The message digest the signature's randomizer gives. -/
noncomputable def xhD : HashSig.Digest :=
  Id.run (LeanXmss.Verification.messageDigest (m := Id) keccakF1600 pk.parameter pk.root sig.leafIndex m
    sig.randomizer)

/-- Byte `g` of the digest. -/
noncomputable def xhByte (g : ℕ) : ℕ := (xhD pk m sig).toNat / 2 ^ (8 * g) % 256

/-- Window `w` of the leaf index. -/
def xhWin (w : ℕ) : ℕ := sig.leafIndex.val / 2 ^ (8 * w) % 256

/-- The chain ends the signature's values reach. -/
noncomputable def xhEnds : List HashSig.Digest :=
  (List.finRange LeanXmss.chainCount).map fun i ↦ Id.run (LeanXmss.Verification.recoverChain (m := Id)
    keccakF1600 pk.parameter sig.leafIndex i (HashSig.digestDigits (xhD pk m sig) i) (sig.chainValues i))

/-- `digit_product` after group `g`. -/
noncomputable def xhProd : ℕ → E
  | 0 => word (2 ^ digitSum4 (xhByte pk m sig 0)) 0
  | g + 1 => xhProd g * word (2 ^ digitSum4 (xhByte pk m sig (g + 1))) 0

/-- The encoding after group `g`, as `encTerm` folds it. -/
noncomputable def xhEnc : ℕ → E
  | 0 => encConst 0 (xhByte pk m sig 0)
  | g + 1 =>
    if g + 1 = 16 then encConst 16 (xhByte pk m sig 16)
    else if xhByte pk m sig (g + 1) = 0 then xhEnc g
    else xhEnc g + encConst (g + 1) (xhByte pk m sig (g + 1))

/-- Chain `i`'s digit. -/
noncomputable def xhDigit (i : ℕ) : ℕ := byteDigit (xhByte pk m sig (i / 4)) (i % 4)

/-- Slot cell `u` of chain `i` in arm `v`: on the arm the digest takes, the cells of step
`digit + u / 2`'s output. -/
noncomputable def xhCv (i v u : ℕ) : E :=
  if v = xhByte pk m sig (i / 4) then
    let pre := chainPre pk.parameter sig.leafIndex.val i
    let O := kout (pre (xhDigit pk m sig i + u / 2))
      (kWalk pre (xhDigit pk m sig i) (u / 2) (xhVals sig (.chain i)).toList)
    if u % 2 = 0 then firstOutputCell O else secondOutputCell true O
  else 0

/-- The one-time key's stream, the hint. -/
noncomputable def xhStream : List E := Prover.wotsStream (xhEnds pk m sig)

/-- The message the key's rows absorb. -/
noncomputable def xhMsg : List UInt8 :=
  leafPre pk.parameter sig.leafIndex.val ++ cellsBytes (xhStream pk m sig)

/-- The path's outputs: the leaf, then node `z + 1` over the node below and the sibling. -/
noncomputable def xhNodeO : ℕ → KeccakState
  | 0 => keyO (xhMsg pk m sig) 9
  | z + 1 => kout (nodePre pk.parameter (z + 1) (sig.leafIndex.val / 2 ^ (z + 1)))
      (if sig.leafIndex.val.testBit z then (xhVals sig (.sib z)).toList ++ outputValue (xhNodeO z)
        else outputValue (xhNodeO z) ++ (xhVals sig (.sib z)).toList)

end Honest

theorem xhNodeO_succ (pk : LeanXmss.PublicKeyFields) (m : HashSig.Message) (sig : LeanXmss.SignatureFields)
    (z : ℕ) : xhNodeO pk m sig (z + 1) = kout (nodePre pk.parameter (z + 1) (sig.leafIndex.val / 2 ^ (z + 1)))
      (if sig.leafIndex.val.testBit z then (xhVals sig (.sib z)).toList ++ outputValue (xhNodeO pk m sig z)
        else outputValue (xhNodeO pk m sig z) ++ (xhVals sig (.sib z)).toList) := by
  rw [xhNodeO]

/-- The word at `g^i`, `0` where the memory has none: a range check's witness. -/
def memAt (rd : K → Option E) (i : ℕ) : E := (rd (addressOfIndex i)).getD 0

/-- **The names' honest words** for the key `pk`, the message `m`, the signature `sig` and the
claim's pointer `p`, over the memory `rd`. -/
noncomputable def xHonest (rd : K → Option E) (pk : LeanXmss.PublicKeyFields) (m : HashSig.Message)
    (sig : LeanXmss.SignatureFields) (p : E) : XName → E
  | .signer => p
  | .sk j => (digestCells (Node.LeanXmssClaim.toClaim (pk.toPublicKey, m))).getD j 0
  | .c i => (Node.LeanXmssClaim.cells (pk.toPublicKey, m)).getD i 0
  | .his w => eOfNat (sig.leafIndex.val / 2 ^ (8 * w))
  | .win w => gen ^ xhWin sig w
  | .rcw w j => if j = 0 then gen ^ (255 - xhWin sig w)
      else if j = 1 then memAt rd (xhWin sig w) else memAt rd (255 - xhWin sig w)
  | .st k => (xhStream pk m sig).getD k 0
  | .dig j => if j = 0 then xhEnc pk m sig 15 else xhEnc pk m sig 17
  | .grp g => gen ^ xhByte pk m sig g
  | .rc g j => if j = 0 then gen ^ (255 - xhByte pk m sig g)
      else if j = 1 then memAt rd (xhByte pk m sig g) else memAt rd (255 - xhByte pk m sig g)
  | .cv i v u => xhCv pk m sig i v u
  | .prod g => xhProd pk m sig g
  | .enc g => xhEnc pk m sig g
  | .state j => cellsOfState (keyO (xhMsg pk m sig) (j / 13)) (j / 13 % 2 == 1) ⟨j % 13, Nat.mod_lt _ (by decide)⟩
  | .slot j => if j % 2 = 0 then firstOutputCell (xhNodeO pk m sig (j / 2))
      else secondOutputCell true (xhNodeO pk m sig (j / 2))

/-! ## The stream -/

section Stream

theorem length_flatMap18 {α : Type} {F : α → List UInt8} (hF : ∀ a, (F a).length = 18) (l : List α) :
    (l.flatMap F).length = 18 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, ih, hF, List.length_cons]
    omega

theorem length_flatMap_le18 (l : List HashSig.Digest) :
    (l.flatMap (HashSig.littleEndianBytes 18)).length = 18 * l.length :=
  length_flatMap18 (fun _ => by simp [HashSig.littleEndianBytes]) l

theorem stream_pad_getD {input : List UInt8} (hl : input.length = 1336) {j : ℕ} (h1 : 1336 ≤ j)
    (h2 : j < 1368) :
    (((input ++ List.replicate ((input.length / rate + 1) * rate + 8 - input.length) 0).modify input.length
        (· ^^^ padFirst)).modify ((input.length / rate + 1) * rate - 1) (· ^^^ padLast)).getD j 0 =
      if j = 1336 then 1 else if j = 1359 then 128 else 0 := by
  rw [hl, List.getD_eq_getElem?_getD]
  simp only [rate, List.getElem?_modify, List.getElem?_append, List.getElem?_replicate, hl]
  rw [ite_eq_right (by omega)]
  by_cases a : j = 1336
  · subst a; simp [padFirst]
  · by_cases b : j = 1359
    · subst b; simp [padLast]
    · simp [a, b, Ne.symm a, Ne.symm b]
      split <;> rfl

theorem lane_of_getD (bs : List UInt8) (i : ℕ) (f : ℕ → UInt8) (h : ∀ k < 8, bs.getD (8 * i + k) 0 = f k) :
    littleEndianLane bs i = littleEndianLane ((List.range 8).map f) 0 := by
  unfold littleEndianLane
  refine List.foldl_ext _ _ _ fun acc k hk => ?_
  have hk := List.mem_range.mp hk
  rw [h k hk, Nat.mul_zero, Nat.zero_add, List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map,
    List.getElem_range]

/-- **A one-time key's stream**: 83 cells, the last two its padding's. -/
theorem wotsStream_pad {ends : List HashSig.Digest} (he : ends.length = 72) :
    (Prover.wotsStream ends).length = 83 ∧ (Prover.wotsStream ends).getD 81 0 = word 1 0 ∧
      (Prover.wotsStream ends).getD 82 0 = word (2 ^ 63) 0 := by
  have hv : (ends.flatMap (HashSig.littleEndianBytes 18)).length = 1296 :=
    (length_flatMap_le18 ends).trans (congrArg (18 * ·) he)
  have hl : (List.replicate 40 (0 : UInt8) ++ ends.flatMap (HashSig.littleEndianBytes 18)).length = 1336 := by
    simp [hv]
  unfold Prover.wotsStream Prover.packedStream
  simp only [List.length_map, List.length_range, hv]
  have hpad := fun (i : ℕ) (hi1 : 167 ≤ i) (hi2 : i ≤ 170) =>
    lane_of_getD _ i _ fun k hk => stream_pad_getD (j := 8 * i + k) hl (by omega) (by omega)
  refine ⟨rfl, ?_, ?_⟩ <;>
    rw [List.getD_eq_getElem _ _ (by simp [hv, Prover.streamCells, rate]), List.getElem_map, List.getElem_range]
  · rw [hpad 167 (by norm_num) (by norm_num), hpad 168 (by norm_num) (by norm_num)]
    decide
  · rw [hpad 169 (by norm_num) (by norm_num), hpad 170 (by norm_num) (by norm_num)]
    decide

theorem padded_getD_lt {input : List UInt8} {n : ℕ} {i : ℕ} (hi : i < input.length) (a b : ℕ)
    (ha : input.length ≤ a) (hb : input.length ≤ b) :
    (((input ++ List.replicate n 0).modify a (· ^^^ padFirst)).modify b (· ^^^ padLast)).getD i 0 =
      input.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, show ¬ a = i by omega, show ¬ b = i by omega]

/-- **Byte `j` of a packed stream's cells** is byte `j` of its values, the prefix's `40` bytes
before them. -/
theorem cellsBytes_packedStream {values : List UInt8} (hv : values.length = 1296) {j : ℕ} (hj : j < 1296) :
    (cellsBytes (Prover.packedStream values)).getD j 0 = values.getD j 0 := by
  have hin : (List.replicate 40 (0 : UInt8) ++ values).length = 1336 := by simp [hv]
  rw [getD_cellsBytes, Prover.packedStream]
  dsimp only
  rw [List.getD_eq_getElem _ _ (by simp [hv, Prover.streamCells, rate]; omega), List.getElem_map,
    List.getElem_range]
  generalize hP : (((List.replicate 40 (0 : UInt8) ++ values ++
      List.replicate (((List.replicate 40 (0 : UInt8) ++ values).length / rate + 1) * rate + 8 -
        (List.replicate 40 (0 : UInt8) ++ values).length) 0).modify
      (List.replicate 40 (0 : UInt8) ++ values).length (· ^^^ padFirst)).modify
      (((List.replicate 40 (0 : UInt8) ++ values).length / rate + 1) * rate - 1) (· ^^^ padLast)) = P
  have e : ∀ l k, k < 8 → 8 * l + k < 1336 →
      byteOf (littleEndianLane P l) k = (List.replicate 40 (0 : UInt8) ++ values).getD (8 * l + k) 0 := by
    intro l k hk hlk
    rw [byteOf_lane _ _ hk, ← hP]
    exact padded_getD_lt (by omega) _ _ (by omega) (by simp only [rate, hin]; omega)
  have hpre : (List.replicate 40 (0 : UInt8) ++ values).getD (40 + j) 0 = values.getD j 0 := by
    rw [getD_append_right' (by simp), List.length_replicate, Nat.add_sub_cancel_left]
  rw [← hpre, cellByte, K.toBytes, getD_wordBytes _ (by omega), ← byteOf]
  by_cases h8 : j % 16 < 8
  · rw [show (⟨j % 16 / 8 % 2, by omega⟩ : Fin 2) = 0 from Fin.ext (by simp; omega)]
    show byteOf (littleEndianLane P (2 * (j / 16 + 3) - 1)) (j % 16 % 8) = _
    rw [e _ _ (by omega) (by omega)]
    congr 1; omega
  · rw [show (⟨j % 16 / 8 % 2, by omega⟩ : Fin 2) = 1 from Fin.ext (by simp; omega)]
    show byteOf (littleEndianLane P (2 * (j / 16 + 3))) (j % 16 % 8) = _
    rw [e _ _ (by omega) (by omega)]
    congr 1; omega

theorem getD_flatMap18 {α : Type} {F : α → List UInt8} (hF : ∀ a, (F a).length = 18) :
    ∀ (l : List α) (i t : ℕ) (hi : i < l.length), t < 18 →
      (l.flatMap F).getD (18 * i + t) 0 = (F (l[i]'hi)).getD t 0
  | a :: l, 0, t, _, ht => by
    rw [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, getD_append_left' (by rw [hF]; omega)]
    rfl
  | a :: l, i + 1, t, hi, ht => by
    rw [List.flatMap_cons, getD_append_right' (by rw [hF]; omega), hF,
      show 18 * (i + 1) + t - 18 = 18 * i + t by omega]
    exact getD_flatMap18 hF l i t (by simpa using hi) ht

end Stream

/-! ## Range checks -/

theorem loadHolds_memAt {rd : K → Option E} {i : ℕ} (h : (rd (addressOfIndex i)).isSome = true) :
    LoadHolds rd (gen ^ i) 0 (memAt rd i) := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
  rw [gen_pow_eq_ofK]
  refine ⟨ofK_isInK _, ?_⟩
  simp only [limb_ofK, memAt, hw, Option.getD_some]
  simpa [addressOfIndex] using hw

/-- `g^255`, an 8-bit dispatch's bound. -/
theorem xBound_eq : xBound = gen ^ 255 := by
  rw [gen_pow_eq_ofK, ← gpowK_eq (by decide)]
  have h : gpowK 255 = K.ofBits 9223372036854810629 := by decide +kernel
  rw [h]
  rfl

/-- `g^147`, the target sum. -/
theorem xTargetW_eq : xTargetW = gen ^ 147 := by
  rw [gen_pow_eq_ofK, ← gpowK_eq (by decide)]
  have h : gpowK 147 = K.ofBits 170393600 := by decide +kernel
  rw [h]
  rfl

/-- **An 8-bit range check of `g^a`**, `a < 256`, on a memory holding its first `256` words. -/
theorem range_honest {X : Type} {rd : Reader} {ρ : X → E}
    (hm : ∀ i < 256, (rd (addressOfIndex i)).isSome = true) {a : ℕ} (ha : a < 256) {x y t1 t2 : Tm X}
    (hx : x.eval ρ = gen ^ a) (hy : y.eval ρ = gen ^ (255 - a))
    (h1 : t1.eval ρ = memAt rd a) (h2 : t2.eval ρ = memAt rd (255 - a)) :
    Cmd.Sat rd ρ (.range x y t1 t2 (.const xBound)) := by
  simp only [Cmd.Sat, Tm.eval, hx, hy, h1, h2]
  refine ⟨loadHolds_memAt (hm a ha), ?_, loadHolds_memAt (hm _ (by omega))⟩
  rw [xBound_eq, ← pow_add]
  congr 1
  omega

/-! ## The codeword -/

section Codeword

variable (pk : LeanXmss.PublicKeyFields) (m : HashSig.Message) (sig : LeanXmss.SignatureFields)

/-- **The product is `g` to the digit sums so far.** -/
theorem xhProd_eq : ∀ g, xhProd pk m sig g = gen ^ ∑ j ∈ Finset.range (g + 1), digitSum4 (xhByte pk m sig j)
  | 0 => by
    rw [xhProd, word_two_pow (by have := digitSum4_le (xhByte pk m sig 0); omega)]
    simp
  | g + 1 => by
    rw [xhProd, xhProd_eq g, word_two_pow (by have := digitSum4_le (xhByte pk m sig (g + 1)); omega),
      ← pow_add, Finset.sum_range_succ _ (g + 1)]

/-- **A verifying signature's digest is a codeword.** -/
theorem xh_valid (hv : Id.run (LeanXmss.Verification.verifyFields (m := Id) keccakF1600 pk m sig) = true) :
    LeanXmss.Codeword.Valid (xhD pk m sig) :=
  ((xmss_verifyFields_iff pk m sig).mp hv).1

/-- **A verifying signature's bytes' digit sums add up to the target.** -/
theorem xh_sum (hv : Id.run (LeanXmss.Verification.verifyFields (m := Id) keccakF1600 pk m sig) = true) :
    ∑ g ∈ Finset.range 18, digitSum4 (xhByte pk m sig g) = 147 := by
  have := xh_valid pk m sig hv
  rw [LeanXmss.Codeword.Valid, digitSum_bytes] at this
  exact this

theorem xhProd_target (hv : Id.run (LeanXmss.Verification.verifyFields (m := Id) keccakF1600 pk m sig) = true) :
    xhProd pk m sig 17 = xTargetW := by
  rw [xhProd_eq, xh_sum pk m sig hv, xTargetW_eq]

end Codeword

/-- **The index pins**: `his[w]` is `his[w + 1] x^8` plus window `w`, the top one window `3` alone. -/
theorem xh_his_pin (sig : LeanXmss.SignatureFields) {w : ℕ} (hw : w < 4) :
    eOfNat (sig.leafIndex.val / 2 ^ (8 * w)) =
      (if w = 3 then word (xhWin sig w) 0
      else if xhWin sig w = 0 then eOfNat (sig.leafIndex.val / 2 ^ (8 * (w + 1))) * word 256 0
      else eOfNat (sig.leafIndex.val / 2 ^ (8 * (w + 1))) * word 256 0 + word (xhWin sig w) 0) := by
  have hL : sig.leafIndex.val < 2 ^ 32 := sig.leafIndex.isLt
  unfold xhWin
  have hk : sig.leafIndex.val / 2 ^ (8 * w) % 256 < 256 := Nat.mod_lt _ (by norm_num)
  split
  · rename_i h3
    subst h3
    have e : (2 : ℕ) ^ (8 * 3) * 256 = 2 ^ 32 := by norm_num
    rw [word_eOfNat, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rw [e]; exact hL))]
  · have hd : sig.leafIndex.val / 2 ^ (8 * w) =
        256 * (sig.leafIndex.val / 2 ^ (8 * (w + 1))) + sig.leafIndex.val / 2 ^ (8 * w) % 256 := by
      rw [show 8 * (w + 1) = 8 * w + 8 by ring, pow_add, ← Nat.div_div_eq_div_mul,
        show (2 : ℕ) ^ 8 = 256 by norm_num]
      omega
    have hq : sig.leafIndex.val / 2 ^ (8 * (w + 1)) < 2 ^ 32 := lt_of_le_of_lt (Nat.div_le_self _ _) hL
    have hmul : eOfNat (sig.leafIndex.val / 2 ^ (8 * (w + 1))) * word 256 0 =
        eOfNat (2 ^ 8 * (sig.leafIndex.val / 2 ^ (8 * (w + 1)))) := by
      rw [word_eOfNat, mul_comm, show (256 : ℕ) = 2 ^ 8 from rfl, eOfNat_two_pow_mul (by omega)]
    rw [hmul]
    split
    · rename_i h0
      rw [hd, h0]
      congr 1
    · rw [word_eOfNat, eOfNat_add_of_lt (by omega)]
      congr 1

/-! ## A slot's cells and value -/

theorem K.ext_lane {a b : K} (h : a.lane = b.lane) : a = b := by
  cases a; cases b; simp_all

/-- **A slot's value fixes its cells.** -/
theorem SlotOf.cells_eq {a b a' b' : E} {u : List UInt8} (h : SlotOf a b u) (h' : SlotOf a' b' u) :
    a = a' ∧ b = b' :=
  ⟨by rw [← ofLimbs_limb a, ← ofLimbs_limb a', K.ext_lane (h.lo.trans h'.lo.symm),
      K.ext_lane (h.hi.trans h'.hi.symm)],
    by rw [← ofLimbs_limb b, ← ofLimbs_limb b', K.ext_lane (h.last.trans h'.last.symm), h.zero, h'.zero]⟩

/-- **A slot's cells fix its value.** -/
theorem SlotOf.value_eq {a b : E} {u u' : List UInt8} (h : SlotOf a b u) (h' : SlotOf a b u') : u = u' := by
  have g : ∀ (s k : ℕ), k < 8 → s + k < 18 → valueWindow u s = valueWindow u' s →
      u.getD (s + k) 0 = u'.getD (s + k) 0 := by
    intro s k hk hsk e
    have := congrArg (byteOf · k) e
    simp only [byteOf_valueWindow _ _ hk] at this
    rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_left ⟨by omega, by omega⟩,
      show ((s : ℤ) + (k : ℤ)).toNat = s + k by omega] at this
    exact this
  apply list_eq_of_getD (h.length.trans h'.length.symm)
  intro j hj
  rw [h.length] at hj
  by_cases a8 : j < 8
  · simpa using g 0 j a8 (by omega) (by exact_mod_cast h.lo.symm.trans h'.lo)
  by_cases a16 : j < 16
  · have := g 8 (j - 8) (by omega) (by omega) (by exact_mod_cast h.hi.symm.trans h'.hi)
    rwa [show 8 + (j - 8) = j by omega] at this
  · have := g 16 (j - 16) (by omega) (by omega) (by exact_mod_cast h.last.symm.trans h'.last)
    rwa [show 16 + (j - 16) = j by omega] at this

/-! ## Rows -/

section Rows

variable {X : Type} {ρ : X → E}

/-- A plain row holds when its output cells hold the permutation of its cells. -/
theorem keccakHolds_plain {f : KeccakFlags} (hf : plainFlags f = true) {ins outs : List E} {imm : ℕ}
    (h : KeccakWrites f (keccakF1600 (stateOfCells (withImmediate (cells13 ins) (K.ofBits imm)) f.odd)) outs)
    (v : Vector UInt8 18) : KeccakHolds f ins outs imm v :=
  ⟨_, by rw [cellsOf_plain hf, keccakInput_plain hf], h⟩

/-- Under `st`, the thirteen output cells. -/
theorem writes_st {f : KeccakFlags} (hst : f.st = true) {O : KeccakState} {outs : List E}
    (h : ∀ c : Fin 13, outs.getD c.val 0 = cellsOfState O f.outOdd c) : KeccakWrites f O outs := by
  unfold KeccakWrites
  rw [ite_eq_left hst]
  exact h

/-- Without `st` or a stream write, the two output cells. -/
theorem writes_pair {f : KeccakFlags} (hst : f.st = false) (hsw : f.sw = none) {O : KeccakState} {a b : E}
    (ha : a = firstOutputCell O) (hb : b = secondOutputCell f.trunc O) : KeccakWrites f O [a, b] := by
  unfold KeccakWrites
  rw [ite_eq_right (by simp [hst]), hsw]
  exact ⟨fun _ => ha, fun _ => hb⟩

end Rows

/-! ## Honest facts -/

section Facts

variable {read : K → Option E} {pk : LeanXmss.PublicKeyFields} {m : HashSig.Message}
  {sig : LeanXmss.SignatureFields} {p : E}

theorem xhByte_lt (g : ℕ) : xhByte pk m sig g < 256 := Nat.mod_lt _ (by norm_num)

theorem xhWin_lt (w : ℕ) : xhWin sig w < 256 := Nat.mod_lt _ (by norm_num)

theorem length_xhEnds : (xhEnds pk m sig).length = 72 := by
  rw [xhEnds, List.length_map, List.length_finRange]; rfl

theorem getElem_xhEnds {i : ℕ} (hi : i < LeanXmss.chainCount) :
    (xhEnds pk m sig)[i]'(by rw [length_xhEnds]; exact hi) =
      Id.run (LeanXmss.Verification.recoverChain (m := Id) keccakF1600 pk.parameter sig.leafIndex ⟨i, hi⟩
        (HashSig.digestDigits (xhD pk m sig) ⟨i, hi⟩) (sig.chainValues ⟨i, hi⟩)) := by
  simp [xhEnds]

/-- The honest claim cells are the canonical claim's. -/
theorem xh_xCs : xCs (xHonest read pk m sig p) = Node.LeanXmssClaim.cells (pk.toPublicKey, m) := by
  have hl : (Node.LeanXmssClaim.cells (pk.toPublicKey, m)).length = 8 := length_packedClaimCells _ _ _
  refine List.ext_getElem (by simp [xCs, hl]) fun i h1 h2 => ?_
  simp only [xCs, List.getElem_map, List.getElem_range, xHonest]
  exact (List.getD_eq_getElem _ _ h2)

theorem xh_cell {i : ℕ} (hi : i < 8) : xHonest read pk m sig p (.c i) = xClaimCell pk m i := by
  have := xCells_eq (pk := pk.toPublicKey) (m := m) (xh_xCs (read := read) (pk := pk) (m := m) (sig := sig) (p := p)) hi
  rwa [LeanXmss.PublicKeyFields.toPublicKey_fields] at this

theorem xh_arm (g : ℕ) : xArm (xHonest read pk m sig p) g = xhByte pk m sig g :=
  logG_gen_pow_256 (xhByte_lt g)

theorem xh_winArm (w : ℕ) : xWin (xHonest read pk m sig p) w = xhWin sig w :=
  logG_gen_pow_256 (xhWin_lt w)

theorem xh_digitEq (i : ℕ) : xDigit (xHonest read pk m sig p) i = xhDigit pk m sig i := by
  rw [xDigit, xh_arm]; rfl

/-- The windows spell the leaf index. -/
theorem xh_idx : xIdx (xHonest read pk m sig p) = sig.leafIndex.val := by
  have hL : sig.leafIndex.val < 2 ^ 32 := sig.leafIndex.isLt
  rw [xIdx, xh_winArm, xh_winArm, xh_winArm, xh_winArm]
  unfold xhWin
  norm_num
  omega

theorem xh_his_word {w : ℕ} (hw : w < 3) :
    eOfNat (sig.leafIndex.val / 2 ^ (8 * w)) =
      eOfNat (sig.leafIndex.val / 2 ^ (8 * (w + 1))) * word 256 0 + word (xhWin sig w) 0 := by
  rw [xh_his_pin sig (by omega), ite_eq_right (by omega)]
  split
  · rename_i h0; rw [h0, show word 0 0 = (0 : E) from rfl, add_zero]
  · rfl

theorem xh_his3 : eOfNat (sig.leafIndex.val / 2 ^ (8 * 3)) = word (xhWin sig 3) 0 := by
  rw [xh_his_pin sig (by omega), ite_eq_left rfl]

/-- The honest key cells. -/
theorem xh_chainCells : ChainCells (xHonest read pk m sig p) pk.parameter sig.leafIndex.val where
  c0 := (xh_cell (by omega)).trans (xClaimCell_zero _ _)
  c1 := (xh_cell (by omega)).trans (xClaimCell_one _ _)
  his := by simp [xHonest, eOfNat]
  lt := sig.leafIndex.isLt

theorem xh_pcells : PCells (xHonest read pk m sig p) pk.parameter :=
  ⟨by rw [xh_chainCells.c0]; rfl, by rw [xh_chainCells.c0]; rfl, by rw [xh_chainCells.c1]; rfl,
    by rw [xh_chainCells.c1]; rfl⟩

theorem xh_his0 : xHonest read pk m sig p (.his 0) = eOfNat sig.leafIndex.val := by
  simp [xHonest]

/-- The honest stream's cells. -/
theorem xh_streamCells : xStreamCells (xHonest read pk m sig p) = xhStream pk m sig := by
  have hl := (wotsStream_pad (length_xhEnds (pk := pk) (m := m) (sig := sig))).1
  refine List.ext_getElem (by simp [xStreamCells, xhStream, hl]) fun k h1 h2 => ?_
  simp only [xStreamCells, List.getElem_map, List.getElem_range, xHonest]
  exact List.getD_eq_getElem _ _ h2

theorem xh_pad : StreamPad (xHonest read pk m sig p) :=
  ⟨(wotsStream_pad (length_xhEnds (pk := pk) (m := m) (sig := sig))).2.1,
    (wotsStream_pad (length_xhEnds (pk := pk) (m := m) (sig := sig))).2.2⟩

theorem xh_leafMsg :
    leafMsg (leafPre pk.parameter sig.leafIndex.val) (xHonest read pk m sig p) = xhMsg pk m sig := by
  rw [leafMsg, xh_streamCells]; rfl

/-- The honest state cells: block `b`'s state in its layout. -/
theorem xh_state (b : ℕ) (c : Fin 13) :
    xHonest read pk m sig p (.state (13 * b + c.val)) = cellsOfState (keyO (xhMsg pk m sig) b) (b % 2 == 1) c := by
  have h1 : (13 * b + c.val) / 13 = b := by omega
  have h2 : (⟨(13 * b + c.val) % 13, Nat.mod_lt _ (by decide)⟩ : Fin 13) = c := Fin.ext (by simp)
  simp only [xHonest, h1, h2]

/-- The honest slot cells: node `z`'s output's. -/
theorem xh_slot (z : ℕ) :
    xHonest read pk m sig p (.slot (2 * z)) = firstOutputCell (xhNodeO pk m sig z) ∧
      xHonest read pk m sig p (.slot (2 * z + 1)) = secondOutputCell true (xhNodeO pk m sig z) := by
  simp only [xHonest]
  rw [ite_eq_left (by omega), ite_eq_right (by omega), show 2 * z / 2 = z by omega, show (2 * z + 1) / 2 = z by omega]
  exact ⟨rfl, rfl⟩

/-- The slot node `z` writes holds its output's value. -/
theorem xh_slotOf (z : ℕ) :
    SlotOf (xHonest read pk m sig p (.slot (2 * z))) (xHonest read pk m sig p (.slot (2 * z + 1)))
      (outputValue (xhNodeO pk m sig z)) := by
  rw [(xh_slot z).1, (xh_slot z).2]
  exact slotOf_output _

/-- The window cell over the honest `his[w + 1]`. -/
theorem xh_winCell {w : ℕ} (hw : w < 4) :
    (winCell w).eval (xHonest read pk m sig p) = nodeCell (word (sig.leafIndex.val / 2 ^ (8 * w + 8)) 0) := by
  have hL : sig.leafIndex.val < 2 ^ 32 := sig.leafIndex.isLt
  by_cases h3 : w = 3
  · subst h3
    rw [Nat.div_eq_of_lt (by omega), word_zero]
    simp [winCell, Tm.eval, nodeCell]
  · rw [winCell, ite_eq_right h3]
    simp only [Tm.eval, nodeCell, xHonest]
    rw [← word_eOfNat, show 8 * (w + 1) = 8 * w + 8 by ring]

end Facts

/-! ## The stream's windows and the chains' ends -/

section Ends

variable {read : K → Option E} {pk : LeanXmss.PublicKeyFields} {m : HashSig.Message}
  {sig : LeanXmss.SignatureFields} {p : E}

/-- **The honest stream's window at chain `i`** is the chain's end. -/
theorem xh_end {i : ℕ} (hi : i < 72) :
    xEnd (xHonest read pk m sig p) i =
      HashSig.littleEndianBytes 18 ((xhEnds pk m sig)[i]'(by rw [length_xhEnds]; exact hi)) := by
  have hS := (wotsStream_pad (length_xhEnds (pk := pk) (m := m) (sig := sig))).1
  have hc : xEndCell i = 18 * i / 16 := by unfold xEndCell; omega
  have hv : ((xhEnds pk m sig).flatMap (HashSig.littleEndianBytes 18)).length = 1296 :=
    (length_flatMap_le18 _).trans (by rw [length_xhEnds])
  show streamWindow _ ((xhStream pk m sig).getD (xEndCell i) 0) ((xhStream pk m sig).getD (xEndCell i + 1) 0) = _
  rw [hc, streamWindow_cellsBytes _ _ (by rw [xhStream, hS]; omega)]
  apply List.ext_getElem (by simp [HashSig.littleEndianBytes, xhStream, hS]; omega)
  intro t h1 h2
  have ht : t < 18 := by simpa [HashSig.littleEndianBytes] using h2
  rw [← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 h2, List.getD_eq_getElem?_getD]
  simp only [List.getElem?_take, ht, ↓reduceIte, List.getElem?_drop]
  rw [← List.getD_eq_getElem?_getD, xhStream, Prover.wotsStream, cellsBytes_packedStream hv (by omega)]
  exact getD_flatMap18 (F := HashSig.littleEndianBytes 18) (fun _ => by simp [HashSig.littleEndianBytes]) _ _ _ _ ht

/-- **A recovered chain's bytes are its steps' walk** from its digit. -/
theorem recover_kWalk (P : HashSig.PublicParameter) (key : LeanXmss.LeafIndex) (i : LeanXmss.ChainIndex)
    (x : HashSig.Digest) {d : ℕ} (hd : d < HashSig.chainLength) :
    HashSig.littleEndianBytes 18 (Id.run (LeanXmss.Verification.recoverChain (m := Id) keccakF1600 P key i
      ⟨d, hd⟩ x)) = kWalk (chainPre P key.val i.val) d (3 - d) (HashSig.littleEndianBytes 18 x) := by
  have hk := kWalk_enc (pre := chainPre P key.val i.val) (HashSig.littleEndianBytes 18)
    (chainStep P key.val i.val) (kstep_chainPre P key.val i.val) x
  have hst := recoverChain_steps P key i x
  have hd4 : d < 4 := hd
  interval_cases d
  · exact (congrArg (HashSig.littleEndianBytes 18) hst.1).trans hk.1.symm
  · exact (congrArg (HashSig.littleEndianBytes 18) hst.2.1).trans hk.2.1.symm
  · exact (congrArg (HashSig.littleEndianBytes 18) hst.2.2.1).trans hk.2.2.symm
  · exact congrArg (HashSig.littleEndianBytes 18) hst.2.2.2

/-- **Chain `i`'s honest end** is its steps' walk of its value. -/
theorem xh_chainEnd {i : ℕ} (hi : i < LeanXmss.chainCount) :
    xEnd (xHonest read pk m sig p) i = kWalk (chainPre pk.parameter sig.leafIndex.val i) (xhDigit pk m sig i)
      (3 - xhDigit pk m sig i) (xhVals sig (.chain i)).toList := by
  have hd : xhDigit pk m sig i < HashSig.chainLength := byteDigit_lt _ _
  have hD : HashSig.digestDigits (xhD pk m sig) ⟨i, hi⟩ = ⟨xhDigit pk m sig i, hd⟩ :=
    Fin.ext (digestDigits_val _ hi)
  rw [xh_end hi, getElem_xhEnds hi, hD]
  refine (recover_kWalk _ _ _ _ hd).trans ?_
  simp [xhVals, show i < 72 from hi]

end Ends

/-! ## The rows, at the honest words -/

section Sat

variable {read : K → Option E} {pk : LeanXmss.PublicKeyFields} {m : HashSig.Message}
  {sig : LeanXmss.SignatureFields} {p : E}

/-- **The claim row holds**: its output cells hold the claim's. -/
theorem xh_claimRow :
    Cmd.Sat read (xHonest read pk m sig p) (.keccak ((List.range 8).map (fun i => .v (.c i)) ++
      [kc (2 ^ 63 + 1)] ++ capZero) [.v (.sk 0), .v (.sk 1)] 0 (.ofBits { w0 := true, w1 := true })) := by
  refine keccak_sat (by simp [capZero]) rfl (v := le18Vec 0) ?_
  show KeccakHolds xClaimFlags _ _ 0 _
  rw [claim_ins, xh_xCs]
  obtain ⟨h0, h1⟩ := claim_outputs_xmss (pk.toPublicKey, m)
  refine ⟨_, by rw [cellsOf_plain (by decide), keccakInput_claim (by decide) (by decide)
    (Node.LeanXmssClaim.cells (pk.toPublicKey, m)) (length_packedClaimCells _ _ _)], writes_pair (by decide) (by decide) h0.symm ?_⟩
  rw [show xClaimFlags.trunc = false by decide]
  exact h1.symm

/-- Group `g`'s encoding is its term at its honest byte. -/
theorem xh_encEq (g : ℕ) :
    xHonest read pk m sig p (.enc g) = (encTerm g (xhByte pk m sig g)).eval (xHonest read pk m sig p) := by
  cases g with
  | zero => rfl
  | succ g =>
    show xhEnc pk m sig (g + 1) = (encTerm (g + 1) (xhByte pk m sig (g + 1))).eval _
    by_cases h16 : g + 1 = 16
    · obtain rfl : g = 15 := by omega
      rfl
    · rw [xhEnc, encTerm]
      simp only [h16, ↓reduceIte, Nat.add_one_sub_one]
      by_cases h0 : xhByte pk m sig (g + 1) = 0
      · simp only [h0, ↓reduceIte]; rfl
      · simp only [h0, ↓reduceIte]; rfl

/-- The honest slot cells of chain `i` on its arm: step `digit + k`'s output. -/
theorem xh_cv (i k : ℕ) :
    xHonest read pk m sig p (.cv i (xhByte pk m sig (i / 4)) (2 * k)) =
        firstOutputCell (kout (chainPre pk.parameter sig.leafIndex.val i (xhDigit pk m sig i + k))
          (kWalk (chainPre pk.parameter sig.leafIndex.val i) (xhDigit pk m sig i) k (xhVals sig (.chain i)).toList)) ∧
      xHonest read pk m sig p (.cv i (xhByte pk m sig (i / 4)) (2 * k + 1)) =
        secondOutputCell true (kout (chainPre pk.parameter sig.leafIndex.val i (xhDigit pk m sig i + k))
          (kWalk (chainPre pk.parameter sig.leafIndex.val i) (xhDigit pk m sig i) k (xhVals sig (.chain i)).toList)) := by
  simp only [xHonest, xhCv, ↓reduceIte]
  rw [ite_eq_left (by omega), ite_eq_right (by omega), show 2 * k / 2 = k by omega, show (2 * k + 1) / 2 = k by omega]
  exact ⟨rfl, rfl⟩

/-- **Chain `i`, honestly**: its commands hold, its first row at its value. -/
theorem xh_chain {i : ℕ} (hi : i < 72) :
    Cmd.SatList read (xHonest read pk m sig p) (xChain i (xhByte pk m sig (i / 4)) (xhDigit pk m sig i)) ∧
      (xhDigit pk m sig i ≠ 3 → CmdFits (xHonest read pk m sig p)
        ((xChain i (xhByte pk m sig (i / 4)) (xhDigit pk m sig i)).headD (.eq (kc 0) (kc 0)))
          (xhVals sig (.chain i))) := by
  unfold xChain
  by_cases h3 : xhDigit pk m sig i = 3
  · rw [h3]
    exact ⟨trivial, fun h => absurd rfl h⟩
  have hd : xhDigit pk m sig i < 3 := by
    have h4 : xhDigit pk m sig i < 4 := byteDigit_lt _ _
    omega
  obtain ⟨hs, hf⟩ := wotsChain_honest (rd := read) (ρ := xHonest read pk m sig p) (c0 := .v (.c 0)) (c1 := .v (.c 1)) (cell := .v (.his 0))
    (slot := fun u => .v (.cv i (xhByte pk m sig (i / 4)) u)) (stream := fun k => .v (.st k))
    (pre := chainPre pk.parameter sig.leafIndex.val i) hd
    ((xh_chainCells (read := read) (pk := pk) (m := m) (sig := sig) (p := p)).pre hi) (v := xhVals sig (.chain i))
    (fun k _ => xh_cv i k) (xh_chainEnd hi)
  exact ⟨hs, fun _ => by rw [wotsChain_head hd]; exact hf⟩

/-- Group `g`'s arm at its honest byte. -/
theorem xh_group {g : ℕ} (hg : g < 18) :
    Cmd.SatList read (xHonest read pk m sig p) (lxGroup g (xhByte pk m sig g)) := by
  rw [lxGroup, Cmd.satList_append, Cmd.satList_unroll]
  refine ⟨fun j _ hj => ?_, ?_, xh_encEq g, trivial⟩
  · have h := (xh_chain (read := read) (pk := pk) (m := m) (sig := sig) (p := p) (i := 4 * g + j) (by omega)).1
    unfold xhDigit at h
    rwa [show (4 * g + j) / 4 = g by omega, show (4 * g + j) % 4 = j by omega] at h
  · cases g <;> rfl

/-! ### The digest -/

theorem encConst_limb1 {g v : ℕ} (hg : g % 16 < 8) : (encConst g v).limb 1 = 0 := by
  simp [encConst, hg, word]
  rfl

/-- **The encodings hold the digest's bytes**, as a slot. -/
theorem xh_encSlot :
    SlotOf (xhEnc pk m sig 15) (xhEnc pk m sig 17) (HashSig.littleEndianBytes 18 (xhD pk m sig)) := by
  set ρ := xHonest (fun _ => none) pk m sig 0
  show SlotOf (ρ (.enc 15)) (ρ (.enc 17)) _
  have henc : ∀ g < 18, ρ (.enc g) = (encTerm g (xArm ρ g)).eval ρ := fun g _ => by rw [xh_arm]; exact xh_encEq g
  have hk : ∀ g < 18, xArm ρ g < 256 := fun g _ => by rw [xh_arm]; exact xhByte_lt g
  have hb : ∀ g < 18, (HashSig.littleEndianBytes 18 (xhD pk m sig)).getD g 0 = UInt8.ofNat (xArm ρ g) := by
    intro g hg
    rw [xh_arm]
    apply UInt8.toNat_inj.mp
    rw [le18_byte _ hg, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (xhByte_lt g)]
    rfl
  have lo := enc_low henc hk 15 (by omega)
  refine ⟨by simp [HashSig.littleEndianBytes], ?_, ?_, ?_, ?_⟩
  · apply eq_of_bytes; intro k hk8
    rw [(lo k hk8).1, byteOf_valueWindow _ _ hk8, ite_eq_left (by omega), ite_eq_left ⟨by omega, by omega⟩]
    simpa using (hb k (by omega)).symm
  · apply eq_of_bytes; intro k hk8
    rw [(lo k hk8).2, byteOf_valueWindow _ _ hk8, ite_eq_left (by omega), ite_eq_left ⟨by omega, by omega⟩,
      show ((8 : ℤ) + (k : ℤ)).toNat = 8 + k by omega]
    exact (hb (8 + k) (by omega)).symm
  · apply eq_of_bytes; intro k hk8
    rw [enc_high henc hk k hk8, byteOf_valueWindow _ _ hk8]
    by_cases k0 : k = 0
    · subst k0; simpa using (hb 16 (by omega)).symm
    · by_cases k1 : k = 1
      · subst k1; simpa using (hb 17 (by omega)).symm
      · rw [ite_eq_right k0, ite_eq_right k1, ite_eq_right (by omega)]
  · show (xhEnc pk m sig 17).limb 1 = 0
    rw [xhEnc, ite_eq_right (by omega)]
    have h16 : (xhEnc pk m sig 16).limb 1 = 0 := by
      rw [xhEnc, ite_eq_left rfl]; exact encConst_limb1 (by decide)
    split
    · exact h16
    · rw [limb_add, h16, encConst_limb1 (by decide), add_zero]

/-- The windows' bytes spell the leaf index. -/
theorem xh_idxOf :
    (⟨idxOf (xhWin sig 0) (xhWin sig 1) (xhWin sig 2) (xhWin sig 3),
      idxOf_lt (xhWin_lt 0) (xhWin_lt 1) (xhWin_lt 2) (xhWin_lt 3)⟩ : LeanXmss.LeafIndex) = sig.leafIndex := by
  have hL : sig.leafIndex.val < 2 ^ 32 := sig.leafIndex.isLt
  apply Fin.ext
  unfold idxOf xhWin
  norm_num
  omega

/-- **The digest row fits the randomizer**: its output cells hold the encodings. -/
theorem xh_dig : CmdFits (xHonest read pk m sig p) xRandCmd (xhVals sig .rand) := by
  obtain ⟨-, -, -, -, -, -, -, hd, hsw, -, -, htr, hst⟩ := xDigFlags_facts
  set R := sig.randomizer
  have hR : rOf (le18Vec R).toList = R := by
    rw [toList_le18Vec]; exact HashSig.ofLittleEndianBytes_littleEndianBytes_digest R
  show KeccakHolds xDigFlags _ _ 0 _
  refine ⟨xorRate zeroState (padBlock (LeanXmss.digestInput (rOf (le18Vec R).toList) pk.parameter pk.root m
    ⟨idxOf (xhWin sig 0) (xhWin sig 1) (xhWin sig 2) (xhWin sig 3),
      idxOf_lt (xhWin_lt 0) (xhWin_lt 1) (xhWin_lt 2) (xhWin_lt 3)⟩)), ?_, ?_⟩
  · have e3 : xHonest read pk m sig p (.his 3) = word (xhWin sig 3) 0 := xh_his3
    have e2 : xHonest read pk m sig p (.his 2) =
        xHonest read pk m sig p (.his 3) * word 256 0 + word (xhWin sig 2) 0 := xh_his_word (by omega)
    have e1 : xHonest read pk m sig p (.his 1) =
        xHonest read pk m sig p (.his 2) * word 256 0 + word (xhWin sig 1) 0 := xh_his_word (by omega)
    have e0 : xHonest read pk m sig p (.his 0) =
        xHonest read pk m sig p (.his 1) * word 256 0 + word (xhWin sig 0) 0 := xh_his_word (by omega)
    rw [xDig_cellsOf pk m (fun i _ h2 => xh_cell h2), keccakInput_digest hd pk m 0 _ _ _ _ (xhWin_lt 0)
      (xhWin_lt 1) (xhWin_lt 2) (xhWin_lt 3) e3 e2 e1 e0 (xhVals sig .rand).toList (by simp)]
    rfl
  · have hO : outputValue (keccakF1600 (xorRate zeroState (padBlock (LeanXmss.digestInput
        (rOf (le18Vec R).toList) pk.parameter pk.root m
        ⟨idxOf (xhWin sig 0) (xhWin sig 1) (xhWin sig 2) (xhWin sig 3),
          idxOf_lt (xhWin_lt 0) (xhWin_lt 1) (xhWin_lt 2) (xhWin_lt 3)⟩))))
        = HashSig.littleEndianBytes 18 (xhD pk m sig) := by
      rw [← le18_messageDigest, hR, xh_idxOf]; rfl
    obtain ⟨e0, e1⟩ := xh_encSlot.cells_eq (hO ▸ slotOf_output _)
    refine writes_pair hst hsw ?_ ?_
    · exact e0
    · rw [htr]; exact e1

/-! ### The key's blocks -/

/-- **A continued block of the key holds** when its output cells hold block `b`'s state: its cells
the stream's nine XORed into the state of block `b - 1`, in block `b`'s layout. -/
theorem key_block_holds {ρ : XName → E} {pre : List UInt8} (hpre : pre.length = 40) {b : ℕ} (hb : 1 ≤ b)
    (hb9 : b ≤ 9)
    {flags : KeccakFlags} (hf : plainFlags flags = true) (hodd : flags.odd = (b % 2 == 0))
    (hprev : ∀ c : Fin 13, ρ (.state (13 * (b - 1) + c.val)) =
      cellsOfState (keyO (leafMsg pre ρ) (b - 1)) flags.odd c)
    {outs : List E} (h : KeccakWrites flags (keyO (leafMsg pre ρ) b) outs) (v : Vector UInt8 18) :
    KeccakHolds flags ((xBlockIns b).map (Tm.eval ρ)) outs 0 v := by
  have hI : ∀ c : Fin 13, cells13 ((xBlockIns b).map (Tm.eval ρ)) c =
      if c.val < 9 then ρ (.st ((17 * b + 1) / 2 - 3 + c.val)) + ρ (.state (13 * (b - 1) + c.val))
      else ρ (.state (13 * (b - 1) + c.val)) := by
    intro c
    fin_cases c <;> rfl
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hprev hI
  refine keccakHolds_plain hf ?_ v
  rw [keccak_block (S := keyO (leafMsg pre ρ) b') (blk := (xStreamCells ρ).drop ((17 * (b' + 1) + 1) / 2 - 3))
    fun c => ?_, hodd, streamBlock_bytes hpre _ hb]
  · exact h
  · rw [withImmediate_zero, hI c, ← hprev c]
    by_cases h9 : c.val < 9
    · rw [ite_eq_left h9, ite_eq_left h9, List.getD_drop, getD_xStreamCells _ (by omega), add_comm]
    · rw [ite_eq_right h9, ite_eq_right h9, add_zero]

/-- **The key's first block holds** when its output cells hold the first state. -/
theorem key_block0_holds {ρ : XName → E} {pre : List UInt8}
    (hp0 : RowPrefix leafFlags0 (cells13 (leafIns0.map (Tm.eval ρ))) (K.ofBits 0) pre) {outs : List E}
    (h : KeccakWrites leafFlags0 (keyO (leafMsg pre ρ) 0) outs) (v : Vector UInt8 18) :
    KeccakHolds leafFlags0 (leafIns0.map (Tm.eval ρ)) outs 0 v := by
  have hS : ∀ c : Fin 13, 3 ≤ c.val → c.val < 9 →
      cells13 (leafIns0.map (Tm.eval ρ)) c = (xStreamCells ρ).getD (c.val - 3) 0 := by
    intro c h3 h9
    obtain ⟨k, hk⟩ := c
    simp only at h3 h9
    interval_cases k <;> (rw [getD_xStreamCells _ (by norm_num)]; rfl)
  have hcap : ∀ c : Fin 13, 9 ≤ c.val → cells13 (leafIns0.map (Tm.eval ρ)) c = 0 := by
    intro c h9
    obtain ⟨k, hk⟩ := c
    simp only at h9
    interval_cases k <;> rfl
  refine ⟨xorRate zeroState (leafMsg pre ρ), ?_, h⟩
  rw [cellsOf_eq_cells13 (by decide) (by decide), keccakInput_streamHead (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hp0 hS hcap]
  rfl

/-- **The key's ten blocks hold**, each writing its state, the last the leaf's slot. -/
theorem xh_leaf : Cmd.SatList read (xHonest read pk m sig p) xLeaf := by
  set ρ := xHonest read pk m sig p
  have hM : leafMsg (leafPre pk.parameter sig.leafIndex.val) ρ = xhMsg pk m sig := xh_leafMsg
  have hpre := length_thPrefix pk.parameter (LeanXmss.addressFields 1 sig.leafIndex.val 0 0)
  have hst : ∀ b c, ((xStateRun b).map (Tm.eval ρ)).getD (Fin.val c) 0 =
      cellsOfState (keyO (xhMsg pk m sig) b) (b % 2 == 1) c := fun b c => by
    rw [xStateRun_getD]; exact xh_state b c
  rw [xLeaf_eq, Cmd.satList_append, Cmd.satList_cons]
  refine ⟨⟨keccak_sat rfl rfl (v := le18Vec 0) ?_, satList_map.mpr fun b hb => ?_⟩, ?_, trivial⟩
  · refine key_block0_holds (leaf0_prefix (xh_pcells (read := read) (pk := pk) (m := m) (sig := sig) (p := p))
      sig.leafIndex.isLt xh_his0) ?_ _
    refine writes_st (by decide) fun c => ?_
    rw [hst 0 c, hM]; rfl
  · obtain ⟨h1, h2⟩ := List.mem_range'_1.mp hb
    have e := ofBits_bits (midBits_valid b)
    refine keccak_sat (by simp [xBlockIns]) (by simp [xStateRun, keccakOutCount, e]) (v := le18Vec 0) ?_
    refine key_block_holds (pre := leafPre pk.parameter sig.leafIndex.val) hpre h1 (by omega) (by simp [plainFlags, e])
      (by simp [e]) (fun c => ?_) ?_ _
    · obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      rw [Nat.add_sub_cancel, hM]
      refine (xh_state b' c).trans ?_
      simp [e, parity_succ]
    · refine writes_st (by simp [e]) fun c => ?_
      rw [hst b c, hM]; simp [e]
  · refine keccak_sat (by simp [xBlockIns]) rfl (v := le18Vec 0) ?_
    refine key_block_holds (pre := leafPre pk.parameter sig.leafIndex.val) hpre (b := 9) (by omega) le_rfl
      (by decide) (by decide) (fun c => ?_) ?_ _
    · rw [show 9 - 1 = 8 from rfl, hM]
      exact xh_state 8 c
    · rw [hM]
      exact writes_pair (by decide) (by decide) (xh_slot (read := read) (p := p) 0).1
        (xh_slot (read := read) (p := p) 0).2

/-! ### The path -/

/-- The honest tips are the stream's windows read as digests. -/
theorem xh_tips :
    (fun i : LeanXmss.ChainIndex => digestOfBytes (xEnd (xHonest read pk m sig p) i.val)) =
      xmssTip pk.parameter sig (xhD pk m sig) := by
  funext i
  obtain ⟨i, hi⟩ := i
  rw [xh_end hi, digestOfBytes, HashSig.ofLittleEndianBytes_littleEndianBytes_digest, getElem_xhEnds hi]
  rfl

/-- **The honest leaf's value is the key's leaf.** -/
theorem xh_leafValue :
    outputValue (xhNodeO pk m sig 0) = HashSig.littleEndianBytes 18 (xmssLeaf pk.parameter sig (xhD pk m sig)) := by
  have hs := xLeaf_sound (xh_leaf (read := fun _ => none) (pk := pk) (m := m) (sig := sig) (p := 0)) xh_pad
    (P := pk.parameter) xh_pcells sig.leafIndex.isLt xh_his0
  have hk : (⟨sig.leafIndex.val % LeanXmss.lifetime, Nat.mod_lt _ (by decide)⟩ : LeanXmss.LeafIndex) =
      sig.leafIndex := Fin.ext (Nat.mod_eq_of_lt sig.leafIndex.isLt)
  rw [hk, xh_tips] at hs
  exact (xh_slotOf (read := fun _ => none) (p := 0) 0).value_eq hs

/-- **The honest path's nodes are the fold of the leaf.** -/
theorem xh_fold : ∀ z ≤ 32, outputValue (xhNodeO pk m sig z) = HashSig.littleEndianBytes 18
    (xFold pk.parameter (xHonest read pk m sig p) (xhVals sig) z (xmssLeaf pk.parameter sig (xhD pk m sig)))
  | 0, _ => xh_leafValue
  | z + 1, hz => by
    have hmod : xIdx (xHonest read pk m sig p) % LeanXmss.lifetime = sig.leafIndex.val := by
      rw [xh_idx]; exact Nat.mod_eq_of_lt sig.leafIndex.isLt
    have ih := xh_fold z (by omega)
    have hsib : HashSig.littleEndianBytes 18 (digestOfBytes (xhVals sig (.sib z)).toList) =
        (xhVals sig (.sib z)).toList := le18_digestOfBytes (by simp)
    rw [xFold_succ _ _ _ (by omega), hmod, le18_nodeHash _ _ _ _ (by split <;> simp [nodePayload_bytes, HashSig.littleEndianBytes])]
    rw [xhNodeO_succ, kout]
    congr 4
    split <;> rw [nodePayload_bytes, hsib, ← ih]

/-- **The honest path reaches the key's root.** -/
theorem xh_root (hv : Id.run (LeanXmss.Verification.verifyFields (m := Id) keccakF1600 pk m sig) = true) :
    outputValue (xhNodeO pk m sig 32) = HashSig.littleEndianBytes 18 pk.root := by
  rw [xh_fold (read := fun _ => none) (p := 0) 32 le_rfl, ← ((xmss_verifyFields_iff pk m sig).mp hv).2]
  have hk : (⟨xIdx (xHonest (fun _ => none) pk m sig 0) % LeanXmss.lifetime, Nat.mod_lt _ (by decide)⟩ :
      LeanXmss.LeafIndex) = sig.leafIndex := by
    apply Fin.ext; rw [xh_idx]; exact Nat.mod_eq_of_lt sig.leafIndex.isLt
  have hs : (fun z : Fin LeanXmss.logLifetime => digestOfBytes (xhVals sig (.sib z.val)).toList) =
      sig.authenticationPath := by
    funext z
    obtain ⟨z, hz⟩ := z
    simp only [xhVals, dite_eq_left (show z < 32 from hz), toList_le18Vec, digestOfBytes,
      HashSig.ofLittleEndianBytes_littleEndianBytes_digest]
  unfold xFold xmssRoot
  rw [hk, hs]
  rfl

/-- **Node `z` of the path fits its sibling**: its slot or, at the top, the claim's root cells hold
its output. -/
theorem xh_node (hv : Id.run (LeanXmss.Verification.verifyFields (m := Id) keccakF1600 pk m sig) = true)
    {z : ℕ} (hz : z < 32) :
    CmdFits (xHonest read pk m sig p) (xNode (z / 8) (xhWin sig (z / 8)) (z % 8)) (xhVals sig (.sib z)) := by
  set idx := sig.leafIndex.val
  have hidx : idx < 2 ^ 32 := sig.leafIndex.isLt
  have hw : z / 8 < 4 := by omega
  have hr : z % 8 < 8 := Nat.mod_lt _ (by decide)
  have hz8 : 8 * (z / 8) + z % 8 = z := Nat.div_add_mod z 8
  obtain ⟨-, -, hdig, hst, hstart, -, -, -, hL, hR, hsw, htr⟩ :=
    nodeFlags (w := z / 8) (b := xhWin sig (z / 8)) hr
  have hpre := node_prefix (xh_pcells (read := read) (pk := pk) (m := m) (sig := sig) (p := p)) (b := xhWin sig (z / 8)) hw hr hidx rfl
    (xh_winCell (read := read) (pk := pk) (m := m) (p := p) hw)
  rw [hz8] at hpre
  have hS : SlotOf ((xHonest read pk m sig p) (.slot (2 * (z + 1) - 2))) ((xHonest read pk m sig p) (.slot (2 * (z + 1) - 1))) (outputValue (xhNodeO pk m sig z)) := by
    rw [show 2 * (z + 1) - 2 = 2 * z by omega, show 2 * (z + 1) - 1 = 2 * z + 1 by omega]
    exact xh_slotOf z
  have hbit : (xhWin sig (z / 8) / 2 ^ (z % 8) % 2 == 0) = !idx.testBit z := by
    rw [xhWin, Nat.testBit_eq_decide_div_mod_eq]
    have : idx / 2 ^ (8 * (z / 8)) % 256 / 2 ^ (z % 8) % 2 = idx / 2 ^ z % 2 := by
      conv_rhs => rw [← hz8]
      rw [pow_add, ← Nat.div_div_eq_div_mul]
      generalize idx / 2 ^ (8 * (z / 8)) = y
      interval_cases (z % 8) <;> omega
    rw [this]
    cases h : idx / 2 ^ z % 2 == 1 <;> simp_all
  rw [xNode_eq]
  refine ⟨xorRate zeroState (padBlock (nodePre pk.parameter (z + 1) (idx / 2 ^ (z + 1)) ++
    (if idx.testBit z then (xhVals sig (.sib z)).toList ++ outputValue (xhNodeO pk m sig z)
      else outputValue (xhNodeO pk m sig z) ++ (xhVals sig (.sib z)).toList))), ?_, ?_⟩
  · rw [cellsOf_eq_cells13 hdig hstart, hz8]
    by_cases hb : idx.testBit z
    · have hR' : (KeccakFlags.ofBits (nodeBits (z / 8) (xhWin sig (z / 8)) (z % 8))).nodeR = true := by
        rw [hR, hbit, hb]; rfl
      rw [keccakInput_nodeR hR' hpre hS (node_oddTail (xHonest read pk m sig p) _ _) (by simp), ite_eq_left hb]
    · have hL' : (KeccakFlags.ofBits (nodeBits (z / 8) (xhWin sig (z / 8)) (z % 8))).nodeL = true := by
        rw [hL, hbit]; simp [hb]
      rw [keccakInput_nodeL hL' hpre hS (node_oddTail (xHonest read pk m sig p) _ _) (by simp), ite_eq_right hb]
  · rw [← kout, ← xhNodeO_succ]
    unfold KeccakWrites
    rw [ite_eq_right (by simp [hst])]
    by_cases hz31 : z < 31
    · have hnt : ¬ (z / 8 = 3 ∧ z % 8 = 7) := by omega
      have ho : nodeOuts (z / 8) (z % 8) = [.v (.slot (2 * (z + 1))), .v (.slot (2 * (z + 1) + 1))] := by
        rw [nodeOuts, ite_eq_right hnt, hz8]
      have htr' : (KeccakFlags.ofBits (nodeBits (z / 8) (xhWin sig (z / 8)) (z % 8))).trunc = true := by
        rw [htr, decide_eq_false hnt]; rfl
      rw [hsw, ite_eq_right hnt, ho, htr']
      exact ⟨fun _ => (xh_slot (read := read) (p := p) (z + 1)).1, fun _ => (xh_slot (read := read) (p := p) (z + 1)).2⟩
    · obtain rfl : z = 31 := by omega
      have ho : nodeOuts (31 / 8) (31 % 8) = [.v (.c 3), .v (.c 4)] := rfl
      rw [hsw, ite_eq_left (show 31 / 8 = 3 ∧ 31 % 8 = 7 by decide), ho]
      simp only [List.map_cons, List.map_nil, Tm.eval, List.getD_cons_zero, List.getD_cons_succ]
      rw [xh_cell (by omega), xh_cell (by omega), xRoot_canon, xh_root hv]

/-- Window `w`'s arm at its honest bits. -/
theorem xh_window (hv : Id.run (LeanXmss.Verification.verifyFields (m := Id) keccakF1600 pk m sig) = true)
    {w : ℕ} (hw : w < 4) :
    Cmd.SatList read (xHonest read pk m sig p) (xWindowArm w (xhWin sig w)) := by
  rw [xWindowArm, Cmd.satList_append, Cmd.satList_unroll]
  refine ⟨fun r _ hr => ⟨?_, trivial⟩, ?_, trivial⟩
  · have h := xh_node (read := read) (p := p) hv (z := 8 * w + r) (by omega)
    rw [show (8 * w + r) / 8 = w by omega, show (8 * w + r) % 8 = r by omega] at h
    rw [xNode_eq] at h ⊢
    exact keccak_sat (by simp [nodeIns, capZero]) (by
      have := nodeFlags (w := w) (b := xhWin sig w) hr
      unfold nodeOuts; split <;> simp [keccakOutCount, this.2.2.2.1, this.2.2.2.2.2.2.1]) h
  · show (xHonest read pk m sig p (.his w)) = (hisTerm w (xhWin sig w)).eval (xHonest read pk m sig p)
    rw [xHonest, xh_his_pin sig hw, hisTerm]
    split_ifs <;> rfl

/-- **`verify_lean_xmss`'s commands hold of the honest words** on a memory holding its first `256`
words and the claim at `p`, when `sig` verifies `m` under `pk`; the signature's values fit their
rows. -/
theorem xmssRef_honest (hm : ∀ i < 256, (read (addressOfIndex i)).isSome = true)
    (hc : XClaimAt read p (Node.LeanXmssClaim.toClaim (pk.toPublicKey, m)))
    (hv : Id.run (LeanXmss.Verification.verifyFields (m := Id) keccakF1600 pk m sig) = true) :
    Cmd.SatList read (xHonest read pk m sig p) xmssRef ∧ XFits (xHonest read pk m sig p) (xhVals sig) := by
  have hpad := xh_pad (read := read) (pk := pk) (m := m) (sig := sig) (p := p)
  refine ⟨?_, xh_dig, fun i hi h3 => ?_, fun z hz => ?_⟩
  · simp only [xmssRef, Cmd.satList_append]
    refine ⟨⟨⟨?_, ?_⟩, xh_leaf⟩, ?_⟩
    · simp only [xPrologue, Cmd.satList_append, Cmd.satList_cons, Cmd.satList_unroll]
      refine ⟨⟨hc.1, hc.2, xh_claimRow, hpad.1, hpad.2, keccak_sat rfl rfl xh_dig, trivial⟩,
        fun g _ _ => ⟨range_honest hm (xhByte_lt g) rfl rfl rfl rfl, trivial⟩⟩
    · simp only [xGroups, Cmd.satList_append, Cmd.satList_unroll, Cmd.satList_cons]
      refine ⟨fun g _ hg => ⟨(Cmd.satArms_iff 0 _).mpr ⟨xhByte pk m sig g, by simpa using xhByte_lt g,
        by rw [Nat.zero_add]; exact gen_pow_eq_ofK _, by simpa using xh_group hg⟩, trivial⟩,
        rfl, rfl, xhProd_target pk m sig hv, trivial⟩
    · rw [Cmd.satList_unroll]
      intro w _ hw
      simp only [xWindow, Cmd.satList_cons]
      refine ⟨range_honest hm (xhWin_lt w) rfl rfl rfl rfl, (Cmd.satArms_iff 0 _).mpr ⟨xhWin sig w,
        by simpa using xhWin_lt w, by rw [Nat.zero_add]; exact gen_pow_eq_ofK _, by simpa using xh_window hv hw⟩,
        trivial⟩
  · unfold xChainCmd
    rw [xh_arm, xh_digitEq] at *
    exact (xh_chain hi).2 h3
  · unfold xNodeCmd
    rw [xh_winArm]
    exact xh_node hv hz

end Sat

end
end LeanVM.Guest.B1.Sig
