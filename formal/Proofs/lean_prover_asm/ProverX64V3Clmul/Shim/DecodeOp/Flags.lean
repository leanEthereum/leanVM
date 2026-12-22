module

public import ProverX64V3Clmul.Shim.DecodeOp.Spec
import ProverAsm.Heavy
public meta import ProverX64V3Clmul.Shim.DecodeOp.Spec

/-!
# `decode_op`'s `KECCAK` flag word

`decodeFlags` (the model) on the flag word `w`, and `flagsOkBV` (the test `decode_op` computes on
the word as a 64-bit value): `decodeFlags w` is the flags `bitsOf w` exactly when `flagsOkBV` holds,
else `badInput` (`decodeFlags_spec`). Below `2 ^ 13` by enumeration (`flags_small`); from `2 ^ 13`
on both fail, `KeccakFlags::word` being below `2 ^ 13` (`word_lt`).
-/

namespace ProverX64V3Clmul.Shim.DecodeOp

open ProverAsm.Model.Shim (decodeFlags RustFlags keccakFlagsAreValid badInput)
open ProverAsm.Model.Execute (Op)

@[expose] public section

/-- The placed-write byte of a flag word: bits `5` to `12`. -/
def pByte (x : BitVec 64) : BitVec 8 := ((x.setWidth 32) >>> 5).setWidth 8

/-- **The flag word's test**: no bit from `13` on, the placed byte `0` or a power of two, one write
mode, `outOdd` only with `state`, `val` only without `odd`. -/
def flagsOkBV (x : BitVec 64) : Bool :=
  let p := pByte x
  x.ult 8192 && (p == 0 || p &&& (p - 1) == 0) &&
    ((if p == 0 then 0#2 else 1#2) + (if x.getLsbD 3 then 1#2 else 0#2) +
      (if x.getLsbD 4 then 1#2 else 0#2) == 1#2) &&
    !(x.getLsbD 1 && !x.getLsbD 3) && !(x.getLsbD 0 && x.getLsbD 2)

/-- The placed write's cell: the index of the placed byte's bit. -/
def placeOf (w : Nat) : Option (Fin 8) :=
  (List.finRange 8).find? fun t ↦ w / 32 % 256 == 2 ^ t.val

/-- The flag bits of a word. -/
def bitsOf (w : Nat) : LeanVM.Semantics.KeccakFlagBits :=
  { odd := w.testBit 0, outOdd := w.testBit 1, val := w.testBit 2, state := w.testBit 3,
    two := w.testBit 4, place := placeOf w }

/-- `decodeFlags w` is `bitsOf w` exactly when the test holds, else `badInput`. -/
def flagsSpec (w : Nat) : Bool :=
  match decodeFlags w with
  | .ok f => flagsOkBV (BitVec.ofNat 64 w) && f.toKeccakFlagBits == bitsOf w
  | .error e => !flagsOkBV (BitVec.ofNat 64 w) && e == badInput

/-- A property of the `2 ^ 13` flag words, as `64` blocks of `128`: the kernel's check of a bounded
`∀` recurses once per value, too deep for `2 ^ 13`. -/
theorem forall_lt_8192 {P : Nat → Prop} (h : ∀ hi < 64, ∀ lo < 128, P (128 * hi + lo)) :
    ∀ n < 8192, P n := fun n hn ↦ by
  have h' := h (n / 128) (by omega) (n % 128) (Nat.mod_lt _ (by decide))
  rwa [Nat.div_add_mod] at h'

theorem flags_small : ∀ w < 8192, flagsSpec w = true := forall_lt_8192 (by heavy_decide)

theorem ite_some {c : Bool} {a v : Nat} (h : (if c = true then some a else none) = some v) :
    c = true ∧ a = v := by
  revert h
  cases c <;> simp

/-- `KeccakFlags::word` is below `2 ^ 13`. -/
theorem word_lt {f : RustFlags} {v : Nat} (h : f.word = some v) : v < 8192 := by
  have fin : ∀ x, (if keccakFlagsAreValid x = true then some x else none) = some v → v < 8192 :=
    fun x hx ↦ by
      obtain ⟨hv, rfl⟩ := ite_some hx
      unfold keccakFlagsAreValid at hv
      simp only [Bool.and_eq_true, beq_iff_eq, Nat.shiftRight_eq_div_pow] at hv
      have := hv.1.1.1
      omega
  unfold RustFlags.word at h
  cases hp : f.place with
  | none =>
    simp only [hp, bind, Option.bind_some] at h
    exact fin _ h
  | some o =>
    simp only [hp, bind] at h
    split at h
    · simp only [Option.bind_some] at h
      exact fin _ h
    · simp at h

theorem decodeFlags_big {w : Nat} (hw : 8192 ≤ w) : decodeFlags w = .error badInput := by
  have key : ∀ pl : Option Nat,
      (⟨w.testBit 0, w.testBit 1, w.testBit 2, w.testBit 3, w.testBit 4, pl⟩ : RustFlags).word ≠
        some w := fun pl h ↦ by
    have := word_lt h
    omega
  unfold decodeFlags
  dsimp only
  split
  · simp only [bind, Except.bind, pure, Except.pure, ne_eq, key, not_false_eq_true, ↓reduceIte,
      throw, throwThe, MonadExceptOf.throw]
  · split <;> simp only [bind, Except.bind, pure, Except.pure, ne_eq, key, not_false_eq_true,
      ↓reduceIte, throw, throwThe, MonadExceptOf.throw]

theorem decodeFlags_spec {w : Nat} (hw : w < 2 ^ 64) : flagsSpec w = true := by
  rcases Nat.lt_or_ge w 8192 with h | h
  · exact flags_small w h
  · have hf : flagsOkBV (BitVec.ofNat 64 w) = false := by
      cases hfl : flagsOkBV (BitVec.ofNat 64 w)
      · rfl
      · unfold flagsOkBV at hfl
        simp only [Bool.and_eq_true] at hfl
        have := hfl.1.1.1.1
        rw [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw] at this
        simp at this
        omega
    unfold flagsSpec
    rw [decodeFlags_big h]
    simp [hf]

/-- **Bad flags**: the test failing, `decodeFlags` fails with `badInput`. -/
theorem decodeFlags_bad {w : Nat} (hw : w < 2 ^ 64) (h : flagsOkBV (BitVec.ofNat 64 w) = false) :
    decodeFlags w = .error badInput := by
  have hs := decodeFlags_spec hw
  unfold flagsSpec at hs
  split at hs
  · simp [h] at hs
  · rename_i e he
    simp only [Bool.and_eq_true, beq_iff_eq] at hs
    rw [he, hs.2]

/-- **Good flags**: the test holding, `decodeFlags` gives the word's bits. -/
theorem decodeFlags_good {w : Nat} (hw : w < 2 ^ 64) (h : flagsOkBV (BitVec.ofNat 64 w) = true) :
    ∃ f, decodeFlags w = .ok f ∧ f.toKeccakFlagBits = bitsOf w := by
  have hs := decodeFlags_spec hw
  unfold flagsSpec at hs
  split at hs
  · rename_i f hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hs
    exact ⟨f, hf, hs.2⟩
  · simp [h] at hs

/-! ## `decodeOp` on `KECCAK` -/

/-- `KECCAK` failing: bad flags or an offset past `2 ^ 32`. -/
theorem decodeOp_keccak_bad (w : Nat → Nat) (h0 : w 0 = 5) (hw : w 11 < 2 ^ 64)
    (hb : ProverAsm.Model.Shim.decodeFlags (w 11) = .error badInput ∨ 2 ^ 32 ≤ w 1 ∨
      2 ^ 32 ≤ w 2 ∨ 2 ^ 32 ≤ w 3 ∨ 2 ^ 32 ≤ w 4 ∨ 2 ^ 32 ≤ w 5 ∨ 2 ^ 32 ≤ w 6 ∨ 2 ^ 32 ≤ w 7 ∨
      2 ^ 32 ≤ w 8 ∨ 2 ^ 32 ≤ w 9 ∨ 2 ^ 32 ≤ w 10) :
    ProverAsm.Model.Shim.decodeOp ((List.range 12).map w) = .error badInput := by
  have herr : ∀ e, ProverAsm.Model.Shim.decodeFlags (w 11) = .error e → e = badInput := fun e he ↦ by
    have hs := decodeFlags_spec hw
    unfold flagsSpec at hs
    rw [he] at hs
    simp only [Bool.and_eq_true, beq_iff_eq] at hs
    exact hs.2
  simp only [ProverAsm.Model.Shim.decodeOp, getD_rec w (show 0 < 12 by decide), h0]
  rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  · simp [hb, error_bind]
  all_goals
    simp only [Nat.reducePow] at hb
    cases hd : ProverAsm.Model.Shim.decodeFlags (w 11) with
    | error e => simp [hd, error_bind, herr e hd]
    | ok f => simp [hd, ok_bind, u32Of_bind, Nat.not_lt.mpr hb]

/-- `KECCAK` succeeding. -/
theorem decodeOp_keccak_good (w : Nat → Nat) (h0 : w 0 = 5) {f : LeanVM.Semantics.KeccakFlags}
    (hf : ProverAsm.Model.Shim.decodeFlags (w 11) = .ok f)
    (hj : w 1 < 2 ^ 32 ∧ w 2 < 2 ^ 32 ∧ w 3 < 2 ^ 32 ∧ w 4 < 2 ^ 32 ∧ w 5 < 2 ^ 32 ∧
      w 6 < 2 ^ 32 ∧ w 7 < 2 ^ 32 ∧ w 8 < 2 ^ 32 ∧ w 9 < 2 ^ 32 ∧ w 10 < 2 ^ 32) :
    ProverAsm.Model.Shim.decodeOp ((List.range 12).map w) =
      .ok (.keccak #v[w 1, w 2, w 3, w 4] (w 5) (w 6) (w 7) (w 8) #v[w 9, w 10] f) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hj
  simp only [Nat.reducePow] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  simp only [ProverAsm.Model.Shim.decodeOp, getD_rec w (show 0 < 12 by decide), h0]
  have hd12 : ((List.range 12).map w).drop 12 = [] := List.drop_eq_nil_of_le (by simp)
  simp [hf, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hd12,
    ProverAsm.Model.Shim.u32Of]

end

end ProverX64V3Clmul.Shim.DecodeOp
