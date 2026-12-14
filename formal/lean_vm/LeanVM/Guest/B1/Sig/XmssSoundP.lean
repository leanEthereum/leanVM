/-
  LeanVM.Guest.B1.Sig.XmssSoundP

  leanXMSS's soundness, the prologue and the digest: what the hinted words, the range rows, the
  claim's stores and the digest row of `verify_lean_xmss` establish.
-/

module

public import LeanVM.Guest.B1.Sig.XmssRef
public import LeanVM.Guest.B1.Sig.XmssDigest
public import LeanVM.Guest.B1.Sig.XmssWots
import Common.Codec
import LeanVM.Guest.GuestConst
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.Value.Tower
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# leanXMSS's prologue and digest

`xPrologue_sound`: the guest's hint `h` (thirteen words, `rnd[1]`, `edge`) is a `Hint` of numbers in
range, `signer`'s five cells hold the claim's cells, `edge[0]`, `edge[1]` are numbers below `2^64`,
`2^16`.

`xDigest_glue`: the digest row's two output cells hold the first `20` bytes of Keccak-256 of the
digest input `R ‖ P ‖ root ‖ FRAME ‖ M ‖ BE_32(e)`.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
  LeanVM.Guest.Value LeanVM.Guest.Value.Keccak LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier

@[expose] public section

/-! ## Words of numbers -/

/-- **A word of `K`** is the word of a number below `2^64`. -/
theorem isInK_word {x : E} (hx : IsInK x) : ∃ n < 2 ^ 64, x = word n 0 := by
  obtain ⟨h1, h2⟩ := hx
  refine ⟨kToNat (x.limb 0), kToNat_lt _, ?_⟩
  rw [eq_ofLimbs_of_limb2 h2, h1]
  show _ = E.ofLimbs (K.ofBits (kToNat (x.limb 0))) (K.ofBits 0) (K.ofBits 0)
  rw [ofBits_kToNat, K.ofBits_zero]

/-- `y` times the word of `b` has limb `1` the number `b`. -/
theorem y_word_limb1 (b : ℕ) : (y * word b 0).limb 1 = K.ofBits b := by
  rw [mul_comm, show word b 0 = E.ofLimbs (K.ofBits b) 0 0 by rw [word, K.ofBits_zero],
    ofLimbs_mul_y]
  simp

/-- A number whose word's limb `1` has zero bits `16` and up is below `2^16`. -/
theorem lt_of_shift {g : ℕ} (hg : g < 2 ^ 64) (h : (K.ofBits g).lane >>> 16 = 0) : g < 2 ^ 16 := by
  have e := congrArg UInt64.toNat h
  rw [UInt64.toNat_shiftRight] at e
  have hk : (K.ofBits g).lane.toNat = g := by
    have := kToNat_ofBits g
    rw [Nat.mod_eq_of_lt hg] at this
    exact this
  rw [hk] at e
  have : (16 : UInt64).toNat % 64 = 16 := rfl
  rw [this, Nat.shiftRight_eq_div_pow] at e
  rcases Nat.div_eq_zero_iff.mp e with h | h
  · simp at h
  · exact h


/-! ## The prologue -/

/-- **A `range_row`'s command** as the compiler folds it (`xRangeRow`): the slots' second cells are
canonical with zero top limbs, and `y` times the `u16` cell has limb `1` below `2^16`. -/
theorem xRangeRow_sat {rd : Reader} {ρ : XName → E} {ua ub : Tm XName} {u16 : Option (Tm XName)}
    {outs : List (Tm XName)} (h : (xRangeRow ua ub u16 outs).Sat rd ρ) :
    SlotTail (ua.eval ρ) ∧ SlotTail (ub.eval ρ) ∧
      (∀ t, u16 = some t → ((y * t.eval ρ).limb 1).lane >>> 16 = 0) ∧ (ua.eval ρ).limb 2 = 0 ∧
      (ub.eval ρ).limb 2 = 0 := by
  have hh : KeccakHolds (thFlags 0) _ (outs.map (Tm.eval ρ)) := h.2.2
  cases u16 with
  | none =>
    have := rangeRow_facts (u16 := 0) (u48 := 0) (ua := ua.eval ρ) (ub := ub.eval ρ) (by
      rw [mul_zero, mul_zero]; exact hh)
    exact ⟨this.1, this.2.1, fun t ht => by simp at ht, this.2.2.2.2.1, this.2.2.2.2.2.1⟩
  | some t =>
    have := rangeRow_facts (u16 := t.eval ρ) (u48 := 0) (ua := ua.eval ρ) (ub := ub.eval ρ) (by
      rw [mul_zero]; exact hh)
    exact ⟨this.1, this.2.1, fun t' ht => by cases ht; exact this.2.2.1, this.2.2.2.2.1,
      this.2.2.2.2.2.1⟩

/-- The hint's numbers from the words' ones. -/
def hintOf (p : ℕ → ℕ) (rt l0 l1 : ℕ) (m : ℕ → ℕ) : Hint := ⟨p, rt, l0, l1, m⟩

/-- **The prologue**: the hinted words are in `K`, the four range rows bound `h[0..6]` and `rnd[1]`
below `2^32` and `edge[1]` below `2^16`, and the five stores put the claim's cells at `signer`. The
hint is the `Hint` of those numbers. -/
theorem xPrologue_sound {rd : Reader} {ρ : XName → E} (hK : Cmd.SatList rd ρ xInK)
    (hR : Cmd.SatList rd ρ xRanges) (hC : Cmd.SatList rd ρ xClaim) :
    ∃ (h : Hint) (rn : ℕ), h.Ok ∧ h.Words (fun i => ρ (.h i)) (ρ (.rnd 1)) rn ∧ rn < 2 ^ 32 ∧
      (∀ i < 5, LoadHolds rd (ρ .signer) i (h.claimCells.getD i 0)) ∧
      ∃ g0 g1 : ℕ, g0 < 2 ^ 64 ∧ g1 < 2 ^ 16 ∧ ρ (.edge 0) = word g0 0 ∧ ρ (.edge 1) = word g1 0 := by
  simp only [xInK, xRanges, Cmd.satList_append, Cmd.satList_unroll] at hK hR
  obtain ⟨hK6, hK12, hKe, -⟩ := hK
  have k0 := hK6 0 (by omega) (by omega)
  have k1 := hK6 1 (by omega) (by omega)
  have k2 := hK6 2 (by omega) (by omega)
  have k3 := hK6 3 (by omega) (by omega)
  have k4 := hK6 4 (by omega) (by omega)
  have k5 := hK6 5 (by omega) (by omega)
  simp only [Cmd.SatList, Cmd.Sat, Tm.eval, and_true] at k0 k1 k2 k3 k4 k5 hK12 hKe
  obtain ⟨r1, r2, r3, r4, -⟩ := hR
  have r1 := xRangeRow_sat r1
  have r2 := xRangeRow_sat r2
  have r3 := xRangeRow_sat r3
  have r4 := xRangeRow_sat r4
  simp only [Tm.eval] at r1 r2 r3 r4
  obtain ⟨t0, t1, s16, z0, z1⟩ := r1
  obtain ⟨t2, t3, -, z2, z3⟩ := r2
  obtain ⟨t4, t5, -, z4, z5⟩ := r3
  obtain ⟨t6, -, -, z6, -⟩ := r4
  have s16 := s16 _ rfl
  simp only [Tm.eval] at s16
  obtain ⟨n0, hn0, e0⟩ := slotTail_word t0 z0
  obtain ⟨n1, hn1, e1⟩ := slotTail_word t1 z1
  obtain ⟨n2, hn2, e2⟩ := slotTail_word t2 z2
  obtain ⟨n3, hn3, e3⟩ := slotTail_word t3 z3
  obtain ⟨n4, hn4, e4⟩ := slotTail_word t4 z4
  obtain ⟨n5, hn5, e5⟩ := slotTail_word t5 z5
  obtain ⟨rn, hrn, er⟩ := slotTail_word t6 z6
  obtain ⟨l0, hl0, e6⟩ := isInK_word k3.1
  obtain ⟨l1, hl1, e7⟩ := isInK_word k3.2
  obtain ⟨m0, hm0, e8⟩ := isInK_word k4.1
  obtain ⟨m1, hm1, e9⟩ := isInK_word k4.2
  obtain ⟨m2, hm2, e10⟩ := isInK_word k5.1
  obtain ⟨m3, hm3, e11⟩ := isInK_word k5.2
  obtain ⟨m4, hm4, e12⟩ := isInK_word hK12.1
  obtain ⟨g0, hg0, eg0⟩ := isInK_word hKe.1
  obtain ⟨g1, hg1, eg1⟩ := isInK_word hKe.2
  rw [eg1, y_word_limb1] at s16
  have hg16 := lt_of_shift hg1 s16
  let h : Hint := ⟨fun i => [n0, n1, n2, n3, n4].getD i 0, n5, l0, l1, fun i => [m0, m1, m2, m3, m4].getD i 0⟩
  have ho : h.Ok := by
    refine ⟨fun i hi => ?_, hn5, hl0, hl1, fun i hi => ?_⟩
    · interval_cases i <;> assumption
    · interval_cases i <;> assumption
  have hw : h.Words (fun i => ρ (.h i)) (ρ (.rnd 1)) rn := by
    refine ⟨fun i hi => ?_, e5, e6, e7, fun i hi => ?_, er⟩
    · interval_cases i <;> assumption
    · interval_cases i <;> assumption
  refine ⟨h, rn, ho, hw, hrn, ?_, g0, g1, hg0, hg16, eg0, eg1⟩
  obtain ⟨c0, c1, c2, c3, c4, -⟩ := hC
  have hs := hw.gsig_eq ho
  intro i hi
  rw [← hs]
  interval_cases i
  exacts [c0, c1, c2, c3, c4]


/-! ## The digest -/

/-- `a + x^8 c`, with `a = 256 c + b`, is the word of the byte `b`: the high part cancels in
characteristic two. -/
theorem word_byte {a b c : ℕ} (hb : b < 256) (hc : c < 2 ^ 32) (ha : a = 2 ^ 8 * c + b) :
    word a 0 + word (2 ^ 8) 0 * word c 0 = word b 0 := by
  rw [word_two_pow_mul (by omega), word_add_word, Nat.xor_zero, ha, ← two_pow_mul_xor (s := 8) hb,
    Nat.xor_comm (2 ^ 8 * c) b, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-- `FRAME`'s cells, as the guest's constants. -/
theorem frame0_word : wordN (guest_const% LX_FRAME0) = word (2 ^ 32 * 1701581312) 0 := by
  norm_num [wordN]

theorem frame_cell : wordN (guest_const% LX_FRAME) =
    cellOf 7510406945838755425 3474018400290157107 := by
  norm_num [wordN, cellOf, word, K.ofBits_zero]

/-- **The digest row**: the two cells `digest[0..2]` hold the first `20` bytes of Keccak-256 of the
digest input, `R ‖ P ‖ root ‖ FRAME ‖ M ‖ BE_32(e)`, with `R` the cell `rnd[0]`'s bytes then the
word `rnd[1]`'s four. The index's bytes are the `his` words'. -/
theorem xDigest_glue {rd : Reader} {ρ : XName → E} {h : Hint} {rn e : ℕ}
    (hw : h.Words (fun i => ρ (.h i)) (ρ (.rnd 1)) rn) (ho : h.Ok) (hrn : rn < 2 ^ 32)
    (he : e < 2 ^ 32) (hhis : ∀ k < 4, ρ (.his k) = word (e / 2 ^ (8 * k)) 0)
    {P : HashSig.PublicParameter} {root : HashSig.Digest} {msg : HashSig.Message}
    (hP : HashSig.littleEndianBytes 20 P = h.pBytes)
    (hroot : HashSig.littleEndianBytes 20 root = h.rootBytes) (hM : msg.bytes.toList = h.msgBytes)
    {k : LeanXmss.LeafIndex} (hk : k.val = e) (hd : Cmd.SatList rd ρ [xDigCmd]) :
    slotValue (ρ (.dig 0)) (ρ (.dig 1)) =
      kHash (xDigestInput (cellBytes (ρ (.rnd 0)) ++ leBytes rn 4) h.pBytes h.rootBytes msg e) := by
  have hv : ∀ i, (fun i => ρ (.h i)) i = ρ (.h i) := fun _ => rfl
  have e1 : e % 256 < 256 := Nat.mod_lt _ (by norm_num)
  have h0 := hhis 0 (by norm_num)
  have h1 := hhis 1 (by norm_num)
  have h2 := hhis 2 (by norm_num)
  have h3 := hhis 3 (by norm_num)
  norm_num at h0 h1 h2 h3
  have xb0 : (xB 0).eval ρ = word (e % 256) 0 := by
    simp only [xB]
    simp only [show (0 : ℕ) ≠ 3 by norm_num, ite_false, Tm.eval, xHis, h0, h1]
    exact word_byte (Nat.mod_lt _ (by norm_num)) (by omega) (by omega)
  have xb1 : (xB 1).eval ρ = word (e / 256 % 256) 0 := by
    simp only [xB]
    simp only [show (1 : ℕ) ≠ 3 by norm_num, ite_false, Tm.eval, xHis, h1, h2]
    exact word_byte (Nat.mod_lt _ (by norm_num)) (by omega) (by omega)
  have xb2 : (xB 2).eval ρ = word (e / 65536 % 256) 0 := by
    simp only [xB]
    simp only [show (2 : ℕ) ≠ 3 by norm_num, ite_false, Tm.eval, xHis, h2, h3]
    exact word_byte (Nat.mod_lt _ (by norm_num)) (by omega) (by omega)
  have xb3 : (xB 3).eval ρ = word (e / 16777216 % 256) 0 := by
    simp only [xB, Tm.eval, ite_true, xHis, h3]
    congr 1
    omega
  have xt : xTail.eval ρ = word (tailNum (e % 256) (e / 256 % 256) (e / 65536 % 256)
      (e / 16777216 % 256)) 0 := by
    have h24 : word (2 ^ 24) 0 = word (2 ^ 8) 0 * word (2 ^ 16) 0 := by
      rw [word_two_pow_mul (by norm_num)]; norm_num
    rw [← tail_word (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
      (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)), h24]
    simp only [xTail, xPow, kn, Tm.eval, xb0, xb1, xb2, xb3]
    ring
  have hins : ([xRnd 0, xDg1, xDg2, xDg3, cn (guest_const% LX_FRAME), xDg5, xDg6, xDg7, kClose] ++
      zeroRun ++ zeroRun : List (Tm XName)).map (Tm.eval ρ) =
      digestWords (ρ (.rnd 0)) (gdg1 (fun i => ρ (.h i)) (ρ (.rnd 1))) (gdg2 fun i => ρ (.h i))
        (gdg3 (fun i => ρ (.h i)) (word (2 ^ 32 * 1701581312) 0))
        (cellOf 7510406945838755425 3474018400290157107) (gdg5 fun i => ρ (.h i))
        (gdg6 fun i => ρ (.h i)) (gdg7 (fun i => ρ (.h i)) (word (tailNum (e % 256) (e / 256 % 256)
          (e / 65536 % 256) (e / 16777216 % 256)) 0)) := by
    rw [← frame0_word, ← frame_cell, ← xt]
    rfl
  obtain ⟨-, -, hh⟩ := hd.1
  rw [hins] at hh
  obtain ⟨R, hR⟩ : ∃ R : HashSig.Randomizer,
      HashSig.littleEndianBytes 20 R = cellBytes (ρ (.rnd 0)) ++ leBytes rn 4 :=
    ⟨_, HashSig.littleEndianBytes_ofLittleEndianBytes (by simp)⟩
  have hk' : k.val = e % 256 + 256 * (e / 256 % 256) + 65536 * (e / 65536 % 256) +
      16777216 * (e / 16777216 % 256) := by omega
  have hh' := (xmssDigest_iff (f := 1701581312) (a := 7510406945838755425)
    (b := 3474018400290157107) (b0 := e % 256) (b1 := e / 256 % 256) (b2 := e / 65536 % 256)
    (b3 := e / 16777216 % 256) ho hw hrn (by norm_num) (by norm_num) (by norm_num)
    (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
    (Nat.mod_lt _ (by norm_num)) frame_numbers hR hP hroot hM hk'
    (outs := [ρ (.dig 0), ρ (.dig 1)])).mp hh
  have hin : xDigestInput (cellBytes (ρ (.rnd 0)) ++ leBytes rn 4) h.pBytes h.rootBytes msg e =
      LeanXmss.digestInput R P root msg k := by
    simp only [xDigestInput, LeanXmss.digestInput, hR, hP, hroot, hk]
  have hlen : (LeanXmss.digestInput R P root msg k).length < 136 := by
    simp [LeanXmss.digestInput, LeanXmss.framedMessage, LeanXmss.context, HashSig.littleEndianBytes,
      HashSig.bigEndian]
  have hs := kstep_eq_kHash (pre := []) (x := LeanXmss.digestInput R P root msg k) (by simpa using hlen)
  rw [slotValue, hh'.2.2, le20_messageDigest, hin]
  simpa [kstep] using hs

end
end LeanVM.Guest.B1.Sig
