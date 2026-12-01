module

public import X86.Pilot.NC33Model
public import X86.Pilot.DispatchView

/-!
# `Lanes::fold`'s chunk values over explicit inputs

`NC33Model.outV` reads its inputs through the task's closure. `val` is the same value over the lanes' words `lw`,
the stride `S`, `alpha` and `beta`, and a memory (`outV_eq`); it depends on the memory only through the lane buffer
and `x_at`'s table (`val_congr`), so `Lanes::fold` states its chunks over its own entry.
-/

namespace X86.Pilot.FoldDispVal

open X86 X86.Sym X86.Pilot.NC33Model X86.Pilot.DispatchKit
open X86.Pilot.XmulXAt (hAt xAt tz mulF64 ctz_lt)
open X86.Pilot.XmulXAtF128 (hAt2 xAt2 xor2)

@[expose] public section

/-- Lanes `2 m` and `2 m + 1` of chunk `i`, over `F128` and over `F64`. -/
def flv (lw : Nat → BitVec 64) (S i : Nat) : BitVec 64 × BitVec 64 :=
  rowA (lw 8) (lw 16) (lw 32) (BitVec.ofNat 64 (2 * (8 * i / S)))
def glv (lw : Nat → BitVec 64) (S i : Nat) : BitVec 64 × BitVec 64 :=
  rowA (lw 8) (lw 16) (lw 32) (BitVec.ofNat 64 (2 * (8 * i / S) + 1))
def fl8v (lw : Nat → BitVec 64) (S i : Nat) : BitVec 64 × BitVec 64 :=
  row8A (lw 16) (lw 24) (lw 32) (BitVec.ofNat 64 (2 * (8 * i / S)))
def gl8v (lw : Nat → BitVec 64) (S i : Nat) : BitVec 64 × BitVec 64 :=
  row8A (lw 16) (lw 24) (lw 32) (BitVec.ofNat 64 (2 * (8 * i / S) + 1))

/-- `self` is `Lanes::Stack`; its lane buffer and the buffer's bytes. -/
def stkv (lw : Nat → BitVec 64) : Bool := lw 0 == BitVec.ofNat 64 18446744073709551615
def vPv (lw : Nat → BitVec 64) : BitVec 64 := if stkv lw then lw 16 else lw 8
def vNv (lw : Nat → BitVec 64) : Nat := if stkv lw then 8 * (lw 24).toNat else 16 * (lw 16).toNat

section
variable [XHostV]

/-- **Limb `c` of coefficient `e` of chunk `i`.** -/
def val (d : DataMem) (lw : Nat → BitVec 64) (S : Nat) (a b : BitVec 64 × BitVec 64) (i e c : Nat) : BitVec 64 :=
  if stkv lw then
    fold64 a b (hAt d (fl8v lw S i).1 (fl8v lw S i).2.toNat (8 * i % S + e))
      (xAt d (fl8v lw S i).1 (fl8v lw S i).2.toNat XT (BitVec.ofNat 64 (8 * i % S + e)))
      (hAt d (gl8v lw S i).1 (gl8v lw S i).2.toNat (8 * i % S + e)) c
  else
    fold128 a b (hAt2 d (flv lw S i).1 (flv lw S i).2.toNat (8 * i % S + e))
      (xAt2 d (flv lw S i).1 (flv lw S i).2.toNat XT (BitVec.ofNat 64 (8 * i % S + e)))
      (hAt2 d (glv lw S i).1 (glv lw S i).2.toNat (8 * i % S + e)) c

/-- `val` reads `self`'s words 0, 8, 16, 24 and 32 only. -/
theorem val_lw {d : DataMem} {lw lw' : Nat → BitVec 64} {S : Nat} {a b : BitVec 64 × BitVec 64} {i e c : Nat}
    (h0 : lw 0 = lw' 0) (h8 : lw 8 = lw' 8) (h16 : lw 16 = lw' 16) (h24 : lw 24 = lw' 24) (h32 : lw 32 = lw' 32) :
    val d lw S a b i e c = val d lw' S a b i e c := by
  unfold val stkv flv glv fl8v gl8v
  rw [h0, h8, h16, h24, h32]

theorem outV_eq (m : MachineData) (i e c : Nat) :
    outV m i e c = val m.dmem (lw m) (Sn m) (pr m.dmem (alP m) e) (pr m.dmem (beP m) e) i e c := rfl

end

/-! ## Congruence -/

section
variable {d d' : DataMem}

/-- A row inside its buffer of `vl` elements of `w` bytes, as the binary checks it. -/
theorem row_in {v vl n l : BitVec 64} {w : Nat} (hw : 0 < w) (hv : NoWrap v (w * vl.toNat)) (hb : bad vl n l = false)
    (hn : 0 < n.toNat) :
    (v + BitVec.ofNat 64 (w * (l * n).toNat)).toNat = v.toNat + w * (l * n).toNat ∧
      w * (l * n).toNat + w * n.toNat ≤ w * vl.toNat := by
  unfold bad at hb
  simp only [Bool.or_eq_false_iff, BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hb
  obtain ⟨h1, h2⟩ := hb
  have e1 : (l + 1) * n = l * n + n := by rw [BitVec.add_mul]; simp
  rw [e1, BitVec.toNat_add] at h1 h2
  have hL := (l * n).isLt
  have hN := n.isLt
  have hs : (l * n).toNat + n.toNat < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hs] at h2
  have hle : w * ((l * n).toNat + n.toNat) ≤ w * vl.toNat := Nat.mul_le_mul_left _ h2
  rw [Nat.mul_add] at hle
  have hwn : 0 < w * n.toNat := Nat.mul_pos hw hn
  unfold NoWrap at hv
  exact ⟨toNat_add_ofNat _ _ (by omega), hle⟩

/-- `hAt2` reads its slice only. -/
theorem hAt2_congr {P : BitVec 64} {len i : Nat} (hn : NoWrap P (16 * len))
    (h : ∀ p, InRange P (16 * len) p → d'.get? p = d.get? p) : hAt2 d' P len i = hAt2 d P len i := by
  unfold hAt2
  by_cases hi : i < len
  · simp only [hi, ↓reduceIte, Prod.mk.injEq]
    exact ⟨word_of_agree hn (by omega) h, word_of_agree hn (by omega) h⟩
  · simp only [hi, ↓reduceIte]

theorem hAt_congr {P : BitVec 64} {len i : Nat} (hn : NoWrap P (8 * len))
    (h : ∀ p, InRange P (8 * len) p → d'.get? p = d.get? p) : hAt d' P len i = hAt d P len i := by
  unfold hAt
  by_cases hi : i < len
  · simp only [hi, ↓reduceIte]
    exact word_of_agree hn (by omega) h
  · simp only [hi, ↓reduceIte]

theorem tword_congr {T : BitVec 64} (hn : NoWrap T 1536) (h : ∀ p, InRange T 1536 p → d'.get? p = d.get? p)
    {c : BitVec 64} (hc : c ≠ 0) :
    word d' (T + BitVec.ofNat 64 (1024 + 8 * tz c)) = word d (T + BitVec.ofNat 64 (1024 + 8 * tz c)) := by
  have := ctz_lt hc
  exact word_of_agree hn (by omega) h

theorem xAt2_congr {P T c : BitVec 64} {len : Nat} (hn : NoWrap P (16 * len))
    (h : ∀ p, InRange P (16 * len) p → d'.get? p = d.get? p) (hT : NoWrap T 1536)
    (hx : ∀ p, InRange T 1536 p → d'.get? p = d.get? p) : xAt2 d' P len T c = xAt2 d P len T c := by
  unfold xAt2
  by_cases h0 : c = 0
  · simp only [h0, ↓reduceIte]
  · simp only [h0, ↓reduceIte, hAt2_congr hn h, tword_congr hT hx h0]

theorem xAt_congr {P T c : BitVec 64} {len : Nat} (hn : NoWrap P (8 * len))
    (h : ∀ p, InRange P (8 * len) p → d'.get? p = d.get? p) (hT : NoWrap T 1536)
    (hx : ∀ p, InRange T 1536 p → d'.get? p = d.get? p) : xAt d' P len T c = xAt d P len T c := by
  unfold xAt
  by_cases h0 : c = 0
  · simp only [h0, ↓reduceIte]
  · simp only [h0, ↓reduceIte, hAt_congr hn h, tword_congr hT hx h0]

/-- A row's slice: inside the buffer, or empty. -/
theorem rowA_sub {v vl n l : BitVec 64} (hv : NoWrap v (16 * vl.toNat))
    (h : ∀ p, InRange v (16 * vl.toNat) p → d'.get? p = d.get? p) :
    NoWrap (rowA v vl n l).1 (16 * (rowA v vl n l).2.toNat) ∧
      ∀ p, InRange (rowA v vl n l).1 (16 * (rowA v vl n l).2.toNat) p → d'.get? p = d.get? p := by
  unfold rowA
  cases hb : bad vl n l
  · rcases Nat.eq_zero_or_pos n.toNat with hn | hn
    · simp only [Bool.false_eq_true, ↓reduceIte, hn, Nat.mul_zero]
      refine ⟨by unfold NoWrap; omega, fun p hp ↦ ?_⟩
      unfold InRange at hp
      simp at hp
    obtain ⟨e1, e2⟩ := row_in (w := 16) (by decide) hv hb hn
    have hsh : (l * n) <<< 4 = BitVec.ofNat 64 (16 * (l * n).toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
      omega
    simp only [Bool.false_eq_true, ↓reduceIte, hsh]
    have hv' := hv
    unfold NoWrap at hv'
    refine ⟨by unfold NoWrap; rw [e1]; omega, fun p hp ↦ h p ?_⟩
    rw [inRange_iff (by rw [e1]; omega), e1] at hp
    rw [inRange_iff hv']
    omega
  · simp only [↓reduceIte]
    refine ⟨by unfold NoWrap; simp, fun p hp ↦ ?_⟩
    unfold InRange at hp
    simp at hp

theorem row8A_sub {v vl n l : BitVec 64} (hv : NoWrap v (8 * vl.toNat))
    (h : ∀ p, InRange v (8 * vl.toNat) p → d'.get? p = d.get? p) :
    NoWrap (row8A v vl n l).1 (8 * (row8A v vl n l).2.toNat) ∧
      ∀ p, InRange (row8A v vl n l).1 (8 * (row8A v vl n l).2.toNat) p → d'.get? p = d.get? p := by
  unfold row8A
  cases hb : bad vl n l
  · rcases Nat.eq_zero_or_pos n.toNat with hn | hn
    · simp only [Bool.false_eq_true, ↓reduceIte, hn, Nat.mul_zero]
      refine ⟨by unfold NoWrap; omega, fun p hp ↦ ?_⟩
      unfold InRange at hp
      simp at hp
    obtain ⟨e1, e2⟩ := row_in (w := 8) (by decide) hv hb hn
    have hsh : l * n * 8 = BitVec.ofNat 64 (8 * (l * n).toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, show (8 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat]
      omega
    simp only [Bool.false_eq_true, ↓reduceIte, hsh]
    have hv' := hv
    unfold NoWrap at hv'
    refine ⟨by unfold NoWrap; rw [e1]; omega, fun p hp ↦ h p ?_⟩
    rw [inRange_iff (by rw [e1]; omega), e1] at hp
    rw [inRange_iff hv']
    omega
  · simp only [↓reduceIte]
    refine ⟨by unfold NoWrap; simp, fun p hp ↦ ?_⟩
    unfold InRange at hp
    simp at hp

variable [XHostV]

/-- **`val` reads the lane buffer and `x_at`'s table only.** -/
theorem val_congr {lw : Nat → BitVec 64} {S : Nat} {a b : BitVec 64 × BitVec 64} {i e c : Nat}
    (hv : NoWrap (vPv lw) (vNv lw)) (hav : ∀ p, InRange (vPv lw) (vNv lw) p → d'.get? p = d.get? p)
    (hx : NoWrap XT 1536) (hax : ∀ p, InRange XT 1536 p → d'.get? p = d.get? p) :
    val d' lw S a b i e c = val d lw S a b i e c := by
  unfold val
  unfold vPv vNv at hv hav
  cases hs : stkv lw
  · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hv hav ⊢
    obtain ⟨n1, a1⟩ := rowA_sub (n := lw 32) (l := BitVec.ofNat 64 (2 * (8 * i / S))) hv hav
    obtain ⟨n2, a2⟩ := rowA_sub (n := lw 32) (l := BitVec.ofNat 64 (2 * (8 * i / S) + 1)) hv hav
    unfold flv glv
    rw [hAt2_congr n1 a1, xAt2_congr n1 a1 hx hax, hAt2_congr n2 a2]
  · simp only [hs, ↓reduceIte] at hv hav ⊢
    obtain ⟨n1, a1⟩ := row8A_sub (n := lw 32) (l := BitVec.ofNat 64 (2 * (8 * i / S))) hv hav
    obtain ⟨n2, a2⟩ := row8A_sub (n := lw 32) (l := BitVec.ofNat 64 (2 * (8 * i / S) + 1)) hv hav
    unfold fl8v gl8v
    rw [hAt_congr n1 a1, xAt_congr n1 a1 hx hax, hAt_congr n2 a2]

end

end

end X86.Pilot.FoldDispVal
