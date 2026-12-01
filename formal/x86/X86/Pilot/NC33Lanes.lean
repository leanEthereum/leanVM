module

public import X86.Pilot.NC33Head

/-!
# `Lanes::fold`'s pool task: the lanes it reads

A lane `row` returns lies in `self`'s buffer, or is the empty slice at 8 (`rowA_sub`); the bytes the task only reads
stay the caller's (`roX`), so `x_at`'s and the coefficients' values over the machine at a call are the model's over the
entry (`xAt2_congr`, `xAt_congr`).
-/

namespace X86.Pilot.NC33Model

open X86.Sym X86.Code.F.New_call_e2812849 X86.Pilot.NC33Walks
open X86.Pilot.XmulXAt (hAt xAt tz)
open X86.Pilot.XmulXAtF128 (hAt2 xAt2)

@[expose] public section

/-- `row`'s slice: empty at 8, or inside `v`'s `vl` elements of `w` bytes. -/
theorem row_sub {v vl n l : BitVec 64} {w : Nat} (hw : 0 < w) (hv : v.toNat + w * vl.toNat ≤ 2 ^ 64)
    (hn : bad vl n l = false) :
    v.toNat ≤ (v + BitVec.ofNat 64 (w * (l * n).toNat)).toNat ∧
      (v + BitVec.ofNat 64 (w * (l * n).toNat)).toNat + w * n.toNat ≤ v.toNat + w * vl.toNat := by
  unfold bad at hn
  simp only [Bool.or_eq_false_iff, BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hn
  obtain ⟨h1, h2⟩ := hn
  have e : (l + 1) * n = l * n + n := by rw [BitVec.add_mul]; simp
  rw [e, BitVec.toNat_add] at h1 h2
  have ha := (l * n).isLt
  have hb := n.isLt
  have hab : (l * n).toNat + n.toNat < 2 ^ 64 := by
    apply Nat.lt_of_not_le
    intro hc
    rw [Nat.mod_eq_sub_mod hc, Nat.mod_eq_of_lt (by omega)] at h1
    omega
  rw [Nat.mod_eq_of_lt hab] at h1 h2
  have hle : w * ((l * n).toNat + n.toNat) ≤ w * vl.toNat := Nat.mul_le_mul_left _ h2
  rw [Nat.mul_add] at hle
  by_cases hn0 : n.toNat = 0
  · have : n = 0 := BitVec.eq_of_toNat_eq (by simpa using hn0)
    subst this
    simp <;> omega
  · have : 0 < w * n.toNat := Nat.mul_pos hw (by omega)
    rw [toNat_add_ofNat _ _ (by omega)]
    omega

theorem rowA_eq {v vl n l : BitVec 64} (hn : bad vl n l = false) :
    rowA v vl n l = (v + BitVec.ofNat 64 (16 * (l * n).toNat), n) := by
  unfold rowA
  rw [hn]
  simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, and_true]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem row8A_eq {v vl n l : BitVec 64} (hn : bad vl n l = false) :
    row8A v vl n l = (v + BitVec.ofNat 64 (8 * (l * n).toNat), n) := by
  unfold row8A
  rw [hn]
  simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, and_true]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 from rfl]
  omega

/-- A lane over `F128`: the empty slice, or inside `v`'s buffer. -/
theorem rowA_sub {v vl n l : BitVec 64} (hv : v.toNat + 16 * vl.toNat ≤ 2 ^ 64) :
    ((rowA v vl n l).1 = 8 ∧ (rowA v vl n l).2 = 0) ∨ (v.toNat ≤ (rowA v vl n l).1.toNat ∧
      (rowA v vl n l).1.toNat + 16 * (rowA v vl n l).2.toNat ≤ v.toNat + 16 * vl.toNat) := by
  cases hb : bad vl n l
  · rw [rowA_eq hb]
    exact .inr (row_sub (by decide) hv hb)
  · left
    unfold rowA
    rw [hb]
    exact ⟨rfl, rfl⟩

theorem row8A_sub {v vl n l : BitVec 64} (hv : v.toNat + 8 * vl.toNat ≤ 2 ^ 64) :
    ((row8A v vl n l).1 = 8 ∧ (row8A v vl n l).2 = 0) ∨ (v.toNat ≤ (row8A v vl n l).1.toNat ∧
      (row8A v vl n l).1.toNat + 8 * (row8A v vl n l).2.toNat ≤ v.toNat + 8 * vl.toNat) := by
  cases hb : bad vl n l
  · rw [row8A_eq hb]
    exact .inr (row_sub (by decide) hv hb)
  · left
    unfold row8A
    rw [hb]
    exact ⟨rfl, rfl⟩

section
variable [XHostV]

/-- A word inside a range the task only reads: the caller's. -/
theorem roX {m : MachineData} (hpre : Pre m) {i : Nat} (hi : i ≤ eOf m) {d : DataMem}
    (hf : SameOutside m.dmem d (Wr m i)) {a : BitVec 64} {n : Nat} (hnw : NoWrap a n) (ho : Apart a n (oA m) (oN m))
    (hk : Apart a n (T m) 1376) {x : BitVec 64} (h1 : a.toNat ≤ x.toNat) (h2 : x.toNat + 8 ≤ a.toNat + n) :
    word d x = word m.dmem x := by
  have hx : x = a + BitVec.ofNat 64 (x.toNat - a.toNat) := by
    apply BitVec.eq_of_toNat_eq
    unfold NoWrap at hnw
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  rw [hx]
  exact roW hpre hi hf hnw ho hk (by omega)

omit [XHostV] in
/-- `x_at` over `F128` reads only the lane and the table. -/
theorem xAt2_congr {d d' : DataMem} {P T : BitVec 64} {len : Nat}
    (hh : ∀ k, hAt2 d' P len k = hAt2 d P len k)
    (ht : ∀ t < 64, word d' (T + BitVec.ofNat 64 (1024 + 8 * t)) = word d (T + BitVec.ofNat 64 (1024 + 8 * t)))
    (c : BitVec 64) : xAt2 d' P len T c = xAt2 d P len T c := by
  unfold xAt2
  split
  · rfl
  · rename_i h0
    split
    · rw [hh, hh]
    · simp only [hh, ht _ (XmulXAt.ctz_lt h0)]

omit [XHostV] in
theorem xAt_congr {d d' : DataMem} {P T : BitVec 64} {len : Nat}
    (hh : ∀ k, hAt d' P len k = hAt d P len k)
    (ht : ∀ t < 64, word d' (T + BitVec.ofNat 64 (1024 + 8 * t)) = word d (T + BitVec.ofNat 64 (1024 + 8 * t)))
    (c : BitVec 64) : xAt d' P len T c = xAt d P len T c := by
  unfold xAt
  split
  · rfl
  · rename_i h0
    split
    · rw [hh, hh]
    · rw [hh, hh, ht _ (XmulXAt.ctz_lt h0)]

/-- `x_at`'s table: the caller's. -/
theorem xt_ro {m : MachineData} (hpre : Pre m) {i : Nat} (hi : i ≤ eOf m) {d : DataMem}
    (hf : SameOutside m.dmem d (Wr m i)) {t : Nat} (ht : t < 64) :
    word d (XT + BitVec.ofNat 64 (1024 + 8 * t)) = word m.dmem (XT + BitVec.ofNat 64 (1024 + 8 * t)) :=
  roW hpre hi hf hpre.xNw hpre.oX.symm hpre.xK (by omega)

/-- The `F128` lanes inside `self`'s buffer (`vP`, `vN`), or empty. -/
theorem fl_sub {m : MachineData} (hpre : Pre m) (hs : stk m = false) (l : BitVec 64) :
    ((rowA (lw m 8) (lw m 16) (lw m 32) l).1 = 8 ∧ (rowA (lw m 8) (lw m 16) (lw m 32) l).2 = 0) ∨
      ((vP m).toNat ≤ (rowA (lw m 8) (lw m 16) (lw m 32) l).1.toNat ∧
      (rowA (lw m 8) (lw m 16) (lw m 32) l).1.toNat + 16 * (rowA (lw m 8) (lw m 16) (lw m 32) l).2.toNat ≤
        (vP m).toNat + vN m) := by
  have hv := hpre.vNw
  unfold vP vN NoWrap at *
  rw [hs] at hv ⊢
  exact rowA_sub hv

theorem fl8_sub {m : MachineData} (hpre : Pre m) (hs : stk m = true) (l : BitVec 64) :
    ((row8A (lw m 16) (lw m 24) (lw m 32) l).1 = 8 ∧ (row8A (lw m 16) (lw m 24) (lw m 32) l).2 = 0) ∨
      ((vP m).toNat ≤ (row8A (lw m 16) (lw m 24) (lw m 32) l).1.toNat ∧
      (row8A (lw m 16) (lw m 24) (lw m 32) l).1.toNat + 8 * (row8A (lw m 16) (lw m 24) (lw m 32) l).2.toNat ≤
        (vP m).toNat + vN m) := by
  have hv := hpre.vNw
  unfold vP vN NoWrap at *
  rw [hs] at hv ⊢
  exact row8A_sub hv

/-- A lane's elements over `F128`: the caller's. -/
theorem hAt2_ro {m : MachineData} (hpre : Pre m) {i : Nat} (hi : i ≤ eOf m) {d : DataMem}
    (hf : SameOutside m.dmem d (Wr m i)) {P len : BitVec 64}
    (hs : (P = 8 ∧ len = 0) ∨ ((vP m).toNat ≤ P.toNat ∧ P.toNat + 16 * len.toNat ≤ (vP m).toNat + vN m))
    (k : Nat) :
    hAt2 d P len.toNat k = hAt2 m.dmem P len.toNat k := by
  unfold hAt2
  split
  · rename_i hk
    rcases hs with ⟨-, rfl⟩ | ⟨h1, h2⟩
    · exact absurd hk (by simp)
    · have hv := hpre.vNw
      unfold NoWrap at hv
      have e0 : (P + BitVec.ofNat 64 (16 * k)).toNat = P.toNat + 16 * k := toNat_add_ofNat _ _ (by omega)
      have e1 : (P + BitVec.ofNat 64 (16 * k + 8)).toNat = P.toNat + 16 * k + 8 := toNat_add_ofNat _ _ (by omega)
      rw [roX hpre hi hf hpre.vNw hpre.oV.symm hpre.vK (by omega) (by omega),
        roX hpre hi hf hpre.vNw hpre.oV.symm hpre.vK (by omega) (by omega)]
  · rfl

theorem hAt_ro {m : MachineData} (hpre : Pre m) {i : Nat} (hi : i ≤ eOf m) {d : DataMem}
    (hf : SameOutside m.dmem d (Wr m i)) {P len : BitVec 64}
    (hs : (P = 8 ∧ len = 0) ∨ ((vP m).toNat ≤ P.toNat ∧ P.toNat + 8 * len.toNat ≤ (vP m).toNat + vN m))
    (k : Nat) :
    hAt d P len.toNat k = hAt m.dmem P len.toNat k := by
  unfold hAt
  split
  · rename_i hk
    rcases hs with ⟨-, rfl⟩ | ⟨h1, h2⟩
    · exact absurd hk (by simp)
    · have hv := hpre.vNw
      unfold NoWrap at hv
      have e0 : (P + BitVec.ofNat 64 (8 * k)).toNat = P.toNat + 8 * k := toNat_add_ofNat _ _ (by omega)
      rw [roX hpre hi hf hpre.vNw hpre.oV.symm hpre.vK (by omega) (by omega)]
  · rfl

end

end

end X86.Pilot.NC33Model
