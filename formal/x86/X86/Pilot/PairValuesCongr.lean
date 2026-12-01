module

public import X86.Pilot.PairValuesModel
public import X86.Spec.Kit

/-!
# `keccak_gkr::table::pair_values` (`Table_pair_values`): the values and the rows through stack and result writes

`V_congr`, `RowsOk_congr`: the values and the rows are the same over a memory that differs only in the result and the
stack (`Xo`), as the tail and `Summand::pair`'s frame do.
-/

namespace X86.Pilot.PairValuesCongr

open X86.Sym X86.Pilot.PairValuesModel
open X86.Pilot.VecBytes (memByte)

@[expose] public section

/-- The result and the stack. -/
def Xo (m : MachineData) (p : BitVec 64) : Prop := InRange (outP m) 64 p ∨ InRange (Wb m) 12224 p

theorem xs_congr {n : Nat} {f g : Nat → BitVec 64} (h : ∀ i < n, f i = g i) : xs n f = xs n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [xs, ih fun i hi => h i (by omega), h n (by omega)]

theorem add0 (P : BitVec 64) : P + BitVec.ofNat 64 0 = P := BitVec.add_zero P

theorem el_shift (d : DataMem) (P : BitVec 64) (a i h : Nat) :
    el d (P + BitVec.ofNat 64 a) i h = word d (P + BitVec.ofNat 64 (a + (16 * i + 8 * h))) := by
  unfold el
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **`Summand::pair`'s reads**: `self`'s weights pointer, the weights, the constant, `low` and `high`. -/
theorem pairV_congr {d d' : DataMem} {s lo hi : BitVec 64} (hs : word d' s = word d s)
    (hw : ∀ i < 1600, ∀ h < 2, el d' (word d s) i h = el d (word d s) i h)
    (hc : ∀ i < 1600, ∀ h < 2, el d' (s + BitVec.ofNat 64 16) i h = el d (s + BitVec.ofNat 64 16) i h)
    (hl : ∀ i < 1600, ∀ h < 2, el d' lo i h = el d lo i h)
    (hh : ∀ i < 1600, ∀ h < 2, el d' hi i h = el d hi i h)
    (k c : Nat) : pairV d' s lo hi k c = pairV d s lo hi k c := by
  have key : ∀ q, ∀ e < 8, ∀ t < 200, pterm d' s lo hi k t e c q = pterm d s lo hi k t e c q := by
    intro q e he t ht
    have hA : posA t + e < 1600 := by unfold posA; omega
    have hB : posB t + e < 1600 := by unfold posB X86.Pilot.Along.along; omega
    have hC : posC t + e < 1600 := by unfold posC X86.Pilot.Along.along; omega
    unfold pterm pbW pyW pxW
    rw [hs, hw _ hA 0 (by decide), hw _ hA 1 (by decide), hc _ hA 0 (by decide), hc _ hA 1 (by decide),
      hl _ hB 0 (by decide), hl _ hB 1 (by decide), hh _ hB 0 (by decide), hh _ hB 1 (by decide),
      hl _ hC 0 (by decide), hl _ hC 1 (by decide), hh _ hC 0 (by decide), hh _ hC 1 (by decide)]
  unfold pairV
  rw [xs_congr fun e he => xs_congr fun t ht => key 0 e he t ht,
    xs_congr fun e he => xs_congr fun t ht => key 1 e he t ht]

section
variable [XHostV]

/-- A byte of a read-only object (`RO`) is neither in the result nor on the stack. -/
theorem notXo {m : MachineData} (hpre : Pre m) {P : BitVec 64} {n : Nat} (hnw : NoWrap P n)
    (ho : Apart P n (outP m) 64) (hk : Apart P n (Wb m) 12248) {o : Nat} (hon : o < n) :
    ¬Xo m (P + BitVec.ofNat 64 o) := by
  have on := hpre.oNw
  have kn := hpre.kNw
  unfold NoWrap at hnw on kn
  unfold Apart at ho hk
  have hP : (P + BitVec.ofNat 64 o).toNat = P.toNat + o := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  intro hx
  rcases hx with hx | hx <;> unfold InRange at hx <;> rw [BitVec.toNat_sub, hP] at hx <;> omega

/-- A word of a read-only object, through `Xo`. -/
theorem word_keep {m : MachineData} (hpre : Pre m) {d d' : DataMem} (h : SameOutside d d' (Xo m)) {P : BitVec 64}
    {n : Nat} (hnw : NoWrap P n) (ho : Apart P n (outP m) 64) (hk : Apart P n (Wb m) 12248) {a : Nat}
    (ha : a + 8 ≤ n) : word d' (P + BitVec.ofNat 64 a) = word d (P + BitVec.ofNat 64 a) :=
  h.word fun q hq => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact notXo hpre hnw ho hk (by omega)

/-- A word of a read-only object, through `Wr`. -/
theorem word_keepW {m : MachineData} {d : DataMem} (h : SameOutside m.dmem d (Wr m)) {P : BitVec 64} {n : Nat}
    (hpre : Pre m) (hro : RO m P n) {a : Nat} (ha : a + 8 ≤ n) :
    word d (P + BitVec.ofNat 64 a) = word m.dmem (P + BitVec.ofNat 64 a) :=
  h.word fun q hq hw => by
    have on := hpre.oNw
    have kn := hpre.kNw
    have rn := hpre.rNw
    have hnw := hro.nw
    have ho := hro.o
    have hk := hro.k
    have hr := hro.r
    unfold NoWrap at hnw on kn rn
    unfold Apart at ho hk hr
    have hP : (P + BitVec.ofNat 64 a + BitVec.ofNat 64 q).toNat = P.toNat + (a + q) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rcases hw with hw | hw | hw <;> unfold InRange at hw <;> rw [BitVec.toNat_sub, hP] at hw
    · omega
    · by_cases hz : 16 * rowsN m = 0
      · omega
      · omega
    · omega

/-- The rows' bytes are neither in the result nor on the stack. -/
theorem rows_notXo {m : MachineData} (hpre : Pre m) {o : Nat} (ho : o < 16 * rowsN m) :
    ¬Xo m (rowsP m + BitVec.ofNat 64 o) :=
  notXo hpre hpre.rNw hpre.rO (by have := hpre.rK; unfold Apart at this ⊢; omega) ho

theorem rows_el {m : MachineData} (hpre : Pre m) {d d' : DataMem} (h : SameOutside d d' (Xo m)) {i hh : Nat}
    (hi : 16 * i + 8 * hh + 8 ≤ 16 * rowsN m) : el d' (rowsP m) i hh = el d (rowsP m) i hh :=
  h.word fun q hq => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact rows_notXo hpre (by omega)

/-- **The values through `Xo`**, from a memory that differs from the entry's only in `Wr`. -/
theorem V_congr {m : MachineData} (hpre : Pre m) {d d' : DataMem} (h0 : SameOutside m.dmem d (Wr m))
    (h : SameOutside d d' (Xo m)) (j c : Nat) : V m d' j c = V m d j c := by
  have smk : Apart (smP m) 25616 (Wb m) 12248 := hpre.sm.k
  have wk : Apart (word m.dmem (smP m)) 25600 (Wb m) 12248 := hpre.wts.k
  have hs : word d' (smP m) = word d (smP m) := by
    have := word_keep (a := 0) hpre h hpre.sm.nw hpre.sm.o smk (by decide)
    rwa [add0] at this
  have hsm : word d (smP m) = word m.dmem (smP m) := by
    have := word_keepW (a := 0) h0 hpre hpre.sm (by decide)
    rwa [add0] at this
  have pv : 3200 ≤ rowsN m → pairV d' (smP m) (rowsP m) (rowsP m + BitVec.ofNat 64 25600) j c =
      pairV d (smP m) (rowsP m) (rowsP m + BitVec.ofNat 64 25600) j c := fun hr =>
    pairV_congr hs (fun i hi hh hh2 => by rw [hsm]; exact word_keep hpre h hpre.wts.nw hpre.wts.o wk (by omega))
      (fun i hi hh hh2 => by rw [el_shift, el_shift]; exact word_keep hpre h hpre.sm.nw hpre.sm.o smk (by omega))
      (fun i hi hh hh2 => rows_el hpre h (by omega))
      (fun i hi hh hh2 => by
        rw [el_shift, el_shift]
        exact h.word fun q hq => by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          exact rows_notXo hpre (by omega)) j c
  unfold V
  by_cases ht : IsTab m
  · simp only [ite_eq_left ht]
    by_cases hr : 3200 ≤ rowsN m
    · simp only [ite_eq_left hr]
      exact pv hr
    · simp only [ite_eq_right hr]
  · simp only [ite_eq_right ht]
    by_cases h1 : segs m ≤ seg m
    · simp only [ite_eq_left h1]
    · simp only [ite_eq_right h1]
      by_cases h2 : gI m < wrt m
      · simp only [ite_eq_left h2]
        exact pv (hpre.wr ht (by omega) h2).rows
      · simp only [ite_eq_right h2]

/-- **The rows through `Xo`.** -/
theorem RowsOk_congr {m : MachineData} (hpre : Pre m) {d d' : DataMem} (h : SameOutside d d' (Xo m))
    (hr : RowsOk m d) : RowsOk m d' := by
  refine ⟨fun ht i hi hh hh2 => ?_, fun ht hs i hi hh hh2 => ?_, fun ht hs hw i hi b hb => ?_,
    fun ht hs hw i hi hh hh2 => ?_⟩
  · have : 1600 * nch m ≤ rowsN m := by unfold nch; omega
    rw [rows_el hpre h (by omega)]
    exact hr.tab ht i hi hh hh2
  · rw [rows_el hpre h (by omega)]
    exact hr.zero ht hs i hi hh hh2
  · have h32 := (hpre.wr ht hs hw).rows
    unfold X86.Pilot.VecBytes.memByte
    rw [h _ (rows_notXo hpre (by omega))]
    exact hr.fold ht hs hw i hi b hb
  · rw [rows_el hpre h (by omega)]
    exact hr.pad ht hs hw i hi hh hh2

end

end

end X86.Pilot.PairValuesCongr
