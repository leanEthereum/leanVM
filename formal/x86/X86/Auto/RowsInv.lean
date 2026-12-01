module

public import X86.Auto.RowsWalks
public import X86.Auto.RowsDefs

/-!
# `PackFold::rows`: what each cut knows, and the contract's facts

`out`'s rows done (`Done`: half `0` below `n0`, half `1` below `n1`), `transpose_bytes`' output for chunk `k` of the
round at `j` (`TOut`), `bytes` (`Bytes`: byte `p` of `bytes[c]` is position `j + p`'s byte `c`). The frame's base
`FB` is the cut's ghost 17; the callees' stacks lie in the outer range `Ow`, below it.
-/

namespace X86.Auto.Rows

open X86 X86.Sym X86.Cfg X86.Pilot X86.Pilot.VecBytes

@[expose] public section

/-- The frame's base and the callees' stack below it. -/
def FB (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 5288
def Ow (m : MachineData) : List (BitVec 64 × Nat) := [(W m, 6464)]

abbrev jv (g : Nat → BitVec 64) : Nat := (g 22).toNat

/-- The arguments and the round's position. -/
def Args (m : MachineData) (g : Nat → BitVec 64) : Prop :=
  g 18 = selfP m ∧ g 19 = blkP m ∧ g 20 = outP m ∧ (g 21).toNat = outN m ∧ jv g % 64 = 0 ∧ jv g < 1600

/-- `out`'s rows of half `0` below `n0`, of half `1` below `n1`. -/
def Done (m : MachineData) (d : DataMem) (n0 n1 : Nat) : Prop :=
  ∀ h < 2, ∀ x < (if h = 0 then n0 else n1), ∀ b < 16,
    memByte d (outP m + BitVec.ofNat 64 (16 * (1600 * h + x) + b)) = foldB m (1600 * h + x) b

/-- `transpose_bytes`' output for chunk `k` of the round at `j`: column `c`'s byte `b` is position `j + 16 k + b`'s
byte `c`. -/
def TOut (m : MachineData) (d : DataMem) (j k : Nat) : Prop :=
  ∀ c < 64, ∀ b < 16, memByte d (FB m + BitVec.ofNat 64 (4192 + 16 * c + b)) = blkB m (64 * (j + 16 * k + b) + c)

/-- `bytes[c]`'s byte `p < n` is position `j + p`'s byte `c`. -/
def Bytes (m : MachineData) (d : DataMem) (j n : Nat) : Prop :=
  ∀ c < 64, ∀ p < n, memByte d (FB m + BitVec.ofNat 64 (64 + 64 * c + p)) = blkB m (64 * (j + p) + c)

/-- The round's head. -/
def IH (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Args m g ∧ (g 23).toNat = 25 - jv g / 64 ∧ Done m d.dmem (jv g) (jv g)

/-- Back from `transpose_bytes` for chunk `k`. -/
def IT (k : Nat) (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Args m g ∧ (g 23).toNat = 25 - jv g / 64 ∧ g 24 = blkP m + BitVec.ofNat 64 (64 * jv g) ∧
    Done m d.dmem (jv g) (jv g) ∧ TOut m d.dmem (jv g) k ∧ Bytes m d.dmem (jv g) (16 * k)

/-- Back from `map_sums` for half `0`. -/
def IM0 (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Args m g ∧ (g 23).toNat + 1 = 25 - jv g / 64 ∧ g 26 = g 22 + 64#64 ∧ low .W8 (g 25) = low .W8 (BitVec.ofNat 64 1) ∧
    Done m d.dmem (jv g + 64) (jv g) ∧ Bytes m d.dmem (jv g) 64

/-- Back from `map_sums` for half `1`. -/
def IM1 (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Args m g ∧ (g 23).toNat + 1 = 25 - jv g / 64 ∧ g 26 = g 22 + 64#64 ∧ Done m d.dmem (jv g + 64) (jv g + 64)

/-- A cut with `out`'s chunk carved: its base. -/
def ICv (I : (Nat → BitVec 64) → MachineData → Prop) (h : Nat) (m : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  I g d ∧ g 27 = outP m + BitVec.ofNat 64 (16 * (1600 * h + jv g))

/-! ## The contract's facts -/

section
variable {m : MachineData}

theorem r_nat [XHostV] (hpre : Pre m) : 11752 ≤ (rspOf m).toNat ∧ (rspOf m).toNat + 8 ≤ 2 ^ 64 := by
  have h1 := hpre.sp
  have h2 := hpre.wNw
  unfold NoWrap W at h2
  rw [toNat_below h1] at h2
  omega

theorem fb_nat [XHostV] (hpre : Pre m) : (FB m).toNat = (rspOf m).toNat - 5288 := by
  unfold FB
  exact toNat_below (by have := hpre.sp; omega)

theorem w_nat [XHostV] (hpre : Pre m) : (W m).toNat = (rspOf m).toNat - 11752 := toNat_below hpre.sp

/-- A range of the stack. -/
theorem inStk [XHostV] (hpre : Pre m) {a : BitVec 64} {n : Nat} (h1 : (rspOf m).toNat - 11752 ≤ a.toNat)
    (h2 : a.toNat + n ≤ (rspOf m).toNat + 8) : Within a n (W m) 11760 := by
  have := w_nat hpre
  have := r_nat hpre
  unfold Within
  omega

/-- A range apart from the stack and `out` is not in the footprint. -/
theorem notFoot [XHostV] (hpre : Pre m) {a : BitVec 64} {n : Nat} (hnw : NoWrap a n) (hw : Apart a n (W m) 11760)
    (ho : Apart a n (outP m) (16 * outN m)) :
    ∀ i < n, ¬Foot m 5288 (Ow m) [(outP m, 16 * outN m)] (a + BitVec.ofNat 64 i) := by
  intro i hi hf
  have := w_nat hpre
  have := r_nat hpre
  have hon := hpre.oNw
  unfold NoWrap at hnw hon
  unfold Apart at hw ho
  have ha : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := toNat_add_ofNat _ _ (by omega)
  rcases hf with hf | ⟨o, ho', hf⟩ | ⟨o, ho', hf⟩
  · rw [inRange_iff (by rw [toNat_below (by omega)]; omega), toNat_below (by omega), ha] at hf
    omega
  · simp only [Ow, List.mem_singleton] at ho'
    subst ho'
    rw [inRange_iff (by simp only; omega), ha] at hf
    simp only at hf
    omega
  · simp only [List.mem_singleton] at ho'
    subst ho'
    rw [inRange_iff (by simp only; omega), ha] at hf
    simp only at hf
    omega

theorem rcx16 [XHostV] (hpre : Pre m) :
    (m.regs.get64 .rcx * BitVec.ofNat 64 (2 ^ (4 % 64))).toNat = 16 * outN m := by
  have h := hpre.oNw
  have h2 := hpre.oW
  have := toNat_lt (W m)
  unfold NoWrap Apart outN outP at *
  auto_bv

theorem apart_le {a b : BitVec 64} {n l l' : Nat} (h : Apart a n b l) (hl : l' ≤ l) : Apart a n b l' := by
  unfold Apart at *
  omega

/-- `out` apart from the frame. -/
theorem out_fb [XHostV] (hpre : Pre m) : Apart (outP m) (16 * outN m) (rspOf m - BitVec.ofNat 64 fsz) (fsz + 8) := by
  have := hpre.oW
  have := w_nat hpre
  have := r_nat hpre
  show Apart (outP m) (16 * outN m) (FB m) 5296
  rw [show (5296 : Nat) = 5296 from rfl]
  unfold Apart at *
  rw [fb_nat hpre]
  omega

end

end

end X86.Auto.Rows
