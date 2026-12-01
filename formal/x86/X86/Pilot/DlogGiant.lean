module

public import X86.Pilot.DlogFill

/-!
# `GPow::dlog`: the giant steps' head and `get`

`preStep`: from `At46`, `w46` (the box's slots, count and the shift) to the head at step 0 (`At54`). `getStep`: from
the head, `w54` to `get(y)` on the box's map (`TblIs`: the probe and the slot the model's), back at 60 (`At60`).
-/

namespace X86.Pilot.Dlog

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.GetOrInsert X86.Pilot.GPowX X86.Cfg X86.Code.F.Dlog_53c7eb9e
  X86.Pilot.DlogWalks X86.Pilot.RustAllocKit

@[expose] public section

def getL : Label := "_RNvMNtNtCs6aX68PUoJQI_19stable_lean_vm_core3cpu5hintsNtB2_7WordMap3get"

theorem trunc32_lt (x : BitVec 64) : (trunc32 x).toNat < 2 ^ 32 := by
  simp only [trunc32, UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth]
  omega

/-- The giant steps' shift, as the binary computes it. -/
theorem shS_val (v : BitVec 64) (hv : v.toNat < 2 ^ 32) :
    BinOp.apply .and .W32 (if CmpOp.apply .ult .W32 v (BitVec.ofNat 64 17) = true then BitVec.ofNat 64 0
      else BinOp.apply .sub .W32 v (BitVec.ofNat 64 17)) (BitVec.ofNat 64 63) =
      BitVec.ofNat 64 ((v.toNat - 17) % 64) := by
  have hm : ∀ x : Nat, x &&& 63 = x % 64 := fun x => by
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  by_cases h : v.toNat < 17
  · have hc : CmpOp.apply .ult .W32 v (BitVec.ofNat 64 17) = true := by
      simp only [CmpOp.apply, low, Width.bits, BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        decide_eq_true_eq]
      omega
    rw [hc]
    simp only [↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, hm]
    omega
  · have hc : CmpOp.apply .ult .W32 v (BitVec.ofNat 64 17) = false := by
      simp only [CmpOp.apply, low, Width.bits, BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        decide_eq_false_iff_not]
      omega
    rw [hc]
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat,
      BitVec.toNat_sub, hm]
    omega

section
variable [AllocModel]

theorem BabyOk.tblIs {d : DataMem} {B : BitVec 64} (hb : BabyOk d B) : TblIs d (mP d B) babyM := by
  have hN := hb.is.1
  have hn := hb.nz
  obtain ⟨t1, t2, -, -, -, t6, -⟩ := hb.ok.tbl hn
  have h16 := babyM_ok.1
  refine ⟨?_, by omega, by rw [← hN]; exact (word d (B + BitVec.ofNat 64 16)).isLt, by rw [← hN]; exact t1,
    by rw [← hN]; exact t2, by rw [← hN]; exact t6, hb.is.2.2⟩
  rw [← hN]
  exact hb.ok.pow hn

theorem BabyOk.cnt {d : DataMem} {B : BitVec 64} (hb : BabyOk d B) : cntT babyM.1 babyM.2.1 < babyM.2.1 := by
  have h := hb.ok.cnt
  rw [hb.is.1, hb.is.2.1, cntT_congr (fun j hj => hb.is.2.2 j hj)] at h
  have := babyM_ok.2
  omega

section
variable [XHostV]

/-- **The giant steps' memory kept** by a change inside the window. -/
theorem BoxMem.win {m : MachineData} (hpre : Pre m) {B : BitVec 64} {d d' : DataMem} (hM : BoxMem m B d)
    {a : BitVec 64} {n : Nat} (hf : SameOutside d d' (InRange a n)) (hk : Kept d d') (ha : NoWrap a n)
    (h1 : (WD m).toNat ≤ a.toNat) (h2 : a.toNat + n ≤ (WD m).toNat + (stack + 288)) :
    BoxMem m B d' ∧ mP d' B = mP d B ∧ mN d' B = mN d B := by
  have w296 : NoWrap (WD m) (stack + 296) := hpre.wNw
  have w288 : NoWrap (WD m) (stack + 288) := hpre.wNw.mono (by omega)
  have ha' := ha
  unfold NoWrap at ha'
  have hX : ∀ {b : BitVec 64} {k : Nat}, NoWrap b k → Apart b k (WD m) (stack + 296) →
      ∀ i < k, ¬InRange a n (b + BitVec.ofNat 64 i) := fun hb hap i hi hx => by
    have hap' := hap
    have hb' := hb
    unfold Apart at hap'
    unfold NoWrap at hb'
    rw [inRange_iff ha, toNat_add_ofNat _ _ (by omega)] at hx
    omega
  have hfw : SameOutside d d' (InRange (WD m) (stack + 288)) := hf.mono fun q hq => by
    rw [inRange_iff ha] at hq
    rw [inRange_iff w288]
    omega
  obtain ⟨hok, hP, hN⟩ := hM.ok.keep hf (hX hM.ok.nw hM.aw.b) (hX hM.ok.tnw hM.aw.t) fun _ => by rw [hpre.live hfw]
  have hS88 : ∀ i < 8, ¬InRange a n (selfOf m + BitVec.ofNat 64 88 + BitVec.ofNat 64 i) := fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hX hpre.sNw hpre.sW _ (by omega)
  have hbx : boxOf d' (selfOf m) = boxOf d (selfOf m) := hf.word hS88
  refine ⟨⟨Gl.inWin hpre hM.gl hfw hk, hbx.trans hM.bx, hM.nz, hok, ⟨hM.aw.b, by rw [hP, hN]; exact hM.aw.t⟩,
    ⟨hM.ar.b, by rw [hP, hN]; exact hM.ar.t⟩, hM.old, fun h => by rw [hP, hN]; exact hM.new h⟩, hP, hN⟩

end

end

end

end X86.Pilot.Dlog
