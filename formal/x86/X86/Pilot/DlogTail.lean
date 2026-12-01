module

public import X86.Pilot.DlogGet

/-!
# `GPow::dlog`: back from `get`

`tailStep`: from `At60`, `w60`: a hit writes `Some(a << 17 | j)` and returns; a miss multiplies `y` by the giant step
and goes back to the head (`At54`), or after the last step writes `None` and returns. `retRest`: the box, `Gl` and the
rest of the postcondition through the result's write.
-/

namespace X86.Pilot.Dlog

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.GetOrInsert X86.Pilot.GPowX X86.Cfg X86.Code.F.Dlog_53c7eb9e
  X86.Pilot.DlogWalks X86.Pilot.RustAllocKit

@[expose] public section

/-- `TEST $1, %al` on a tag 0 or 1. -/
theorem tag_cond (c : Bool) :
    (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (if c = true then 1 else 0) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0)) =
      c := by
  cases c <;> decide

/-- The giant steps' exit test `(a + 1) >> sh == 0`. -/
theorem shr_cond {a sh : Nat} (hs : sh < 64) (ha : a < 2 ^ sh) :
    CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BinOp.apply .shr .W64 (BitVec.ofNat 64 (a + 1)) (BitVec.ofNat 64 sh))
      (BinOp.apply .shr .W64 (BitVec.ofNat 64 (a + 1)) (BitVec.ofNat 64 sh))) (BitVec.ofNat 64 0) =
      decide (a + 1 < 2 ^ sh) := by
  have hp : 2 ^ sh ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
  have hx : (BitVec.ofNat 64 (a + 1) >>> sh).toNat = (a + 1) / 2 ^ sh := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, XmulXAt.sc_eq sh hs]
  have hu : (BitVec.ofNat 64 (a + 1)).ushiftRight sh = BitVec.ofNat 64 (a + 1) >>> sh := rfl
  rw [hu]
  by_cases h : a + 1 < 2 ^ sh
  · have h0 : (a + 1) / 2 ^ sh = 0 := Nat.div_eq_of_lt h
    simp only [h, decide_true, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [hx, h0]
    rfl
  · have h1 : 0 < (a + 1) / 2 ^ sh := Nat.div_pos (by omega) (Nat.two_pow_pos sh)
    simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro he
    have := congrArg BitVec.toNat he
    rw [hx] at this
    simp at this
    omega

section
variable [AllocModel] [XHostV]

/-- **The rest of the postcondition** through a write of `sret`. -/
theorem retRest {m : MachineData} (hpre : Pre m) {B : BitVec 64} {d d' : DataMem} (hM : BoxMem m B d)
    (hf : SameOutside d d' (InRange (retP m) 32)) (hk : Kept d d') :
    boxOf d' (selfOf m) ≠ 0 ∧ BabyOk d' (boxOf d' (selfOf m)) ∧
      (boxOf m.dmem (selfOf m) ≠ 0 → boxOf d' (selfOf m) = boxOf m.dmem (selfOf m)) ∧
      (boxOf m.dmem (selfOf m) = 0 → NewIn m.dmem (boxOf d' (selfOf m)) 40 ∧
        NewIn m.dmem (mP d' (boxOf d' (selfOf m))) (24 * mN d' (boxOf d' (selfOf m)))) ∧ Gl m d' := by
  have rn := hpre.rNw
  have hX : ∀ {b : BitVec 64} {k : Nat}, NoWrap b k → Apart b k (retP m) 32 →
      ∀ i < k, ¬InRange (retP m) 32 (b + BitVec.ofNat 64 i) := fun hb hap i hi =>
    not_inRange_of_apart hap hb rn hi
  have hbx : boxOf d' (selfOf m) = B := by
    unfold boxOf
    rw [hf.word fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hX hpre.sNw hpre.rS.symm _ (by omega)]
    exact hM.bx
  have hlive : live d' = live d := AllocModel.live_congr fun i hi => hf _ (hX base_nw hpre.rG.symm i hi)
  obtain ⟨hok, hP, hN⟩ := hM.ok.keep hf (hX hM.ok.nw hM.ar.b) (hX hM.ok.tnw hM.ar.t) fun _ => by rw [hlive]
  rw [hbx]
  refine ⟨hM.nz, hok, fun h => (hM.old h), fun h => by rw [hP, hN]; exact hM.new h,
    ⟨(hM.gl.so.trans hf).mono fun q hq => ?_, hM.gl.kp.trans hk, fun q hq => by rw [hlive]; exact hM.gl.lv q hq⟩⟩
  rcases hq with hq | hq
  · exact hq
  · exact .inl hq

end

end

end X86.Pilot.Dlog
