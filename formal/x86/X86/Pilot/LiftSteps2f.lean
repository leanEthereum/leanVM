module

public import X86.Pilot.LiftSteps2e
import all X86.Pilot.LiftWalks
public meta import X86.Code.F.New_call_95ffed1d
public meta import X86.Sym

/-!
# `stack_open::basis::Terms::lift`'s pool task (`New_call_31`): the copy-out, the next block, the exit

`out` to the scratch at 1760 (`f1Step`: `wF1`, `memcpy`), the scratch to `output[h]` (`f2Step`: `wF2`, `memcpy`;
the blocks stored and the frame grow by block `h`, `blk_step`), the next block or the exit (`f3Step`: `wF3`), the
pops and the return (`exitStep`: `wX`).
-/

namespace X86.Pilot.LiftSteps2f

open X86.Sym X86.Model X86.Code.F.New_call_95ffed1d X86.Pilot.LiftWalks X86.Pilot.LiftModel X86.Pilot.LiftGeo
  X86.Pilot.LiftLemmas X86.Pilot.LiftSteps1 X86.Pilot.LiftSteps1b X86.Pilot.LiftSteps1c X86.Pilot.LiftSteps1e
  X86.Pilot.LiftSteps2 X86.Pilot.LiftSteps2b

@[expose] public section

theorem shl10N (c : Nat) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 10) = BitVec.ofNat 64 (1024 * c) := by
  simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 10) = 10 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  simp only [Width.bits]
  omega

/-- The pops of the exit: the saves at `SA`. -/
def pops : List (Reg64 × Nat) := [(.rbx, 0), (.r12, 8), (.r13, 16), (.r14, 24), (.r15, 32), (.rbp, 40)]

section
variable [XHostV]

/-- `memcpy`'s red zone below a call from the frame (RSP at frame offset 24). -/
theorem zone_nat {m : MachineData} (hpre : Pre m) {d : MachineData} (hsp : rspOf d = G m + BitVec.ofNat 64 24) :
    (Memcpy.zone d).toNat = (G m).toNat - 16 := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  unfold Memcpy.zone
  rw [hsp, BitVec.toNat_sub, g_add hpre (by decide), BitVec.toNat_ofNat]
  omega

theorem zone_ok {m : MachineData} (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem)
    (hsp : rspOf d = G m + BitVec.ofNat 64 24) : Mapped d.dmem (Memcpy.zone d) 48 ∧ NoWrap (Memcpy.zone d) 48 := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hz := zone_nat hpre hsp
  exact part_ok (fxK hpre).1 (fxK hpre).2 hk (by omega) (by omega)

/-- Block `h`'s address as a number. -/
theorem outV_h {m : MachineData} (hpre : Pre m) {h : Nat} (h1 : sOf m ≤ h) (h2 : h < eOf m) :
    (outV m h).toNat = (outV m (sOf m)).toNat + 1024 * (h - sOf m) := by
  have e := outV_nat hpre h1 h2 (o := 0) (by decide)
  rwa [BitVec.add_zero] at e

/-- **Block `h` stored**: the blocks stored and the frame grow by one block. -/
theorem blk_step {m : MachineData} (hpre : Pre m) {h : Nat} (hge : sOf m ≤ h) (hlt : h < eOf m) {d d' : DataMem}
    (hP : Prog m d h) (hfr : SameOutside m.dmem d (Fr m h)) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ p, X p → InRange (outV m h) 1024 p ∨ InRange (T m) 2912 p)
    (hnew : ∀ x < 64, ∀ w < 2, word d' (outV m h + BitVec.ofNat 64 (16 * x + 8 * w)) = liftW m h x w) :
    Prog m d' (h + 1) ∧ SameOutside m.dmem d' (Fr m (h + 1)) := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have kO := (sep hpre).kO
  have u0 := (fxO hpre).2
  unfold Apart at kO
  unfold NoWrap at u0
  have eh := outV_h hpre hge hlt
  have hb : 1024 * (h - sOf m) + 1024 ≤ 1024 * (eOf m - sOf m) := by
    have : h - sOf m + 1 ≤ eOf m - sOf m := by omega
    omega
  refine ⟨fun h' g1' g2' x hx w hw => ?_, (hfr.trans hf).mono fun p hp => ?_⟩
  · by_cases hh : h' < h
    · have e := outV_nat hpre g1' (by omega) (o := 16 * x + 8 * w) (by omega)
      have : 1024 * (h' - sOf m) + 1024 ≤ 1024 * (h - sOf m) := by
        have : h' - sOf m + 1 ≤ h - sOf m := by omega
        omega
      rw [keepW hf (by rw [e]; omega) fun p hp => by
        rcases hX p hp with hp | hp
        · rw [inRange_iff (by omega), eh] at hp
          rw [e]
          omega
        · rw [inRange_iff (by omega)] at hp
          rw [e]
          omega]
      exact hP h' g1' hh x hx w hw
    · rw [show h' = h by omega]
      exact hnew x hx w hw
  · have hgrow : InRange (outV m (sOf m)) (1024 * (h - sOf m)) p ∨ InRange (outV m h) 1024 p →
        InRange (outV m (sOf m)) (1024 * (h + 1 - sOf m)) p := by
      have : 1024 * (h + 1 - sOf m) = 1024 * (h - sOf m) + 1024 := by omega
      rw [inRange_iff (by omega), inRange_iff (by omega), inRange_iff (by omega), eh, this]
      omega
    rcases hp with (hp | hp) | hp
    · exact .inl (hgrow (.inl hp))
    · exact .inr hp
    · rcases hX p hp with hp | hp
      · exact .inl (hgrow (.inr hp))
      · exact .inr hp

end

end

end X86.Pilot.LiftSteps2f
