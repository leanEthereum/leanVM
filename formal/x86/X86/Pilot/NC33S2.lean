module

public import X86.Pilot.NC33S1c

/-!
# `Lanes::fold`'s pool task, the `F64` arm: the products and `reduce`

From `P201`: `alpha F` at 480 (`mul_base_unreduced`, `F` in YMM0, YMM1, `P209`), `beta X F` at 224 (`P214`), their
sum's `reduce` at 480 (`P242`), then `G`'s loop's head (`P245 0`).
-/

namespace X86.Pilot.NC33Model

open X86.Sym X86.Code.F.New_call_33 X86.Pilot.NC33Walks
open X86.Pilot.ReduceMap (red64)

@[expose] public section

theorem word_of_li {d : DataMem} {a x : BitVec 64} (h : Mem.loadInt d a 8 = some (x.toNat : Int)) :
    word d a = x := by
  unfold word
  rw [h, Option.getD_some, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem ld4_lane [Labels] (E : Env) (o : Nat) {q : Nat} (hq : q < 4) :
    ((ld4 o).eval E).extractLsb' (64 * q) 64 = E.load 0 (o + 8 * q) 8 := by
  obtain rfl | rfl | rfl | rfl : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
  all_goals simp only [ld4, VSym.eval, Sym.eval, BitVec.zeroExtend_eq_setWidth]
  all_goals lane_simp

section
variable [Host]

/-- `alpha F` and `beta X F` over `F64`, unreduced, and their sum reduced. -/
def accF8 (m : MachineData) (i e c h : Nat) : BitVec 64 :=
  (BitVec.clmul (pick (pr m.dmem (alP m) e) c) (f8 m i e)).extractLsb' (64 * h) 64
def accX8 (m : MachineData) (i e c h : Nat) : BitVec 64 :=
  (BitVec.clmul (pick (pr m.dmem (beP m) e) c) (x8 m i e)).extractLsb' (64 * h) 64
def rdF8 (m : MachineData) (i e c : Nat) : BitVec 64 :=
  red64 (accX8 m i e c 0 ^^^ accF8 m i e c 0) (accX8 m i e c 1 ^^^ accF8 m i e c 1)

theorem outV_S {m : MachineData} (hs : stk m = true) (i e c : Nat) :
    outV m i e c = rdF8 m i e c ^^^ (if c = 0 then g8 m i e else 0) := by
  unfold outV fold64 rdF8 accF8 accX8
  rw [hs]
  simp only [↓reduceIte, Nat.mul_zero, Nat.mul_one]
  rw [BitVec.xor_comm (BitVec.extractLsb' 0 64 (BitVec.clmul _ (f8 m i e))),
    BitVec.xor_comm (BitVec.extractLsb' 64 64 (BitVec.clmul _ (f8 m i e)))]

/-- **`mul_base_unreduced`** of the 128 bytes at `a` (read only) by the eight factors `F` into the frame at `o`, from a
call leaf with RSP 120 into the frame. -/
theorem mbucall {k i0 : Nat} (hmul : Spec (Labels.label mbuL) MulBaseUnreduced.Pre MbuFrame.PostS) {m : MachineData}
    (hpre : Pre m) {i : Nat} {st1 : MachineState} {env : Env} (hB : Bs m i st1)
    (hpc : Stop.Ok env k st1 (.call mbuL i0)) (hsp : rspOf st1.data = Fb m + BitVec.ofNat 64 120) {a : BitVec 64}
    (hsi : st1.data.regs.get64 .rsi = a) (hamap : Mapped m.dmem a 128) (hanw : NoWrap a 128)
    (haK : Apart a 128 (T m) 1376) (haO : Apart a 128 (oA m) (oN m)) (hal : a.toNat % 32 = 0) {o : Nat}
    (hdi : st1.data.regs.get64 .rdi = Fb m + BitVec.ofNat 64 o) (ho : o + 256 ≤ 1280) (ho1 : 128 ≤ o)
    (hoa : o % 32 = 0) {F : Nat → BitVec 64} (hfa : ∀ e < 8, MulBaseUnreduced.factor st1.data e = F e)
    {R : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + i0) → rspOf st2.data = Fb m + BitVec.ofNat 64 128 →
      (∀ e < 8, ∀ c < 2, ∀ h < 2, word st2.data.dmem (Fb m + BitVec.ofNat 64 (o + aoff e c h)) =
        (BitVec.clmul (pick (pr m.dmem a e) c) (F e)).extractLsb' (64 * h) 64) →
      SameOutside st1.data.dmem st2.data.dmem (FR m o (o + 256)) → Saved st1.data st2.data →
      Eventually (step1 Host.exe) R st2) :
    Eventually (step1 Host.exe) R st1 := by
  obtain ⟨hga, g1, g2, g3, g4, g5, g6⟩ := gp hpre
  have hk := hB.fix.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  have aK := haK
  have a0 := hanw
  unfold Apart at aK
  unfold NoWrap at a0
  have fo := frame_part hmF hnF (Kept.refl _) (o := o) (n := 256) ho (by decide)
  have fk := frame_part hmF hnF (Kept.refl _) (o := 120) (n := 8) (by decide) (by decide)
  have no := frame_nat hnF (o := o) (by omega)
  have nk := frame_nat hnF (o := 120) (by decide)
  have hP : MulBaseUnreduced.Pre st1.data := by
    show Mapped _ (reg st1.data .rsi) 128 ∧ _
    simp only [reg, hsi, hdi, hsp]
    refine ⟨hamap.of_kept hk, hanw, hal, fo.1, fo.2, by rw [no]; omega, fk.1, fk.2, ?_, ?_,
      frame_apart hnF ho (by decide) (by decide) (by decide) (by omega)⟩
    · unfold Apart; rw [no]; omega
    · unfold Apart; rw [nk]; omega
  refine call_leaf hpc hmul hP fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨hv, hf2, hsv2⟩ := hq
  have hie : i ≤ eOf m := Nat.le_of_lt hB.lt
  refine cont st2 hpc2 (rsp_back hsp hsp2) (fun e he c hc h hh => ?_) ?_ hsv2
  · have hj : 8 * (e / 2) + 4 * c + 2 * (e % 2) + h < 32 := by omega
    have h1 := word_of_li (hv _ hj)
    simp only [reg, hdi, fbo] at h1
    rw [show o + aoff e c h = o + 8 * (8 * (e / 2) + 4 * c + 2 * (e % 2) + h) by unfold aoff; omega, h1]
    unfold MulBaseUnreduced.outWord
    simp only [reg, hsi]
    have e1 : 2 * ((8 * (e / 2) + 4 * c + 2 * (e % 2) + h) / 8) + (8 * (e / 2) + 4 * c + 2 * (e % 2) + h) / 2 % 2 =
        e := by omega
    have e2 : (8 * (e / 2) + 4 * c + 2 * (e % 2) + h) / 4 % 2 = c := by omega
    have e3 : (8 * (e / 2) + 4 * c + 2 * (e % 2) + h) % 2 = h := by omega
    rw [e1, e2, e3, hfa e he, roW hpre hie hB.frame hanw haO haK (o := 8 * (2 * e + c)) (by omega)]
    obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
    · simp only [pick, pr, ↓reduceIte, show 8 * (2 * e + 0) = 16 * e by omega]
    · simp only [pick, pr, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, show 8 * (2 * e + 1) = 16 * e + 8 by omega]
  · refine hf2.mono fun p hp => ?_
    simp only [reg, hdi] at hp
    exact fr_of_in hpre ho hp

end

end

end X86.Pilot.NC33Model
