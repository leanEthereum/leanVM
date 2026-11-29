module

public import X86.Pilot.NC33F1d

/-!
# `Lanes::fold`'s pool task, the `F128` arm: the products and `reduce`

From `P88`: `alpha F` into the frame at 480 (`mul_unreduced`, `P95`), `beta X F` at 224 (`P99`), their sum at 736 and
`reduce` of it at 480 (`P127`), then `G`'s loop's head (`P130 0`).
-/

namespace X86.Pilot.NC33Model

open X86.Sym X86.Code.F.New_call_33 X86.Pilot.NC33Walks
open X86.Pilot.MulUnreduced (kar)
open X86.Pilot.ReduceMap (red64)

@[expose] public section

/-- Word `q` of element `e`'s coefficient `c` in an `Acc8`: register `e / 2`, its `d_c`, lane `e % 2`. -/
def aoff (e c q : Nat) : Nat := 64 * (e / 2) + 32 * c + 16 * (e % 2) + 8 * q

theorem aoff_lt {e c q : Nat} (he : e < 8) (hc : c < 2) (hq : q < 2) : aoff e c q + 8 ≤ 256 := by
  unfold aoff; omega

section
variable [Host]

/-- `alpha F` and `beta X F`, unreduced: word `q` of coefficient `e`'s limb `c`. -/
def accF (m : MachineData) (i e c q : Nat) : BitVec 64 :=
  (kar c (pr m.dmem (alP m) e).1 (pr m.dmem (alP m) e).2 (fE m i e).1 (fE m i e).2).extractLsb' (64 * q) 64
def accX (m : MachineData) (i e c q : Nat) : BitVec 64 :=
  (kar c (pr m.dmem (beP m) e).1 (pr m.dmem (beP m) e).2 (xE m i e).1 (xE m i e).2).extractLsb' (64 * q) 64
/-- Their sum reduced. -/
def rdF (m : MachineData) (i e c : Nat) : BitVec 64 :=
  red64 (accX m i e c 0 ^^^ accF m i e c 0) (accX m i e c 1 ^^^ accF m i e c 1)

/-- The output over `F128`: the reduced sum plus `G`. -/
theorem outV_F {m : MachineData} (hs : stk m = false) (i e c : Nat) :
    outV m i e c = rdF m i e c ^^^ pick (gE m i e) c := by
  unfold outV fold128 rdF accF accX
  rw [hs]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.mul_one]
  rw [BitVec.xor_comm (BitVec.extractLsb' 0 64 (kar c _ _ _ _)),
    BitVec.xor_comm (BitVec.extractLsb' 64 64 (kar c _ _ _ _))]

omit [Host] in
/-- A frame offset added to the frame's address. -/
theorem fbo (m : MachineData) (o x : Nat) :
    Fb m + BitVec.ofNat 64 o + BitVec.ofNat 64 x = Fb m + BitVec.ofNat 64 (o + x) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **`mul_unreduced`** of the 128 bytes at `a` (read only) by the frame's at `r` into the frame at `o`, from a call
leaf with RSP 120 into the frame. -/
theorem mucall {k i0 : Nat} (hmul : Spec (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Post) {m : MachineData}
    (hpre : Pre m) {i : Nat} {st1 : MachineState} {env : Env} (hB : Bs m i st1)
    (hpc : Stop.Ok env k st1 (.call mulL i0)) (hsp : rspOf st1.data = Fb m + BitVec.ofNat 64 120) {a : BitVec 64}
    (hsi : st1.data.regs.get64 .rsi = a) (hamap : Mapped m.dmem a 128) (hanw : NoWrap a 128)
    (haK : Apart a 128 (T m) 1376) (haO : Apart a 128 (oA m) (oN m)) (hal : a.toNat % 32 = 0) {r o : Nat}
    (hdx : st1.data.regs.get64 .rdx = Fb m + BitVec.ofNat 64 r)
    (hdi : st1.data.regs.get64 .rdi = Fb m + BitVec.ofNat 64 o)
    (hr : r + 128 ≤ 1280) (ho : o + 256 ≤ 1280) (hro : r + 128 ≤ o ∨ o + 256 ≤ r) (hr1 : 128 ≤ r) (ho1 : 128 ≤ o)
    (hra : r % 32 = 0) (hoa : o % 32 = 0) {R : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + i0) → rspOf st2.data = Fb m + BitVec.ofNat 64 128 →
      (∀ e < 8, ∀ c < 2, ∀ q < 2, word st2.data.dmem (Fb m + BitVec.ofNat 64 (o + aoff e c q)) =
        (kar c (pr m.dmem a e).1 (pr m.dmem a e).2 (word st1.data.dmem (Fb m + BitVec.ofNat 64 (r + 16 * e)))
          (word st1.data.dmem (Fb m + BitVec.ofNat 64 (r + 16 * e + 8)))).extractLsb' (64 * q) 64) →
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
  have hP : MulUnreduced.Pre st1.data := by
    have e1 : MulUnreduced.selfOf st1.data = a := hsi
    have e2 : MulUnreduced.rhsOf st1.data = Fb m + BitVec.ofNat 64 r := hdx
    have e3 : MulUnreduced.outOf st1.data = Fb m + BitVec.ofNat 64 o := hdi
    have fr := frame_part hmF hnF (Kept.refl _) (o := r) (n := 128) hr (by decide)
    have fo := frame_part hmF hnF (Kept.refl _) (o := o) (n := 256) ho (by decide)
    have fk := frame_part hmF hnF (Kept.refl _) (o := 120) (n := 8) (by decide) (by decide)
    have nr := frame_nat hnF (o := r) (by omega)
    have no := frame_nat hnF (o := o) (by omega)
    have nk := frame_nat hnF (o := 120) (by decide)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [e1, e2, e3, hsp]
    · exact hamap.of_kept hk
    · exact hanw
    · exact fr.1
    · exact fr.2
    · exact fo.1
    · exact fo.2
    · exact fk.1
    · exact fk.2
    · exact hal
    · rw [nr]; omega
    · rw [no]; omega
    · unfold Apart; rw [nr]; omega
    · unfold Apart; rw [no]; omega
    · unfold Apart; rw [nk]; omega
    · exact frame_apart hnF hr ho (by decide) (by decide) hro
    · exact frame_apart hnF hr (by decide) (by decide) (by decide) (by omega)
    · exact frame_apart hnF ho (by decide) (by decide) (by decide) (by omega)
  refine call_leaf hpc hmul hP fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨hv, hf2, hsv2⟩ := hq
  have hie : i ≤ eOf m := Nat.le_of_lt hB.lt
  refine cont st2 hpc2 (rsp_back hsp hsp2) (fun e he c hc q hq => ?_) ?_ hsv2
  · have h := hv e he c hc q hq
    unfold MulUnreduced.outOf MulUnreduced.aW MulUnreduced.bW MulUnreduced.selfOf MulUnreduced.rhsOf at h
    rw [hdi, hsi, hdx, fbo, fbo, fbo] at h
    rw [show o + aoff e c q = o + (64 * (e / 2) + 32 * c + 16 * (e % 2) + 8 * q) from rfl, h,
      roW hpre hie hB.frame hanw haO haK (o := 16 * e + 8 * 0) (by omega),
      roW hpre hie hB.frame hanw haO haK (o := 16 * e + 8 * 1) (by omega)]
    simp only [pr, Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.add_assoc]
  · refine hf2.mono fun p h => ?_
    rw [show MulUnreduced.outOf st1.data = Fb m + BitVec.ofNat 64 o from hdi] at h
    exact fr_of_in hpre ho h

/-- **`reduce`** of the frame's 256 bytes at 736 into its 128 at 480, from a call leaf with RSP 120. -/
theorem redcall {k i0 : Nat} (hred : Spec (Labels.label redL) AccReduce.Pre AccReduce.Post) {m : MachineData}
    (hpre : Pre m) {i : Nat} {st1 : MachineState} {env : Env} (hB : Bs m i st1)
    (hpc : Stop.Ok env k st1 (.call redL i0)) (hsp : rspOf st1.data = Fb m + BitVec.ofNat 64 120)
    (hsi : st1.data.regs.get64 .rsi = Fb m + BitVec.ofNat 64 736)
    (hdi : st1.data.regs.get64 .rdi = Fb m + BitVec.ofNat 64 480) {R : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + i0) → rspOf st2.data = Fb m + BitVec.ofNat 64 128 →
      (∀ e < 8, ∀ c < 2, word st2.data.dmem (Fb m + BitVec.ofNat 64 (480 + (16 * e + 8 * c))) =
        red64 (word st1.data.dmem (Fb m + BitVec.ofNat 64 (736 + aoff e c 0)))
          (word st1.data.dmem (Fb m + BitVec.ofNat 64 (736 + aoff e c 1)))) →
      SameOutside st1.data.dmem st2.data.dmem (FR m 480 608) → Saved st1.data st2.data →
      Eventually (step1 Host.exe) R st2) :
    Eventually (step1 Host.exe) R st1 := by
  obtain ⟨hga, g1, g2, g3, g4, g5, g6⟩ := gp hpre
  have hk := hB.fix.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  have hie : i ≤ eOf m := Nat.le_of_lt hB.lt
  have rK : Apart AccReduce.T 16 (T m) 1376 := hpre.rK
  have r0 := hpre.rNw
  unfold Apart at rK
  unfold NoWrap at r0
  have hP : AccReduce.Pre st1.data := by
    have e1 : AccReduce.accOf st1.data = Fb m + BitVec.ofNat 64 736 := hsi
    have e2 : AccReduce.outOf st1.data = Fb m + BitVec.ofNat 64 480 := hdi
    have fa := frame_part hmF hnF (Kept.refl _) (o := 736) (n := 256) (by decide) (by decide)
    have fo := frame_part hmF hnF (Kept.refl _) (o := 480) (n := 128) (by decide) (by decide)
    have fk := frame_part hmF hnF (Kept.refl _) (o := 120) (n := 8) (by decide) (by decide)
    have na := frame_nat hnF (o := 736) (by decide)
    have no := frame_nat hnF (o := 480) (by decide)
    have nk := frame_nat hnF (o := 120) (by decide)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hpre.rMap.of_kept hk, hpre.rNw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      try simp only [e1, e2, hsp]
    · exact fa.1
    · exact fa.2
    · exact fo.1
    · exact fo.2
    · exact fk.1
    · exact fk.2
    · rw [roW0 hpre hie hB.frame hpre.rNw hpre.oR.symm hpre.rK (by decide)]; exact hpre.r0
    · rw [roW hpre hie hB.frame hpre.rNw hpre.oR.symm hpre.rK (by decide)]; exact hpre.r1
    · rw [na]; omega
    · rw [no]; omega
    · exact frame_apart hnF (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact frame_apart hnF (by decide) (by decide) (by decide) (by decide) (by decide)
    · unfold Apart; rw [na]; omega
    · exact frame_apart hnF (by decide) (by decide) (by decide) (by decide) (by decide)
    · unfold Apart; rw [no]; omega
    · unfold Apart; rw [nk]; omega
  refine call_leaf hpc hred hP fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨hv, hf2, hsv2⟩ := hq
  refine cont st2 hpc2 (rsp_back hsp hsp2) (fun e he c hc => ?_) ?_ hsv2
  · have h := hv e he c hc
    unfold AccReduce.outOf AccReduce.accW AccReduce.accOf at h
    rw [hdi, hsi, fbo, fbo, fbo] at h
    exact h
  · refine hf2.mono fun p h => ?_
    rw [show AccReduce.outOf st1.data = Fb m + BitVec.ofNat 64 480 from hdi] at h
    exact fr_of_in hpre (by decide) h

end

end

end X86.Pilot.NC33Model
