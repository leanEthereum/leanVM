module

public import X86.Pilot.LeavesExit

/-!
# `leaf::Formula::leaves`: `mul_base_unreduced` and `reduce`

`mul_base_unreduced` of term `t` from the facts at its call (`MC`) to `AM` (`mbuCall`); `Acc8::reduce` of the
accumulators after every term (`RC`) to `AR` (`redCall`). Also the frame parts the callees use (`mapF`, `inF`).
-/

namespace X86.Pilot.LeavesCalls

open X86.Sym X86.Pilot.LeavesWalks X86.Pilot.LeavesModel X86.Pilot.LeavesInv X86.Pilot.LeavesGeo
open X86.Pilot.ReduceMap (red64)

@[expose] public section

theorem word_of_li {d : DataMem} {a x : BitVec 64} (h : Mem.loadInt d a 8 = some (x.toNat : Int)) : word d a = x := by
  unfold word
  rw [h, Option.getD_some, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem fb_off (m : MachineData) (a b : Nat) :
    FB m + BitVec.ofNat 64 a + BitVec.ofNat 64 b = FB m + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

variable [Host]

/-- A part of the frame, mapped and not wrapping. -/
theorem mapF {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) {o n : Nat} (h : o + n ≤ 1024) :
    Mapped d (FB m + BitVec.ofNat 64 o) n ∧ NoWrap (FB m + BitVec.ofNat 64 o) n := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  exact part_ok hpre.kMap hpre.kNw hk (by rw [fb_add hpre (by omega)]; omega) (by rw [fb_add hpre (by omega)]; omega)

/-- A byte of a frame range, as a number. -/
theorem inF {m : MachineData} (hpre : Pre m) {o n : Nat} (h : o + n ≤ 1024) {p : BitVec 64}
    (hp : InRange (FB m + BitVec.ofNat 64 o) n p) : (FB m).toNat + o ≤ p.toNat ∧ p.toNat < (FB m).toNat + o + n := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  rw [inRange_iff (by rw [fb_add hpre (by omega)]; omega), fb_add hpre (by omega)] at hp
  omega

/-- A frame range lies in the frame. -/
theorem inF_fb {m : MachineData} (hpre : Pre m) {o n : Nat} (h : o + n ≤ 1024) {p : BitVec 64}
    (hp : InRange (FB m + BitVec.ofNat 64 o) n p) : InRange (FB m) 1024 p :=
  hp.widen0 h (fbNw hpre)

/-- The constants' offsets. -/
def cwsN : List (Nat × BitVec 64) :=
  [(144, 0), (152, 0), (160, 0), (168, 0), (176, 0), (184, 0), (208, 0), (216, 0), (232, 0)]

omit [Host] in
theorem wordsOff_cws (m : MachineData) (N o n : Nat) : wordsOff (cws m) N o n = wordsOff cwsN N o n := rfl

def cws0N : List (Nat × BitVec 64) := [(144, 0), (152, 0), (168, 0), (176, 0), (184, 0)]

omit [Host] in
theorem wordsOff_cws0 (m : MachineData) (N o n : Nat) : wordsOff (cws0 m) N o n = wordsOff cws0N N o n := rfl

omit [Host] in
theorem wordsAvoid_cws0 (m : MachineData) (r N : Nat) (lim : List (Nat × Nat × Nat)) :
    wordsAvoid (cws0 m) r N lim = wordsAvoid cws0N r N lim := rfl

omit [Host] in
theorem wordsAvoid_cws (m : MachineData) (r N : Nat) (lim : List (Nat × Nat × Nat)) :
    wordsAvoid (cws m) r N lim = wordsAvoid cwsN r N lim := rfl

/-- The constants miss a frame range (decided by `wordsOff`). -/
theorem cws_off {m : MachineData} (hpre : Pre m) {L : List (Nat × BitVec 64)} {o n : Nat}
    (hw : wordsOff L 1024 o n = true) (h : o + n ≤ 1024) :
    ∀ p ∈ L, ∀ j < 8, ¬InRange (FB m + BitVec.ofNat 64 o) n (FB m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) :=
  words_off (fbNw hpre) hw h

/-! ## `mul_base_unreduced` -/

theorem mbuPre {m : MachineData} (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem)
    (hsi : d.regs.get64 .rsi = FB m + BitVec.ofNat 64 544) (hdi : d.regs.get64 .rdi = FB m + BitVec.ofNat 64 256)
    (hsp : rspOf d = FB m + BitVec.ofNat 64 120) : MulBaseUnreduced.Pre d := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  have eA := fb_add hpre (o := 544) (by decide)
  have eO := fb_add hpre (o := 256) (by decide)
  have eK := fb_add hpre (o := 120) (by decide)
  unfold MulBaseUnreduced.Pre
  simp only [reg]
  rw [hsi, hdi, hsp]
  refine ⟨(mapF hpre hk (by decide)).1, (mapF hpre hk (by decide)).2, by rw [eA]; omega,
    (mapF hpre hk (by decide)).1, (mapF hpre hk (by decide)).2, by rw [eO]; omega,
    (mapF hpre hk (by decide)).1, (mapF hpre hk (by decide)).2, ?_, ?_, ?_⟩ <;> unfold Apart
  · rw [eA, eO]; omega
  · rw [eA, eK]; omega
  · rw [eO, eK]; omega

theorem termOut_eq (m : MachineData) (t w : Nat) :
    termOut m t w = (BitVec.clmul (wT m t (w / 4 % 2)) (kT m t (2 * (w / 8) + w / 2 % 2))).extractLsb' (64 * (w % 2))
        64 :=
  rfl

/-- **`mul_base_unreduced` of term `t`**: the broadcast weight times the factors, at 256. -/
theorem mbuCall {k : Nat} (hmbu : Spec (Labels.label mbuL) MulBaseUnreduced.Pre MbuFrame.PostS) {m : MachineData}
    (hpre : Pre m) {t : Nat} {env : Env} {st : MachineState} (hpc : Stop.Ok env k st (.call mbuL 235))
    (hC : MC m t st) : Eventually (step1 Host.exe) (AM k m t) st := by
  have hB := hC.ctx.base
  refine call_leaf hpc hmbu (mbuPre hpre hB.cf.kept hC.rsi hC.rdi hC.rsp) fun st2 hpc2 hsp2 hQ => .done _ ?_
  obtain ⟨hout, hf, hsv⟩ := hQ
  simp only [reg] at hf hout
  rw [hC.rdi] at hf
  have hY : ∀ p, InRange (FB m + BitVec.ofNat 64 256) 256 p → (FB m).toNat + 256 ≤ p.toNat ∧
      p.toNat < (FB m).toNat + 512 := fun p hp => by have := inF hpre (o := 256) (n := 256) (by decide) hp; omega
  refine ⟨hpc2, ⟨hC.ctx.zr, hC.ctx.tl, (hsv.1 .r13 rfl).trans hC.ctx.r13,
    spill_keep hpre hC.ctx.spill hf fun p hp => by have := hY p hp; omega,
    base_call hpre hB hsv hf (fun p hp => inF_fb hpre (by decide) hp) (cws_off hpre (by rw [wordsOff_cws]; decide)
        (by decide))⟩,
    rsp_back hC.rsp hsp2, (hsv.1 .rbx rfl).trans hC.rbx, (hsv.1 .r14 rfl).trans hC.r14, fun w hw => ?_⟩
  have h0 := word_of_li (hout w hw)
  simp only [reg] at h0
  rw [hC.rdi, fb_off] at h0
  unfold fwd
  rw [h0, termOut_eq]
  unfold MulBaseUnreduced.outWord
  simp only [reg]
  rw [hC.rsi, fb_off, hC.fac _ (by omega)]
  have hb := hC.bc (2 * (2 * (w / 8) + w / 2 % 2) + w / 4 % 2) (by omega)
  unfold fwd at hb
  rw [hb, show (2 * (2 * (w / 8) + w / 2 % 2) + w / 4 % 2) % 2 = w / 4 % 2 by omega]

/-! ## `Acc8::reduce` -/

theorem redPre {m : MachineData} (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem)
    (hf : SameOutside m.dmem d.dmem (InRange (T m) 1104))
    (hsi : d.regs.get64 .rsi = FB m + BitVec.ofNat 64 256) (hdi : d.regs.get64 .rdi = FB m + BitVec.ofNat 64 544)
    (hsp : rspOf d = FB m + BitVec.ofNat 64 120) : AccReduce.Pre d := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  have eA := fb_add hpre (o := 256) (by decide)
  have eO := fb_add hpre (o := 544) (by decide)
  have eK := fb_add hpre (o := 120) (by decide)
  have tR := (sep hpre).tR
  have tN := hpre.rNw
  unfold Apart at tR
  unfold NoWrap at tN
  have hT : ∀ o, o + 8 ≤ 16 → word d.dmem (AccReduce.T + BitVec.ofNat 64 o) =
      word m.dmem (AccReduce.T + BitVec.ofNat 64 o) := fun o ho => keepIn hpre hf hpre.rNw tR.symm ho
  have hT0 := hT 0 (by decide)
  rw [BitVec.add_zero] at hT0
  have ha : AccReduce.accOf d = FB m + BitVec.ofNat 64 256 := hsi
  have ho : AccReduce.outOf d = FB m + BitVec.ofNat 64 544 := hdi
  have mA := mapF hpre hk (o := 256) (n := 256) (by decide)
  have mO := mapF hpre hk (o := 544) (n := 128) (by decide)
  have mK := mapF hpre hk (o := 120) (n := 8) (by decide)
  refine ⟨ha ▸ mA.1, ha ▸ mA.2, ho ▸ mO.1, ho ▸ mO.2, hsp ▸ mK.1, hsp ▸ mK.2, hpre.rMap.of_kept hk, hpre.rNw,
    hT0.trans hpre.r0, (hT 8 (by decide)).trans hpre.r1, by rw [ha, eA]; omega, by rw [ho, eO]; omega, ?_, ?_, ?_, ?_,
    ?_, ?_⟩ <;> unfold Apart <;> (try rw [ha]) <;> (try rw [ho]) <;> (try rw [hsp]) <;> (try rw [eA]) <;>
    (try rw [eO]) <;> (try rw [eK]) <;> omega

/-- **`reduce` of the accumulators after every term**: the reduced rows at 544. -/
theorem redCall {k : Nat} (hred : Spec (Labels.label redL) AccReduce.Pre AccReduce.Post) {m : MachineData}
    (hpre : Pre m) {env : Env} {st : MachineState} (hpc : Stop.Ok env k st (.call redL 291)) (hR : RC m st) :
    Eventually (step1 Host.exe) (AR k m) st := by
  have hB := hR.base
  refine call_leaf hpc hred (redPre hpre hB.cf.kept hB.fr hR.rsi hR.rdi hR.rsp) fun st2 hpc2 hsp2 hQ => .done _ ?_
  obtain ⟨hout, hf, hsv⟩ := hQ
  simp only [AccReduce.outOf] at hf hout
  rw [hR.rdi] at hf hout
  refine ⟨hpc2, hR.zr, rsp_back hR.rsp hsp2, (hsv.1 .rbx rfl).trans hR.rbx, (hsv.1 .r14 rfl).trans hR.r14,
    (hsv.1 .r15 rfl).trans hR.r15, fun e he c hc => ?_,
    base_call hpre hB hsv hf (fun p hp => inF_fb hpre (by decide) hp) (cws_off hpre (by rw [wordsOff_cws0]; decide)
      (by decide))⟩
  have h0 := hout e he c hc
  rw [fb_off] at h0
  unfold fwd
  rw [show 544 + 16 * e + 8 * c = 544 + (16 * e + 8 * c) by omega, h0]
  unfold AccReduce.accW
  simp only [AccReduce.accOf]
  rw [hR.rsi, fb_off, fb_off]
  have e0 := hR.acc (8 * (e / 2) + 4 * c + 2 * (e % 2)) (by omega)
  have e1 := hR.acc (8 * (e / 2) + 4 * c + 2 * (e % 2) + 1) (by omega)
  unfold fwd at e0 e1
  rw [show 256 + (64 * (e / 2) + 32 * c + 16 * (e % 2) + 8 * 0) = 256 + 8 * (8 * (e / 2) + 4 * c + 2 * (e % 2)) by
    omega, e0, show 256 + (64 * (e / 2) + 32 * c + 16 * (e % 2) + 8 * 1) =
      256 + 8 * (8 * (e / 2) + 4 * c + 2 * (e % 2) + 1) by omega, e1]

end

end X86.Pilot.LeavesCalls
