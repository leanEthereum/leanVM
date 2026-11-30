module

public import X86.Pilot.LayoutOfFinPKit
public import X86.Pilot.LayoutOfFinWalks2
public import X86.Pilot.RustAlloc
import all X86.Pilot.LayoutOfFinWalks
import all X86.Pilot.LayoutOfFinWalks2

/-!
# `cpu::layout::layout_of`: `__rust_alloc` for the placements

Back from `stack_offsets` (407): the placements' size `16 * 158` checked, the offsets' length and `log2_ceil` saved,
`__rust_alloc(2528, 8)` (`stepM407`, to `A426`). The blocks of `M407` as `EB` (`eb_of`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfFinWalks
open X86.Code.F.Layout_layout_of (code)

@[expose] public section

variable [XHost] [AllocModel]

/-- `M407`'s blocks. -/
theorem eb_of {k : Nat} {m : MachineData} {d0 : DataMem} {q ob : BitVec 64} {st : MachineState}
    (h : M407 k m d0 q ob st) :
    EB m d0 q (ptrAt st.data.dmem (F m + 144#64)) (capAt st.data.dmem (F m + 144#64)) ob st.data.dmem := by
  have hob := h.ob
  have hcl := cmt_len m
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩ := hob.own (by rw [hcl]; decide)
  rw [hcl] at o2 o3 o4 o5 o6 o7 o8
  exact ⟨h.kb, h.ks, h.cv, ⟨o1, o2, o3, o4, o5, o6, o7, o8, hob.val⟩⟩

/-- **`__rust_alloc` for the placements.** -/
theorem stepM407 {k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (MallocKit.NonNull RustAlloc.Post))
    {m : MachineData} (hpre : Pre m) {d0 : DataMem} {q ob : BitVec 64} (st : MachineState) (h : M407 k m d0 q ob st) :
    Eventually (stepX) (A426 k m d0 q (ptrAt st.data.dmem (F m + 144#64)) (capAt st.data.dmem (F m + 144#64)) ob)
      st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hk := h.fx.cf.kept
  have hk0 := h.fx.k0
  have heb := eb_of h
  let E := Env.ofMachine st.data [(Fb m, 960)] (fun _ => 0) (Host.addrOf (k + 426)).toBitVec
  have hwf : E.WF := wf0 hpre hk
  have hrsp : st.data.regs.get64 .rsp = Fb m + BitVec.ofNat 64 16 := by rw [rsp_fold, h.rsp, fb16]
  have hal := fb_al hpre
  have hm : Match E SF st.data := by match_with using [SF] [hrsp] [hal]
  have hqn := h.kb.nw
  unfold NoWrap at hqn
  have hr14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 2528 := h.r14
  have hsub : BinOp.apply .sub .W64 (st.data.regs.get64 .r15) (st.data.regs.get64 .rbp) = BitVec.ofNat 64 2528 := by
    show BinOp.apply .sub .W64 (reg st.data .r15) (reg st.data .rbp) = _
    rw [h.r15, h.rbp]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.add_comm, BitVec.add_sub_cancel]; rfl
  walk_open hp f407 hwf h.pc hm [hr14, hsub] [] as st1 hm1 hc1 hpc1
  rotate_left
  · exfalso
    have hc : (CmpOp.apply .ult .W64 (BinOp.apply .sub .W64 (st.data.regs.get64 .r15) (st.data.regs.get64 .rbp))
        (BitVec.ofNat 64 9223372036854775800) || CmpOp.apply .eq .W64 (BinOp.apply .sub .W64
        (st.data.regs.get64 .r15) (st.data.regs.get64 .rbp)) (BitVec.ofNat 64 9223372036854775800)) = false := hc1.1
    rw [hsub] at hc; exact absurd hc (by decide)
  ok_split f407_ok with a1kp a1bx a1si a1di a1sp a1r10 a1r13 a1r14 a1r15 a1ra a1w40 a1w88 a1ww a1rg
  have hke1 : KE m d0 st1 := KE.walkR hpre h.fx.toKE (R := [(Fb m, 960)]) rfl hm1 hwf a1ww (by decide)
    (avoid_of (ws_off' m) (by omega) rfl) (avoidE m (by decide))
  have hk1 := hke1.cf.kept
  have f1 := frR hm1 hwf a1ww (r := 0) rfl (by decide)
  have hsp1 : rspOf st1.data = F m - 8#64 := ((reg_of hm1 a1sp).trans (eval_ptr rfl 8)).trans (fb8 hpre)
  have hs1 : (rspOf st1.data).toNat = (F m).toNat - 8 := by
    rw [hsp1, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, toNat_below (by omega)]
  have hWn : (RustAlloc.W st1.data).toNat = (F m).toNat - 8 - (stack + 32) := by
    unfold RustAlloc.W; rw [toNat_below (by omega), hs1]
  have hdi1 : reg st1.data .rdi = BitVec.ofNat 64 2528 := (reg_of hm1 a1di).trans hsub
  have hsi1 : reg st1.data .rsi = BitVec.ofNat 64 8 := reg_of hm1 a1si
  have hwG := hpre.wG
  have hbw := AllocModel.base_nw
  have hwn : NoWrap (W m) (wN + 8) := hpre.wNw
  unfold Apart at hwG
  unfold NoWrap at hbw hwn
  have hP : RustAlloc.Pre st1.data := by
    refine ⟨by unfold RustAlloc.alignOf; rw [hsi1]; decide, by omega, ?_, by unfold NoWrap; omega,
      by unfold Apart; omega, hke1.cf.df.trans hpre.df⟩
    have he : RustAlloc.W st1.data = W m + BitVec.ofNat 64 3120 :=
      BitVec.eq_of_toNat_eq (by rw [hWn, toNat_add_ofNat _ _ (by omega)]; omega)
    rw [he]
    exact (hpre.wMap.shift (by omega)).of_kept hk1
  -- What the walk writes: frame bytes, data memory at the base.
  have hX1 : ∀ a, (∃ p ∈ [((0 : Nat), (8 : Nat), (16 : Nat)), (0, 40, 48), (0, 88, 96)],
      (Fb m).toNat + p.2.1 ≤ a.toNat ∧ a.toNat < (Fb m).toNat + p.2.2) →
      (d0.get? a).isSome ∨ st.data.dmem.get? a = none ∨ InRange base size a ∨ False :=
    fun a ha => .inl (lim_some hpre hk0 (by decide) ha)
  have hlv1 : ∀ x, live st1.data.dmem x = live st.data.dmem x := MallocKit.live_eq f1 fun i hi hx => by
    obtain ⟨p, hp', a, b⟩ := hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rw [toNat_add_ofNat _ _ (by omega)] at a b
    rcases hp' with rfl | rfl | rfl <;> dsimp only at a b <;> omega
  have heb1 := heb.keepG f1 hX1 (fun _ _ h => h) (fun _ _ _ h => h) (fun _ _ h => h) fun x _ => hlv1 x
  let X : BitVec 64 → Prop := fun a => st1.data.dmem.get? a = none ∨ InRange base size a ∨
    InRange (RustAlloc.W st1.data) (stack + 32) a
  have hW1 : (RustAlloc.W st1.data).toNat + (stack + 32) ≤ (F m).toNat - 8 := by omega
  have hXm : ∀ o, o + 8 ≤ 944 → ∀ j < 8, ¬X (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := fun o ho j hj hx => by
    rcases hx with hx | hx | hx
    · have := frame_some hpre hk1 (o := o) (j := j) (by omega); rw [hx] at this; exact absurd this (by decide)
    · exact word_reg hpre ho j hj hx
    · exact word_low hpre ho hW1 j hj hx
  have hX2 : ∀ a, X a → (d0.get? a).isSome ∨ st1.data.dmem.get? a = none ∨ InRange base size a ∨ False :=
    fun a ha => by
      rcases ha with ha | ha | ha
      · exact .inr (.inl ha)
      · exact .inr (.inr (.inl ha))
      · rw [inRange_iff (by omega)] at ha
        exact .inl (hk0 _ (win_some hpre (by rw [inRange_iff (by omega)]; omega)))
  refine CallFrame.step hke1.cf hpc1 hra hP (X := X) (fun d' hq => ⟨(hq.1.2.1 hq.2).2.2.2.mono fun a ha => ?_,
    hq.1.2.2⟩) (fun p hp j hj => hXm p.1 (ws_off m p hp).2 j hj) fun st2 hpc2 hsp2 hq hcf2 hcs2 => ?_
  · rcases ha with ha | ha | ha
    · obtain ⟨i, hi, rfl⟩ := in_off' ha
      exact .inl ((hq.1.2.1 hq.2).1.2.1 i hi)
    · exact .inr (.inl ha)
    · exact .inr (.inr ha)
  obtain ⟨⟨-, hq1, hsv⟩, hne⟩ := hq
  obtain ⟨c5, -, c6, c8⟩ := hq1 hne
  have hsz : RustAlloc.sizeOf st1.data = 2528 := by
    unfold RustAlloc.sizeOf; rw [hdi1]; rfl
  rw [hsz] at c5 c6 c8
  have hf2 : SameOutside st1.data.dmem st2.data.dmem X := c8.mono fun a ha => by
    rcases ha with ha | ha | ha
    · obtain ⟨i, hi, rfl⟩ := in_off' ha
      exact .inl (c5.2.1 i hi)
    · exact .inr (.inl ha)
    · exact .inr (.inr ha)
  have hnn : ∀ x, (st1.data.dmem.get? x).isSome → x ≠ reg st2.data .rax := fun x hx e => by
    have := c5.2.1 0 (by decide)
    rw [BitVec.add_zero, ← e] at this
    rw [this] at hx; exact absurd hx (by decide)
  have heb2 := heb1.keepG hf2 hX2 (fun _ _ h => h) (fun _ _ _ h => h) (fun _ _ h => h) fun x hx => by
    refine c6.2 x (hnn x ?_)
    rcases hx with rfl | ⟨hc, rfl⟩ | rfl
    · have := heb1.kb.map 0 (by decide); rwa [BitVec.add_zero] at this
    · obtain ⟨-, -, o3, -⟩ := heb1.cv.own hc
      have := o3 0 (by have := heb1.cv.c63; omega); rwa [BitVec.add_zero] at this
    · have := heb1.obk.map 0 (by decide); rwa [BitVec.add_zero] at this
  -- The frame words through the walk and the call.
  have w2 : ∀ o, o + 8 ≤ 944 → word st2.data.dmem (F m + BitVec.ofNat 64 o) =
      word st1.data.dmem (F m + BitVec.ofNat 64 o) := fun o ho => hf2.word (hXm o ho)
  have w1 : ∀ o, o + 8 ≤ 944 → (o + 8 ≤ 24 ∨ 32 ≤ o) → (o + 8 ≤ 72 ∨ 80 ≤ o) → 0 ≤ o →
      word st1.data.dmem (F m + BitVec.ofNat 64 o) = word st.data.dmem (F m + BitVec.ofNat 64 o) :=
    fun o ho h1 h2 _ => f1.word fun i hi hx => by
      obtain ⟨x, hx', a, b⟩ := hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
      rw [off2, toNat_add_ofNat _ _ (by omega)] at a b
      rcases hx' with rfl | rfl | rfl <;> dsimp only at a b <;> omega
  have hw1 : ∀ o, o + 8 ≤ 944 → word st1.data.dmem (F m + BitVec.ofNat 64 o) =
      (loadSym f407.S1.mem 0 (o + 16) 8).eval E := fun o ho => by
    rw [← Fb_add]; exact hm1.word hwf (r := 0) (sz := 960) (by rw [a1rg]; rfl) rfl (by omega)
  have hob := h.ob
  have hcl := cmt_len m
  refine .done _ ⟨hpc2, ?_, ?_, h.q0, heb2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsp2, hsp1, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← fb8 hpre, off2, fb16]
  · refine KE.step hpre hke1 hcf2 (hke1.fw.keep hf2 fun p hp j hj => hXm p.1 (by
      have := fwsE_off m p hp; omega) j hj) hf2 (fun a ha => ?_) (fun x hx => c6.2 x (hnn x hx))
      (hke1.kd.trans hsv.2.1)
    rcases ha with ha | ha | ha
    · exact .inr ha
    · exact .inl (.inr (.inr (.inl ha)))
    · exact .inl (xk_win hpre d0 (by omega) (by omega) ha)
  · refine ⟨hne, c6.1, c5.2.2.1, c5.1, c5.2.2.2, fun i hi => fresh0 hpre hke1.fr hk1
      (not_inRange_of_apart c5.2.2.2 c5.1 hbw hi) (c5.2.1 i hi), fresh_ap c5.2.1 c5.1 (by decide) heb1.kb.map
      (by decide), fresh_ap c5.2.1 c5.1 (by decide) heb1.obk.map (by decide), fun hc => ?_⟩
    obtain ⟨-, -, o3, -⟩ := heb1.cv.own hc
    exact fresh_ap c5.2.1 c5.1 (by decide) o3 (by have := heb1.cv.c63; omega)
  · rw [show F m + 16#64 = F m + BitVec.ofNat 64 16 from rfl, w2 16 (by omega),
      w1 16 (by omega) (.inl (by omega)) (.inl (by omega)) (by omega)]
    exact h.w16
  · rw [show F m + 24#64 = F m + BitVec.ofNat 64 24 from rfl, w2 24 (by omega), hw1 24 (by omega), a1w40]
    exact (ld0 hpre hk (o := 528) (by omega)).trans hob.w528
  · rw [show F m + 64#64 = F m + BitVec.ofNat 64 64 from rfl, w2 64 (by omega),
      w1 64 (by omega) (.inr (by omega)) (.inl (by omega)) (by omega)]
    exact h.w64
  · rw [show F m + 72#64 = F m + BitVec.ofNat 64 72 from rfl, w2 72 (by omega), hw1 72 (by omega), a1w88]
    refine (ld0 hpre hk (o := 504) (by omega)).trans ?_
    rw [hob.w504, hcl]
  · unfold capAt
    rw [show F m + 144#64 = F m + BitVec.ofNat 64 144 from rfl, w2 144 (by omega),
      w1 144 (by omega) (.inr (by omega)) (.inr (by omega)) (by omega)]
  · refine (hcs2 .rbx rfl).trans ((reg_of hm1 a1bx).trans ?_)
    refine (ld0 hpre hk (o := 520) (by omega)).trans ?_
    rw [hob.w520, hcl]
  · exact (hcs2 .rbp rfl).trans ((reg_all hm1 a1kp (by simp)).trans h.rbp)
  · refine (hcs2 .r12 rfl).trans ((reg_all hm1 a1kp (by simp)).trans h.r12)
  · exact (hcs2 .r13 rfl).trans ((reg_of hm1 a1r13).trans ((ld0 hpre hk (o := 512) (by omega)).trans hob.w512))
  · exact (hcs2 .r14 rfl).trans (reg_of hm1 a1r14)
  · exact (hcs2 .r15 rfl).trans ((reg_of hm1 a1r15).trans hsub)

end

end X86.Pilot.LayoutOf
