module

public import X86.Pilot.PBS19

/-!
# `coverage::Region::plan`: `all`'s header, to the copy loop

`s37`: back from `__rust_alloc`, the null test (never: `NonNull`), `all`'s header into the frame (capacity `n0` at
112, the block at 120, length 0 at 128), then the copy loop's head (`n0 ≠ 0`).
-/

namespace X86.Pilot.PB

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.PBModel X86.Pilot.MallocKit X86.Cfg
open X86.Pilot.PBWalks X86.Code.F.Plan

@[expose] public section

variable [AllocModel] [XHost]

/-- `A37`'s frame facts. -/
theorem A37.fix {k : Nat} {m : MachineData} {st : MachineState} (h : A37 k m st) : Fix m st.data :=
  ⟨h.core.cf, h.core.out, h.core.mem, h.core.ro⟩

/-- **To the copy loop's head.** -/
theorem s37 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {st : MachineState} (h : A37 k m st) :
    Eventually stepX (H51 k m 0) st := by
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  obtain ⟨hBm, hBn, hBg⟩ := B_ok hpre
  have hal := hpre.al
  have hk := h.core.cf.kept
  have hfx := h.fix
  let E := Env.ofMachine st.data [(B m, 320)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hBm.of_kept hk, hBn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : rspOf st.data = B m + BitVec.ofNat 64 16 := h.core.rsp
  have hm : Match E S37 st.data := by
    match_with using [S37] [hrsp] [hB, h0, h1, hal]
  have hn50 := n0_lt m hpre
  obtain ⟨hnz, -⟩ := h.buf.own h.n0
  have hrax : (Sym.reg .rax).eval E = reg st.data .rax := rfl
  have hr15 : (Sym.reg .r15).eval E = BitVec.ofNat 64 (F0 m).length := h.r15
  ok_split w37_ok with a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 b6 b7 b8 c0 c1 c2 c3 c4 c5 c6 c7 c8
  walk_open hp w37 hwf h.core.pc hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    have := (zt _ hc1.1).mp rfl
    rw [hrax] at this
    exact hnz (BitVec.eq_of_toNat_eq this)
  · exfalso
    have := (zt _ hc1.1).mp rfl
    rw [hr15, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_only [hn50])] at this
    exact h.n0 this
  · have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B m + BitVec.ofNat 64 112) (136 - 112)) :=
      hm1.sameOutside_range hwf c7 (r := 0) (sz := 320) (lo := 112) (hi := 136) rfl (hBn.mono (by decide))
        (by decide)
    have hfx1 := hfx.walk hpre (by decide) (by decide) (by decide) hf1 hm1.df (hm1.kept hwf)
    have hw : ∀ o, o + 8 ≤ 320 → word st1.data.dmem (B m + BitVec.ofNat 64 o) =
        (loadSym w37.S2.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 320) (by rw [c8]; rfl) rfl ho
    have hl := live_frame hpre (by decide) (by decide) hf1
    have hX : ∀ q, InRange (B m + BitVec.ofNat 64 112) (136 - 112) q → (m.dmem.get? q).isSome ∨
        st.data.dmem.get? q = none ∨ InRange base size q :=
      fun q hq => .inl (frame_some hpre (in_frame hpre (by decide) (by decide) hq))
    have hkeep : ∀ (r : Reg64), r ∈ [Reg64.rax, Reg64.rdx, Reg64.rsi, Reg64.rdi, Reg64.r8, Reg64.r9, Reg64.r10,
        Reg64.r11] → st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr => reg_all hm1 c1 hr
    have hcs := hm1.calleeSaved c0
    have h120 : fw st1.data m 120 = reg st.data .rax := by unfold fw; rw [hw 120 (by decide), c5]; rfl
    have hra1 : st1.data.regs.get64 .rax = st.data.regs.get64 .rax := hkeep .rax (by simp)
    refine .done _ ⟨⟨hpc1, by reg_fast [] [], hfx1.cf, hfx1.out, hfx1.mem, hfx1.ro⟩, ?_, Nat.pos_of_ne_zero h.n0,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold fw
      rw [hf1.word fun j hj => nin_frame hpre (by decide) (by decide) (.inr (by omega_only [hj]))
        (by omega_only [hj])]
      exact h.chp
    · show st1.data.regs.get64 .rbx = _
      rw [hcs .rbx rfl]
      refine h.rbx.trans ?_
      unfold PushKit.ptrAt
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (hf1.word fun j hj => nin_frame hpre (by decide) (by decide) (.inl (by omega_only []))
        (by omega_only [hj])).symm
    · show st1.data.regs.get64 .rbp = _
      rw [hcs .rbp rfl]; exact h.rbp
    · show st1.data.regs.get64 .r12 = _
      rw [hcs .r12 rfl]; exact h.r12
    · show st1.data.regs.get64 .r13 = _
      rw [hcs .r13 rfl]; exact h.r13
    · show st1.data.regs.get64 .r14 = _
      rw [hcs .r14 rfl]; exact h.r14
    · show st1.data.regs.get64 .r15 = _
      rw [hcs .r15 rfl]; exact h.r15
    · show st1.data.regs.get64 .rcx = _
      rw [hm1.regs .rcx _ c2]
      rfl
    · show st1.data.regs.get64 .rax = _
      rw [hra1, h120, Nat.mul_zero, BitVec.add_zero]
    · unfold fw
      rw [hw 112 (by decide), c6]
      exact h.r15
    · rw [h120, List.take_zero]
      exact h.buf.keep hf1 hX (fun q _ => hl q) (hm1.kept hwf)
    · have hhd : ∀ o, 240 ≤ o → o + 8 ≤ 264 → word st1.data.dmem (B m + BitVec.ofNat 64 o) =
          word st.data.dmem (B m + BitVec.ofNat 64 o) := fun o h1o h2o => hf1.word fun j hj =>
        nin_frame hpre (by decide) (by decide) (.inl (by omega_only [h1o])) (by omega_only [h2o, hj])
      have hcap : capAt st1.data.dmem (B m + BitVec.ofNat 64 240) =
          capAt st.data.dmem (B m + BitVec.ofNat 64 240) := by
        unfold capAt; rw [hhd 240 (by decide) (by decide)]
      have hpt : PushKit.ptrAt st1.data.dmem (B m + BitVec.ofNat 64 240) =
          PushKit.ptrAt st.data.dmem (B m + BitVec.ofNat 64 240) := by
        unfold PushKit.ptrAt
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, hhd (240 + 8) (by decide) (by decide)]
      rw [hcap, hpt, h120]
      exact h.ap

end

end X86.Pilot.PB
