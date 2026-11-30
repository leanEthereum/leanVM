module

public import X86.Pilot.LayoutOfTurnS245a

/-!
# `cpu::layout::layout_of`: a count column's store, the walk

Back from a count column's `malloc(32)` (245) to the next column's head or past the last (`walk245`): `Coord::Col`'s
tag and column in the block, the element `{1, block, 1}` in the column's slot.
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfTurnWalks (nCc ccE ccS U245 u245 u245_ok st245 raxZ lastC)
open X86.Code.F.Layout_layout_of (code)

@[expose] public section

/-- A block not data memory misses a mapped one. -/
theorem nin_fresh {d : DataMem} {b a : BitVec 64} {n k : Nat} (hf : ∀ i < n, d.get? (b + BitVec.ofNat 64 i) = none)
    (hm : Mapped d a k) : ∀ i < n, ¬InRange a k (b + BitVec.ofNat 64 i) := fun i hi hin => by
  obtain ⟨i', hi', he⟩ := in_off' hin
  have := hm i' hi'
  rw [← he, hf i hi] at this
  exact absurd this (by decide)

variable [XHost] [AllocModel]

/-- **A count column's store, the walk.** -/
theorem walk245 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {t : Nat} {d0 : DataMem}
    {p : BitVec 64} {j : Nat} (st : MachineState) (h : CM k m t d0 p j st) (st2 : MachineState)
    (hpc2 : st2.pc = Host.addrOf (k + 245)) (hsp2 : rspOf st2.data = F m) (hfx2 : TFix m t d0 st2)
    (hcs2 : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st.data.regs.get64 r)
    (hne : reg st2.data .rax ≠ 0)
    (hfr : ∀ i < 32, st.data.dmem.get? (reg st2.data .rax + BitVec.ofNat 64 i) = none)
    (hnw : NoWrap (reg st2.data .rax) 32) (hmap : Mapped st2.data.dmem (reg st2.data .rax) 32)
    (hrg : Apart (reg st2.data .rax) 32 base size) (hk2 : Kept st.data.dmem st2.data.dmem) {Q : MachineState → Prop}
    (cont : ∀ st3 : MachineState, ((st3.pc = Host.addrOf (k + 242) ∧ j + 1 < nCc t) ∨
        (st3.pc = Host.addrOf (k + 262) ∧ j + 1 = nCc t)) → rspOf st3.data = F m →
      SameOutside st2.data.dmem st3.data.dmem (fun a => InRange (reg st2.data .rax) 32 a ∨
        InRange (p + BitVec.ofNat 64 (24 * j)) 24 a) →
      Kept st2.data.dmem st3.data.dmem → (∀ x, live st3.data.dmem x = live st2.data.dmem x) →
      CallFrame m (F m) (ws m) st3.data →
      TagAt st3.data.dmem (reg st2.data .rax) 1 →
      word st3.data.dmem (reg st2.data .rax + 8#64) = BitVec.ofNat 64 j + word st2.data.dmem (F m + 16#64) →
      word st3.data.dmem (p + BitVec.ofNat 64 (24 * j)) = 1#64 →
      word st3.data.dmem (p + BitVec.ofNat 64 (24 * j) + 8#64) = reg st2.data .rax →
      word st3.data.dmem (p + BitVec.ofNat 64 (24 * j) + 16#64) = 1#64 →
      (∀ q ∈ [Reg64.rbx, .rbp, .r12], reg st3.data q = reg st.data q) → reg st3.data .r13 = F m + 160#64 →
      reg st3.data .r14 = p + BitVec.ofNat 64 (16 + 24 * (j + 1)) → reg st3.data .r15 = BitVec.ofNat 64 (j + 1) →
      Eventually stepX Q st3) : Eventually stepX Q st2 := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hjl := h.jlt
  have hn := nCc_pos h.fs.t6
  have hk := hfx2.cf.kept
  have hk0 := h.fs.fx.k0
  have hk1 := h.fs.fx.cf.kept
  have hcnw := h.cb.nw
  unfold NoWrap at hcnw
  have hqnN : (p + BitVec.ofNat 64 (24 * j)).toNat = p.toNat + 24 * j := toNat_add_ofNat _ _ (by omega)
  have hqn : NoWrap (p + BitVec.ofNat 64 (24 * j)) 24 := by unfold NoWrap; rw [hqnN]; omega
  have hqm : Mapped st2.data.dmem (p + BitVec.ofNat 64 (24 * j)) 24 :=
    (h.cb.map.of_kept hk2).shift (by omega)
  have hqf0 : ∀ i < 24, d0.get? (p + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 i) = none := fun i hi => by
    rw [off2]; exact h.cb.f0 _ (by omega)
  obtain ⟨hFm, hFn⟩ := frameM hpre hk
  have hbF : Apart (reg st2.data .rax) 32 (Fb m) 960 := fresh_ap hfr hnw (by omega) (frameM hpre hk1).1 (by omega)
  have hqF : Apart (p + BitVec.ofNat 64 (24 * j)) 24 (Fb m) 960 :=
    fresh_ap hqf0 hqn (by omega) (frameM hpre hk0).1 (by omega)
  have hbq : Apart (reg st2.data .rax) 32 (p + BitVec.ofNat 64 (24 * j)) 24 :=
    fresh_ap hfr hnw (by omega) (h.cb.map.shift (by omega)) (by omega)
  have hFn' := hFn
  have hnw' := hnw
  have hqn' := hqn
  have hbF' := hbF
  have hqF' := hqF
  have hbq' := hbq
  unfold Apart at hbF' hqF' hbq'
  unfold NoWrap at hFn' hnw' hqn'
  let E := Env.ofMachine st2.data [(Fb m, 960), (reg st2.data .rax, 32), (p + BitVec.ofNat 64 (24 * j), 24)]
    (fun _ => 0) 0
  have hwf : E.WF := by
    env_with [⟨hFm, hFn⟩, ⟨hmap, hnw⟩, ⟨hqm, hqn⟩] [g0, g2, g3, g5, hFn', hnw', hqn', hbF', hqF', hbq']
  have hrsp : st2.data.regs.get64 .rsp = Fb m + BitVec.ofNat 64 16 := by rw [rsp_fold, hsp2, fb16]
  have hr13 : st2.data.regs.get64 .r13 = Fb m + BitVec.ofNat 64 176 := by
    rw [Fb_add]; exact (hcs2 .r13 rfl).trans h.fs.r13
  have hr14 : st2.data.regs.get64 .r14 = p + BitVec.ofNat 64 (16 + 24 * j) := (hcs2 .r14 rfl).trans h.r14
  have hal := fb_al hpre
  have hm : Match E U245 st2.data := by
    match_with using [U245] [hrsp, hr13] [hal]
    show st2.data.regs.get64 .r14 = E.base 2 + BitVec.ofInt 64 16
    rw [Env.base_eq (b := p + BitVec.ofNat 64 (24 * j)) (n := 24) rfl, hr14,
      show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 from rfl, off2]
    congr 2
    omega
  have hnz : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (st2.data.regs.get64 .rax) (st2.data.regs.get64 .rax))
      (BitVec.ofNat 64 0) = false := andSelf_ne2 hne
  have hok := u245_ok
  ok_split (show _ from by unfold st245 at hok; exact hok) with kp sp r13 r14 r15 m10 m18 m20 m28 m30 ww rg
  have hr15 : st2.data.regs.get64 .r15 = BitVec.ofNat 64 j := (hcs2 .r15 rfl).trans h.r15
  have hrbx : st2.data.regs.get64 .rbx = BitVec.ofNat 64 (nCc t) := (hcs2 .rbx rfl).trans h.rbx
  have post : ∀ st3 : MachineState, Match E u245.S1 st3.data →
      ((st3.pc = Host.addrOf (k + 242) ∧ j + 1 < nCc t) ∨ (st3.pc = Host.addrOf (k + 262) ∧ j + 1 = nCc t)) →
      Eventually stepX Q st3 := by
    intro st3 hm1 hpc
    have f1 : SameOutside st2.data.dmem st3.data.dmem (fun a => InRange (reg st2.data .rax) 32 a ∨
        InRange (p + BitVec.ofNat 64 (24 * j)) 24 a) :=
      (hm1.sameOutside_within hwf ww).mono fun a ⟨q, hq', b, sz, hb, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
        rcases hq' with rfl | rfl | rfl <;> simp at hb <;> obtain ⟨rfl, rfl⟩ := hb <;> dsimp only at h1 h2
        · exact .inl (by rw [inRange_iff hnw']; omega)
        · exact .inl (by rw [inRange_iff hnw']; omega)
        · exact .inr (by rw [inRange_iff hqn']; omega)
    have hap : ∀ q ∈ [((1 : Nat), (0 : Nat), (4 : Nat)), (1, 8, 16), (2, 0, 24)], q.1 ≠ 0 →
        ∀ b sz', [(Fb m, 960), (reg st2.data .rax, 32), (p + BitVec.ofNat 64 (24 * j), 24)][q.1]? =
          some (b, sz') → Apart b q.2.2 (Fb m) 960 := by
      intro q hq hne' b sz' hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> simp at hb <;> obtain ⟨rfl, rfl⟩ := hb
      · exact hbF.mono (by decide) (Nat.le_refl _)
      · exact hbF.mono (by decide) (Nat.le_refl _)
      · exact hqF
    have hcf3 : CallFrame m (F m) (ws m) st3.data :=
      cf_unsh (CallFrame.walk (cf_sh hfx2.cf) hm1 hwf ww rfl (avoid_of (ws_off m) (by decide) (by decide)) hap)
    have hbw := AllocModel.base_nw
    have hlv3 : ∀ x, live st3.data.dmem x = live st2.data.dmem x := MallocKit.live_eq f1 fun i hi hx => by
      rcases hx with hx | hx
      · exact not_inRange_of_apart hrg.symm hbw hnw hi hx
      · have h2 := not_inRange_of_apart h.cb.rg.symm hbw h.cb.nw hi
        rw [inRange_iff hqn', hqnN] at hx
        rw [inRange_iff hcnw] at h2
        omega
    have hW1 : ∀ o, o + 8 ≤ 32 → word st3.data.dmem (reg st2.data .rax + BitVec.ofNat 64 o) =
        (loadSym u245.S1.mem 1 o 8).eval E := fun o ho =>
      hm1.word hwf (r := 1) (sz := 32) (by rw [rg]; rfl) rfl ho
    have hW2 : ∀ o, o + 8 ≤ 24 → word st3.data.dmem (p + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 o) =
        (loadSym u245.S1.mem 2 o 8).eval E := fun o ho =>
      hm1.word hwf (r := 2) (sz := 24) (by rw [rg]; rfl) rfl ho
    have h12 : st2.data.regs.get64 .r12 = 1#64 := (hcs2 .r12 rfl).trans h.r12
    refine cont st3 hpc (((reg_of hm1 sp).trans (eval_ptr rfl 16)).trans (fb16 m)) f1 (hm1.kept hwf) hlv3 hcf3
      (tag_walk hm1 hwf (r := 1) (sz := 32) rfl (by omega) m10) ?_ ?_ ?_ ?_ ?_
      (((reg_of hm1 r13).trans (eval_ptr rfl 176)).trans (Fb_add m 160)) ?_ ?_
    · rw [hW1 8 (by omega), m18]
      show BinOp.apply .add .W64 (st2.data.regs.get64 .r15) (E.load 0 32 8) = _
      rw [addB2, hr15, load_eq rfl hFm (by omega), Fb_add]
    · have := hW2 0 (by omega)
      rw [BitVec.add_zero] at this
      rw [this, m20]
      exact h12
    · rw [hW2 8 (by omega), m28]; rfl
    · rw [hW2 16 (by omega), m30]; exact h12
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact (reg_all hm1 kp (q := .rbx) (by simp)).trans (hcs2 .rbx rfl)
      · exact (reg_all hm1 kp (q := .rbp) (by simp)).trans (hcs2 .rbp rfl)
      · exact (reg_all hm1 kp (q := .r12) (by simp)).trans (hcs2 .r12 rfl)
    · refine (reg_of hm1 r14).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (st2.data.regs.get64 .r14) = _
      rw [addB2, hr14, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
    · refine (reg_of hm1 r15).trans ?_
      show BinOp.apply .add .W64 (st2.data.regs.get64 .r15) (BitVec.ofNat 64 1) = _
      rw [hr15, addN]
  walk_open hp u245 hwf hpc2 hm [] [] as st3 hm1 hc1 hpc1
  · exfalso
    have hc : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (st2.data.regs.get64 .rax) (st2.data.regs.get64 .rax))
      (BitVec.ofNat 64 0) = true := hc1.1
    rw [hnz] at hc; exact absurd hc (by decide)
  · have hc : (SBool.not (SBool.cmp .eq .W64 (.reg .rbx) (.bin .add .W64 (.reg .r15) (.lit 1)))).eval E = true :=
      hc1.of_mem (by simp)
    have e : (!(CmpOp.apply .eq .W64 (st2.data.regs.get64 .rbx)
        (BinOp.apply .add .W64 (st2.data.regs.get64 .r15) (BitVec.ofNat 64 1)))) = true := hc
    rw [hrbx, hr15, addN] at e
    refine post st3 hm1 (.inl ⟨hpc1, ?_⟩)
    rcases Nat.lt_or_ge (j + 1) (nCc t) with h1 | h1
    · exact h1
    · have e1 : nCc t = j + 1 := by omega
      rw [e1] at e
      simp [CmpOp.apply] at e
  · have hc : (SBool.not (SBool.cmp .eq .W64 (.reg .rbx) (.bin .add .W64 (.reg .r15) (.lit 1)))).eval E = false :=
      hc1.of_mem (by simp)
    have e : (!(CmpOp.apply .eq .W64 (st2.data.regs.get64 .rbx)
        (BinOp.apply .add .W64 (st2.data.regs.get64 .r15) (BitVec.ofNat 64 1)))) = false := hc
    rw [hrbx, hr15, addN] at e
    refine post st3 hm1 (.inr ⟨hpc1, ?_⟩)
    have e2 : BitVec.ofNat 64 (nCc t) = BitVec.ofNat 64 (j + 1) := by simpa [CmpOp.apply] using e
    have e3 := congrArg BitVec.toNat e2
    rw [lt64 (by omega), lt64 (by omega)] at e3
    omega

end

end X86.Pilot.LayoutOf
