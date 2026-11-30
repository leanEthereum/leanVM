module

public import X86.Pilot.NewCall0CBdE
public import X86.Pilot.NewCall0CSteps12

/-!
# `New_call`: the bus's prefix, kit

`HB.keep8`: `HB` through writes in the stack window that may also reach frame 80 to 96 (the depth's word).
`inLim2`: the frames a walk writing its return slot and frame 80 writes. `x1615_nr`: to the heights' free with the
same memory and the replay failed.
-/

namespace X86.Pilot.NewCall0CCuts

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.NewCall0Model X86.Pilot.NewCall0CModel
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XKit X86.Pilot.NewCall0CKit

@[expose] public section

theorem inLim2 {m : MachineData} {q : BitVec 64} (h : InLim m [(0, 8, 16), (0, 80, 88)] q) :
    (R m).toNat + 8 ≤ q.toNat ∧ q.toNat < (R m).toNat + 16 ∨
      (R m).toNat + 80 ≤ q.toNat ∧ q.toNat < (R m).toNat + 88 := by
  obtain ⟨p, hp, h1, h2⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact .inl ⟨h1, h2⟩
  · exact .inr ⟨h1, h2⟩

variable [AllocModel] [XHost] {m : MachineData} {i : Nat} {d0 : DataMem}

omit [XHost] in
/-- **`HB` through a change** in the stack window missing frame 32 to 80 and 96 to 104, the same RBX, RBP, R12. -/
theorem HB.keep8 (hpre : Pre m) {st st' : MachineState} (h : HB m i d0 st) (hB : CB m i d0 st)
    {Y : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem Y)
    (hY : ∀ q, Y q → (R m).toNat ≤ q.toNat + 60000 ∧ q.toNat < (R m).toNat + 3392 ∧ (q.toNat < (R m).toNat + 32 ∨
      (R m).toNat + 80 ≤ q.toNat ∧ q.toNat < (R m).toNat + 96 ∨ (R m).toNat + 104 ≤ q.toNat))
    (hk : Kept st.data.dmem st'.data.dmem) (hlv : live st'.data.dmem = live st.data.dmem)
    (hbx : st'.data.regs.get64 .rbx = st.data.regs.get64 .rbx)
    (hbp : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp)
    (h12 : st'.data.regs.get64 .r12 = st.data.regs.get64 .r12) : HB m i d0 st' := by
  obtain ⟨g0, -, -, -, -, -, g6⟩ := geo hpre
  have kf : ∀ {p : BitVec 64}, FB d0 st.data.dmem p 48 → ∀ o, o + 8 ≤ 48 →
      word st'.data.dmem (p + BitVec.ofNat 64 o) = word st.data.dmem (p + BitVec.ofNat 64 o) := by
    intro p hF o ho
    have hnw := hF.nw
    unfold NoWrap at hnw
    refine Cfg.keepW hf (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun q hq => ?_
    rw [toNat_add_ofNat _ _ (by omega)]
    refine Classical.byContradiction fun hc => ?_
    have hin : InRange p 48 q := by rw [inRange_iff hnw]; omega
    have := fresh_win hpre hB hF.fresh hin
    have := hY q hq
    omega
  have kw : ∀ o, (32 ≤ o ∧ o + 8 ≤ 80 ∨ 96 ≤ o ∧ o + 8 ≤ 104) →
      word st'.data.dmem (R m + BitVec.ofNat 64 o) = word st.data.dmem (R m + BitVec.ofNat 64 o) :=
    fun o ho => Cfg.keepW hf (by rw [r_off hpre (by omega)]; omega) fun q hq => by
      have := hY q hq
      rw [r_off hpre (by omega)]
      omega
  have h32 := kw 32 (by decide)
  refine ⟨hbp.trans h.rbp, h12.trans h.r12, h.l8, h.hi0, h.rt, h.pw, h.lm, h.lb, h.ck, h.sl, fun k hk => ?_,
    by rw [hbx]; exact h.blk.keep hk (congrFun hlv _), by rw [h32]; exact h.hb.keep hk (congrFun hlv _),
    by rw [hbx, h32]; exact h.ap, fun k hk => ?_, (kw 48 (by decide)).trans h.w48,
    (kw 96 (by decide)).trans h.w96, (kw 64 (by decide)).trans h.w64, (kw 72 (by decide)).trans h.w72,
    (kw 40 (by decide)).trans h.w40⟩
  · rw [hbx, kf h.blk (8 * k) (by omega)]
    exact h.rw k hk
  · rw [h32, kf h.hb (8 * k) (by omega)]
    exact h.hw k hk

/-- **To the heights' free** with the same memory, the replay failed. -/
theorem x1615_nr {k : Nat} {st st1 : MachineState} (hs : HB m i d0 st) (hB : CB m i d0 st)
    (hpc : st1.pc = Host.addrOf (k + 1615)) (he : st1.data.dmem = st.data.dmem) (hdf : st1.data.df = st.data.df)
    (hsp : rspOf st1.data = SP m) (h13 : st1.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1247)
    (hbp : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp)
    (hbx : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx)
    (hdi : st1.data.regs.get64 .rdi = word st.data.dmem (R m + BitVec.ofNat 64 32)) (hn : chRes m i = none) :
    X1615 k m i d0 st1 :=
  ⟨hpc, cb_dmem hB he hdf hsp, h13, hbp.trans hs.rbp, hn, by rw [he, hbx]; exact hs.blk,
    by rw [he, hdi]; exact hs.hb, by rw [hbx, hdi]; exact hs.ap⟩

end

end X86.Pilot.NewCall0CCuts
