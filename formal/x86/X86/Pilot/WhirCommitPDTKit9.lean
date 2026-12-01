module

public import X86.Pilot.WhirCommitPDTKit8
public import X86.Cfg.Tac2Kit

/-!
# `commit_words`: `free` from a `top_layers` cut

`TB.keepR`, `LB.keepR`: `TB`, `LB` through a change that frees bytes `Rf` off the blocks they read. `tq_free`: a call
of `free(a)` on a block of this run, from a cut with RSP at `G - 8`: the continuation gets the frame, the bytes off
the block and the callee's window as they were, data memory and the registry's entries off the block kept.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **`TB` through a change that frees `Rf`** off the blocks it reads. -/
theorem TB.keepR {SX : Nat} {m : MachineData} {p q : BitVec 64} {d d' : MachineData} (hpre : Pre SX m)
    (hSX : 16 ≤ SX) (h : TB SX m p q d) (hcf : CallFrame m (G m) (ws m) d') {X : BitVec 64 → Prop}
    (hf : SameOutside d.dmem d'.dmem X) {Rf : BitVec 64 → Prop}
    (hk : ∀ x, ¬Rf x → (d.dmem.get? x).isSome → (d'.dmem.get? x).isSome)
    (hlv : ∀ x, ¬Rf x → (d.dmem.get? x).isSome → live d'.dmem x = live d.dmem x)
    (hRm : ∀ x, Rf x → m.dmem.get? x = none) (hpR : ∀ i < 32768 * (argsOf m).items, ¬Rf (p + BitVec.ofNat 64 i))
    (hqR : ∀ i < 16 * (argsOf m).rc, ¬Rf (q + BitVec.ofNat 64 i))
    (hbR : ∀ i < 32 * 2 ^ (argsOf m).ld, ¬Rf (fw m d.dmem 176 + BitVec.ofNat 64 i))
    (hrR : (fw m d.dmem 112).toNat ≠ 0 → ∀ i < 8 * (fw m d.dmem 112).toNat, ¬Rf (fw m d.dmem 120 + BitVec.ofNat 64 i))
    (hX : ∀ x, X x → Xf SX m x ∧ NotTQ m d.dmem x) (hrg : RegInv d.dmem → RegInv d'.dmem) : TB SX m p q d' := by
  have e : ∀ o, o ∈ tqW → fw m d'.dmem o = fw m d.dmem o := fun o ho =>
    tq_fw hpre hSX (by decide) hf (fun x hx => (hX x hx).2) (.inl ho)
  refine ⟨⟨h.toTQ0.keepR hpre hSX hcf hf hk hlv hRm hpR hbR hrR (fun x hx => ⟨(hX x hx).1, (hX x hx).2.tq0⟩) hrg,
    tt_keep hpre hSX h.tt hf (fun x hx => (hX x hx).2), h.sl⟩, h.rc0, h.qb.keepR hk hlv hqR (by have := h.rc0; omega),
    h.qp, ?_, fun h0 => ?_⟩
  · rw [e 176 (by simp [tqW, tq0W])]; exact h.qL
  · rw [e 112 (by simp [tqW, tq0W])] at h0; rw [e 120 (by simp [tqW, tq0W]), e 112 (by simp [tqW, tq0W])]
    exact h.qR h0

/-- **`LB` through a change that frees `Rf`** off the blocks it reads. -/
theorem LB.keepR {SX : Nat} {m : MachineData} {p q : BitVec 64} {b len : Nat} {d d' : MachineData}
    (hpre : Pre SX m) (hSX : 16 ≤ SX) (h : LB SX m p q b len d) (hcf : CallFrame m (G m) (ws m) d')
    {X : BitVec 64 → Prop} (hf : SameOutside d.dmem d'.dmem X) {Rf : BitVec 64 → Prop}
    (hk : ∀ x, ¬Rf x → (d.dmem.get? x).isSome → (d'.dmem.get? x).isSome)
    (hlv : ∀ x, ¬Rf x → (d.dmem.get? x).isSome → live d'.dmem x = live d.dmem x)
    (hRm : ∀ x, Rf x → m.dmem.get? x = none) (hpR : ∀ i < 32768 * (argsOf m).items, ¬Rf (p + BitVec.ofNat 64 i))
    (hqR : ∀ i < 16 * (argsOf m).rc, ¬Rf (q + BitVec.ofNat 64 i))
    (hbR : ∀ i < 32 * 2 ^ (argsOf m).ld, ¬Rf (fw m d.dmem 176 + BitVec.ofNat 64 i))
    (hrR : (fw m d.dmem 112).toNat ≠ 0 → ∀ i < 8 * (fw m d.dmem 112).toNat, ¬Rf (fw m d.dmem 120 + BitVec.ofNat 64 i))
    (hrsp : rspOf d' = G m) (hlen : len ≤ (argsOf m).rc)
    (hX : ∀ x, X x → Xf SX m x ∧ NotW (tqW ++ lbW) m d.dmem x ∧ ¬InRange q (16 * (argsOf m).rc) x ∧
      ¬InRange p (32768 * (argsOf m).items) x) (hrg : RegInv d.dmem → RegInv d'.dmem) : LB SX m p q b len d' := by
  have hX1 : ∀ x, X x → Xf SX m x ∧ NotTQ m d.dmem x := fun x hx =>
    ⟨(hX x hx).1, (hX x hx).2.1.sub fun _ ho => List.mem_append_left _ ho⟩
  refine ⟨h.tb.keepR hpre hSX hcf hf hk hlv hRm hpR hqR hbR hrR hX1 hrg, hrsp,
    h.cw.keep hpre h.tb.cb.db.nw hf fun x hx => (hX x hx).2.2.2,
    h.lt, tbl_keep hpre hSX (by decide) (by rfl) h.tl hf fun x hx => (hX x hx).2.1, ?_,
    h.runs.keep (by omega) h.tb.qb.nw hf fun x hx => (hX x hx).2.2.1⟩
  rw [tq_fw hpre hSX (l := tqW ++ lbW) (by decide) hf (fun x hx => (hX x hx).2.1) (.inl (by simp [lbW]))]
  exact h.ln

/-- **`free(a)`** of a block of this run, from a `top_layers` cut. -/
theorem tq_free {SX k i : Nat} {env : Env} {st : MachineState} {R : MachineState → Prop} {m : MachineData}
    {p : BitVec 64} (hpre : Pre SX m) (hSX : 296 ≤ SX) (hS : stack + 304 ≤ SX)
    (hfree : Spec (Labels.label "free") FreePre FreePost) (hq : TQ0 SX m p st.data)
    (hpc : Stop.Ok env k st (.call "free" i)) (hrsp : rspOf st.data = B0 m + BitVec.ofNat 64 8)
    {a : BitVec 64} {n : Nat} (hb : Blk m.dmem st.data.dmem a n) (hn : 0 < n) (hdi : st.data.regs.get64 .rdi = a)
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = G m → CallFrame m (G m) (ws m) st'.data →
      SameOutside st.data.dmem st'.data.dmem (fun x => InRange a n x ∨ LoW SX m st.data.dmem x) →
      (∀ x, ¬InRange a n x → (st.data.dmem.get? x).isSome → (st'.data.dmem.get? x).isSome) →
      (∀ x, ¬InRange a n x → (st.data.dmem.get? x).isSome → live st'.data.dmem x = live st.data.dmem x) →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) →
      (RegInv st.data.dmem → RegInv st'.data.dmem) → Eventually stepX R st') :
    Eventually stepX R st := by
  have g := geo hpre (by omega)
  have hk1 := hq.fx.cf.kept
  obtain ⟨-, hBn⟩ := frame_ok hpre (by omega) hk1
  have e8 : (B0 m + BitVec.ofNat 64 8).toNat = (B0 m).toNat + 8 := frame_nat hBn (by decide)
  have hwin : win st.data = B0 m + BitVec.ofNat 64 8 - BitVec.ofNat 64 stack := by unfold win; rw [hrsp]
  have hwa : (B0 m + BitVec.ofNat 64 8 - BitVec.ofNat 64 stack).toNat = (B0 m).toNat + 8 - stack := by
    rw [toNat_below (by rw [e8]; omega_only [g.hB, g.sp, hS]), e8]
  obtain ⟨wM, wN⟩ := part_ok hpre.wMap hpre.wNw hk1 (b := B0 m + BitVec.ofNat 64 8 - BitVec.ofNat 64 stack)
    (n := stack + 8) (by omega_only [hwa, g.hB, g.hW, g.sp, hS]) (by omega_only [hwa, g.hB, g.hW, g.sp, hS])
  have hnw := hb.nw
  unfold NoWrap at hnw
  have ho := blk_out hpre hb hn
  have hne : a ≠ 0 := hb.ne
  have hP : FreePre st.data := by
    refine ⟨⟨by rw [hrsp, e8]; omega_only [g.hB, g.sp, hS], by rw [hwin]; exact wM, by rw [hwin]; exact wN, ?_,
      hq.fx.cf.df.trans hpre.df⟩, .inr ⟨n, ?_⟩⟩
    · rw [hwin]; unfold Apart; rw [hwa]; omega_only [g.wG, g.hW, g.hB, g.sp, g.w0, hS]
    · rw [reg, hdi]
      refine ⟨hb.lv, hb.map, hb.nw, hb.rg, ?_⟩
      rw [hwin]; unfold Apart; rw [hwa]; omega_only [ho, g.hB, g.hW, g.sp, hS]
  have hlvA : live st.data.dmem (reg st.data .rdi) = some n := by rw [reg, hdi]; exact hb.lv
  have hneA : reg st.data .rdi ≠ 0 := by rw [reg, hdi]; exact hne
  refine Cfg.CallFrame.free hq.fx.cf hpc hfree hP
    (X := fun x => InRange a n x ∨ InRange base size x ∨ InRange (win st.data) stack x) (Rf := InRange a n)
    (fun d' hq' => by
      have := (hq'.2 n hlvA hneA).2.2.2
      rw [reg, hdi] at this
      exact this) (fun w hw j hj hx => ?_) fun st' hpc' hsp' hq' hcfo hcs => ?_
  · have hw' : w.1 + 8 ≤ 1152 ∧ 1080 ≤ w.1 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have e := frame_word_nat hBn (o := w.1) hw'.1 hj
    rcases hx with hx | hx | hx
    · rw [inRange_iff hnw, e] at hx; omega_only [hx, ho, g.hB, g.hW, g.sp, hSX, hw'.1, hj]
    · rw [inRange_iff g.b0, e] at hx; omega_only [hx, g.wG, g.hB, g.hW, g.sp, g.w0, hSX, hw'.1, hj]
    · rw [hwin, inRange_iff (by rw [hwa]; omega_only [g.hB, g.sp, hS, g.w0, g.hW]), hwa, e] at hx
      omega_only [hx, hw'.2, hj, g.hB, g.sp, hS]
  · obtain ⟨-, -, hlvo, hfr, hso⟩ := hq'.2 n hlvA hneA
    rw [reg, hdi] at hlvo hfr hso
    refine cont st' hpc' ?_ (CallFrame.rebase hcfo rfl fun x hx => hcfo.kept x (fun hi => ?_) hx)
      (hfr.mono fun x hx => ?_) (fun x hx hm => hso.2.1 x hx hm) (fun x hx _ => hlvo x fun e => hx (by
        rw [e]; exact inRange_iff hnw |>.mpr (by omega))) hcs fun r => Reg0Alloc.regInv_free r hP hq'
    · rw [hsp', hrsp, G_B0, BitVec.add_assoc]; rfl
    · rw [inRange_iff hnw] at hi
      have := hb.fresh (x.toNat - a.toNat) (by omega)
      rw [show a + BitVec.ofNat 64 (x.toNat - a.toNat) = x by
        apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega] at this
      rw [this] at hx
      exact absurd hx (by decide)
    · rcases hx with hx | hx | hx
      · exact .inl hx
      · exact .inr (.inr (.inl hx))
      · rw [hwin, inRange_iff (by rw [hwa]; omega_only [g.hB, g.sp, hS, g.w0, g.hW]), hwa] at hx
        exact .inr (.inr (.inr ⟨by omega_only [hx, g.hB, g.hW, g.sp, hS], by omega_only [hx, g.hB, g.hG, g.sp, hS]⟩))

end

end

end X86.Pilot.WhirCommit
