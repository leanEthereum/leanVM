module

public import X86.Pilot.WhirCommitPDTXDKit

/-!
# `commit_words`: `free` after `transform`'s dispatch

`xr_free`: a call of `free(a)` from a cut with the frame's `CallFrame` (`tq_free` without `TQ0`). `XRr.free`: `XRr`
through a `free` of a block apart from the codeword's, the leaves' and the rows' blocks.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **`free(a)`** from a cut with the frame's `CallFrame`. -/
theorem xr_free {SX k i : Nat} {env : Env} {st : MachineState} {R : MachineState → Prop} {m : MachineData}
    (hpre : Pre SX m) (hSX : 296 ≤ SX) (hS : stack + 304 ≤ SX)
    (hfree : Spec (Labels.label "free") FreePre FreePost) (hcf : CallFrame m (G m) (ws m) st.data)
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
  have hk1 := hcf.kept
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
      hcf.df.trans hpre.df⟩, .inr ⟨n, ?_⟩⟩
    · rw [hwin]; unfold Apart; rw [hwa]; omega_only [g.wG, g.hW, g.hB, g.sp, g.w0, hS]
    · rw [reg, hdi]
      refine ⟨hb.lv, hb.map, hb.nw, hb.rg, ?_⟩
      rw [hwin]; unfold Apart; rw [hwa]; omega_only [ho, g.hB, g.hW, g.sp, hS]
  have hlvA : live st.data.dmem (reg st.data .rdi) = some n := by rw [reg, hdi]; exact hb.lv
  have hneA : reg st.data .rdi ≠ 0 := by rw [reg, hdi]; exact hne
  refine Cfg.CallFrame.free hcf hpc hfree hP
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
        exact .inr (.inr (.inr ⟨by omega_only [hx, g.hB, g.hW, g.sp, hS],
          by omega_only [hx, g.hB, g.hG, g.sp, hS]⟩))

/-- **A walk writing only the return slot** (`G - 8`) of the frame: the change is `LoW`, the caller's words, data
memory and the registry kept. -/
theorem walk_ret [Labels] {SX : Nat} {m : MachineData} (hpre : Pre SX m) (hSX : 16 ≤ SX) {d : MachineData}
    (hcf : CallFrame m (G m) (ws m) d) {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState} {st : MachineState}
    {lim : List (Nat × Nat × Nat)} (hm : Match (Env.ofMachine d [(B0 m, 1168)] vars ret) S st.data)
    (hwf : (Env.ofMachine d [(B0 m, 1168)] vars ret).WF) (hww : writesWithin S lim = true)
    (hl : lim.all (fun r => r.1 == 0 && decide (8 ≤ r.2.1) && decide (r.2.2 ≤ 16)) = true)
    (hav : wordsAvoid ((ws m).map fun p => (p.1 + 16, p.2)) 0 1168 lim = true) :
    SameOutside d.dmem st.data.dmem (LoW SX m d.dmem) ∧ Kept d.dmem st.data.dmem ∧
      CallFrame m (G m) (ws m) st.data ∧ ∀ x, live st.data.dmem x = live d.dmem x := by
  have g := geo hpre hSX
  have hf0 : SameOutside d.dmem st.data.dmem (fun x =>
      (B0 m).toNat + 8 ≤ x.toNat ∧ x.toNat < (B0 m).toNat + 16) := by
    refine (hm.sameOutside_within hwf hww).mono fun x ⟨r, hr, bb, sz, hb, h1, h2⟩ => ?_
    have hr' := List.all_eq_true.mp hl r hr
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hr'
    simp only [Env.ofMachine_regions] at hb
    rw [hr'.1.1] at hb
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    omega
  have hlv : ∀ x, live st.data.dmem x = live d.dmem x := MallocKit.live_eq hf0 fun i hi hx => by
    have e : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := toNat_add_ofNat _ _ (by omega_only [g.b0, hi])
    rw [e] at hx
    omega_only [hx, hi, g.hB, g.hW, g.sp, g.w0, g.wG, hSX]
  have hc : CallFrame m (G m) (ws m) st.data := by
    have hw' : WordsAt d.dmem (B0 m) ((ws m).map fun p => (p.1 + 16, p.2)) := fun pp hp => by
      obtain ⟨qq, hq, rfl⟩ := List.mem_map.mp hp
      rw [← hcf.words qq hq, G_off]
    have hap : ∀ r ∈ lim, r.1 ≠ 0 → ∀ bb sz', [(B0 m, 1168)][r.1]? = some (bb, sz') →
        Apart bb r.2.2 (B0 m) 1168 := fun r hr h0 => by
      have hr' := List.all_eq_true.mp hl r hr
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hr'
      exact absurd hr'.1.1 h0
    have hc' : CallFrame d (B0 m) ((ws m).map fun p => (p.1 + 16, p.2)) st.data :=
      CallFrame.walk ⟨hw', rfl, Kept.refl _⟩ hm hwf hww (r := 0) (sz := 1168) List.getElem?_cons_zero hav hap
    refine ⟨fun qq hq => ?_, hm.df.trans hcf.df, hcf.kept.trans (hm.kept hwf)⟩
    rw [G_off]
    exact hc'.words (qq.1 + 16, qq.2) (List.mem_map.mpr ⟨qq, hq, rfl⟩)
  refine ⟨hf0.mono fun x hx => .inr (.inr ⟨by omega_only [hx, g.hB, g.hW, g.sp, hSX], by
    omega_only [hx, g.hB, g.hG, g.sp, hSX]⟩), hm.kept hwf, hc, hlv⟩

omit [XHostV] in
/-- A `LoW` byte after a change keeping data memory is `LoW` before. -/
theorem lo_back {SX : Nat} {m : MachineData} {d d' : DataMem} (hk : Kept d d') {x : BitVec 64}
    (h : LoW SX m d' x) : LoW SX m d x := by
  rcases h with h | h | h
  · left
    cases hd : d.get? x with
    | none => rfl
    | some v => have := hk x (by rw [hd]; rfl); rw [h] at this; exact absurd this (by decide)
  · exact .inr (.inl h)
  · exact .inr (.inr h)

/-- **`XRr` through a `free`** of a block of the run apart from the codeword's, the leaves' and the rows' blocks. -/
theorem XRr.free {SX : Nat} {m : MachineData} {p : BitVec 64} {d d' : MachineData} (hpre : Pre SX m)
    (hSX : 16 ≤ SX) (h : XRr SX m p d) (hcf : CallFrame m (G m) (ws m) d') {a : BitVec 64} {n : Nat}
    (hb : Blk m.dmem d.dmem a n) (hap : Apart a n p (32768 * (argsOf m).items))
    (hal : Apart a n (fw m d.dmem 176) (32 * 2 ^ (argsOf m).ld))
    (har : (fw m d.dmem 112).toNat ≠ 0 → Apart a n (fw m d.dmem 120) (8 * (fw m d.dmem 112).toNat))
    (hf : SameOutside d.dmem d'.dmem (fun x => InRange a n x ∨ LoW SX m d.dmem x))
    (hk : ∀ x, ¬InRange a n x → (d.dmem.get? x).isSome → (d'.dmem.get? x).isSome)
    (hlv : ∀ x, ¬InRange a n x → (d.dmem.get? x).isSome → live d'.dmem x = live d.dmem x)
    (hrg : RegInv d.dmem → RegInv d'.dmem) :
    XRr SX m p d' ∧ ∀ o, o + 8 ≤ 1152 → fw m d'.dmem o = fw m d.dmem o := by
  obtain ⟨hx, fK⟩ := h.toXR.free hpre hSX hcf hb hap hal hf hk hlv hrg
  have e112 := fK 112 (by omega)
  have e120 := fK 120 (by omega)
  have e176 := fK 176 (by omega)
  have hnw := hb.nw
  unfold NoWrap at hnw
  refine ⟨⟨hx, fun h0 => ?_, fun h0 => ?_, fun h0 => ?_⟩, fK⟩ <;> rw [e112] at h0 <;> rw [e112, e120]
  · have hr := h.rbk h0
    have hrn := hr.nw
    have ha := har h0
    unfold NoWrap at hrn
    unfold Apart at ha
    exact hr.keepR hk hlv (fun i hi hx' => by
      rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega)] at hx'; omega) (by omega)
  · exact h.rp h0
  · rw [e176]; exact h.rl h0

end

end

end X86.Pilot.WhirCommit
