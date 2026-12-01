module

public import X86.Pilot.RV2Exit
public import X86.Pilot.RV2CallsB

/-!
# `whir::replay_whir`: step kit

A callee's result word tested (`err_test`, `back_ok`), a point through a walk
writing only the frame (`frame_keep`, `Mem.frame`, `PtB.walk`), a call's common facts (`callFacts`), a point through
a walk to a transcript callee and the callee (`ptb_call`).
-/

namespace X86.Pilot.RV2

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Model.Sponge
open X86.Pilot.SpongeModel (spongeOf spongeOf_congr)
open X86.Pilot.ReplaySc (nin0 nin_sub apart_in)
open X86.Pilot.PushLoopKit (in_split)

@[expose] public section

/-! ## The model's step forms -/

theorem lift_word (f : RVKc.TS → RVKc.Res) (x : WS) : resWord (lift f x) = RVKc.resWord (f (x.1, x.2.1)) := by
  unfold lift
  cases f (x.1, x.2.1) <;> rfl

theorem lift_ok {f : RVKc.TS → RVKc.Res} {x y : WS} (h : lift f x = .ok y) :
    f (x.1, x.2.1) = .ok (y.1, y.2.1) ∧ y.2.2 = x.2.2 := by
  unfold lift at h
  revert h
  cases f (x.1, x.2.1) with
  | ok z => intro h; cases h; exact ⟨rfl, rfl⟩
  | error e => intro h; cases h

theorem lift_err {f : RVKc.TS → RVKc.Res} {x : WS} {e : BitVec 64} (h : lift f x = .error e) :
    f (x.1, x.2.1) = .error e := by
  unfold lift at h
  revert h
  cases f (x.1, x.2.1) with
  | ok z => intro h; cases h
  | error e' => intro h; cases h; rfl

/-! ## A callee's result word -/

theorem ok_word : CmpOp.apply .eq .W64 (18446744073709551615#64) 18446744073709551615#64 = true := by decide

variable [AllocModel] [XHostV]

omit [AllocModel] in
theorem err_test (E : Env) (x : BitVec 64) (hx : E.regs .rax = x) :
    (SBool.not (SBool.cmp .eq .W64 (.reg .rax) (.lit 18446744073709551615))).eval E =
      !(CmpOp.apply .eq .W64 x 18446744073709551615#64) := by
  show (!(CmpOp.apply .eq .W64 (E.regs .rax) _)) = _
  rw [hx]
  rfl

/-- **A result taken**: the test passed, the callee returned `Ok`. -/
theorem back_ok {m : MachineData} {c : Cfg} {k i : Nat} {r : Res} {K : WS → Res} {R : MachineData → Prop} {g : Bool}
    {st : MachineState} {ret : BitVec 64} (hB : Back k m c i r K R g st)
    (hc : (SBool.not (SBool.cmp .eq .W64 (.reg .rax) (.lit 18446744073709551615))).eval (E1 m st.data ret) = false) :
    ∃ x, r = .ok x := by
  rw [err_test _ _ hB.rax] at hc
  cases h : r with
  | ok x => exact ⟨x, rfl⟩
  | error e =>
    rw [h] at hc
    have := hB.ne e h
    simp only [resWord, CmpOp.apply, low_W64, Bool.not_eq_false', beq_iff_eq] at hc
    exact absurd hc this

/-! ## Walks writing the frame -/

theorem B_in {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h : InRange (B m) 272 q) :
    InRange (W m) (stack + 1400) q := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  unfold InRange at h ⊢
  rw [BitVec.toNat_sub] at h ⊢
  have := q.isLt
  omega_only [h, hB, hW, h0, w0, this]

/-- A write in the stack keeps the blocks and the registry. -/
theorem w_keepH {m : MachineData} (hpre : Pre m) {d1 d2 : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d1 d2 X)
    (hX : ∀ q, X q → InRange (W m) (stack + 1400) q) : KeepH m d1 d2 := by
  have hdat : ∀ q, X q → (m.dmem.get? q).isSome ∧ ¬InRange base size q := fun q h => by
    obtain ⟨j, hj, rfl⟩ := in_split (hX q h)
    exact ⟨wMap hpre.stk j (by omega), nin0 (wNw hpre.stk) base_nw (wG hpre.stk) (Nat.le_refl _) (by omega)⟩
  refine ⟨fun q hq _ => hf q fun h => ?_, fun p => congrFun (live_congr fun i hi =>
    hf _ fun h => (hdat _ h).2 (in_base i hi)) p⟩
  have := (hdat q h).1
  rw [hq] at this
  exact absurd this (by decide)

/-- **What a point keeps through a write in the frame.** -/
theorem frame_keep {m : MachineData} (hpre : Pre m) {c : Cfg} {st : MachineState} {d : DataMem} (h : PtB m c st)
    (hf : SameOutside st.data.dmem d (InRange (B m) 272)) (hk : Kept st.data.dmem d) :
    SameOutside m.dmem d (Fr m) ∧ Kept m.dmem d ∧ Lv m d ∧ CfgB m c d := by
  have hK := w_keepH hpre hf fun _ => B_in hpre
  exact ⟨(h.fr.trans hf).mono fun q hq => hq.elim id fun hq => .inr (.inr (.inl (B_in hpre hq))), h.ko.trans hk,
    fun q hq => (hK.2 q).trans (h.lv q hq), h.cfg.keep hK hk⟩

/-- The transcript misses the frame. -/
theorem self_notB {m : MachineData} (hpre : Pre m) {i : Nat} (hi : i < 360) :
    ¬InRange (B m) 272 (selfOf m + BitVec.ofNat 64 i) := fun h =>
  nin0 hpre.sN (wNw hpre.stk) hpre.sW (by omega) hi (B_in hpre h)

/-- **The replay's memory through a write in the frame.** -/
theorem Mem.frame {m : MachineData} (hpre : Pre m) {s : Sponge} {o oo : Nat} {d1 d2 : DataMem} (hM : Mem m s o oo d1)
    (hf : SameOutside d1 d2 (InRange (B m) 272)) (hk : Kept d1 d2) : Mem m s o oo d2 := by
  have hs : ∀ i < 360, d2.get? (selfOf m + BitVec.ofNat 64 i) = d1.get? (selfOf m + BitVec.ofNat 64 i) :=
    fun i hi => hf _ (self_notB hpre hi)
  have hw : ∀ o, o + 8 ≤ 360 →
      X86.word d2 (selfOf m + BitVec.ofNat 64 o) = X86.word d1 (selfOf m + BitVec.ofNat 64 o) :=
    fun o ho => word_congr fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hs (o + i) (by omega)
  have hn : (X86.word d1 (selfOf m + BitVec.ofNat 64 320)).toNat ≤ 4 := by
    rw [← SpongeModel.len_pending, hM.sp]; exact hM.pend
  have hK := w_keepH hpre hf fun _ => B_in hpre
  exact hM.through' hf (fun q hq => .inr (.inr (.inl (B_in hpre hq))))
    hK.2 hk (by rw [spongeOf_congr hn fun i hi => hs i (by omega)]; exact hM.sp) hM.pend
    (by rw [hw 336 (by decide)]; exact hM.off) hM.olt (by rw [hw 344 (by decide)]; exact hM.oow) hM.oolt

/-- The ground word through a write in the frame. -/
theorem gnd_frame {m : MachineData} (hpre : Pre m) {d1 d2 : DataMem} (hf : SameOutside d1 d2 (InRange (B m) 272)) :
    X86.word d2 (selfOf m) = X86.word d1 (selfOf m) := by
  have := word_congr (d := d1) (d' := d2) (a := selfOf m + BitVec.ofNat 64 0) fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hf _ (self_notB hpre (by omega))
  rwa [BitVec.add_zero] at this

/-- A walk's writes in the frame. -/
theorem walk_frame {m : MachineData} (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem) {ret : BitVec 64}
    {S : SState} {st1 : MachineState} (hm1 : Match (E1 m d ret) S st1.data) {lim : List (Nat × Nat × Nat)}
    (hww : writesWithin S lim = true)
    (hl : lim.all (fun p => p.1 == 0 && decide (0 ≤ p.2.1) && decide (p.2.2 ≤ 272)) = true) :
    SameOutside d.dmem st1.data.dmem (InRange (B m) 272) := by
  have hh := hm1.sameOutside_range (E1_wf hpre hk ret) hww (r := 0) (sz := 280) (lo := 0) (hi := 272) rfl
    ((B_ok hpre hk).2.mono (by decide)) hl
  simp only [BitVec.add_zero, Nat.sub_zero] at hh
  exact hh

/-! ## A call to a transcript callee -/

/-- The call's common facts: the slot written, the memory kept, RDI the transcript, RSP the frame's base. -/
theorem callFacts {m : MachineData} (hpre : Pre m) {c : Cfg} {st st1 : MachineState} {ret : BitVec 64} {S : SState}
    (hb : PtB m c st) (hm1 : Match (E1 m st.data ret) S st1.data) (hcall : RV2Walks.callOk S = true) :
    SameOutside st.data.dmem st1.data.dmem (InRange (B m) 8) ∧ Kept st.data.dmem st1.data.dmem ∧
      reg st1.data .rdi = selfOf m ∧ rspOf st1.data = B m ∧ st1.data.df = st.data.df := by
  simp only [RV2Walks.callOk, Bool.and_eq_true, beq_iff_eq] at hcall
  obtain ⟨⟨⟨⟨⟨sdi, ssp⟩, -⟩, sww⟩, -⟩, -⟩ := hcall
  exact ⟨slot_of hpre hb.ko hm1 sww, hm1.kept (E1_wf hpre hb.ko ret), (reg_of hm1 sdi).trans hb.r14,
    (reg_of hm1 ssp).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)), hm1.df⟩

/-- **A point through a walk writing the call slot, and a callee writing in `XT`.** -/
theorem ptb_call {m : MachineData} (hpre : Pre m) {c : Cfg} {st st1 st2 : MachineState} (h : PtB m c st)
    (hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B m) 8)) (hk1 : Kept st.data.dmem st1.data.dmem)
    (hsp1 : rspOf st1.data = B m) (hdf1 : st1.data.df = st.data.df) (h14 : reg st1.data .r14 = reg st.data .r14)
    {X : BitVec 64 → Prop} (hf2 : SameOutside st1.data.dmem st2.data.dmem X) (hX : ∀ q, X q → XT m q)
    (hsv : Saved st1.data st2.data) (hsp2 : rspOf st2.data = rspOf st1.data + 8#64) : PtB m c st2 := by
  obtain ⟨hw1, hfr1, hko1, hlv1, hcf1⟩ := h.slot hpre hf1 hk1
  exact ⟨(hsv.1 .r14 rfl).trans (h14.trans h.r14), by rw [hsp2, hsp1], words_xt hpre (ws_off m c) hw1 hf2 hX,
    hsv.2.2.trans (hdf1.trans h.df), (hfr1.trans hf2).mono fun q hq => hq.elim id fun hq => xt_fr hpre (hX q hq),
    hko1.trans hsv.2.1, fun q hq => ((xt_keep hpre hf2 hX).2 q).trans (hlv1 q hq), hcf1.xt hpre hf2 hX hsv.2.1⟩

/-- The replay's memory through a walk writing only the call slot. -/
theorem Mem.slot {m : MachineData} (hpre : Pre m) {s : Sponge} {o oo : Nat} {d d' : DataMem} (hM : Mem m s o oo d)
    (hf : SameOutside d d' (InRange (B m) 8)) (hk : Kept d d') : Mem m s o oo d' :=
  hM.frame hpre (hf.mono fun q h => by unfold InRange at *; omega) hk

end

end X86.Pilot.RV2
