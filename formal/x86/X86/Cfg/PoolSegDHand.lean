module

public import X86.Cfg.PoolSegDWalks
public import X86.Cfg.PoolSegHand
public import X86.Cfg.PoolRelDLocal

/-!
# The dispatcher's segments: hand steps and the return

* `dsegP`: `dseg` as local steps (`lstepP`), for a walk after a hand step.
* `DBase.ofOut`: `DBase` from the frame kept outside ranges below the saved registers.
* `DBase.push`: `DBase` 8 deeper after `callq *%r` (`step_callR`).
* `d198P`: from directive 198 (after `IN_TASK`'s clear) to `dispatch`'s return (`dGoal .done`).
* `d197P`: from directive 197 (`movb $0, %fs:IN_TASK`), through `d198P`.
-/

namespace X86.Conc.Rel

open Std X86.Sym X86.End X86.Conc.Pool X86.Code.F.Stable_parallel_dispatch_b14088d6

@[expose] public section

theorem wD198_ok : (wD198.S0.mem == [] && wD198.S0.reg .rsp == some (.ptr 0 152) &&
    wD198.S0.reg .rbx == some (.load 0 96 8) && wD198.S0.reg .r12 == some (.load 0 104 8) &&
    wD198.S0.reg .r13 == some (.load 0 112 8) && wD198.S0.reg .r14 == some (.load 0 120 8) &&
    wD198.S0.reg .r15 == some (.load 0 128 8) && wD198.S0.reg .rbp == some (.load 0 136 8)) = true := by
  decide +kernel

section
variable [XHost]

/-- **A dispatcher's segment by a checked walk**, as local steps. -/
theorem dsegP {c : Ctx} (h : DFr c) (hp : Placed code c.kd) {s : MachineState} {i : Nat} (hpc : s.pc = dA c.toEnv i)
    (hmap : Mapped s.data.dmem (dB c) 152) (hrsp : rq s .rsp = dFrame c) {L : List (Reg64 × Nat)}
    (hL : ∀ p ∈ L, rq s p.1 = BitVec.ofNat 64 p.2) (ret : BitVec 64) {lv : List Leaf}
    (hw : runC okD code jumps cutsD i (dS L) = some lv)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (dEnv c s ret) c.kd) lv) {goal : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (dEnv c s ret) c.kd st' →
      st'.data.regs.fsBase = s.data.regs.fsBase →
      Eventually (lstepP c.toEnv (dW c) fun _ ↦ True) goal st') lv) :
    Eventually (lstepP c.toEnv (dW c) fun _ ↦ True) goal s := by
  refine walkC_then hp (fun j hj ↦ .inl ⟨j, ?_, rfl⟩) (covD h s ret) (frT _ _ _) hw (dEnv_wf h hmap ret) hret
    (fun a hw ↦ (written_nil rfl hw).elim) hpc (dS_match ret hrsp hL) rfl cont
  have : code.length = 211 := by decide +kernel
  omega

/-- **`DBase` from the frame kept** outside ranges below the saved registers. -/
theorem DBase.ofOut {c : Ctx} {s st' : MachineState} (h : DFr c)
    (hit : ¬ InRange (stackWin c.D c.m0) (c.D + 8) (inTaskOf c.m0.regs.fsBase.toBitVec)) {v : UInt8}
    (hB : DBase c 0 v s) {R : List (Nat × Nat)} (hf : DOut c R s st') (hR : (R.all fun p ↦ decide (p.2 ≤ 96)) = true)
    (hfs : st'.data.regs.fsBase = s.data.regs.fsBase) (hdf : st'.data.df = s.data.df) {o : Nat}
    (hrsp : rq st' .rsp = dFrame c - BitVec.ofNat 64 o) : DBase c o v st' := by
  have hmw : ∀ o', 96 ≤ o' → o' + 8 ≤ 152 → missR R o' (o' + 8) = true := fun o' h1 h2 ↦ by
    unfold missR
    rw [List.all_eq_true] at hR ⊢
    intro p hp
    have := of_decide_eq_true (hR p hp)
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  refine ⟨hrsp, fun k hk ↦ ?_, ?_, hfs.trans hB.fs, hdf.trans hB.df, ?_⟩
  · have e := hB.saved k hk
    unfold mq at e ⊢
    rw [dB_rsp h (by omega)] at e ⊢
    rw [DOut.loadInt h hf (by omega) (hmw _ (by omega) (by omega))]
    exact e
  · have e := hB.ret
    unfold mq at e ⊢
    rw [show rspOf c.m0 = dB c + BitVec.ofNat 64 144 by rw [← dB_rsp h (o := 0) (by omega), BitVec.sub_zero]]
      at e ⊢
    rw [DOut.loadInt h hf (by omega) (hmw _ (by omega) (by omega))]
    exact e
  · have hi := hB.inTask
    unfold inTaskIs at hi ⊢
    rw [hfs, ← hi]
    rw [hB.fs] at hi ⊢
    refine hf _ fun ⟨p, hp, h1, h2⟩ ↦ hit ((inRange_iff ?_).mpr ⟨?_, ?_⟩)
    all_goals have hq := of_decide_eq_true (List.all_eq_true.mp hR p hp)
    all_goals simp only [stackWin, toNat_below h.lo]
    all_goals have := h.bN; have := h.D; have := h.lo; have := h.top; omega

/-- **`DBase` after a call's push.** -/
theorem DBase.push {c : Ctx} (h : DFr c)
    (hit : ¬ InRange (stackWin c.D c.m0) (c.D + 8) (inTaskOf c.m0.regs.fsBase.toBitVec)) {v : UInt8}
    {d : MachineData} {pc pc' : Int64} (hB : DBase c 0 v ⟨d, pc⟩) (k : Nat) : DBase c 8 v ⟨pushedR k d, pc'⟩ := by
  have hr : rspOf d = dFrame c := hB.rsp0
  have hnw := h.nw
  unfold NoWrap at hnw
  have hb := h.bN
  refine DBase.ofOut (s := ⟨d, pc⟩) (st' := ⟨pushedR k d, pc'⟩) h hit hB (R := [(0, 8)])
    (fun q hq ↦ pushedR_out k d q fun hin ↦ hq ?_)
    (by decide) rfl rfl ((pushedR_rsp k d).trans (by rw [hr]))
  rw [hr, ← dB_add c, BitVec.add_sub_cancel] at hin
  rw [inRange_iff (by omega)] at hin
  exact ⟨(0, 8), by simp, by omega, by omega⟩

end

variable [Host]

/-- **The dispatcher's `callq *%r`** at directive `j`, a local step. -/
theorem dcallR {c : Ctx} (hc : CtxOk c) (hp : Placed code c.kd) {j : Nat} {r : Reg64}
    (hj : code.drop j = .instr (.regular .W64 .W64 (.call (.reg (.low r .W64)))) :: code.drop (j + 1))
    (hj2 : j < 211) {m : MachineData} {v : UInt8} (hB : DBase c 0 v ⟨m, dA c.toEnv j⟩)
    (hmap : Mapped m.dmem (dFrame c - 8#64) 152) :
    letI : XHost := xhOf ‹_›
    lstepP c.toEnv (dW c) (fun _ ↦ True) ⟨m, dA c.toEnv j⟩
      (fun st ↦ st = ⟨pushedR (c.kd + j) m, Int64.ofBitVec (m.regs.get64 r)⟩) := by
  letI : XHost := xhOf ‹_›
  have h := dFr_of hc
  have hr : rspOf m = dFrame c := hB.rsp0
  have hdp := infix_at hp hj
  have hnw := h.nw
  unfold NoWrap at hnw
  refine lstepP_step1 hdp (.inl ⟨j, hj2, rfl⟩) rfl (step1_imp (step_callR hdp ?_) fun st e ↦ ⟨?_, trivial, e⟩)
  · rw [hr]
    exact fun i hi ↦ hmap i (by omega)
  · subst e
    refine fun q hq ↦ pushedR_out _ m q fun hin ↦ hq (dlo_dW h ?_)
    rw [hr, show dFrame c - 8#64 = dB c from rfl] at hin
    have := (inRange_iff (by omega)).mp hin
    exact ⟨this.1, by omega⟩

/-- The state `movb $0, %fs:IN_TASK` leaves. -/
def clrIT (m : MachineData) : MachineData :=
  { m with dmem := Mem.storeInt m.dmem (Sym.fsAddr m inTaskLabel) 1 (((0 : Int64).toBitVec.truncate 8).toInt) }

/-- **From directive 198 to `dispatch`'s return.** -/
theorem d198P {c : Ctx} (hc : CtxOk c) (hp : Placed code c.kd) (q' : Nat) (s : MachineState)
    (hpc : s.pc = dA c.toEnv 198) (hB : DBase c 0 0 s) (hmap : Mapped s.data.dmem (dFrame c - 8#64) 152) :
    letI : XHost := xhOf ‹_›
    Eventually (lstepP c.toEnv (dW c) fun _ ↦ True) (dGoal c .done q') s := by
  letI : XHost := xhOf ‹_›
  have h := dFr_of hc
  ok_split wD198_ok with hmem hrsp hbx h12 h13 h14 h15 hbp
  refine dsegP h hp hpc hmap hB.rsp0 (L := []) (by simp) 0 wD198 ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc'⟩ hfs ↦ .done _ ?_, trivial⟩
  have hwf := dEnv_wf h hmap 0
  have hd : st'.data.dmem = s.data.dmem := Match.dmem_eq hm hwf hmem
  have sw : ∀ k (hk : k < 6), word s.data.dmem (dB c + BitVec.ofNat 64 (136 - 8 * k)) =
      c.m0.regs.get64 (pushed[k]'(by simp [pushed]; omega)) := fun k hk ↦ by
    have e := hB.saved k hk
    rw [dB_rsp h (by omega), show 144 - 8 * (k + 1) = 136 - 8 * k by omega] at e
    exact word_of_mq e
  have e0 : dB c + BitVec.ofNat 64 144 = rspOf c.m0 := by
    rw [← dB_rsp h (o := 0) (by omega), BitVec.sub_zero]
  refine ⟨?_, ?_, fun r hr ↦ ?_, hfs.trans hB.fs, hm.df.trans hB.df, ?_⟩
  · rw [hpc']
    show Int64.ofBitVec ((dEnv c s 0).load 0 144 8) = _
    rw [show (dEnv c s 0).load 0 144 8 = word s.data.dmem (dB c + BitVec.ofNat 64 144) from
      load_eq (R := [(dB c, 152)]) rfl hmap (by omega), e0]
    have e := hB.ret
    unfold mq at e
    unfold retOf word
    rw [e]
  · rw [rq_ptr hm hrsp]
    have := h.bN
    have := h.top
    have := h.D
    have := h.lo
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · have k5 := (rq_load hmap hm hbx (by omega)).trans (sw 5 (by omega))
    have k4 := (rq_load hmap hm h12 (by omega)).trans (sw 4 (by omega))
    have k3 := (rq_load hmap hm h13 (by omega)).trans (sw 3 (by omega))
    have k2 := (rq_load hmap hm h14 (by omega)).trans (sw 2 (by omega))
    have k1 := (rq_load hmap hm h15 (by omega)).trans (sw 1 (by omega))
    have k0 := (rq_load hmap hm hbp (by omega)).trans (sw 0 (by omega))
    cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
    · exact k5
    · exact k0
    · exact k4
    · exact k3
    · exact k2
    · exact k1
  · unfold inTaskIs
    rw [hfs, hd]
    exact hB.inTask

/-- **From directive 197 (`IN_TASK` cleared) to `dispatch`'s return.** -/
theorem d197P {c : Ctx} (hc : CtxOk c) (hp : Placed code c.kd) (q' : Nat) (m : MachineData)
    (hB : DBase c 0 1 ⟨m, dA c.toEnv 197⟩) (hmap : Mapped m.dmem (dFrame c - 8#64) 152) :
    letI : XHost := xhOf ‹_›
    Eventually (lstepP c.toEnv (dW c) fun _ ↦ True) (dGoal c .done q') ⟨m, dA c.toEnv 197⟩ := by
  letI : XHost := xhOf ‹_›
  have hdp := infix_at hp dcode197
  have hfs : m.regs.fsBase = c.m0.regs.fsBase := hB.fs
  have hIT : Sym.fsAddr m inTaskLabel = inTaskOf c.m0.regs.fsBase.toBitVec := by
    unfold Sym.fsAddr inTaskOf; rw [hfs]
  have hb : (m.dmem.get? (Sym.fsAddr m inTaskLabel)).isSome := by
    have h1 : m.dmem.get? (Sym.fsAddr m inTaskLabel) = some 1 := hB.inTask
    rw [h1]; rfl
  have hchg : ∀ p, p ≠ inTaskOf c.m0.regs.fsBase.toBitVec →
      (Mem.storeInt m.dmem (Sym.fsAddr m inTaskLabel) 1 (((0 : Int64).toBitVec.truncate 8).toInt)).get? p =
        m.dmem.get? p := by
    intro p hp
    rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.get?_eq_getElem?]
    refine Classical.byContradiction fun hne ↦ hp ?_
    have hin := storeInt_ne (by decide) hne
    unfold InRange at hin
    rw [← hIT]
    bv_omega
  have hwinne : ∀ p, InRange (stackWin c.D c.m0) (c.D + 8) p → p ≠ inTaskOf c.m0.regs.fsBase.toBitVec :=
    fun p hp e ↦ hc.winIT (e ▸ hp)
  refine .step _ (fun st ↦ st = ⟨clrIT m, dA c.toEnv 198⟩)
    (lstepP_step1 hdp (.inl ⟨197, by decide, rfl⟩) rfl
      (step_movbFs hdp hb ⟨fun p hp ↦ hchg p fun e ↦ hp (.inr (.inl e)), trivial, rfl⟩)) ?_
  rintro _ rfl
  refine d198P hc hp q' _ rfl ?_ fun i hi ↦ ?_
  · unfold clrIT
    have hld : ∀ o, o ≤ c.D → Mem.loadInt (Mem.storeInt m.dmem (Sym.fsAddr m inTaskLabel) 1
        (((0 : Int64).toBitVec.truncate 8).toInt)) (rspOf c.m0 - BitVec.ofNat 64 o) 8 =
        Mem.loadInt m.dmem (rspOf c.m0 - BitVec.ofNat 64 o) 8 := fun o ho ↦
      loadInt_congr' fun j hj ↦ hchg _ (hwinne _ (inWin ho hj))
    refine ⟨hB.rsp, fun k hk ↦ ?_, ?_, hB.fs, hB.df, ?_⟩
    · unfold mq
      rw [show Mem.loadInt _ _ 8 = _ from hld _ (by have := hc.D; omega)]
      exact hB.saved k hk
    · unfold mq
      have := hld 0 (by omega)
      rw [BitVec.sub_zero] at this
      rw [show Mem.loadInt _ _ 8 = _ from this]
      exact hB.ret
    · unfold inTaskIs
      show (Mem.storeInt m.dmem (Sym.fsAddr m inTaskLabel) 1 (((0 : Int64).toBitVec.truncate 8).toInt)).get?
        (Sym.fsAddr m inTaskLabel) = some 0
      rw [X86.Sym.get?_storeInt m.dmem (Sym.fsAddr m inTaskLabel) (Sym.fsAddr m inTaskLabel) 1
        (((0 : Int64).toBitVec.truncate 8).toInt) (by decide), BitVec.sub_self,
        ite_t (by decide : (0#64).toNat < 1)]
      decide
  · show (Mem.storeInt m.dmem _ _ _).get? _ |>.isSome
    rw [hchg _ (hwinne _ (dFrame_win hc hi))]
    exact hmap i hi

end

end X86.Conc.Rel
