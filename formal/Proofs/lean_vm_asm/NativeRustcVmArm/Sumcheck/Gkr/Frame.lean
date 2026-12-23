module

public import Bridge.NativeRustcVmArm.Code.Vm.Memset.Names
public import NativeRustcVmArm.Sumcheck.Gkr.Exec
public import NativeRustcVmArm.Sumcheck.Loop
public meta import NativeRustcVmArm.Ring.Frame
public meta import NativeRustcVmArm.Spec.Sumcheck

/-! The 256-byte Gkr sumcheck frame, entry and exits. -/

namespace NativeRustcVmArm.Sumcheck.Gkr

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.SumcheckOfGkrStep
open NativeRustcVmArm.Ring NativeRustcVm.Transcript NativeVm.Model NativeRustcVm.Sumcheck

@[expose] public section

/-- The prologue's save slots, above the 120-byte message and the 32-byte equality option. -/
def slotsG : List (Nat × XReg) :=
  [(160, .X29), (168, .X30), (176, .X28), (184, .X27), (192, .X26), (200, .X25),
    (208, .X24), (216, .X23), (224, .X22), (232, .X21), (240, .X20), (248, .X19)]

/-- The callee-saved registers left untouched. -/
def keepG : List XReg := []

abbrev tG (m0 : MachineData) : BitVec 64 := m0.regs.X1.toBitVec
abbrev outG (m0 : MachineData) : BitVec 64 := m0.regs.X0.toBitVec
abbrev cpG (m0 : MachineData) : BitVec 64 := m0.regs.X2.toBitVec
abbrev slG (m0 : MachineData) : BitVec 64 := m0.regs.X6.toBitVec
abbrev ptG (m0 : MachineData) : BitVec 64 := m0.regs.X4.toBitVec
abbrev cntG (m0 : MachineData) : Nat := m0.regs.X3.toNat

/-- The result option is written only on exit, after the last point read. -/
def outsG (m0 : MachineData) (n : Nat) (q : BitVec 64) : Prop :=
  InRange (slG m0) (24 * n) q ∨ InRange (cpG m0) 24 q ∨ InRange (tG m0) tstateBytes q

abbrev FrG (m0 : MachineData) (n : Nat) (m : MachineData) : Prop :=
  Fr m0 256 sumcheckGkrStack slotsG keepG (outsG m0 n) m

abbrev GPre [Labels] (a : NativeRustcVm.Region) (s : TState) (claim : EW) (pt : Array EW)
    (n : Nat) (m0 : MachineData) : Prop :=
  SumcheckGkrPre a s claim pt m0 ∧ n = m0.regs.X7.toNat

abbrev RoundsG (a : NativeRustcVm.Region) (s : TState) (claim : EW) (pt : Array EW)
    (m0 : MachineData) (d : Mem 64) (i : Nat) : Prop :=
  ∃ c, Rounds d (tG m0) a (slG m0) claim (cntG m0) (pt[·]?) s i c ∧
    NativeRustcVm.EWAt d (cpG m0) c

/-- The frame and loop registers at the next round's head. -/
structure Regs (pt : Array EW) (n : Nat) (m0 : MachineData) (i : Nat) (m : MachineData) : Prop where
  x19 : m.regs.getXReg .X19 = m0.regs.X0
  x20 : m.regs.getXReg .X20 = m0.regs.X2
  x21 : m.regs.getXReg .X21 = m0.regs.X5
  x22 : (m.regs.getXReg .X22).toBitVec = ptG m0 + BitVec.ofNat 64 (24 * i)
  x23 : m.regs.getXReg .X23 = m0.regs.X3
  x24 : m.regs.getXReg .X24 = m0.regs.X1
  x25 : (m.regs.getXReg .X25).toBitVec = slG m0 + BitVec.ofNat 64 (24 * i)
  x26 : (m.regs.getXReg .X26).toBitVec = BitVec.ofNat 64 (24 * (n - i))
  x27 : (m.regs.getXReg .X27).toNat = i
  x28 : (m.regs.getXReg .X28).toBitVec = base m0 256 + BitVec.ofNat 64 128

/-- At the loop head, `i` rounds are done and a slot remains. -/
structure Inv (a : NativeRustcVm.Region) (s : TState) (claim : EW) (pt : Array EW)
    (n : Nat) (m0 : MachineData) (i : Nat) (m : MachineData) : Prop where
  fr : FrG m0 n m
  lt : i < n
  regs : Regs pt n m0 i m
  run : RoundsG a s claim pt m0 m.dmem i

/-- At the success exit, the claim pointer holds the result of all rounds. -/
structure Done (a : NativeRustcVm.Region) (s : TState) (claim : EW) (pt : Array EW)
    (n : Nat) (m0 m : MachineData) : Prop where
  fr : FrG m0 n m
  x19 : m.regs.getXReg .X19 = m0.regs.X0
  x20 : m.regs.getXReg .X20 = m0.regs.X2
  run : RoundsG a s claim pt m0 m.dmem n

end

public section

variable [Host] {a : NativeRustcVm.Region} {s : TState} {claim : EW} {pt : Array EW}
  {n : Nat} {m0 : MachineData} {k : Nat}

theorem geo (h : GPre a s claim pt n m0) :
    Geo a s claim m0 (tG m0) (outG m0) (slG m0) (cntG m0) n sumcheckGkrStack 256 slotsG (outsG m0 n) := by
  refine ⟨?_, fun _ hq ↦ .inr hq, fun _ hq ↦ .inr (.inr hq), fun _ hq ↦ .inl hq,
    fun _ hq ↦ .inr (.inl hq), by native_decide, by native_decide, by native_decide, by decide⟩
  rw [h.2]
  exact h.1.1

omit [Host] in
theorem keepG_saved : ∀ r ∈ keepG, calleeSaved r = true := by native_decide

omit [Host] in
theorem slotsG8 : ∀ p ∈ slotsG, p.1 + 8 ≤ 256 := by native_decide

/-- Round writes do not reach any coordinate of the point. -/
theorem pt_keep (hpre : GPre a s claim pt n m0) {m : MachineData} (hf : FrG m0 n m) :
    NativeRustcVm.EWsAt m.dmem (ptG m0) pt.toList := by
  have g := geo hpre
  obtain ⟨hpt, hnw, hst, hat, has, hac⟩ := hpre.1.2.2
  rw [← hpre.2] at has
  refine NativeRustcVm.BytesAt.of_sameOutside hpt hf.same fun j hj hq ↦ ?_
  rw [NativeRustcVm.length_ewsBytes, Array.length_toList] at hj
  have hin := NativeRustcVm.inRange_add (a := ptG m0) hj (by unfold NoWrap at hnw; omega)
  rcases hq with hq | hq | hq | hq
  · exact NativeRustcVm.Apart.not_inRange hst hnw g.stack_noWrap hin hq
  · exact NativeRustcVm.Apart.not_inRange has hnw g.slOk.2.1 hin hq
  · exact NativeRustcVm.Apart.not_inRange hac hnw g.claimOk.2.1 hin hq
  · exact NativeRustcVm.Apart.not_inRange hat hnw g.ctx.fp.1.2 hin hq

omit [Host] in
/-- Frame, result and claim are pairwise disjoint; all loads in the exit are mapped. -/
theorem exit_wf [Labels] {a : NativeRustcVm.Region} {s : TState} {claim : EW} {m0 m : MachineData}
    {t out sl : BitVec 64} {count n N : Nat} {slots : List (Nat × XReg)}
    {keep : List XReg} {outs : BitVec 64 → Prop}
    (g : Geo a s claim m0 t out sl count n N 256 slots outs)
    (hf : Fr m0 256 N slots keep outs m) :
    (Env.ofMachine m [(base m0 256, 256), (out, 32), (m0.regs.X2.toBitVec, 24)]).WF := by
  have hc := g.ctx
  have ho := g.outOk
  have hp := g.claimOk
  refine Env.wf_of ⟨⟨hc.mapped_fr (g.at_ hf), hc.noWrap_fr⟩,
    ⟨fun i hi ↦ hf.kept _ (ho.1 i hi), ho.2.1⟩,
    ⟨fun i hi ↦ hf.kept _ (hp.1 i hi), hp.2.1⟩, trivial⟩ ?_
  refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.pairwise_singleton _ _))
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    constructor
    · have h := hc.apart_of_stack (o := 0) (by decide : 0 + 256 ≤ 256) ho.2.2.2.2.1
      rw [NativeRustcVm.addr_add_zero] at h
      exact h
    · have h := hc.apart_of_stack (o := 0) (by decide : 0 + 256 ≤ 256) hp.2.2.2.2.1
      rw [NativeRustcVm.addr_add_zero] at h
      exact h
  · simp only [List.mem_singleton, forall_eq]
    exact g.ok.2.2.2.2.2.2.2.2.2.2.2.1.symm

omit [Host] in
/-- A certificate that a block leaves chosen symbolic registers unchanged. -/
theorem keepRegs [Labels] {env : Env} {S S' : SState} {m m' : MachineData} {rs : List XReg}
    (hm : Match env S m) (hm' : Match env S' m')
    (h : rs.all (fun r ↦ (S.reg r).isSome && S'.reg r == S.reg r) = true) :
    ∀ r ∈ rs, m'.regs.getXReg r = m.regs.getXReg r := by
  intro r hr
  obtain ⟨hs, he⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h r hr)
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
  exact Match.reg_eq hm hm' hv ((beq_iff_eq.mp he).trans hv)

/-- Common finalization after the result branch sets the tag, then restores the caller's frame. -/
theorem exit_of (hp : Placed code k) (hpre : GPre a s claim pt n m0) {m : MachineData}
    (hf : FrG m0 n m) (hx19 : m.regs.getXReg .X19 = m0.regs.X0)
    (hx20 : m.regs.getXReg .X20 = m0.regs.X2) {ds : List Directive} {j : Nat}
    {S1 S2 : SState} {x : Exit} (hk : ds.IsInfixAt Host.prog j) (hx1 : exec ds outS = some (S1, x))
    (hpc1 : ∀ st, PcOk (Env.ofMachine m [(base m0 256, 256), (outG m0, 32), (cpG m0, 24)]) x
      (Host.addrOf (j + ds.length)) st → st.pc = Host.addrOf (k + b13Offset))
    (hx2 : exec b13 S1 = some (S2, .ret))
    (hok : exitOk S2 256 slotsG keepG = true) (hW : ∀ w ∈ S2.mem, w.r = 1 ∧ w.off + w.n ≤ 32)
    {r : Option ((Array EW × EW) × TState)}
    (hr : r = (sumcheckFn claim (cntG m0) (pt[·]?) n).run s)
    (hxs : ∀ xs c s', r = some ((xs, c), s') →
      xs.toList.length ≤ n ∧ NativeRustcVm.EWsAt m.dmem (slG m0) xs.toList)
    (hts : NextAt m.dmem (tG m0) a r)
    (hout : ∀ st : MachineState,
      Match (Env.ofMachine m [(base m0 256, 256), (outG m0, 32), (cpG m0, 24)]) S2 st.data →
      OptEWAt st.data.dmem (outG m0) (r.map (·.1.2))) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = retOf m0 ∧ SumcheckGkrPost a s claim pt m0 st.data) ⟨m, Host.addrOf j⟩ := by
  have g := geo hpre
  have hS := g.ok.1
  have hk13 : b13.IsInfixAt Host.prog (k + b13Offset) := b13_in_code.trans hp.1 (by simp [b13])
  have hwf := exit_wf g hf
  have hm : Match (Env.ofMachine m [(base m0 256, 256), (outG m0, 32), (cpG m0, 24)]) outS m :=
    match_ofMachine ⟨rfl, fun _ ↦ Bus.base_aligned hS (by native_decide) (by native_decide),
        rfl, nofun, rfl, nofun, trivial⟩
      (by simp [Sym.eval, hf.sp])
      ⟨by simpa [Sym.eval] using congrArg UInt64.toBitVec hx19,
        by simpa [Sym.eval] using congrArg UInt64.toBitVec hx20, trivial⟩ trivial trivial trivial
  refine exec_then hk hx1 hwf hm fun st1 hm1 hpc1' ↦ ?_
  refine exec_at hk13 hx2 hwf (hpc1 st1 hpc1') hm1 fun st hm' hpc ↦ Eventually.done _ ?_
  obtain ⟨hret, hsv⟩ := Fr.exit hf hm' hwf hok
  have hwr : ∀ q, Written (Env.ofMachine m [(base m0 256, 256), (outG m0, 32), (cpG m0, 24)]) S2 q →
      InRange (outG m0) 32 q := fun q hq ↦ Written.inRange (r := 1) rfl g.outOk.2.1 hW hq
  have hs := hm'.sameOutside hwf
  refine ⟨hpc.trans hret, ?_, ?_, hsv⟩
  · change SumcheckOut st.data.dmem (tG m0) a (outG m0) (slG m0)
      ((sumcheckFn claim (cntG m0) (pt[·]?) m0.regs.X7.toNat).run s)
    rw [← hpre.2, ← hr]
    exact ⟨hout st hm', fun xs c s' h ↦ g.sl_keep hs (fun q hq ↦ .inr (.inr (.inl (hwr q hq))))
      (hxs xs c s' h).1 (hxs xs c s' h).2, fun x s' h ↦
        g.t_keep hs (hm'.kept hwf) (fun q hq ↦ .inr (.inr (.inl (hwr q hq)))) (hts x s' h)⟩
  · change SameOutside _ _ (fun q ↦ InRange (outG m0) 32 q ∨
      InRange (slG m0) (24 * m0.regs.X7.toNat) q ∨ InRange (cpG m0) 24 q ∨
      InRange (tG m0) tstateBytes q ∨ InRange (stackBelow m0 sumcheckGkrStack) sumcheckGkrStack q)
    rw [← hpre.2]
    refine NativeRustcVm.SameOutside.mono (NativeRustcVm.SameOutside.trans hf.same hs) fun q hq ↦ ?_
    rcases hq with (hq | hq | hq | hq) | hq
    · exact .inr (.inr (.inr (.inr hq)))
    · exact .inr (.inl hq)
    · exact .inr (.inr (.inl hq))
    · exact .inr (.inr (.inr (.inl hq)))
    · exact .inl (hwr q hq)

/-- At success the three claim limbs are copied into the option payload. -/
theorem exit_done (hp : Placed code k) (hpre : GPre a s claim pt n m0) {m : MachineData}
    (hd : Done a s claim pt n m0 m) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = retOf m0 ∧ SumcheckGkrPost a s claim pt m0 st.data)
      ⟨m, Host.addrOf (k + b11Offset)⟩ := by
  obtain ⟨c, ⟨xs, sn, hrun, hsz, hxs, hts⟩, hc⟩ := hd.run
  have hk11 : b11.IsInfixAt Host.prog (k + b11Offset) := b11_in_code.trans hp.1 (by simp [b11])
  refine exit_of hp hpre hd.fr hd.x19 hd.x20 hk11 run_b11
    (fun st h ↦ h.trans (hp.label (j := b13Offset) label_9_at))
    (by rw [← after_eq run_b11]; exact run_b13a) (by native_decide) (by native_decide) hrun.symm
    (fun xs' c s' h ↦ by cases h; exact ⟨by simp [hsz], hxs⟩) (fun x s' h ↦ by cases h; exact hts)
    fun st hm' ↦ ?_
  obtain ⟨h0, h1, h2⟩ := NativeRustcVm.ewAt_iff.1 hc
  have w0 := NativeRustcVmArm.Sumcheck.Match.wordAt_write hm' (r := 1) (o := 0) rfl (by native_decide)
    (v := .lit 1) (by native_decide)
  have w8 := NativeRustcVmArm.Sumcheck.Match.wordAt_write hm' (r := 1) (o := 8) rfl (by native_decide)
    (v := .load 2 0 8) (by native_decide)
  have w16 := NativeRustcVmArm.Sumcheck.Match.wordAt_write hm' (r := 1) (o := 16) rfl (by native_decide)
    (v := .load 2 8 8) (by native_decide)
  have w24 := NativeRustcVmArm.Sumcheck.Match.wordAt_write hm' (r := 1) (o := 24) rfl (by native_decide)
    (v := .load 2 16 8) (by native_decide)
  rw [NativeRustcVm.addr_add_zero] at w0
  refine ⟨w0, ?_⟩
  rw [NativeRustcVm.ewAt_iff]
  simp only [off, NativeRustcVm.addr_add_add]
  refine ⟨?_, ?_, ?_⟩
  · convert w8 using 1
    show c.c0 = UInt64.ofBitVec (Env.load _ 2 0 8)
    rw [NativeRustcVmArm.Sumcheck.load_word (by rw [NativeRustcVm.addr_add_zero]; exact h0)]
  · convert w16 using 1
    show c.c1 = UInt64.ofBitVec (Env.load _ 2 8 8)
    rw [NativeRustcVmArm.Sumcheck.load_word h1]
  · convert w24 using 1
    show c.c2 = UInt64.ofBitVec (Env.load _ 2 16 8)
    rw [NativeRustcVmArm.Sumcheck.load_word h2]

/-- At failure only the result tag is written. -/
theorem exit_fail (hp : Placed code k) (hpre : GPre a s claim pt n m0) {m : MachineData}
    (hf : FrG m0 n m) (hx19 : m.regs.getXReg .X19 = m0.regs.X0)
    (hx20 : m.regs.getXReg .X20 = m0.regs.X2)
    (hnone : (sumcheckFn claim (cntG m0) (pt[·]?) n).run s = none) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = retOf m0 ∧ SumcheckGkrPost a s claim pt m0 st.data)
      ⟨m, Host.addrOf (k + b12Offset)⟩ := by
  have hk12 : b12.IsInfixAt Host.prog (k + b12Offset) := b12_in_code.trans hp.1 (by simp [b12])
  refine exit_of hp hpre hf hx19 hx20 hk12 run_b12 (fun st h ↦ h)
    (by rw [← after_eq run_b12]; exact run_b13b) (by native_decide) (by native_decide) (r := none) hnone.symm
    (fun _ _ _ h ↦ nomatch h) (fun _ _ h ↦ nomatch h) fun st hm' ↦ ?_
  have w0 := NativeRustcVmArm.Sumcheck.Match.wordAt_write hm' (r := 1) (o := 0) rfl (by native_decide)
    (v := .lit 0) (by native_decide)
  rw [NativeRustcVm.addr_add_zero] at w0
  exact w0

/-- Save the caller, clear the message, then enter the loop or return the initial claim. -/
theorem entry_spec (hp : Placed code k)
    (hms : Spec (Labels.label NativeRustcVmArm.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (hpre : GPre a s claim pt n m0) :
    Eventually (step1 Host.exe)
      (fun st ↦ (st.pc = Host.addrOf (k + b11Offset) ∧ Done a s claim pt n m0 st.data) ∨
        (st.pc = Host.addrOf (k + b3Offset) ∧ Inv a s claim pt n m0 0 st.data))
      ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  have g := geo hpre
  have hS := g.ok.1
  let e := Env.ofMachine m0 [(base m0 256, 256)]
  have hwf : e.WF := Env.wf_of ⟨Bus.frame_mapped hS (by decide : 256 ≤ sumcheckGkrStack), trivial⟩
    (List.pairwise_singleton _ _)
  have hm : Match e entryS m0 :=
    match_ofMachine ⟨rfl, fun _ ↦ Bus.base_aligned hS (by native_decide) (by native_decide), trivial⟩
      (by change _ = base m0 256 + BitVec.ofNat 64 256; rw [base_add_eq]) trivial trivial trivial trivial
  have hk0 : b0.IsInfixAt Host.prog (k + b0Offset) := b0_in_code.trans hp.1 (by simp [b0])
  have hk1 : b1.IsInfixAt Host.prog (k + b1Offset) := b1_in_code.trans hp.1 (by simp [b1])
  have hk2 : b2.IsInfixAt Host.prog (k + b2Offset) := b2_in_code.trans hp.1 (by simp [b2])
  have hl7 := hp.label (j := b11Offset) label_7_at
  refine exec_then hk0 run_b0 hwf hm fun st0 hm0 hpc0 ↦ ?_
  have hf0 : FrG m0 n st0.data := Fr.ofPrologue g.hN (by native_decide) hm0 hwf rfl
    (by native_decide) slotsG8 (by native_decide) (by native_decide)
  have hout : st0.data.regs.X0.toBitVec = base m0 256 + BitVec.ofNat 64 8 := hm0.regs .X0 _ rfl
  have hlen : st0.data.regs.X2.toNat = 120 := by
    exact congrArg BitVec.toNat (hm0.regs .X2 (Sym.lit 120) rfl)
  have hs0 := hm0.sameOutside hwf
  have hwrite : ∀ q, Written e (after b0 entryS) q →
      InRange (stackBelow m0 sumcheckGkrStack) sumcheckGkrStack q :=
    fun q hq ↦ g.ctx.inRange_frame (Written.inRange (r := 0) rfl g.ctx.noWrap_fr
      (by rw [after_eq run_b0]; native_decide) hq)
  have hts0 := g.t_keep hs0 (hm0.kept hwf) (fun q hq ↦ .inl (hwrite q hq)) g.ok.2.2.1
  have hc0 := g.claim_keep hs0 (fun q hq ↦ .inl (hwrite q hq)) g.claimAt
  refine call_then hpc0 hms (g.memsetPre hf0 hout hlen) fun st1 hpc1 hmset ↦ ?_
  obtain ⟨hf1, -, hts1, hc1⟩ := g.afterMemset hf0 hmset hout hlen keepG_saved
  have hsav := hmset.2.2.2
  have hx19 : st1.data.regs.getXReg .X19 = m0.regs.X0 :=
    (hsav.1 .X19 rfl).trans (UInt64.toBitVec_inj.mp (hm0.regs .X19 _ rfl))
  have hx20 : st1.data.regs.getXReg .X20 = m0.regs.X2 :=
    (hsav.1 .X20 rfl).trans (UInt64.toBitVec_inj.mp (hm0.regs .X20 _ rfl))
  have hx21 : st1.data.regs.getXReg .X21 = m0.regs.X5 :=
    (hsav.1 .X21 rfl).trans (UInt64.toBitVec_inj.mp (hm0.regs .X21 _ rfl))
  have hx22 : st1.data.regs.getXReg .X22 = m0.regs.X4 :=
    (hsav.1 .X22 rfl).trans (UInt64.toBitVec_inj.mp (hm0.regs .X22 _ rfl))
  have hx23 : st1.data.regs.getXReg .X23 = m0.regs.X3 :=
    (hsav.1 .X23 rfl).trans (UInt64.toBitVec_inj.mp (hm0.regs .X23 _ rfl))
  have hx24 : st1.data.regs.getXReg .X24 = m0.regs.X1 :=
    (hsav.1 .X24 rfl).trans (UInt64.toBitVec_inj.mp (hm0.regs .X24 _ rfl))
  have hx25 : st1.data.regs.getXReg .X25 = m0.regs.X6 :=
    (hsav.1 .X25 rfl).trans (UInt64.toBitVec_inj.mp (hm0.regs .X25 _ rfl))
  have hx26 : st1.data.regs.getXReg .X26 = m0.regs.X7 :=
    (hsav.1 .X26 rfl).trans (UInt64.toBitVec_inj.mp (hm0.regs .X26 _ rfl))
  have hwf1 := Bus.wf_frame (F := 256) hS (by native_decide) hf1.kept
  have hm1 : Match (Env.ofMachine st1.data [(base m0 256, 256)]) frS st1.data :=
    Bus.match_frame hS (by native_decide) (by native_decide) hf1.sp
  refine exec_at hk1 run_b1 hwf1 hpc1 hm1 fun st2 hm2 hpc2 ↦ ?_
  obtain ⟨hf2, hd2⟩ := frBlock hf1 hS (by native_decide) (by native_decide) hm2 rfl rfl (by native_decide) (by native_decide)
  have hc : ((st1.data.regs.getXReg .X26).toBitVec == 0#64) = (n == 0) := by
    rw [hx26, hpre.2]
    apply Bool.eq_iff_iff.2
    simp only [beq_iff_eq]
    constructor
    · intro h; exact congrArg BitVec.toNat h
    · intro h; exact BitVec.eq_of_toNat_eq h
  simp only [PcOk, SBool.eval, CmpOp.apply, Sym.eval, Sym.low_W64] at hpc2
  change st2.pc = (if ((st1.data.regs.getXReg .X26).toBitVec == 0#64) = true then _ else _) at hpc2
  rw [hc] at hpc2
  by_cases h0 : n = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte] at hpc2
    refine Eventually.done _ (.inl ⟨hpc2.trans hl7, hf2, ?_, ?_, ?_⟩)
    · exact (UInt64.toBitVec_inj.mp (hm2.regs .X19 _ rfl)).trans hx19
    · exact (UInt64.toBitVec_inj.mp (hm2.regs .X20 _ rfl)).trans hx20
    · rw [hd2, h0]
      exact ⟨claim, rounds_zero (hts1 _ hts0), hc1 _ hc0⟩
  · have hb : (n == 0) = false := by simpa using h0
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at hpc2
    refine exec_at hk2 run_b2 hwf1 hpc2 hm2 fun st3 hm3 hpc3 ↦ ?_
    obtain ⟨hf3, hd3⟩ := frBlock hf1 hS (by native_decide) (by native_decide) hm3 rfl rfl (by native_decide) (by native_decide)
    refine Eventually.done _ (.inr ⟨hpc3, hf3, Nat.pos_of_ne_zero h0, ?_, ?_⟩)
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact (UInt64.toBitVec_inj.mp (hm3.regs .X19 _ rfl)).trans hx19
      · exact (UInt64.toBitVec_inj.mp (hm3.regs .X20 _ rfl)).trans hx20
      · exact (UInt64.toBitVec_inj.mp (hm3.regs .X21 _ rfl)).trans hx21
      · simpa using (hm3.regs .X22 _ rfl).trans (congrArg UInt64.toBitVec hx22)
      · exact (UInt64.toBitVec_inj.mp (hm3.regs .X23 _ rfl)).trans hx23
      · exact (UInt64.toBitVec_inj.mp (hm3.regs .X24 _ rfl)).trans hx24
      · simpa using (hm3.regs .X25 _ rfl).trans (congrArg UInt64.toBitVec hx25)
      · rw [hm3.regs .X26 _ rfl]
        simp only [Sym.eval, BinOp.apply, Sym.low_W64, Sym.ext_W64]
        change UnOp.apply (.ubfm 61 60) .W64 ((st1.data.regs.getXReg .X26).toBitVec +
          UnOp.apply (.shift .LSL 1) .W64 (st1.data.regs.getXReg .X26).toBitVec) = _
        rw [slot_count_bytes, hx26, UInt64.toNat_toBitVec, hpre.2, Nat.sub_zero]
      · exact congrArg BitVec.toNat (hm3.regs .X27 (Sym.lit 0) rfl)
      · exact hm3.regs .X28 _ rfl
    · rw [hd3]
      exact ⟨claim, rounds_zero (hts1 _ hts0), hc1 _ hc0⟩

end

end NativeRustcVmArm.Sumcheck.Gkr
