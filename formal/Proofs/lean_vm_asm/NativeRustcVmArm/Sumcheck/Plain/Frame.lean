module

public import Bridge.NativeRustcVmArm.Code.Vm.Memset.Names
public import NativeRustcVmArm.Sumcheck.Plain.Exec
public import NativeRustcVmArm.Sumcheck.Loop
public meta import NativeRustcVmArm.Ring.Frame
public meta import NativeRustcVmArm.Spec.Sumcheck

/-! Plain sumcheck's frame, message initialization, and option return paths. -/
namespace NativeRustcVmArm.Sumcheck.Plain

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.SumcheckOfSumcheckPlain
open NativeRustcVmArm.Ring NativeRustcVm.Transcript NativeVm.Model NativeRustcVm.Sumcheck

set_option linter.concreteInstances false

@[expose] public section

def slotsP : List (Nat × XReg) :=
  [(160, .X30), (168, .X25), (176, .X24), (184, .X23), (192, .X22), (200, .X21), (208, .X20), (216, .X19)]

def keepP : List XReg := [.X26, .X27, .X28, .X29]

abbrev tP (m0 : MachineData) : BitVec 64 := m0.regs.X1.toBitVec
abbrev outP (m0 : MachineData) : BitVec 64 := m0.regs.X0.toBitVec
abbrev cpP (m0 : MachineData) : BitVec 64 := m0.regs.X2.toBitVec
abbrev slP (m0 : MachineData) : BitVec 64 := m0.regs.X4.toBitVec
abbrev nP (m0 : MachineData) : Nat := m0.regs.X5.toNat
abbrev cntP (m0 : MachineData) : Nat := m0.regs.X3.toNat
abbrev fb (m0 : MachineData) : BitVec 64 := base m0 224

/-- Only the success/failure exits write the option. -/
def outsP (m0 : MachineData) (q : BitVec 64) : Prop :=
  InRange (slP m0) (24 * nP m0) q ∨ InRange (cpP m0) 24 q ∨ InRange (tP m0) tstateBytes q

abbrev FrP (m0 m : MachineData) : Prop :=
  Fr m0 224 sumcheckPlainStack slotsP keepP (outsP m0) m

/-- The modeled current claim is in the caller's mutable claim slot. -/
abbrev RoundsP (a : NativeRustcVm.Region) (s : TState) (c : EW) (m0 : MachineData) (d : Mem 64)
    (i : Nat) : Prop :=
  ∃ ci, Rounds d (tP m0) a (slP m0) c (cntP m0) (fun _ ↦ none) s i ci ∧
    NativeRustcVm.EWAt d (cpP m0) ci

def fixedRegs : List XReg := [.X19, .X20, .X21, .X22]

structure Fixed (m0 m : MachineData) : Prop where
  x19 : m.regs.getXReg .X19 = m0.regs.X0
  x20 : m.regs.getXReg .X20 = m0.regs.X2
  x21 : m.regs.getXReg .X21 = m0.regs.X3
  x22 : m.regs.getXReg .X22 = m0.regs.X1

/-- At `b3`, with `i` rounds completed and bytes remaining in the challenge slice. -/
structure Inv (a : NativeRustcVm.Region) (s : TState) (c : EW) (m0 : MachineData) (i : Nat) (m : MachineData) : Prop where
  fr : FrP m0 m
  lt : i < nP m0
  fixed : Fixed m0 m
  x23 : (m.regs.getXReg .X23).toBitVec = slP m0 + BitVec.ofNat 64 (24 * i)
  x24 : (m.regs.getXReg .X24).toBitVec = BitVec.ofNat 64 (24 * (nP m0 - i))
  run : RoundsP a s c m0 m.dmem i

/-- At `b8`, with the result already in the mutable claim slot. -/
structure Done (a : NativeRustcVm.Region) (s : TState) (c : EW) (m0 m : MachineData) : Prop where
  fr : FrP m0 m
  fixed : Fixed m0 m
  run : RoundsP a s c m0 m.dmem (nP m0)

end

public section

theorem keepP_saved : ∀ r ∈ keepP, calleeSaved r = true := by native_decide
theorem slotsP8 : ∀ p ∈ slotsP, p.1 + 8 ≤ 224 := by native_decide

theorem Fixed.keep {m0 m m' : MachineData} (h : Fixed m0 m)
    (e : ∀ r ∈ fixedRegs, m'.regs.getXReg r = m.regs.getXReg r) : Fixed m0 m' :=
  ⟨(e .X19 (by simp [fixedRegs])).trans h.x19, (e .X20 (by simp [fixedRegs])).trans h.x20,
    (e .X21 (by simp [fixedRegs])).trans h.x21, (e .X22 (by simp [fixedRegs])).trans h.x22⟩

theorem Fixed.saved {m0 m m' : MachineData} (h : Fixed m0 m) (hs : Saved m m') : Fixed m0 m' := by
  have hcallee : ∀ r ∈ fixedRegs, calleeSaved r = true := by native_decide
  exact h.keep fun r hr ↦ hs.1 r (hcallee r hr)

theorem regKeep [Labels] {m m' : MachineData} {rs : List (BitVec 64 × Nat)} {S : SState}
    (hm : Match (Env.ofMachine m rs) S m') {r : XReg} (h : S.reg r = some (.reg r)) :
    m'.regs.getXReg r = m.regs.getXReg r := UInt64.toBitVec_inj.mp (hm.regs r _ h)

theorem Fixed.of_match [Labels] {m0 m m' : MachineData} {rs : List (BitVec 64 × Nat)} {S : SState}
    (h : Fixed m0 m) (hm : Match (Env.ofMachine m rs) S m')
    (hk : ∀ r ∈ fixedRegs, S.reg r = some (.reg r)) : Fixed m0 m' :=
  h.keep fun r hr ↦ regKeep hm (hk r hr)

variable [Host] {a : NativeRustcVm.Region} {s : TState} {c : EW} {m0 : MachineData} {k : Nat}

theorem geo (h : SumcheckPlainPre a s c m0) :
    Geo a s c m0 (tP m0) (outP m0) (slP m0) (cntP m0) (nP m0) sumcheckPlainStack 224 slotsP (outsP m0) :=
  ⟨h, fun _ hq ↦ .inr hq, fun _ hq ↦ .inr (.inr hq), fun _ hq ↦ .inl hq,
    fun _ hq ↦ .inr (.inl hq), by native_decide, by native_decide, by native_decide, by decide⟩

private theorem exit_of (hp : Placed code k) (hpre : SumcheckPlainPre a s c m0) {m : MachineData}
    (hf : FrP m0 m) {rs : List (BitVec 64 × Nat)} {S0 S1 S2 : SState} {x : Exit}
    {ds : List Directive} {j : Nat} (hk : ds.IsInfixAt Host.prog j)
    (hwf : (Env.ofMachine m ((fb m0, 224) :: (outP m0, 32) :: rs)).WF)
    (hm : Match (Env.ofMachine m ((fb m0, 224) :: (outP m0, 32) :: rs)) S0 m)
    (run1 : exec ds S0 = some (S1, x))
    (branch : ∀ st, PcOk (Env.ofMachine m ((fb m0, 224) :: (outP m0, 32) :: rs)) x
      (Host.addrOf (j + ds.length)) st → st.pc = Host.addrOf (k + b10Offset))
    (run2 : exec b10 S1 = some (S2, .ret))
    (hok : exitOk S2 224 slotsP keepP = true) (hW : ∀ w ∈ S2.mem, w.r = 1 ∧ w.off + w.n ≤ 32)
    {r : Option ((Array EW × EW) × TState)}
    (hr : r = (sumcheckPlain c (cntP m0) (nP m0)).run s)
    (hxs : ∀ xs c' s', r = some ((xs, c'), s') →
      xs.toList.length ≤ nP m0 ∧ NativeRustcVm.EWsAt m.dmem (slP m0) xs.toList)
    (hts : NextAt m.dmem (tP m0) a r)
    (hout : ∀ st : MachineState, Match (Env.ofMachine m ((fb m0, 224) :: (outP m0, 32) :: rs)) S2 st.data →
      OptEWAt st.data.dmem (outP m0) (r.map (·.1.2))) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m0 ∧ SumcheckPlainPost a s c m0 st.data)
      ⟨m, Host.addrOf j⟩ := by
  have g := geo hpre
  have hk10 := b10_in_code.trans hp.1 (by simp [b10])
  refine exec_then hk run1 hwf hm fun st1 hm1 hpc1 ↦ ?_
  refine exec_at hk10 run2 hwf (branch st1 hpc1) hm1 fun st hm' hpc ↦ .done _ ?_
  obtain ⟨hret, hsv⟩ := Fr.exit hf hm' hwf hok
  have hs := hm'.sameOutside hwf
  have hwr : ∀ q, Written (Env.ofMachine m ((fb m0, 224) :: (outP m0, 32) :: rs)) S2 q →
      InRange (outP m0) 32 q := fun q hq ↦ Written.inRange (r := 1) rfl g.outOk.2.1 hW hq
  refine ⟨hpc.trans hret, ?_, ?_, hsv⟩
  · change SumcheckOut _ _ _ _ _ ((sumcheckPlain c (cntP m0) (nP m0)).run s)
    rw [← hr]
    exact ⟨hout st hm', fun xs c' s' h ↦ g.sl_keep hs (fun q hq ↦ .inr (.inr (.inl (hwr q hq))))
      (hxs xs c' s' h).1 (hxs xs c' s' h).2,
      fun x s' h ↦ g.t_keep hs (hm'.kept hwf) (fun q hq ↦ .inr (.inr (.inl (hwr q hq)))) (hts x s' h)⟩
  · refine NativeRustcVm.SameOutside.mono (NativeRustcVm.SameOutside.trans hf.same hs) fun q hq ↦ ?_
    rcases hq with (hq | hq | hq | hq) | hq
    · exact .inr (.inr (.inr (.inr hq)))
    · exact .inr (.inl hq)
    · exact .inr (.inr (.inl hq))
    · exact .inr (.inr (.inr (.inl hq)))
    · exact .inl (hwr q hq)

/-- The exit copies all three claim limbs to the option payload, then stores its tag. -/
theorem exit_done (hp : Placed code k) (hpre : SumcheckPlainPre a s c m0) {m : MachineData}
    (hd : Done a s c m0 m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m0 ∧ SumcheckPlainPost a s c m0 st.data)
      ⟨m, Host.addrOf (k + b8Offset)⟩ := by
  obtain ⟨ci, ⟨xs, sn, hrun, hsz, hxs, hts⟩, hc⟩ := hd.run
  have g := geo hpre
  let env := Env.ofMachine m [(fb m0, 224), (outP m0, 32), (cpP m0, 24)]
  have hap (x : BitVec 64) (n : Nat) (h : Apart x n (stackBelow m0 sumcheckPlainStack) sumcheckPlainStack) :
      Apart (fb m0) 224 x n := by
    have he := g.ctx.apart_of_stack (o := 0) (by decide : 0 + 224 ≤ 224) h
    rwa [NativeRustcVm.addr_add_zero] at he
  have hwf : env.WF := by
    refine Env.wf_of ⟨⟨g.ctx.mapped_fr (g.at_ hd.fr), g.ctx.noWrap_fr⟩,
      ⟨fun i hi ↦ hd.fr.kept _ (g.outOk.1 i hi), g.outOk.2.1⟩,
      ⟨fun i hi ↦ hd.fr.kept _ (g.claimOk.1 i hi), g.claimOk.2.1⟩, trivial⟩ ?_
    refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.pairwise_singleton _ _))
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hap _ _ g.outOk.2.2.2.2.1, hap _ _ g.claimOk.2.2.2.2.1⟩
    · simp only [List.mem_singleton, forall_eq]
      exact g.ok.2.2.2.2.2.2.2.2.2.2.2.1.symm
  have hm : Match env doneS m :=
    match_ofMachine ⟨rfl, fun _ ↦ Bus.base_aligned g.ok.1 (by native_decide) (by native_decide),
      rfl, nofun, rfl, nofun, trivial⟩ (by simp [Sym.eval, hd.fr.sp])
      ⟨by simpa [Sym.eval] using congrArg UInt64.toBitVec hd.fixed.x19,
        by simpa [Sym.eval] using congrArg UInt64.toBitVec hd.fixed.x20, trivial⟩ trivial trivial trivial
  have hk := b8_in_code.trans hp.1 (by simp [b8])
  refine exit_of hp hpre hd.fr hk hwf hm run_b8 (fun _ h ↦ h.trans (hp.label (j := b10Offset) label_6_at))
    (by rw [← after_eq run_b8]; exact run_b10) (by native_decide) (by native_decide)
    (r := some ((xs, ci), sn)) (by rw [← sumcheckFn_none]; exact hrun.symm)
    (fun xs' ci' s' h ↦ by cases h; exact ⟨by simp [hsz], hxs⟩) (fun x s' h ↦ by cases h; exact hts)
    fun st hm' ↦ ?_
  obtain ⟨hc0, hc1, hc2⟩ := NativeRustcVm.ewAt_iff.mp hc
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
    show ci.c0 = UInt64.ofBitVec (Env.load _ 2 0 8)
    rw [NativeRustcVmArm.Sumcheck.load_word (by rw [NativeRustcVm.addr_add_zero]; exact hc0)]
  · convert w16 using 1
    show ci.c1 = UInt64.ofBitVec (Env.load _ 2 8 8)
    rw [NativeRustcVmArm.Sumcheck.load_word hc1]
  · convert w24 using 1
    show ci.c2 = UInt64.ofBitVec (Env.load _ 2 16 8)
    rw [NativeRustcVmArm.Sumcheck.load_word hc2]

/-- A rejected round writes only the absent tag. -/
theorem exit_fail (hp : Placed code k) (hpre : SumcheckPlainPre a s c m0) {m : MachineData}
    (hf : FrP m0 m) (hx19 : m.regs.getXReg .X19 = m0.regs.X0)
    (hnone : (sumcheckFn c (cntP m0) (fun _ ↦ none) (nP m0)).run s = none) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m0 ∧ SumcheckPlainPost a s c m0 st.data)
      ⟨m, Host.addrOf (k + b9Offset)⟩ := by
  have g := geo hpre
  have hwf : (Env.ofMachine m [(fb m0, 224), (outP m0, 32)]).WF :=
    Bus.wf_frame2 g.ok.1 (by native_decide) hf.kept ⟨g.outOk.1, g.outOk.2.1⟩ g.outOk.2.2.2.2.1
  have hm : Match (Env.ofMachine m [(fb m0, 224), (outP m0, 32)]) outS m := by
    have he := Bus.match_frame2 (r := .X19) (n := 32) g.ok.1 (by native_decide) (by native_decide) hf.sp
    rwa [hx19] at he
  have hk := b9_in_code.trans hp.1 (by simp [b9])
  refine exit_of hp hpre hf hk hwf hm run_b9 (fun _ h ↦ h)
    (by rw [← after_eq run_b9]; exact run_b10_fail) (by native_decide) (by native_decide)
    (r := none) (by rw [← sumcheckFn_none]; exact hnone.symm)
    (fun _ _ _ h ↦ nomatch h) (fun _ _ h ↦ nomatch h) fun st hm' ↦ ?_
  have w0 := NativeRustcVmArm.Sumcheck.Match.wordAt_write hm' (r := 1) (o := 0) rfl (by native_decide)
    (v := .lit 0) (by native_decide)
  rwa [NativeRustcVm.addr_add_zero] at w0

/-- Save the caller, zero the 120-byte message, and branch on whether a round is needed. -/
theorem entry_spec (hp : Placed code k)
    (hms : Spec (Labels.label NativeRustcVmArm.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (hpre : SumcheckPlainPre a s c m0) :
    Eventually (step1 Host.exe)
      (fun st ↦ (st.pc = Host.addrOf (k + b8Offset) ∧ Done a s c m0 st.data) ∨
        (st.pc = Host.addrOf (k + b3Offset) ∧ Inv a s c m0 0 st.data))
      ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  have g := geo hpre
  have hS := g.ok.1
  let env := Env.ofMachine m0 [(fb m0, 224)]
  have hwf : env.WF := Env.wf_of ⟨Bus.frame_mapped hS (by decide : 224 ≤ sumcheckPlainStack), trivial⟩
    (List.pairwise_singleton _ _)
  have hm : Match env entryS m0 :=
    match_ofMachine ⟨rfl, fun _ ↦ Bus.base_aligned hS (by native_decide) (by native_decide), trivial⟩
      (by change _ = fb m0 + BitVec.ofNat 64 224; rw [base_add_eq]) trivial trivial trivial trivial
  have hk0 := b0_in_code.trans hp.1 (by simp [b0])
  have hk1 := b1_in_code.trans hp.1 (by simp [b1])
  have hk2 := b2_in_code.trans hp.1 (by simp [b2])
  refine exec_then hk0 run_b0 hwf hm fun st0 hm0 hpc0 ↦ ?_
  have hf0 : FrP m0 st0.data := Fr.ofPrologue g.hN (by native_decide) hm0 hwf rfl
    (by native_decide) slotsP8 (by native_decide) (by native_decide)
  have hout : st0.data.regs.X0.toBitVec = fb m0 + BitVec.ofNat 64 8 := hm0.regs .X0 _ rfl
  have hlen : st0.data.regs.X2.toNat = 120 := congrArg BitVec.toNat (hm0.regs .X2 (Sym.lit 120) rfl)
  have hs0 := hm0.sameOutside hwf
  have hwrite : ∀ q, Written env (after b0 entryS) q → InRange (stackBelow m0 sumcheckPlainStack) sumcheckPlainStack q :=
    fun q hq ↦ g.ctx.inRange_frame (Written.inRange (r := 0) rfl g.ctx.noWrap_fr
      (by rw [after_eq run_b0]; native_decide) hq)
  have hts0 := g.t_keep hs0 (hm0.kept hwf) (fun q hq ↦ .inl (hwrite q hq)) g.ok.2.2.1
  have hc0 := g.claim_keep hs0 (fun q hq ↦ .inl (hwrite q hq)) g.claimAt
  have hfixed0 : Fixed m0 st0.data :=
    ⟨UInt64.toBitVec_inj.mp (hm0.regs .X19 _ rfl), UInt64.toBitVec_inj.mp (hm0.regs .X20 _ rfl),
      UInt64.toBitVec_inj.mp (hm0.regs .X21 _ rfl), UInt64.toBitVec_inj.mp (hm0.regs .X22 _ rfl)⟩
  refine call_then hpc0 hms (g.memsetPre hf0 hout hlen) fun st1 hpc1 hmset ↦ ?_
  obtain ⟨hf1, -, hts1, hc1⟩ := g.afterMemset hf0 hmset hout hlen keepP_saved
  have hsav := hmset.2.2.2
  have hfixed1 := hfixed0.saved hsav
  have hx23 : st1.data.regs.getXReg .X23 = m0.regs.X4 :=
    (hsav.1 .X23 rfl).trans (UInt64.toBitVec_inj.mp (hm0.regs .X23 _ rfl))
  have hx24 : st1.data.regs.getXReg .X24 = m0.regs.X5 :=
    (hsav.1 .X24 rfl).trans (UInt64.toBitVec_inj.mp (hm0.regs .X24 _ rfl))
  have hwf1 := Bus.wf_frame (F := 224) hS (by native_decide) hf1.kept
  have hm1 : Match (Env.ofMachine st1.data [(fb m0, 224)]) frS st1.data :=
    Bus.match_frame hS (by native_decide) (by native_decide) hf1.sp
  refine exec_at hk1 run_b1 hwf1 hpc1 hm1 fun st2 hm2 hpc2 ↦ ?_
  have hc : ((st1.data.regs.getXReg .X24).toBitVec == 0#64) = (nP m0 == 0) := by
    rw [hx24]
    exact Bool.eq_iff_iff.mpr ⟨fun h ↦ beq_iff_eq.mpr (congrArg BitVec.toNat (beq_iff_eq.mp h)),
      fun h ↦ beq_iff_eq.mpr (BitVec.eq_of_toNat_eq (beq_iff_eq.mp h))⟩
  simp only [PcOk, SBool.eval, CmpOp.apply, Sym.eval, Sym.low_W64] at hpc2
  change st2.pc = (if ((st1.data.regs.getXReg .X24).toBitVec == 0#64) = true then _ else _) at hpc2
  rw [hc] at hpc2
  by_cases h0 : nP m0 = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte] at hpc2
    obtain ⟨hf2, hd2⟩ := frBlock hf1 hS (by native_decide) (by native_decide) hm2 rfl rfl (by native_decide) (by native_decide)
    refine .done _ (.inl ⟨hpc2.trans (hp.label (j := b8Offset) label_4_at), hf2,
      hfixed1.of_match hm2 (by native_decide), ?_⟩)
    rw [hd2, h0]
    exact ⟨c, rounds_zero (hts1 _ hts0), hc1 _ hc0⟩
  · have hb : (nP m0 == 0) = false := by simpa using h0
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at hpc2
    refine exec_at hk2 run_b2 hwf1 hpc2 hm2 fun st3 hm3 hpc3 ↦ ?_
    obtain ⟨hf3, hd3⟩ := frBlock hf1 hS (by native_decide) (by native_decide) hm3 rfl rfl (by native_decide) (by native_decide)
    refine .done _ (.inr ⟨hpc3, hf3, Nat.pos_of_ne_zero h0, hfixed1.of_match hm3 (by native_decide), ?_, ?_, ?_⟩)
    · simpa using congrArg UInt64.toBitVec ((regKeep hm3 (r := .X23) rfl).trans hx23)
    · rw [hm3.regs .X24 _ rfl]
      simp only [Sym.eval, BinOp.apply, Sym.low_W64, Sym.ext_W64]
      change UnOp.apply (.ubfm 61 60) .W64 ((st1.data.regs.getXReg .X24).toBitVec +
        UnOp.apply (.shift .LSL 1) .W64 (st1.data.regs.getXReg .X24).toBitVec) = _
      rw [slot_count_bytes, hx24, UInt64.toNat_toBitVec, Nat.sub_zero]
    · rw [hd3]
      exact ⟨c, rounds_zero (hts1 _ hts0), hc1 _ hc0⟩

end

end NativeRustcVmArm.Sumcheck.Plain
