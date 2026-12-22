module

public import NativeRustcVm.Sumcheck.RoundPoly
public import NativeRustcVmArm.Bus.VerifyBusBalance.Challenges
public import NativeRustcVmArm.Bus.VerifyBusBalance.ClaimsPre
public import Bridge.NativeRustcVmArm.Code.Vm.TStateReadScalars.Names

namespace NativeRustcVmArm.Bus.VerifyBusBalance

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.VerifyBusBalance
open NativeVm.Model NativeRustcVmArm.Ring NativeRustcVm.Transcript NativeRustcVm.Bus
open NativeRustcVm.Layout NativeRustcVmArm.Bus.Gkr ClaimsExec

public section
variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {L : LayoutW} {m0 : MachineData} {k : Nat}

private abbrev Live := [XReg.X19, .X20, .X21, .X23, .X22, .X24, .X25, .X26, .X27, .X28]

private structure ClaimRegs (L : LayoutW) (m0 : MachineData) (pt : Array EW) (m : MachineData) : Prop where
  x19 : m.regs.getXReg .X19 = m0.regs.X2
  x20 : m.regs.getXReg .X20 = m0.regs.X1
  x21 : (m.regs.getXReg .X21).toNat = pt.size
  x23 : (m.regs.getXReg .X23).toBitVec = loc m0 3560
  x22 : m.regs.getXReg .X22 = m0.regs.X0
  x24 : m.regs.getXReg .X24 = m0.regs.X3
  x25 : (m.regs.getXReg .X25).toNat = min L.logBytecode pt.size
  x26 : (m.regs.getXReg .X26).toNat = min L.logMemory pt.size
  x27 : (m.regs.getXReg .X27).toNat = L.logBytecode
  x28 : (m.regs.getXReg .X28).toBitVec = loc m0 6584

omit [Host] in
private theorem ClaimRegs.keep {pt : Array EW} {m m' : MachineData} (A : ClaimRegs L m0 pt m)
    (hr : RegsEq Live m m') : ClaimRegs L m0 pt m' := by
  refine ⟨(hr .X19 (by simp)).trans A.x19, (hr .X20 (by simp)).trans A.x20, ?_, ?_,
    (hr .X22 (by simp)).trans A.x22, (hr .X24 (by simp)).trans A.x24, ?_, ?_, ?_, ?_⟩
  · rw [hr .X21 (by simp)]; exact A.x21
  · rw [hr .X23 (by simp)]; exact A.x23
  · rw [hr .X25 (by simp)]; exact A.x25
  · rw [hr .X26 (by simp)]; exact A.x26
  · rw [hr .X27 (by simp)]; exact A.x27
  · rw [hr .X28 (by simp)]; exact A.x28

private theorem rss_call (h : VerifyBusBalancePre a s0 L m0)
    (hrss : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.TStateReadScalars.entryLabel)
      (ReadScalarsPre a s) (ReadScalarsPost a s))
    {st : MachineState} {next : Int64} {R : MachineState → Prop}
    (hfr : Fr m0 7072 verifyBusBalanceStack slots keep (outs m0) st.data)
    (hpc : st.pc = Labels.label NativeRustcVmArm.Vm.TStateReadScalars.entryLabel ∧ retOf st.data = next)
    (x0 : st.data.regs.X0 = m0.regs.X0) (x1 : st.data.regs.X1.toBitVec = loc m0 6584)
    (x2 : st.data.regs.X2.toNat = 3) {s : TState} (hts : TStateAt st.data.dmem m0.regs.X0.toBitVec a s)
    (cont : ∀ m2, Fr m0 7072 verifyBusBalanceStack slots keep (outs m0) m2 →
      m2.regs.X0 = okWord ((readScalars 3).run s).isSome →
      (∀ xs s', (readScalars 3).run s = some (xs, s') → NativeRustcVm.EWsAt m2.dmem (loc m0 6584) xs.toList) →
      NextAt m2.dmem m0.regs.X0.toBitVec a ((readScalars 3).run s) →
      (∀ r, calleeSaved r = true → m2.regs.getXReg r = st.data.regs.getXReg r) →
      SameOutside st.data.dmem m2.dmem (fun q ↦ InRange (stackBelow st.data readScalarsStack)
        readScalarsStack q ∨ InRange (loc m0 6584) 72 q ∨ InRange m0.regs.X0.toBitVec tstateBytes q) →
      Eventually (step1 Host.exe) R ⟨m2, next⟩) :
    Eventually (step1 Host.exe) R st := by
  have hS := pre_stack h
  have c := ctx h
  have hat := Fr.at_ c hfr (outs_not_rc h)
  refine Fr.callLocal (o := 6584) (n := 72)
    (X := fun q ↦ InRange (loc m0 6584) 72 q ∨ InRange m0.regs.X0.toBitVec tstateBytes q)
    hfr hS.2.1 le_rss keep_callee (slots_lo (by native_decide)) (by native_decide) (outs_not_frame h)
    (fun q hq ↦ hq.elim .inr fun h' ↦ .inl (.inl h')) (hrss a s) hpc ?_
    (fun m' hq ↦ ⟨NativeRustcVm.SameOutside.mono hq.2.2.2.1 fun _ hq' ↦ by
      rw [x0, x1, x2] at hq'
      exact hq'.elim (fun h ↦ .inr (.inl h)) (fun h ↦ h.elim (fun h ↦ .inr (.inr h)) Or.inl),
      hq.2.2.2.2⟩)
    fun m2 hfr2 hq2 hcs2 hs2 ↦ ?_
  · unfold ReadScalarsPre
    rw [x0, x1, x2]
    exact ⟨hfr.stackOk hS rfl le_rss, c.rcAt hat le_rss, hts, c.tstateOk hat le_rss,
      c.outOk hat le_rss (by native_decide)⟩
  · dsimp only [ReadScalarsPost] at hq2
    rw [x0, x1, x2] at hq2
    exact cont m2 hfr2 hq2.1 hq2.2.1 hq2.2.2.1 hcs2 hs2

private theorem scalar_tag {m : MachineData} {x : Option EW}
    (h : OptEWAt m.dmem (loc m0 5072) x) :
    (SBool.bit .W32 (.load 0 5072 4) 0).not.eval (Env.ofMachine m [(base m0 7072, 7072)]) = x.isNone := by
  cases x with
  | none =>
    have he : (Env.ofMachine m [(base m0 7072, 7072)]).load 0 5072 4 = 0#64 :=
      Transcript.load4_of_tag (w := 0) (.inl rfl) h
    simp only [SBool.eval, Sym.eval, he]; native_decide
  | some x =>
    have he : (Env.ofMachine m [(base m0 7072, 7072)]).load 0 5072 4 = 1#64 :=
      Transcript.load4_of_tag (w := 1) (.inr rfl) h.1
    simp only [SBool.eval, Sym.eval, he]; rfl

private theorem saved_scalar {m st : MachineData} {rs : List (BitVec 64 × Nat)} {S : SState}
    {o : Nat} {v : EW} (hm : Match (Env.ofMachine m ((base m0 7072, 7072) :: rs)) S st)
    (ho : o + 24 ≤ 7072) (hv : NativeRustcVm.EWAt m.dmem (loc m0 5080) v)
    (h0 : ∀ i < 8, findWrite 0 (o + i) S.mem = some (.load 0 5080 8, i))
    (h1 : ∀ i < 8, findWrite 0 (o + 8 + i) S.mem = some (.load 0 5088 8, i))
    (h2 : ∀ i < 8, findWrite 0 (o + 16 + i) S.mem = some (.load 0 5096 8, i)) :
    NativeRustcVm.EWAt st.dmem (loc m0 o) v := by
  simp only [ewAt_iff, off_off] at hv ⊢
  exact ⟨wr_eval hm (by omega) _ h0 (Transcript.load_ofMachine rfl hv.1),
    wr_eval hm (by omega) _ h1 (Transcript.load_ofMachine rfl hv.2.1),
    wr_eval hm (by omega) _ h2 (Transcript.load_ofMachine rfl hv.2.2)⟩

omit [Host] in
private theorem claim_write_ok {m : MachineData} {S : SState}
    (h : (S.mem.all fun w ↦ (w.r == 0 && decide (w.off + w.n ≤ 6976)) ||
      (w.r == 1 && decide (w.off + w.n ≤ 144648))) = true) :
    ∀ w ∈ S.mem, WriteOk
      (Env.ofMachine m [(base m0 7072, 7072), (m0.regs.X3.toBitVec, 144648)]) 7072 slots (outs m0) w := by
  intro w hw
  have hw' := List.all_eq_true.mp h w hw
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw'
  rcases hw' with ⟨hr, hle⟩ | ⟨hr, hle⟩
  · exact .inl ⟨hr, by omega, fun p hp ↦ .inl (hle.trans (slots_ge p hp).1)⟩
  · refine .inr ⟨by simp [hr], fun b sz hb ↦ ?_⟩
    rw [hr] at hb
    simp only [Env.ofMachine, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨hle, fun i hi ↦ .inr (.inr (NativeRustcVm.inRange_add
      (by rw [claimsBytes_eq]; exact hi) (by rw [claimsBytes_eq]; native_decide)))⟩

private theorem claim_written (h : VerifyBusBalancePre a s0 L m0) {m : MachineData} {S : SState}
    (hall : (S.mem.all fun w ↦ (w.r == 0 && decide (w.off + w.n ≤ 7072)) ||
      (w.r == 1 && decide (w.off + w.n ≤ 144648))) = true) {q : BitVec 64}
    (hq : Written (Env.ofMachine m [(base m0 7072, 7072), (m0.regs.X3.toBitVec, 144648)]) S q) :
    InRange (loc m0 0) 7072 q ∨ InRange m0.regs.X3.toBitVec claimsBytes q := by
  obtain ⟨w, hw, b, sz, hb, h1, h2⟩ := hq
  have hw' := List.all_eq_true.mp hall w hw
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw'
  rcases hw' with ⟨hr, hle⟩ | ⟨hr, hle⟩
  · rw [hr] at hb
    simp only [Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    left
    have hN := (pre_stack h).2.1
    have hf := N_ge
    have hl := m0.regs.SP.toNat_lt
    have hb0 := base_toNat (m0 := m0) (F := 7072) (by omega)
    rw [show loc m0 0 = base m0 7072 from Bus.add_zero' _, Sym.inRange_iff (by omega)]
    omega
  · rw [hr] at hb
    simp only [Env.ofMachine, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    right
    have hnw : m0.regs.X3.toBitVec.toNat + claimsBytes ≤ 2 ^ 64 := (pre_cl h).2.1
    rw [claimsBytes_eq] at hnw ⊢
    rw [Sym.inRange_iff (by omega)]
    omega

private theorem toNat_lit {m st : MachineData} {S : SState} {x : XReg} {j : Nat}
    (hm : Match (Env.ofMachine m [(base m0 7072, 7072)]) S st) (hx : S.reg x = some (.lit j))
    (hj : j < 2 ^ 64) : (st.regs.getXReg x).toNat = j := by
  rw [← UInt64.toNat_toBitVec, reg_lit hm hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj]

/-- Read the three memory values and the two final counters, rejecting any failed read,
then initialize the claims buffer and append its first entry. -/
theorem scalar_claim_spec (hp : Placed code k) (h : VerifyBusBalancePre a s0 L m0)
    (hms : Spec (Labels.label NativeRustcVmArm.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (hrss : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.TStateReadScalars.entryLabel)
      (ReadScalarsPre a s) (ReadScalarsPost a s))
    (hrs : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.TStateReadScalar.entryLabel)
      (ReadScalarPre a s) (ReadScalarPost a s))
    (hpcl : ∀ cs, Spec (Labels.label NativeRustcVmArm.Vm.PushClaim.entryLabel)
      (PushClaimPre cs) (PushClaimPost cs))
    {sp w pt tv : Array EW} {beta : EW} {s : TState} {m : MachineData}
    (cont : ∀ mem mf bf s3 m',
      (verifyBusBalance L).run s0 = (readScalar.run s3).bind
        (fun y ↦ some (resultOf L sp w beta pt tv mem mf bf y.1, y.2)) →
      Pushing a s0 L m0 sp w pt tv mem beta mf bf s3 #[⟨0, memoryLow L pt, mem.getD 0 0⟩] m' →
      Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨m', Host.addrOf (k + b30Offset)⟩)
    (A : AtClaims a s0 L m0 sp w pt tv beta s m) :
    Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨m, Host.addrOf (k + b22Offset)⟩ := by
  have hS := pre_stack h
  have hlm := (pre_lay h).log_memory_le
  have hlb := (pre_lay h).log_bytecode_le
  have hpsz : pt.size ≤ 63 := by
    simpa only [Array.length_toList, busPointCap] using A.gkr.point.1
  have hlen : NativeRustcVm.WordAt m.dmem (loc m0 3552) pt.size.toUInt64 := by
    simpa only [Array.length_toList, off_off] using A.gkr.point.2.1
  have hpt : NativeRustcVm.EWsAt m.dmem (loc m0 3560) pt.toList := by
    simpa only [off, NativeRustcVm.addr_add_add] using A.gkr.point.2.2
  have I : ClaimInputs m0 L sp w pt tv beta m.dmem :=
    ⟨A.push, A.pull, A.count, A.slotAt, A.sp_size, A.weights, A.w_size, A.betaAt, A.gkr.values, A.gkr.values_size, hpt, hpsz⟩
  let e := Env.ofMachine m [(base m0 7072, 7072)]
  have elen : e.load 0 3552 8 = BitVec.ofNat 64 pt.size := Transcript.load_ofMachine rfl hlen
  have looks := ite_len elen (by omega)
  have lx25 : e.regs .X25 = BitVec.ofNat 64 L.logMemory := bv_of_toNat A.x25
  have lx27 : e.regs .X27 = BitVec.ofNat 64 L.logBytecode := bv_of_toNat A.x27
  have nat_of_bv {x : UInt64} {n : Nat} (hx : x.toBitVec = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) :
      x.toNat = n := by
    rw [← UInt64.toNat_toBitVec, hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  refine Fr.runBlock hS N_ge rfl A.fr (b22_in_code.trans hp.1 (by simp [b22])) run_b22 rfl rfl
    (by native_decide) (by native_decide) fun st19 f19 d19 hm19 pc19 ↦ ?_
  have M19 : ClaimRegs L m0 pt st19.data := by
    refine ⟨(reg_of hm19 rfl).trans A.x19, (reg_of hm19 rfl).trans A.x20, ?_, ?_,
      (reg_of hm19 rfl).trans A.x22, (reg_of hm19 rfl).trans A.x24, ?_, ?_,
      by rw [reg_of hm19 (r := .X27) (r' := .X27) rfl]; exact A.x27, reg_ptr 6584 hm19 rfl⟩
    · apply nat_of_bv _ (by omega)
      rw [hm19.regs .X21 _ rfl]
      exact looks
    · rw [hm19.regs .X23 _ rfl]
      show (if CmpOp.apply .ult .W64 (e.load 0 3552 8) 64#64 then e.regs .X23 else 8#64) = _
      rw [elen, ult_ofNat (a := pt.size) (b := 64) (by omega) (by native_decide),
        decide_eq_true (show pt.size < 64 by omega)]
      exact A.x23
    · apply nat_of_bv _ (by omega : min L.logBytecode pt.size < 2 ^ 64)
      rw [hm19.regs .X25 _ rfl]
      exact ite_min lx27 looks (by omega) (by omega)
    · apply nat_of_bv _ (by omega : min L.logMemory pt.size < 2 ^ 64)
      rw [hm19.regs .X26 _ rfl]
      exact ite_min lx25 looks (by omega) (by omega)
  simp only [PcOk] at pc19
  rw [Nat.add_assoc, b22_next] at pc19
  refine ms_call h hms f19 pc19 (o := 6584) (n := 72) (by native_decide)
    (reg_ptr (x := .X0) 6584 hm19 rfl) (toNat_lit (x := .X2) (j := 72) hm19 rfl (by native_decide))
    fun m20 f20 hk20 cr20 hs20 ↦ ?_
  have M20 := M19.keep (regsEq_call cr20 (by native_decide))
  have I20 := (d19 ▸ I).of_keep
    (keepIv_callL hS f19.sp le_mem (by native_decide) hs20 (by native_decide) (by native_decide))
  have ts20 := ts_call h f19 le_mem (by native_decide) hk20 hs20 (d19 ▸ A.ts)
  refine Fr.runBlock hS N_ge rfl f20 (b23_in_code.trans hp.1 (by simp [b23])) run_b23 rfl rfl
    (by native_decide) (by native_decide) fun st20 f20' d20 hm20 pc20 ↦ ?_
  have M20' := M20.keep (regsEq_block hm20 (by native_decide))
  simp only [PcOk] at pc20
  rw [Nat.add_assoc, b23_next] at pc20
  refine rss_call h hrss f20' pc20 ((reg_of hm20 (r := .X0) (r' := .X22) rfl).trans M20.x22)
    (reg_ptr (x := .X1) 6584 hm20 rfl) (toNat_lit (x := .X2) (j := 3) hm20 rfl (by native_decide)) (d20 ▸ ts20)
    fun m21 f21 status21 vals21 next21 cr21 hs21 ↦ ?_
  have M21 := M20'.keep (regsEq_call cr21 (by native_decide))
  have I21 := (d20 ▸ I20).of_keep (keepIv_callT h f20'.sp le_rss (by native_decide) hs21 (by native_decide) (by native_decide))
  refine Fr.runBlock hS N_ge rfl f21 (b24_in_code.trans hp.1 (by simp [b24])) run_b24 rfl rfl
    (by native_decide) (by native_decide) fun st21 f21' d21 hm21 pc21 ↦ ?_
  have M21' := M21.keep (regsEq_block hm21 (by native_decide))
  have hrun := A.run
  unfold tailRun at hrun
  cases rMem : (readScalars 3).run s with
  | none =>
    have h0 : m21.regs.X0 = 0 := by rw [status21, rMem]; rfl
    refine fail_cond hp h pc21 ?_ f21' (by rw [hrun, rMem]; rfl)
    simp [SBool.eval, CmpOp.apply, Sym.eval, Env.ofMachine_regs, show m21.regs.getXReg .X0 = 0 from h0]
  | some p =>
  obtain ⟨mem, s1⟩ := p
  have mem21 := vals21 mem s1 rMem
  have memSize := NativeRustcVm.Sumcheck.readScalars_size rMem
  have ts21 := next21 mem s1 rMem
  rw [rMem, Option.bind_some] at hrun
  have h1 : m21.regs.X0 = 1 := by rw [status21, rMem]; rfl
  refine at_pc (pass_cond pc21 (claims_ok_test _ _ h1).1) (Fr.runBlock hS N_ge rfl f21'
    (b25_in_code.trans hp.1 (by simp [b25])) run_b25 rfl rfl (by native_decide) (by native_decide)
    fun st22 f22 d22 hm22 pc22 ↦ ?_)
  have M22 := M21'.keep (regsEq_block hm22 (by native_decide))
  simp only [PcOk] at pc22
  rw [Nat.add_assoc k b24Offset b24.length, b24_next,
    Nat.add_assoc k b25Offset b25.length, b25_next] at pc22
  refine rs_call h hrs f22 pc22 (reg_ptr (x := .X0) 5072 hm22 rfl)
    ((reg_of hm22 (r := .X1) (r' := .X22) rfl).trans M21'.x22) (d22 ▸ d21 ▸ ts21)
    fun m23 f23 opt23 next23 _ cr23 hs23 ↦ ?_
  have M23 := M22.keep (regsEq_call cr23 (by native_decide))
  have k23 : KeepIv (inputIv ++ [(6584, 6656)]) m0 m21.dmem m23.dmem :=
    ((KeepIv.rfl' d21).trans (KeepIv.rfl' d22)).trans
      (keepIv_callT h f22.sp le_rs (by native_decide) hs23 (by native_decide) (by native_decide))
  refine Fr.runBlock hS N_ge rfl f23 (b26_in_code.trans hp.1 (by simp [b26])) run_b26 rfl rfl
    (by native_decide) (by native_decide) fun st23 f23' d23 hm23 pc23 ↦ ?_
  have M23' := M23.keep (regsEq_block hm23 (by native_decide))
  have c23 := scalar_tag opt23
  cases rMf : readScalar.run s1 with
  | none => exact fail_cond hp h pc23 (by rw [c23, rMf]; rfl) f23' (by rw [hrun, rMf]; rfl)
  | some p =>
  obtain ⟨mf, s2⟩ := p
  have ts23 := next23 mf s2 rMf
  rw [rMf, Option.bind_some] at hrun
  rw [rMf] at opt23
  have hw24 := Bus.wf_frame hS N_ge f23'.kept
  refine at_pc (pass_cond pc23 (by rw [c23, rMf]; rfl)) (exec_then
    (b27_in_code.trans hp.1 (by simp [b27])) run_b27 hw24 (Bus.match_frame hS N_ge rfl f23'.sp)
    fun st24 hm24 pc24 ↦ ?_)
  have f24 := Bus.Fr.block f23' hS.2.1 N_ge hm24 hw24 rfl (by native_decide) (by native_decide) slots_le
  have M24 := M23'.keep (regsEq_block hm24 (by native_decide))
  have mfInput : NativeRustcVm.EWAt st23.data.dmem (loc m0 5080) mf := by
    rw [d23]
    have hv : NativeRustcVm.EWAt m23.dmem (off (loc m0 5072) 8) mf := opt23.2
    simpa only [off_off] using hv
  have mf24 : NativeRustcVm.EWAt st24.data.dmem (loc m0 6904) mf :=
    saved_scalar (o := 6904) (v := mf) hm24 (by native_decide) mfInput
      (by native_decide) (by native_decide) (by native_decide)
  have k24 := (k23.trans (KeepIv.rfl' d23)).trans
    (keepIv_block hm24 hw24 (sizes := [7072]) rfl (by native_decide) (by native_decide))
  have ts24 := ts_block h hm24 hw24 (by native_decide) (d23 ▸ ts23)
  simp only [PcOk] at pc24
  rw [Nat.add_assoc k b26Offset b26.length, b26_next,
    Nat.add_assoc k b27Offset b27.length, b27_next] at pc24
  refine rs_call h hrs f24 pc24 (reg_ptr (x := .X0) 5072 hm24 rfl)
    ((reg_of hm24 (r := .X1) (r' := .X22) rfl).trans M23'.x22) ts24
    fun m25 f25 opt25 next25 _ cr25 hs25 ↦ ?_
  have M25 := M24.keep (regsEq_call cr25 (by native_decide))
  have k25 : KeepIv (inputIv ++ [(6584, 6656), (6904, 6928)]) m0 st24.data.dmem m25.dmem :=
    keepIv_callT h f24.sp le_rs (by native_decide) hs25 (by native_decide) (by native_decide)
  refine Fr.runBlock hS N_ge rfl f25 (b28_in_code.trans hp.1 (by simp [b28])) run_b28 rfl rfl
    (by native_decide) (by native_decide) fun st25 f25' d25 hm25 pc25 ↦ ?_
  have M25' := M25.keep (regsEq_block hm25 (by native_decide))
  have c25 := scalar_tag opt25
  cases rBf : readScalar.run s2 with
  | none => exact fail_cond hp h pc25 (by rw [c25, rBf]; rfl) f25' (by rw [hrun, rBf]; rfl)
  | some p =>
  obtain ⟨bf, s3⟩ := p
  have ts25 := next25 bf s3 rBf
  rw [rBf, Option.bind_some] at hrun
  rw [rBf] at opt25
  have hcl := pre_cl h
  have hw26 : (Env.ofMachine st25.data [(base m0 7072, 7072), (m0.regs.X3.toBitVec, 144648)]).WF :=
    Bus.wf_frame2 hS N_ge f25'.kept ⟨hcl.1, hcl.2.1⟩ hcl.2.2.2.2.1
  have h24 := congrArg UInt64.toBitVec M25'.x24
  have hm26 := match_frameW (n := 144648) hS N_ge rfl f25'.sp (r := .X24) h24
  refine at_pc (pass_cond pc25 (by rw [c25, rBf]; rfl)) (exec_then
    (b29_in_code.trans hp.1 (by simp [b29])) run_b29 hw26 hm26 fun st26 hm26' pc26 ↦ ?_)
  have f26 := Fr.ofBlockW f25' hm26 hm26' hw26 rfl rfl (fun r hr ↦ by simp at hr)
    rfl N_ge hS.2.1 slots_le (claim_write_ok (by native_decide))
  have M26 : ClaimRegs L m0 pt st26.data := by
    have hnew : st26.data.regs.getXReg .X24 = m0.regs.X3 := UInt64.toBitVec_inj.mp (by
      rw [hm26'.regs .X24 _ rfl, eval_ptr_off rfl]; simp)
    have R : RegsEq [.X19, .X20, .X21, .X23, .X22, .X25, .X26, .X27, .X28] st25.data st26.data :=
      regsEq_block hm26' (by native_decide)
    refine ⟨(R .X19 (by simp)).trans M25'.x19, (R .X20 (by simp)).trans M25'.x20,
      by rw [R .X21 (by simp)]; exact M25'.x21, by rw [R .X23 (by simp)]; exact M25'.x23,
      (R .X22 (by simp)).trans M25'.x22, hnew, by rw [R .X25 (by simp)]; exact M25'.x25,
      by rw [R .X26 (by simp)]; exact M25'.x26, by rw [R .X27 (by simp)]; exact M25'.x27,
      by rw [R .X28 (by simp)]; exact M25'.x28⟩
  have k26 : KeepIv (inputIv ++ [(6584, 6656), (6904, 6928)]) m0 st24.data.dmem st26.data.dmem :=
    (k25.trans (KeepIv.rfl' d25)).trans
      (keepIv_block hm26' hw26 (sizes := [7072, 144648]) rfl (by native_decide) (by native_decide))
  have kMem := k24.trans (k26.mono (ivSub (by native_decide)))
  have I26 := I21.of_keep (kMem.mono (ivSub (by native_decide)))
  have mem26 := NativeRustcVm.Tables.EWsAt.of_same mem21
    (kMem.sameIn (lo := 6584) (hi := 6656) (n := 72) (by native_decide) (by native_decide) (by native_decide))
    (by rw [Array.length_toList, memSize])
  have mf26 := NativeRustcVm.Layout.EWAt.of_same mf24
    (k26.sameIn (lo := 6904) (hi := 6928) (n := 24) (by native_decide) (by native_decide) (by native_decide)) le_rfl
  have bfInput : NativeRustcVm.EWAt st25.data.dmem (loc m0 5080) bf := by
    rw [d25]
    have hv : NativeRustcVm.EWAt m25.dmem (off (loc m0 5072) 8) bf := opt25.2
    simpa only [off_off] using hv
  have bf26 : NativeRustcVm.EWAt st26.data.dmem (loc m0 6928) bf :=
    saved_scalar (o := 6928) (v := bf) hm26' (by native_decide) bfInput
      (by native_decide) (by native_decide) (by native_decide)
  have cl26 : ClaimsWAt st26.data.dmem m0.regs.X3.toBitVec #[] := by
    have hw := Transcript.wordAt_write hm26' (r := 1) (o := 0) rfl (by native_decide) (v := .lit 0) (by native_decide)
    refine ⟨by simp [claimCap], ?_, by simp⟩
    change NativeRustcVm.WordAt st26.data.dmem m0.regs.X3.toBitVec (UInt64.ofBitVec 0#64)
    simpa only [off, Bus.add_zero', Sym.eval] using hw
  have ts26 := (d25 ▸ ts25).frame (hm26'.kept hw26)
    (fun q hq ↦ (claim_written h (by native_decide) hq).elim (loc_not_tsw h (le_refl _)) (cl_not_tsw h))
    (hm26'.sameOutside hw26)
  have v0 : NativeRustcVm.EWAt st26.data.dmem (loc m0 6584) (mem.getD 0 0) := by
    have hm : 0 < mem.size := by omega
    have hw := mem26.getElem (i := 0) (by rwa [Array.length_toList])
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hm, Option.getD_some]
    simpa only [Nat.mul_zero, Bus.add_zero', List.getElem_toArray, Array.getElem_toList] using hw
  simp only [PcOk] at pc26
  rw [Nat.add_assoc k b28Offset b28.length, b28_next,
    Nat.add_assoc k b29Offset b29.length, b29_next] at pc26
  refine pc_call h hpcl f26 pc26 cl26 (by simp [claimCap]) I26.pointAt hpsz
    (j := L.logMemory) (id := 0) (o := 6584) hlm (by native_decide) v0
    ((UInt64.toBitVec_inj.mp (by
      change (st26.data.regs.getXReg .X0).toBitVec = _
      rw [hm26'.regs .X0 _ rfl, eval_ptr_off rfl]; simp)) :
      st26.data.regs.X0 = m0.regs.X3) ?_ ?_ ?_ (reg_ptr (x := .X4) 6584 hm26' rfl)
    fun m27 f27 h27 cl27 hk27 cr27 hs27 ↦ ?_
  · change (st26.data.regs.getXReg .X1).toNat = 0
    rw [← UInt64.toNat_toBitVec, reg_lit hm26' (r := .X1) (n := 0) rfl]; rfl
  · change st26.data.regs.getXReg .X2 = _
    rw [reg_of hm26' (r := .X2) (r' := .X23) rfl]
    exact UInt64.toBitVec_inj.mp (by rw [UInt64.toBitVec_ofBitVec]; exact M25'.x23)
  · change st26.data.regs.getXReg .X3 = _
    rw [reg_of hm26' (r := .X3) (r' := .X26) rfl]
    exact UInt64.toBitVec_inj.mp (by rw [bv_of_toNat M25'.x26]; rfl)
  · have C := M26.keep (regsEq_call cr27 (by native_decide))
    have kp {iv : List (Nat × Nat)} (hi : iv.all (fun o ↦ decide (o.2 ≤ 7072)) = true) :
        KeepIv iv m0 st26.data.dmem m27.dmem :=
      keepIv_call hS f26.sp le_pc (NativeRustcVm.SameOutside.mono hs27 fun _ hh ↦ hh.symm)
        hi fun i hj hq ↦ outs_not_frame h _ (.inr (.inr hq)) (loc_in i (inIv_lt hi hj))
    have ts27 := ts26.frame hk27 (fun q hq ↦ hq.elim (cl_not_tsw h) fun hq ↦
      have c := callee_apart h f26 le_pc hq
      ⟨fun h' ↦ c.2.1 (.inl h'), c.1⟩) hs27
    have S26 : ClaimScalars m0 mem mf bf st26.data.dmem := ⟨mem26, memSize, mf26, bf26⟩
    exact cont mem mf bf s3 m27 hrun ⟨f27, I26.of_keep (kp (by native_decide)), S26.of_keep (kp (by native_decide)),
      C.x19, C.x20, C.x21, C.x23, C.x22, C.x24, C.x25, C.x26, C.x27, C.x28, ts27, cl27, h27⟩

end

end NativeRustcVmArm.Bus.VerifyBusBalance
