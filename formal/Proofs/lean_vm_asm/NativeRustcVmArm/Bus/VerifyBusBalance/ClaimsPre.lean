module

public import Bridge.NativeRustcVmArm.Code.Vm.PushClaim.Names
public import Bridge.NativeRustcVmArm.Code.Vm.TStateReadScalar.Names
public import NativeRustcVmArm.Bus.VerifyBusBalance.ValuePre
public import NativeRustcVmArm.Bus.VerifyBusBalance.FrameKeep
public import NativeRustcVmArm.Bus.VerifyBusBalance.FrameCalls
public import NativeRustcVmArm.Bus.VerifyBusBalance.ClaimsExec

namespace NativeRustcVmArm.Bus.VerifyBusBalance

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.VerifyBusBalance
open NativeVm.Model NativeRustcVmArm.Ring NativeRustcVm.Transcript NativeRustcVm.Bus
open NativeRustcVm.Layout NativeRustcVmArm.Bus.Gkr

public section

abbrev inputIv : List (Nat × Nat) := [(232, 5064), (7064, 7088)]
abbrev scalarIv : List (Nat × Nat) := [(6576, 6648), (7016, 7064)]

/-- The non-overwritten inputs maintain the same representation after a call or block. -/
theorem ClaimInputs.of_keep {m0 : MachineData} {L : LayoutW} {sp w pt tv : Array EW} {beta : EW}
    {d d' : Mem 64} (h : ClaimInputs m0 L sp w pt tv beta d) (hk : KeepIv inputIv m0 d d') :
    ClaimInputs m0 L sp w pt tv beta d' := by
  have i1 : ((232, 5064) : Nat × Nat) ∈ inputIv := by simp
  have i2 : ((7064, 7088) : Nat × Nat) ∈ inputIv := by simp
  have hb : busLayoutBytes = lit% busLayoutBytes := rfl
  refine ⟨BusLayoutWAt.of_same h.push (hk.sameIn i1 (by omega) (by rw [hb]; omega)),
    BusLayoutWAt.of_same h.pull (hk.sameIn i1 (by omega) (by rw [hb]; omega)),
    BusLayoutWAt.of_same h.count (hk.sameIn i1 (by omega) (by rw [hb]; omega)),
    NativeRustcVm.Tables.EWsAt.of_same h.slotAt (hk.sameIn i1 (n := 96) (by omega) (by omega))
      (by rw [Array.length_toList, h.sp_size]), h.sp_size,
    NativeRustcVm.Tables.EWsAt.of_same h.weights (hk.sameIn i1 (n := 384) (by omega) (by omega))
      (by rw [Array.length_toList, h.w_size]), h.w_size,
    NativeRustcVm.Layout.EWAt.of_same h.betaAt (hk.sameIn i2 (n := 24) (by omega) (by decide)) le_rfl,
    NativeRustcVm.Tables.EWsAt.of_same h.tvAt (hk.sameIn i1 (n := 72) (by omega) (by omega))
      (by rw [Array.length_toList, h.tv_size]), h.tv_size,
    NativeRustcVm.Tables.EWsAt.of_same h.pointAt (hk.sameIn i1 (n := 1512) (by omega) (by omega))
      (by rw [Array.length_toList]; have := h.pt_size; omega), h.pt_size⟩

/-- Keep the five scalar values after the two final counters have been copied out. -/
theorem ClaimScalars.of_keep {m0 : MachineData} {mem : Array EW} {mf bf : EW}
    {d d' : Mem 64} (h : ClaimScalars m0 mem mf bf d) (hk : KeepIv scalarIv m0 d d') :
    ClaimScalars m0 mem mf bf d' := by
  have i1 : ((6576, 6648) : Nat × Nat) ∈ scalarIv := by simp
  have i2 : ((7016, 7064) : Nat × Nat) ∈ scalarIv := by simp
  exact ⟨NativeRustcVm.Tables.EWsAt.of_same h.memAt (hk.sameIn i1 (n := 72) (by omega) (by omega))
      (by rw [Array.length_toList, h.mem_size]), h.mem_size,
    NativeRustcVm.Layout.EWAt.of_same h.mfAt (hk.sameIn i2 (n := 24) (by omega) (by decide)) le_rfl,
    NativeRustcVm.Layout.EWAt.of_same h.bfAt (hk.sameIn i2 (n := 24) (by omega) (by decide)) le_rfl⟩

/-- A prefix of the point materialized by the slice ABI. -/
theorem claim_slice_prefix {m : MachineData} {p : BitVec 64} {pt : Array EW}
    (h : NativeRustcVm.EWsAt m.dmem p pt.toList) (hsz : pt.size ≤ 63) (k : Nat) :
    slice m (UInt64.ofBitVec p) (min k pt.size).toUInt64 = pt.extract 0 k := by
  have e := NativeRustcVm.ewsOf_of_ewsAt (NativeRustcVm.EWsAt.take h k)
  have hl : (pt.toList.take k).length = min k pt.size := by simp
  rw [hl] at e
  have hn : (min k pt.size).toUInt64.toNat = min k pt.size :=
    UInt64.toNat_ofNat_of_lt' (by have : UInt64.size = 2 ^ 64 := rfl; omega)
  unfold slice
  rw [UInt64.toBitVec_ofBitVec, hn, e]
  apply Array.ext'
  simp

/-- `x < y` of two numbers. -/
theorem ult_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .ult .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [CmpOp.apply, Sym.low_W64, ult_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb]

/-- A word as a number's bits. -/
theorem bv_of_toNat {x : UInt64} {n : Nat} (h : x.toNat = n) : x.toBitVec = BitVec.ofNat 64 n := by
  have hl : x.toNat < 2 ^ 64 := by rw [← UInt64.toNat_toBitVec]; exact x.toBitVec.isLt
  apply BitVec.eq_of_toNat_eq
  rw [UInt64.toNat_toBitVec, h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- The point's length as `b22` reads it: below `64`, itself. -/
abbrev lenS : Sym := .ite (.cmp .ult .W64 (.load 0 3544 8) (.lit 64)) (.load 0 3544 8) (.lit 0)

theorem ite_len [Labels] {env : Env} {n : Nat} (hl : env.load 0 3544 8 = BitVec.ofNat 64 n)
    (hn : n < 64) : lenS.eval env = BitVec.ofNat 64 n := by
  simp only [Sym.eval, SBool.eval, hl, ult_ofNat (a := n) (b := 64) (by omega) (by decide),
    decide_eq_true hn, ↓reduceIte]

theorem ite_min [Labels] {env : Env} {x : XReg} {L : Sym} {a n : Nat}
    (hx : env.regs x = BitVec.ofNat 64 a) (hL : L.eval env = BitVec.ofNat 64 n) (ha : a < 2 ^ 64)
    (hn : n < 2 ^ 64) :
    (Sym.ite (.cmp .ult .W64 (.reg x) L) (.reg x) L).eval env = BitVec.ofNat 64 (min a n) := by
  simp only [Sym.eval, SBool.eval, hx, hL, ult_ofNat ha hn]
  by_cases h : a < n
  · simp [h, Nat.min_eq_left (Nat.le_of_lt h)]
  · simp [h, Nat.min_eq_right (by omega : n ≤ a)]


end

public section
variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {L : LayoutW} {pub : Vector UInt64 4} {m0 : MachineData}

/-- **`read_scalar(out, t)`** from the frame, the output at `5064`. -/
theorem rs_call (h : VerifyBusBalancePre a s0 L pub m0)
    (hrs : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.TStateReadScalar.entryLabel) (ReadScalarPre a s) (ReadScalarPost a s))
    {st : MachineState} {next : Int64} {R : MachineState → Prop}
    (hfr : Fr m0 7184 verifyBusBalanceStack slots keep (outs m0) st.data)
    (hpc : st.pc = Labels.label NativeRustcVmArm.Vm.TStateReadScalar.entryLabel ∧ retOf st.data = next)
    (x0 : st.data.regs.X0.toBitVec = loc m0 5064) (x1 : st.data.regs.X1 = m0.regs.X0)
    {s : TState} (hts : TStateAt st.data.dmem m0.regs.X0.toBitVec a s)
    (cont : ∀ m2, Fr m0 7184 verifyBusBalanceStack slots keep (outs m0) m2 →
      OptEWAt m2.dmem (loc m0 5064) ((readScalar.run s).map (·.1)) →
      NextAt m2.dmem m0.regs.X0.toBitVec a (readScalar.run s) →
      Kept st.data.dmem m2.dmem →
      (∀ r, calleeSaved r = true → m2.regs.getXReg r = st.data.regs.getXReg r) →
      SameOutside st.data.dmem m2.dmem (fun q ↦
        InRange (stackBelow st.data readScalarStack) readScalarStack q ∨
          InRange (loc m0 5064) 32 q ∨ InRange m0.regs.X0.toBitVec tstateBytes q) →
      Eventually (step1 Host.exe) R ⟨m2, next⟩) :
    Eventually (step1 Host.exe) R st := by
  have hS := pre_stack h
  have c := ctx h
  have hat := Fr.at_ c hfr (outs_not_rc h)
  refine Fr.callLocal (o := 5064) (n := 32)
    (X := fun q ↦ InRange (loc m0 5064) 32 q ∨ InRange m0.regs.X0.toBitVec tstateBytes q)
    hfr hS.2.1 le_rs keep_callee (slots_lo (by omega)) (by omega) (outs_not_frame h)
    (fun q hq ↦ hq.elim .inr fun h' ↦ .inl (.inl h')) (hrs a s) hpc ?_
    (fun m' hq ↦ ⟨NativeRustcVm.SameOutside.mono hq.2.2.1 fun q hq' ↦ by
      rw [x0, x1] at hq'
      rcases hq' with hq' | hq' | hq'
      · exact .inr (.inl hq')
      · exact .inr (.inr hq')
      · exact .inl hq', hq.2.2.2⟩)
    fun m2 hfr2 hq2 hcs2 hs2 ↦ ?_
  · unfold ReadScalarPre
    rw [x0, x1]
    exact ⟨hfr.stackOk hS rfl le_rs, c.rcAt hat le_rs, hts, c.tstateOk hat le_rs,
      c.outOk hat le_rs (by omega)⟩
  · dsimp only [ReadScalarPost] at hq2
    rw [x0, x1] at hq2
    exact cont m2 hfr2 hq2.1 hq2.2.1 hq2.2.2.2.2.2 hcs2 hs2

/-- Push one claim, directly reading its EW coefficient from a frame slot. -/
theorem pc_call (h : VerifyBusBalancePre a s0 L pub m0)
    (hpcl : ∀ cs, Spec (Labels.label NativeRustcVmArm.Vm.PushClaim.entryLabel)
      (PushClaimPre cs) (PushClaimPost cs))
    {st : MachineState} {next : Int64} {R : MachineState → Prop}
    (hfr : Fr m0 7184 verifyBusBalanceStack slots keep (outs m0) st.data)
    (hpc : st.pc = Labels.label NativeRustcVmArm.Vm.PushClaim.entryLabel ∧ retOf st.data = next)
    {cs : Array ColumnClaimW} (hcl : ClaimsWAt st.data.dmem m0.regs.X4.toBitVec cs)
    (hcs : cs.size < claimCap) {pt : Array EW}
    (hpt : NativeRustcVm.EWsAt st.data.dmem (loc m0 3552) pt.toList) (hpsz : pt.size ≤ 63)
    {j id o : Nat} {v : EW} (hj : j ≤ 30) (ho : o + 24 ≤ 7184)
    (hv : NativeRustcVm.EWAt st.data.dmem (loc m0 o) v)
    (x0 : st.data.regs.X0 = m0.regs.X4) (x1 : st.data.regs.X1.toNat = id)
    (x2 : st.data.regs.X2 = UInt64.ofBitVec (loc m0 3552))
    (x3 : st.data.regs.X3 = (min j pt.size).toUInt64)
    (x4 : st.data.regs.X4.toBitVec = loc m0 o)
    (cont : ∀ m2, Fr m0 7184 verifyBusBalanceStack slots keep (outs m0) m2 → m2.regs.X0 = 1 →
      ClaimsWAt m2.dmem m0.regs.X4.toBitVec (cs.push ⟨id, pt.extract 0 j, v⟩) →
      Kept st.data.dmem m2.dmem →
      (∀ r, calleeSaved r = true → m2.regs.getXReg r = st.data.regs.getXReg r) →
      SameOutside st.data.dmem m2.dmem (fun q ↦
        InRange m0.regs.X4.toBitVec claimsBytes q ∨
          InRange (stackBelow st.data pushClaimStack) pushClaimStack q) →
      Eventually (step1 Host.exe) R ⟨m2, next⟩) :
    Eventually (step1 Host.exe) R st := by
  have hS := pre_stack h
  have c := ctx h
  have hat := Fr.at_ c hfr (outs_not_rc h)
  have n3 : (min j pt.size).toUInt64.toNat = min j pt.size :=
    UInt64.toNat_ofNat_of_lt' (by have : UInt64.size = 2 ^ 64 := rfl; omega)
  have hcl' := pre_cl h
  refine Fr.callSpec hfr hS.2.1 le_pc keep_callee slots_le (outs_not_frame h) (hpcl cs) hpc ?_
    (fun m' hq ↦ ⟨NativeRustcVm.SameOutside.mono hq.2.1 fun q hq' ↦ by
      rw [x0] at hq'
      exact hq'.elim (fun h ↦ .inr (.inr (.inr h))) Or.inl, hq.2.2⟩)
    fun m2 hfr2 hq2 hcs2 ↦ ?_
  · unfold PushClaimPre
    rw [x0, x4]
    have he := loc_inOk h hfr le_pc ho
    refine ⟨hfr.stackOk hS rfl le_pc, hcl, ⟨fun i hi ↦ hfr.kept _ (hcl'.1 i hi), hcl'.2.1⟩,
      c.apart hat le_pc hcl'.2.2.2.2.1, ?_, ?_, he.1, he.2,
      (c.apart_of_stack ho hcl'.2.2.2.2.1).symm⟩
    · unfold SliceOk
      rw [x2, x3, n3, UInt64.toBitVec_ofBitVec]
      exact loc_inOk h hfr le_pc (by omega)
    · rw [x2, x3, n3, UInt64.toBitVec_ofBitVec]
      exact (c.apart_of_stack (o := 3552) (k := 24 * min j pt.size) (by omega)
        hcl'.2.2.2.2.1).symm
  · obtain ⟨h1, h2, h3⟩ := hq2
    have hc : cs.size < claimCap ∧ st.data.regs.X3.toNat ≤ pointCap := ⟨hcs, by
      rw [x3, n3]; unfold pointCap; omega⟩
    simp only [hc, and_self, ↓reduceIte] at h1
    have hsl : slice st.data st.data.regs.X2 st.data.regs.X3 = pt.extract 0 j := by
      rw [x2, x3]; exact claim_slice_prefix hpt hpsz j
    rw [hsl, x1, x0, x4, NativeRustcVm.ewOf_of_ewAt hv] at h1
    refine cont m2 hfr2 h1.1 h1.2 h3.2.2 hcs2 ?_
    rw [← x0]
    exact h2

/-- The state between claim appends: all values are already in their final frame slots. -/
structure Pushing (a : NativeRustcVm.Region) (s0 : TState) (L : LayoutW) (pub : Vector UInt64 4)
    (m0 : MachineData) (sp w pt tv mem : Array EW) (beta mf bf : EW) (s : TState)
    (cs : Array ColumnClaimW) (m : MachineData) : Prop where
  fr : Fr m0 7184 verifyBusBalanceStack slots keep (outs m0) m
  inputs : ClaimInputs m0 L sp w pt tv beta m.dmem
  scalars : ClaimScalars m0 mem mf bf m.dmem
  x19 : m.regs.getXReg .X19 = m0.regs.X3
  x20 : m.regs.getXReg .X20 = m0.regs.X1
  x21 : m.regs.getXReg .X21 = m0.regs.X2
  x22 : (m.regs.getXReg .X22).toNat = pt.size
  x23 : (m.regs.getXReg .X23).toBitVec = loc m0 3552
  x24 : m.regs.getXReg .X24 = m0.regs.X0
  x25 : m.regs.getXReg .X25 = m0.regs.X4
  x26 : (m.regs.getXReg .X26).toNat = min L.logBytecode pt.size
  x27 : (m.regs.getXReg .X27).toNat = min L.logMemory pt.size
  x28 : (m.regs.getXReg .X28).toNat = L.logBytecode
  x29 : (m.regs.getXReg .X29).toBitVec = loc m0 6576
  ts : TStateAt m.dmem m0.regs.X0.toBitVec a s
  cl : ClaimsWAt m.dmem m0.regs.X4.toBitVec cs
  ok : m.regs.X0 = 1

/-- The registers a status block keeps. -/
abbrev pushRegs : List XReg :=
  [.X0, .X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29]

omit [Host] in
/-- A status block has no stores and leaves all arguments of later calls unchanged. -/
theorem Pushing.of_status {sp w pt tv mem : Array EW} {beta mf bf : EW} {s : TState}
    {cs : Array ColumnClaimW} {m m' : MachineData}
    (h : Pushing a s0 L pub m0 sp w pt tv mem beta mf bf s cs m)
    (hf : Fr m0 7184 verifyBusBalanceStack slots keep (outs m0) m') (hd : m'.dmem = m.dmem)
    (hr : RegsEq pushRegs m m') :
    Pushing a s0 L pub m0 sp w pt tv mem beta mf bf s cs m' := by
  refine ⟨hf, hd ▸ h.inputs, hd ▸ h.scalars, (hr .X19 (by simp)).trans h.x19,
    (hr .X20 (by simp)).trans h.x20, (hr .X21 (by simp)).trans h.x21, ?_, ?_,
    (hr .X24 (by simp)).trans h.x24, (hr .X25 (by simp)).trans h.x25, ?_, ?_, ?_, ?_,
    hd ▸ h.ts, hd ▸ h.cl, ?_⟩
  · rw [hr .X22 (by simp)]; exact h.x22
  · rw [hr .X23 (by simp)]; exact h.x23
  · rw [hr .X26 (by simp)]; exact h.x26
  · rw [hr .X27 (by simp)]; exact h.x27
  · rw [hr .X28 (by simp)]; exact h.x28
  · rw [hr .X29 (by simp)]; exact h.x29
  · exact (hr .X0 (by simp)).trans h.ok

/-- The call's preserved registers and its two writable regions advance the claim cursor. -/
theorem Pushing.of_call (h : VerifyBusBalancePre a s0 L pub m0)
    {sp w pt tv mem : Array EW} {beta mf bf : EW} {s : TState} {cs cs' : Array ColumnClaimW}
    {m m' : MachineData} (P : Pushing a s0 L pub m0 sp w pt tv mem beta mf bf s cs m)
    (hf : Fr m0 7184 verifyBusBalanceStack slots keep (outs m0) m')
    (hr : ∀ r, calleeSaved r = true → m'.regs.getXReg r = m.regs.getXReg r)
    (hs : SameOutside m.dmem m'.dmem (fun q ↦ InRange m0.regs.X4.toBitVec claimsBytes q ∨
      InRange (stackBelow m pushClaimStack) pushClaimStack q))
    (hk : Kept m.dmem m'.dmem) (hc : ClaimsWAt m'.dmem m0.regs.X4.toBitVec cs')
    (ho : m'.regs.X0 = 1) : Pushing a s0 L pub m0 sp w pt tv mem beta mf bf s cs' m' := by
  have hkeep {iv : List (Nat × Nat)} (hi : iv.all (fun p ↦ decide (p.2 ≤ 7184)) = true) :
      KeepIv iv m0 m.dmem m'.dmem :=
    keepIv_call (pre_stack h) P.fr.sp le_pc (NativeRustcVm.SameOutside.mono hs fun _ hq ↦ hq.symm)
      hi fun i hj hq ↦ outs_not_frame h _ (.inr (.inr hq)) (loc_in i (inIv_lt hi hj))
  refine ⟨hf, P.inputs.of_keep (hkeep (by decide)), P.scalars.of_keep (hkeep (by decide)),
    (hr .X19 rfl).trans P.x19, (hr .X20 rfl).trans P.x20, (hr .X21 rfl).trans P.x21, ?_, ?_,
    (hr .X24 rfl).trans P.x24, (hr .X25 rfl).trans P.x25, ?_, ?_, ?_, ?_, ?_, hc, ho⟩
  · rw [hr .X22 rfl]; exact P.x22
  · rw [hr .X23 rfl]; exact P.x23
  · rw [hr .X26 rfl]; exact P.x26
  · rw [hr .X27 rfl]; exact P.x27
  · rw [hr .X28 rfl]; exact P.x28
  · rw [hr .X29 rfl]; exact P.x29
  · exact P.ts.frame hk (fun q hq ↦ hq.elim (cl_not_tsw h) fun hq ↦
      have c := callee_apart h P.fr le_pc hq
      ⟨fun h' ↦ c.2.1 (.inl h'), c.1⟩) hs

omit [Host] in
/-- The return value of each proved push is one; both compiled success tests fall through. -/
theorem claims_ok_test [Labels] (m : MachineData) (rs : List (BitVec 64 × Nat))
    (h : m.regs.X0 = 1) :
    ((SBool.cmp .eq .W32 (.reg .X0) (.lit 0)).eval (Env.ofMachine m rs) = false) ∧
    ((SBool.bit .W32 (.reg .X0) 0).not.eval (Env.ofMachine m rs) = false) := by
  have hx : (m.regs.getXReg .X0).toBitVec = 1#64 := congrArg UInt64.toBitVec h
  simp only [SBool.eval, Sym.eval, Env.ofMachine_regs, hx]
  decide

end

end NativeRustcVmArm.Bus.VerifyBusBalance
