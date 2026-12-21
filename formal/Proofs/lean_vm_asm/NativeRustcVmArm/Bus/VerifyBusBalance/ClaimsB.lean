module

public import NativeRustcVmArm.Bus.VerifyBusBalance.ClaimsPre

namespace NativeRustcVmArm.Bus.VerifyBusBalance

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.VerifyBusBalance
open NativeVm.Model NativeRustcVmArm.Ring NativeRustcVm.Transcript NativeRustcVm.Bus
open NativeRustcVm.Layout NativeRustcVmArm.Bus.Gkr ClaimsExec

public section
variable [Host] {a : NativeRustcVm.Region} {s0 s : TState} {L : LayoutW} {m0 : MachineData}
variable {w pt tv mem : Array EW} {beta mf bf : EW}

abbrev Preserved := [XReg.X0, .X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28]

/-- A successful push falls through either compiled test of its one-bit result. -/
theorem claim_status (h : VerifyBusBalancePre a s0 L m0) {m : MachineData} {cs : Array ColumnClaimW}
    (P : Pushing a s0 L m0 w pt tv mem beta mf bf s cs m)
    {D : List Directive} {k : Nat} {S : SState} {condition : SBool}
    (hk : D.IsInfixAt Host.prog k)
    (he : exec D localS = some (S, .cond condition NativeRustcVmArm.Vm.VerifyBusBalance.label_23))
    (hmem : S.mem = []) (hsp : S.sp = .ptr 0 0)
    (hr : Preserved.all (fun r ↦ S.reg r == some (.reg r)) = true)
    (hc : condition.eval (Env.ofMachine m [(base m0 7168, 7168)]) = false)
    {R : MachineState → Prop}
    (cont : ∀ m', Pushing a s0 L m0 w pt tv mem beta mf bf s cs m' →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k + D.length)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf k⟩ := by
  have hwf := Bus.wf_frame (pre_stack h) N_ge P.fr.kept
  have hm := Bus.match_frame (pre_stack h) N_ge rfl P.fr.sp
  refine exec_then hk he hwf hm fun st hm' hpc ↦ ?_
  have hf := Bus.Fr.block P.fr (pre_stack h).2.1 N_ge hm' hwf hsp
    (by rw [hmem]; decide) nofun slots_le
  obtain ⟨m', pc⟩ := st
  have e : pc = Host.addrOf (k + D.length) := (Bus.pc_of_cond hpc).2 hc
  rw [e]
  exact cont m' (P.of_status hf (hm'.dmem_eq hwf hmem) (regsEq_block hm' hr))

/-- One of the four appends after the initial reset and claim. -/
theorem claim_push_block (h : VerifyBusBalancePre a s0 L m0)
    (hpcl : ∀ cs, Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.PushClaim.entryLabel)
      (PushClaimPre cs) (PushClaimPost cs))
    {m : MachineData} {cs : Array ColumnClaimW} (P : Pushing a s0 L m0 w pt tv mem beta mf bf s cs m)
    {D : List Directive} {k : Nat} {S : SState} (hk : D.IsInfixAt Host.prog k)
    (he : exec D localS = some (S, .call NativeRustcVmArm.Vm.PushClaim.entryLabel))
    (hmem : S.mem = []) (hsp : S.sp = .ptr 0 0)
    (hr : csL.all (fun r ↦ S.reg r == some (.reg r)) = true)
    {j id o : Nat} {v : EW} (hj : j ≤ 30) (ho : o + 24 ≤ 7168) (hcs : cs.size < claimCap) (hid : id < 2 ^ 64)
    (hv : NativeRustcVm.EWAt m.dmem (loc m0 o) v)
    {n : XReg} {p : Sym}
    (h0 : S.reg .X0 = some (.reg .X24)) (h1 : S.reg .X1 = some (.lit id))
    (h2 : S.reg .X2 = some (.reg .X22)) (h3 : S.reg .X3 = some (.reg n))
    (hn : (m.regs.getXReg n).toNat = min j pt.size)
    (h4 : S.reg .X4 = some p) (hpa : p.eval (Env.ofMachine m [(base m0 7168, 7168)]) = loc m0 o)
    {R : MachineState → Prop}
    (cont : ∀ m', Pushing a s0 L m0 w pt tv mem beta mf bf s (cs.push ⟨id, pt.extract 0 j, v⟩) m' →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k + D.length)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf k⟩ := by
  have hwf := Bus.wf_frame (pre_stack h) N_ge P.fr.kept
  have hm := Bus.match_frame (pre_stack h) N_ge rfl P.fr.sp
  refine exec_then hk he hwf hm fun st hm' hpc ↦ ?_
  have hf := Bus.Fr.block P.fr (pre_stack h).2.1 N_ge hm' hwf hsp
    (by rw [hmem]; decide) nofun slots_le
  have hd : st.data.dmem = m.dmem := hm'.dmem_eq hwf hmem
  have hreg : RegsEq csL m st.data := regsEq_block hm' hr
  have hcallee : ∀ r, calleeSaved r = true → r ∈ csL := by
    intro r hc
    cases r <;> first | contradiction | simp [csL]
  have hsplit : stackBelow st.data pushClaimStack = stackBelow m pushClaimStack := by
    rw [stackBelow_eq hf.sp (le_pc.trans (pre_stack h).2.1),
      stackBelow_eq P.fr.sp (le_pc.trans (pre_stack h).2.1)]
  refine pc_call h hpcl hf hpc (hd ▸ P.cl) hcs (hd ▸ P.inputs.pointAt) P.inputs.pt_size hj ho
    (hd ▸ hv) ((reg_of hm' h0).trans P.x24) ?_ ?_ ?_ ((hm'.regs .X4 _ h4).trans hpa)
    fun m' hfr' hsuccess hcl' hkeep' hregs' hs' ↦ by
      rw [hd, hsplit] at hs'
      exact cont m' (P.of_call h hfr' (fun r hc ↦ (hregs' r hc).trans (hreg r (hcallee r hc)))
        hs' (hd ▸ hkeep') hcl' hsuccess)
  · change (st.data.regs.getXReg .X1).toNat = id
    rw [← UInt64.toNat_toBitVec, hm'.regs .X1 _ h1]
    exact Nat.mod_eq_of_lt hid
  · exact UInt64.toBitVec_inj.mp ((hm'.regs .X2 _ h2).trans P.x22)
  · change st.data.regs.getXReg .X3 = _
    rw [reg_of hm' h3]
    apply UInt64.toNat_inj.mp
    rw [hn, UInt64.toNat_ofNat_of_lt']
    have hp := P.inputs.pt_size
    have : UInt64.size = 2 ^ 64 := rfl
    omega

omit [Host] in
/-- The entry at limb slot `i` of the three-element memory read. -/
theorem claim_mem_entry {d : Mem 64} {xs : Array EW} (h : NativeRustcVm.EWsAt d (loc m0 4976) xs.toList)
    {i : Nat} (hi : i < xs.size) : NativeRustcVm.EWAt d (loc m0 (4976 + 24 * i)) (xs.getD i 0) := by
  have hw := h.getElem (i := i) (by rwa [Array.length_toList])
  rw [NativeRustcVm.addr_add_add] at hw
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
  simpa only [List.getElem_toArray, Array.getElem_toList] using hw

omit [Host] in
private theorem claimsOf_explicit {L : LayoutW} {pt mem : Array EW} {mf bf : EW} (hs : mem.size = 3) :
    claimsOf L pt mem mf bf = #[⟨0, memoryLow L pt, mem.getD 0 0⟩,
      ⟨1, memoryLow L pt, mem.getD 1 0⟩, ⟨2, memoryLow L pt, mem.getD 2 0⟩,
      ⟨3, memoryLow L pt, mf⟩, ⟨4, bytecodeLow L pt, bf⟩] := by
  apply Array.ext
  · simp [claimsOf, hs]
  · intro i hi hi'
    have he : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
      change i < 5 at hi'; omega
    rcases he with rfl | rfl | rfl | rfl | rfl <;>
      simp [claimsOf, hs, Array.getElem_push, Array.getElem_zipWith, memoryLow, bytecodeLow,
        Array.getD_eq_getD_getElem?] <;> decide

/-- The remaining four appends and their successful return checks. -/
theorem claims_rest {k : Nat} (hp : Placed code k) (h : VerifyBusBalancePre a s0 L m0)
    (hpcl : ∀ cs, Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.PushClaim.entryLabel)
      (PushClaimPre cs) (PushClaimPost cs))
    {m : MachineData} (P : Pushing a s0 L m0 w pt tv mem beta mf bf s
      #[⟨0, memoryLow L pt, mem.getD 0 0⟩] m)
    (hrun : (verifyBusBalance L).run s0 =
      ((bytecodeShare w (bytecodeLow L pt)).run s).bind fun y ↦
        some (resultOf L w beta pt tv mem mf bf y.1.1 y.1.2.1 y.1.2.2, y.2))
    {R : MachineState → Prop}
    (cont : ∀ m', AtShare a s0 L m0 w pt tv mem beta mf bf s m' →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k + b36Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b27Offset)⟩ := by
  have hlm := (pre_lay h).log_memory_le
  have hlb := (pre_lay h).log_bytecode_le
  refine claim_status h P (b27_in_code.trans hp.1 (by simp [b27])) run_b27
    rfl rfl rfl (claims_ok_test _ _ P.ok).2 fun u0 Q0 ↦ ?_
  rw [b27_length, b27Length]
  have he0 : NativeRustcVm.EWAt u0.dmem (loc m0 5000) (mem.getD 1 0) := claim_mem_entry Q0.scalars.memAt (i := 1) (by rw [Q0.scalars.mem_size]; decide)
  refine claim_push_block h hpcl Q0 (b28_in_code.trans hp.1 (by simp [b28])) run_b28
    rfl rfl rfl (j := L.logMemory) (id := 1) (o := 5000) (n := .X26)
    (by omega) (by decide) (by simp [claimCap]) (by decide) he0 rfl rfl rfl rfl Q0.x26
    rfl ?_ fun _ P1 ↦ ?_
  · simp only [Sym.eval, BinOp.apply, Sym.low_W64, Sym.ext_W64, Env.ofMachine_regs, Q0.x28]
    rw [NativeRustcVm.addr_add_add]
  rw [b28_length, b28Length]
  refine claim_status h P1 (b29_in_code.trans hp.1 (by simp [b29])) run_b29
    rfl rfl rfl (claims_ok_test _ _ P1.ok).1 fun m1 Q1 ↦ ?_
  rw [b29_length, b29Length]
  have he1 : NativeRustcVm.EWAt m1.dmem (loc m0 5024) (mem.getD 2 0) := claim_mem_entry Q1.scalars.memAt (i := 2) (by rw [Q1.scalars.mem_size]; decide)
  refine claim_push_block h hpcl Q1 (b30_in_code.trans hp.1 (by simp [b30])) run_b30
    rfl rfl rfl (j := L.logMemory) (id := 2) (o := 5024) (n := .X26)
    (by omega) (by decide) (by simp [claimCap]) (by decide) he1 rfl rfl rfl rfl Q1.x26
    rfl ?_ fun _ P2 ↦ ?_
  · simp only [Sym.eval, BinOp.apply, Sym.low_W64, Sym.ext_W64, Env.ofMachine_regs, Q1.x28]
    rw [NativeRustcVm.addr_add_add]
  rw [b30_length, b30Length]
  refine claim_status h P2 (b31_in_code.trans hp.1 (by simp [b31])) run_b31
    rfl rfl rfl (claims_ok_test _ _ P2.ok).1 fun m2 Q2 ↦ ?_
  rw [b31_length, b31Length]
  have he2 : NativeRustcVm.EWAt m2.dmem (loc m0 7000) (mf) := Q2.scalars.mfAt
  refine claim_push_block h hpcl Q2 (b32_in_code.trans hp.1 (by simp [b32])) run_b32
    rfl rfl rfl (j := L.logMemory) (id := 3) (o := 7000) (n := .X26)
    (by omega) (by decide) (by simp [claimCap]) (by decide) he2 rfl rfl rfl rfl Q2.x26
    rfl ?_ fun _ P3 ↦ ?_
  · exact eval_ptr_off (i := 0) (n := 7168) rfl 7000
  rw [b32_length, b32Length]
  refine claim_status h P3 (b33_in_code.trans hp.1 (by simp [b33])) run_b33
    rfl rfl rfl (claims_ok_test _ _ P3.ok).1 fun m3 Q3 ↦ ?_
  rw [b33_length, b33Length]
  have he3 : NativeRustcVm.EWAt m3.dmem (loc m0 7024) (bf) := Q3.scalars.bfAt
  refine claim_push_block h hpcl Q3 (b34_in_code.trans hp.1 (by simp [b34])) run_b34
    rfl rfl rfl (j := L.logBytecode) (id := 4) (o := 7024) (n := .X25)
    (by omega) (by decide) (by simp [claimCap]) (by decide) he3 rfl rfl rfl rfl Q3.x25
    rfl ?_ fun _ P4 ↦ ?_
  · exact eval_ptr_off (i := 0) (n := 7168) rfl 7024
  rw [b34_length, b34Length]
  refine claim_status h P4 (b35_in_code.trans hp.1 (by simp [b35])) run_b35
    rfl rfl rfl (claims_ok_test _ _ P4.ok).1 fun m4 Q4 ↦ ?_
  rw [b35_length, b35Length]
  refine cont m4 ⟨Q4.fr, hrun, Q4.inputs, Q4.scalars, Q4.x19, Q4.x20, Q4.x21, Q4.x22,
    Q4.x23, Q4.x25, Q4.x26, Q4.x27, Q4.ts, ?_⟩
  rw [claimsOf_explicit Q4.scalars.mem_size]
  exact Q4.cl

end

end NativeRustcVmArm.Bus.VerifyBusBalance
