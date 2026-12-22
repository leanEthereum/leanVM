module

public import NativeRustcVmArm.Ring.Weight.Copy
public import NativeRustcVmArm.Ring.Weight.Exit
public import NativeRustcVmArm.Ring.Weight.Prod

/-! Shared head and tail of the coefficient loops: load a coefficient, then add its product. -/

namespace NativeRustcVmArm.Ring.Weight

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Vm.RingWeight
open NativeRustcVmArm.Arrays (after)
open NativeRustcVm (EWAt)

set_option linter.concreteInstances false

@[expose] public section

structure Turn (m0 : MachineData) (r : XReg) (i : Nat) (m : MachineData) : Prop where
  fr : WFr m0 m
  args : Meta m0 m
  idx : (m.regs.getXReg r).toBitVec = BitVec.ofNat 64 (24*i)
  sum : total m = (Acc m0 i).1
  powers : PowAt m0 m.dmem ((Acc m0 i).2.getD · 0)

structure CoefCode (r : XReg) (ds : List Directive) : Prop where
  run : exec ds (coefS r) = some (after ds (coefS r), .fall)
  sp : (after ds (coefS r)).sp = .ptr 0 0
  writes : ∀ w ∈ (after ds (coefS r)).mem, w.r = 0 ∧ 904 ≤ w.off ∧ w.off+w.n ≤ 928
  w0 : ∀ i < 8, findWrite 0 (904+i) (after ds (coefS r)).mem = some (.load 1 0 8,i)
  w1 : ∀ i < 8, findWrite 0 (912+i) (after ds (coefS r)).mem = some (.load 1 8 8,i)
  w2 : ∀ i < 8, findWrite 0 (920+i) (after ds (coefS r)).mem = some (.load 1 16 8,i)
  x20 : (after ds (coefS r)).reg .X20 = some (.reg .X20)
  x23 : (after ds (coefS r)).reg .X23 = some (.reg .X23)
  x24 : (after ds (coefS r)).reg .X24 = some (.reg .X24)
  x26 : (after ds (coefS r)).reg .X26 = some (.reg .X26)

def addCond (r : XReg) : SBool :=
  .not (.cmp .eq .W64 (.bin .add .W64 (.reg r) (.lit 24)) (.lit 1536))

structure AddCode (r a b c : XReg) (ds : List Directive) (loop : Label) : Prop where
  run : exec ds regsS = some (after ds regsS, .cond (addCond r) loop)
  mem : (after ds regsS).mem = []
  sp : (after ds regsS).sp = .sp
  idx : (after ds regsS).reg r = some (.bin .add .W64 (.reg r) (.lit 24))
  x20 : (after ds regsS).reg .X20 = some (.reg .X20)
  x24 : (after ds regsS).reg .X24 = some (.bin .eor .W64 (.reg a) (.reg .X24))
  x26 : (after ds regsS).reg .X26 = some (.bin .eor .W64 (.reg b) (.reg .X26))
  x23 : (after ds regsS).reg .X23 = some (.bin .eor .W64 (.reg c) (.reg .X23))

end

public section

variable [Host] {k : Nat} {m0 : MachineData}

/-- The coefficient is copied to the mutable product slot. The powers and loop metadata stay put. -/
theorem loadCoef (h : RingWeightPre m0) {r : XReg} {ds : List Directive} {a : Nat}
    (hk : ds.IsInfixAt Host.prog a) (code : CoefCode r ds) {i : Nat} {m : MachineData}
    (hi : i < 64) (hI : Turn m0 r i m) {R : MachineState → Prop}
    (cont : ∀ st, Match (Env.ofMachine m [(fb m0,1088),(atA m0.regs.X5 i,24)]) (after ds (coefS r)) st →
      WFr m0 st → Meta m0 st → total st = (Acc m0 i).1 →
      PowAt m0 st.dmem ((Acc m0 i).2.getD · 0) → EWAt st.dmem (atF m0 904) ((cL m0).getD i 0) →
      Eventually (step1 Host.exe) R ⟨st, Host.addrOf (a+ds.length)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf a⟩ := by
  have hn := n36 h
  let rs := [(fb m0,1088),(atA m0.regs.X5 i,24)]
  have hc := h.2.2.2.2.1
  have hco : 24*i+24 ≤ 24*NativeRustcVm.Ring.coeffCount := by change 24*i+24 ≤ 24*64; omega
  have hwf : (Env.ofMachine m rs).WF := win_wf2
    ⟨fun j hj ↦ hI.fr.kept _ (frame_mapped h.1 (by native_decide) j hj),fbw h⟩
    (arg_win hI.fr hc.1 hco (by native_decide))
    (by
      have hap := win_apart h hc.2 hc.1.2 hco (by native_decide) (o' := 0) (len' := 1088) (by native_decide)
      rw [NativeRustcVm.addr_add_zero] at hap
      exact hap.symm)
  have hm : Match (Env.ofMachine m rs) (coefS r) m :=
    match_ofMachine ⟨rfl,fun _ ↦ frame_aligned h.1 (by native_decide) (by native_decide),rfl,nofun,trivial⟩
      (by change m.regs.SP.toBitVec = fb m0 + 0#64; rw [BitVec.add_zero]; exact hI.fr.sp)
      trivial trivial trivial ⟨by
        simp only [Sym.eval,eval_add,Env.ofMachine_regs]
        change m.regs.X20.toBitVec + (m.regs.getXReg r).toBitVec = atA m0.regs.X5 i + 0#64
        rw [hI.args.x20,hI.idx,BitVec.add_zero],trivial⟩
  refine exec_then hk code.run hwf hm fun st hm' hpc ↦ ?_
  have hf := hI.fr.ofBlockW hm hm' hwf rfl code.sp (fun _ h ↦ False.elim (List.not_mem_nil h))
    rfl (by native_decide) (hN h) slots_le (by
      intro w hw
      obtain ⟨hr, hlo, hhi⟩ := code.writes w hw
      refine .inl ⟨hr, by omega, fun p hp ↦ ?_⟩
      have := (by decide : ∀ p ∈ slots, p.1 + 8 ≤ 904 ∨ 928 ≤ p.1) p hp
      omega)
  have hs : FrameSame m0 m.dmem st.data.dmem 904 928 := by
    intro j hj hd
    refine hm'.get?_mem0 hwf ?_
    rintro ⟨w, hw, b, sz, hb, h1, h2⟩
    obtain ⟨hr,hlo,hhi⟩ := code.writes w hw
    rw [hr] at hb
    change some (fb m0,1088) = some (b,sz) at hb
    cases hb
    rw [frame_toNat h (by omega),fbN h] at h1 h2
    omega
  have hcoef := ew_copy hm' (r := 0) (o := 904) (s := 1) (p := 0) rfl rfl (by native_decide)
    code.w0 code.w1 code.w2 (x := (cL m0).getD i 0)
    (by simpa only [NativeRustcVm.addr_add_zero] using elem_c h hI.fr hi)
  have e20 : st.data.regs.X20 = m.regs.X20 := reg_of hm' code.x20 rfl
  have e23 : st.data.regs.X23 = m.regs.X23 := reg_of hm' code.x23 rfl
  have e24 : st.data.regs.X24 = m.regs.X24 := reg_of hm' code.x24 rfl
  have e26 : st.data.regs.X26 = m.regs.X26 := reg_of hm' code.x26 rfl
  have ht : total st.data = (Acc m0 i).1 := by unfold total; rw [e23,e24,e26]; exact hI.sum
  exact at_pc hpc (cont _ hm' hf (hI.args.frame e20 hs (by native_decide)) ht
    (fun j hj ↦ hs.ew (hI.powers j hj) (by omega) (.inl (by omega))) hcoef)

/-- Add one product and branch to the next coefficient or to an epilogue trampoline. -/
theorem addTurn {r a b c : XReg} {ds : List Directive} {head : Nat} {l : Label}
    (hk : ds.IsInfixAt Host.prog head) (code : AddCode r a b c ds l) {i : Nat} {m : MachineData}
    (hi : i < 64) (hf : WFr m0 m) (hm : Meta m0 m)
    (hidx : (m.regs.getXReg r).toBitVec = BitVec.ofNat 64 (24*i))
    (hs : total m = (Acc m0 i).1)
    (hpow : PowAt m0 m.dmem ((Acc m0 (i+1)).2.getD · 0))
    (hprod : (⟨m.regs.getXReg a,m.regs.getXReg b,m.regs.getXReg c⟩ : EW) =
      prodOf (Acc m0 i).2 (qL m0) ((cL m0).getD i 0))
    {R : MachineState → Prop}
    (next : ∀ m', Turn m0 r (i+1) m' → i+1 < 64 → Eventually (step1 Host.exe) R ⟨m', Labels.label l⟩)
    (done : ∀ m', WFr m0 m' → total m' = ringWeight (rL m0) (qL m0) (cL m0) →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (head+ds.length)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf head⟩ := by
  refine exec_then hk code.run (Env.wf_nil m) (match_regs m) fun st hm' hpc ↦ ?_
  have hf' := regs_fr hf hm' code.mem code.sp
  have hd : st.data.dmem = m.dmem := hm'.dmem_eq (Env.wf_nil m) code.mem
  have h20 : st.data.regs.X20 = m0.regs.X5 := (reg_of hm' code.x20 (w := m.regs.X20) rfl).trans hm.x20
  have hx24 : st.data.regs.X24 = m.regs.getXReg a ^^^ m.regs.X24 := by
    apply reg_of hm' code.x24; simp only [Sym.eval,Env.ofMachine_regs,eval_xor]; rfl
  have hx26 : st.data.regs.X26 = m.regs.getXReg b ^^^ m.regs.X26 := by
    apply reg_of hm' code.x26; simp only [Sym.eval,Env.ofMachine_regs,eval_xor]; rfl
  have hx23 : st.data.regs.X23 = m.regs.getXReg c ^^^ m.regs.X23 := by
    apply reg_of hm' code.x23; simp only [Sym.eval,Env.ofMachine_regs,eval_xor]; rfl
  have ht : total st.data = (Acc m0 (i+1)).1 := by
    rw [acc_succ hi]
    change total st.data = (Acc m0 i).1 + _
    rw [← hs, ← hprod]
    change (⟨st.data.regs.X24,st.data.regs.X26,st.data.regs.X23⟩ : EW) =
      ⟨m.regs.X24 ^^^ m.regs.getXReg a,m.regs.X26 ^^^ m.regs.getXReg b,m.regs.X23 ^^^ m.regs.getXReg c⟩
    rw [hx24,hx26,hx23,UInt64.xor_comm (m.regs.getXReg a),UInt64.xor_comm (m.regs.getXReg b),
      UInt64.xor_comm (m.regs.getXReg c)]
  have hadd : BitVec.ofNat 64 (24*i) + 24#64 = BitVec.ofNat 64 (24*(i+1)) := by
    rw [show 24#64 = BitVec.ofNat 64 24 from rfl,addNat]
    rfl
  have hc : (addCond r).eval (Env.ofMachine m []) = decide (i+1 ≠ 64) := by
    simp only [addCond,SBool.eval,CmpOp.apply,low_W64,Sym.eval,Env.ofMachine_regs,eval_add,hidx,hadd]
    change Bool.not (BitVec.ofNat 64 (24*(i+1)) == BitVec.ofNat 64 1536) = _
    rw [beq_nat (by omega) (by native_decide)]
    by_cases he : i+1 = 64 <;> simp [he,show 24*(i+1)=1536 ↔ i+1=64 by omega]
  simp only [PcOk,hc,decide_eq_true_eq] at hpc
  by_cases he : i+1 = 64
  · rw [ite_eq_right (not_not_intro he)] at hpc
    exact at_pc hpc (done _ hf' (by rw [ht,he,acc_done]))
  · rw [ite_eq_left he] at hpc
    exact at_pc hpc (next _ ⟨hf',⟨h20,hd.symm ▸ hm.bytes,hd.symm ▸ hm.count⟩,
      by rw [hm'.regs r _ code.idx]; simp only [Sym.eval,eval_add,Env.ofMachine_regs,hidx]; exact hadd,
      ht, hd.symm ▸ hpow⟩ (by omega))

omit [Host] in
theorem turnStart {m : MachineData} {r : XReg} (hC : Copied m0 m) (hr : (m.regs.getXReg r).toBitVec = 0) :
    Turn m0 r 0 m :=
  ⟨hC.fr,hC.args,hr,hC.total0,hC.powers⟩

end

end NativeRustcVmArm.Ring.Weight
