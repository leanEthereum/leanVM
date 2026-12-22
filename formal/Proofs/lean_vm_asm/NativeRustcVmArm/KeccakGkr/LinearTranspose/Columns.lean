module

public import NativeRustcVmArm.KeccakGkr.LinearTranspose.Col
public import NativeRustcVmArm.KeccakGkr.LinearTranspose.Lanes

/-! The column setup blocks and the five completed passes. -/
namespace NativeRustcVmArm.KeccakGkr.LinearTranspose

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Sumcheck
open NativeRustcVmArm.Arrays
open NativeRustcVmArm.Vm.LinearTranspose

@[expose] public section

def Pass.setup : Pass → List Directive | .zero => b5 | .one => b7 | .two => b9 | .three => b11 | .four => b13
def Pass.setupOffset : Pass → Nat
  | .zero => b5Offset | .one => b7Offset | .two => b9Offset | .three => b11Offset | .four => b13Offset

def Pass.initial8 (p : Pass) : Sym := match p with
  | .zero => .bin .add .W64 (.reg .X19) (.lit 16)
  | .one => .bin .add .W64 (.reg .X21) (.lit 16896)
  | _ => .bin .add .W64 (.reg .X19) (.lit (1536 * p.col))
def Pass.initial9 (p : Pass) : Sym := match p with
  | .zero => .lit 64
  | .one => .lit (2 ^ 64 - 1536)
  | _ => .bin .add .W64 (.reg .X21) (.lit (15360 + 1536 * p.col))
def Pass.initial10 (p : Pass) (T : SState) : Prop := match p with
  | .zero => T.reg .X10 = some (.reg .X21)
  | .one => True
  | _ => T.reg .X10 = some (.lit (2 ^ 64 - 1536))

structure SetupCert (p : Pass) (T : SState) : Prop where
  step : exec p.setup regsS = some (T, .fall)
  saved : keepsAll regsS T [.X28, .X29] = true
  mem : T.mem = []
  ctx : [XReg.X19, .X20, .X21, .X22].all
    (fun r ↦ (regsS.reg r).isSome && T.reg r == regsS.reg r) = true
  x8 : T.reg .X8 = some p.initial8
  x9 : T.reg .X9 = some p.initial9
  x10 : p.initial10 T

end

public section

variable [Host] {m0 : MachineData} {ws : Array EW} {k : Nat}

omit [Host] in
private theorem setup_exec (p : Pass) : ∃ T, SetupCert p T := by
  cases p
  · exact ⟨_, e5, by native_decide, rfl, by native_decide, rfl, rfl, rfl⟩
  · exact ⟨_, e7, by native_decide, rfl, by native_decide, rfl, rfl, trivial⟩
  · exact ⟨_, e9, by native_decide, rfl, by native_decide, rfl, rfl, rfl⟩
  · exact ⟨_, e11, by native_decide, rfl, by native_decide, rfl, rfl, rfl⟩
  · exact ⟨_, e13, by native_decide, rfl, by native_decide, rfl, rfl, rfl⟩

private theorem setup_at (hp : Placed code k) (p : Pass) : p.setup.IsInfixAt Host.prog (k + p.setupOffset) := by
  cases p
  · exact b5_in_code.trans hp.1 (by simp [b5])
  · exact b7_in_code.trans hp.1 (by simp [b7])
  · exact b9_in_code.trans hp.1 (by simp [b9])
  · exact b11_in_code.trans hp.1 (by simp [b11])
  · exact b13_in_code.trans hp.1 (by simp [b13])

private theorem setup_regs (p : Pass) {s s' : MachineData} {T : SState} (h : Ctx m0 s)
    (hm : Match (Env.ofMachine s []) T s') (ht : SetupCert p T) :
    s'.regs.X8.toBitVec = p.x8 m0 0 ∧ s'.regs.X9.toBitVec = p.x9 m0 0 ∧ p.x10 m0 0 s' := by
  have h19 := congrArg UInt64.toBitVec h.x19
  have h21 := congrArg UInt64.toBitVec h.x21
  change (s.regs.getXReg .X19).toBitVec = cA m0 at h19
  change (s.regs.getXReg .X21).toBitVec = gA m0 at h21
  have r8 := hm.regs .X8 _ ht.x8
  have r9 := hm.regs .X9 _ ht.x9
  have h10 := ht.x10
  cases p
  all_goals try have r10 := hm.regs .X10 _ h10
  all_goals
    simp only [Pass.initial8, Pass.initial9, Pass.col] at r8 r9
    sym_simp at r8 r9
    try sym_simp at r10
    simp only [Env.ofMachine_regs] at r8 r9
    try simp only [Env.ofMachine_regs] at r10
    change s'.regs.X8.toBitVec = _ at r8
    change s'.regs.X9.toBitVec = _ at r9
    try change s'.regs.X10.toBitVec = _ at r10
  · exact ⟨r8.trans (congrArg (· + 16#64) h19), r9, r10.trans (h21.trans (BitVec.add_zero _).symm)⟩
  · exact ⟨r8.trans (congrArg (· + 16896#64) h21), r9, trivial⟩
  all_goals exact ⟨r8.trans (congrArg (· + _) h19), r9.trans (congrArg (· + _) h21), r10⟩

private theorem enter_col (hp : Placed code k) (hpre : LinearTransposePre ws m0) (p : Pass)
    {s : MachineState} (hc : s.pc = Host.addrOf (k + p.setupOffset)) (hctx : Ctx m0 s.data)
    (hmem : ColMem m0 ws (64 * p.col) s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + p.exit) ∧ ColDone m0 ws p s'.data) s := by
  obtain ⟨T, ht⟩ := setup_exec p
  refine exec_at (setup_at hp p) ht.step (Env.wf_nil _) hc (match_nil _) fun s' hm hc' ↦ ?_
  have hb' := hctx.body.of_block (match_nil _) hm (Env.wf_nil _) rfl free_ok ht.saved
  have hctx' := ctx_keep hctx hb' (KeccakGkr.Match.regs_keep (match_nil _) hm _ ht.ctx)
  have he : p.setupOffset + p.setup.length = p.head := by cases p <;> native_decide
  simp only [PcOk, Nat.add_assoc, he] at hc'
  have hd := hm.dmem_eq (Env.wf_nil _) ht.mem
  obtain ⟨h8, h9, h10⟩ := setup_regs p hctx hm ht
  exact col_loop hp hpre (p := p) (z := 0) hc'
    ⟨hctx', ⟨by rw [hd]; exact hmem.g, by rw [hd, Nat.add_zero]; exact hmem.c⟩, by native_decide, h8, h9, h10⟩

theorem columns (hp : Placed code k) (hpre : LinearTransposePre ws m0) {s : MachineState}
    (hc : s.pc = Host.addrOf (k + b5Offset)) (h : GDone m0 ws s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + b15Offset) ∧ ColDone m0 ws .four s'.data) s :=
  (enter_col hp hpre .zero hc h.ctx ⟨h.g, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩).bind fun _ ⟨hc, h⟩ ↦
    (enter_col hp hpre .one hc h.ctx h.mem).bind fun _ ⟨hc, h⟩ ↦
      (enter_col hp hpre .two hc h.ctx h.mem).bind fun _ ⟨hc, h⟩ ↦
        (enter_col hp hpre .three hc h.ctx h.mem).bind fun _ ⟨hc, h⟩ ↦ enter_col hp hpre .four hc h.ctx h.mem

end

end NativeRustcVmArm.KeccakGkr.LinearTranspose
