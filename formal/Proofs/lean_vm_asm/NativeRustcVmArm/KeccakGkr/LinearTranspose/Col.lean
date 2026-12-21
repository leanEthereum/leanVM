module

public import NativeRustcVmArm.KeccakGkr.LinearTranspose.ColMem

/-! The five column loops share a store and a memory invariant. The first uses a
countdown; the others count a byte offset up from -1536. -/
namespace NativeRustcVmArm.KeccakGkr.LinearTranspose

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Sumcheck
open NativeRustcVmArm.Vm.LinearTranspose

@[expose] public section

inductive Pass where | zero | one | two | three | four

def Pass.col : Pass → Nat | .zero => 0 | .one => 1 | .two => 2 | .three => 3 | .four => 4
def Pass.block : Pass → List Directive | .zero => b6 | .one => b8 | .two => b10 | .three => b12 | .four => b14
def Pass.head : Pass → Nat | .zero => b6Offset | .one => b8Offset | .two => b10Offset | .three => b12Offset | .four => b14Offset
def Pass.exit : Pass → Nat | .zero => b7Offset | .one => b9Offset | .two => b11Offset | .three => b13Offset | .four => b15Offset
def Pass.label : Pass → Label
  | .zero => ".LLinearTranspose_5" | .one => ".LLinearTranspose_7" | .two => ".LLinearTranspose_9"
  | .three => ".LLinearTranspose_11" | .four => ".LLinearTranspose_13"
def Pass.start : Pass → SState
  | .zero => col0S | .one => col1S | .two => colS 2 | .three => colS 3 | .four => colS 4

def Pass.x8 (p : Pass) (m0 : MachineData) (z : Nat) : BitVec 64 := match p with
  | .zero => cA m0 + BitVec.ofNat 64 (24 * z + 16)
  | .one => gA m0 + 16896#64
  | _ => cA m0 + BitVec.ofNat 64 (1536 * p.col)
def Pass.x9 (p : Pass) (m0 : MachineData) (z : Nat) : BitVec 64 := match p with
  | .zero => 64#64 - BitVec.ofNat 64 z
  | .one => BitVec.ofNat 64 (24 * z) - 1536#64
  | _ => gA m0 + BitVec.ofNat 64 (15360 + 1536 * p.col)
def Pass.x10 (p : Pass) (m0 : MachineData) (z : Nat) (s : MachineData) : Prop := match p with
  | .zero => s.regs.X10.toBitVec = gA m0 + BitVec.ofNat 64 (24 * z)
  | .one => True
  | _ => s.regs.X10.toBitVec = BitVec.ofNat 64 (24 * z) - 1536#64

structure Col (m0 : MachineData) (ws : Array EW) (p : Pass) (z : Nat) (s : MachineData) : Prop where
  ctx : Ctx m0 s
  mem : ColMem m0 ws (64 * p.col + z) s
  lt : z < 64
  x8 : s.regs.X8.toBitVec = p.x8 m0 z
  x9 : s.regs.X9.toBitVec = p.x9 m0 z
  x10 : p.x10 m0 z s

structure ColDone (m0 : MachineData) (ws : Array EW) (p : Pass) (s : MachineData) : Prop where
  ctx : Ctx m0 s
  mem : ColMem m0 ws (64 * p.col + 64) s

def Pass.last : Pass → SBool
  | .zero => .cmp .eq .W64 (.reg .X9) (.lit 1)
  | .one => .cmp .eq .W64 (.bin .add .W64 (.reg .X9) (.lit 24)) (.lit 0)
  | _ => .cmp .eq .W64 (.bin .add .W64 (.reg .X10) (.lit 24)) (.lit 0)
def Pass.next8 : Pass → Sym | .zero => .ptr 1 40 | _ => .reg .X8
def Pass.next9 : Pass → Sym
  | .zero => .bin .sub .W64 (.reg .X9) (.lit 1)
  | .one => .bin .add .W64 (.reg .X9) (.lit 24)
  | _ => .reg .X9
def Pass.track10 (p : Pass) (T : SState) : Prop := match p with
  | .zero => T.reg .X10 = some (.ptr 0 24)
  | .one => True
  | _ => T.reg .X10 = some (.bin .add .W64 (.reg .X10) (.lit 24))

structure ColCert (p : Pass) (T : SState) : Prop where
  step : exec p.block p.start = some (T, .cond (.not p.last) p.label)
  mem : T.mem = colWrites
  saved : keepsRegs p.start T [.X28, .X29] = true
  ctx : [XReg.X19, .X20, .X21, .X22].all
    (fun r ↦ (p.start.reg r).isSome && T.reg r == p.start.reg r) = true
  x8 : T.reg .X8 = some p.next8
  x9 : T.reg .X9 = some p.next9
  x10 : p.track10 T

end

public section

variable [Host] {m0 : MachineData} {ws : Array EW} {k : Nat}

omit [Host] in
private theorem col_exec (p : Pass) : ∃ T, ColCert p T := by
  cases p
  · exact ⟨_, e6, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl⟩
  · exact ⟨_, e8, rfl, by decide +kernel, by decide +kernel, rfl, rfl, trivial⟩
  · exact ⟨_, e10, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl⟩
  · exact ⟨_, e12, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl⟩
  · exact ⟨_, e14, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl⟩

private theorem col_at (hp : Placed code k) (p : Pass) : p.block.IsInfixAt Host.prog (k + p.head) := by
  cases p
  · exact b6_in_code.trans hp.1 (by simp [b6])
  · exact b8_in_code.trans hp.1 (by simp [b8])
  · exact b10_in_code.trans hp.1 (by simp [b10])
  · exact b12_in_code.trans hp.1 (by simp [b12])
  · exact b14_in_code.trans hp.1 (by simp [b14])

private theorem col_label (hp : Placed code k) (p : Pass) : Kraken.Labels.label! p.label = Host.addrOf (k + p.head) := by
  cases p
  · exact hp.label label_5_at
  · exact hp.label label_7_at
  · exact hp.label label_9_at
  · exact hp.label label_11_at
  · exact hp.label label_13_at

private theorem col_match {p : Pass} {z : Nat} {s : MachineData} (h : Col m0 ws p z s) :
    Match (colEnv m0 s p.col z) p.start s := by
  have h8 := h.x8; have h9 := h.x9; have h10 := h.x10
  have h19 := congrArg UInt64.toBitVec h.ctx.x19
  have h21 := congrArg UInt64.toBitVec h.ctx.x21
  change s.regs.X19.toBitVec = cA m0 at h19
  change s.regs.X21.toBitVec = gA m0 at h21
  cases p
  · refine match_ofMachine ⟨rfl, nofun, rfl, nofun, trivial⟩ rfl ⟨?_, ?_, trivial⟩ trivial trivial trivial
    · change s.regs.X10.toBitVec = (colEnv m0 s Pass.zero.col z).base 0 + 0#64
      simp only [colEnv_base0, Pass.col, Nat.mul_zero, Nat.zero_add, BitVec.add_zero]
      exact h10
    · change s.regs.X8.toBitVec = (colEnv m0 s Pass.zero.col z).base 1 + 16#64
      simp only [colEnv_base1, Pass.col, Nat.mul_zero, Nat.zero_add]
      rw [h8, Pass.x8, show 16#64 = BitVec.ofNat 64 16 from rfl, NativeRustcVm.addr_add_add]
  · refine match_ofMachine ⟨rfl, nofun, rfl, nofun, trivial⟩ rfl trivial trivial trivial ⟨?_, ?_, ?_, trivial⟩
    all_goals
      simp only [addRegs, Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
    · change s.regs.X21.toBitVec + s.regs.X9.toBitVec =
        gA m0 + BitVec.ofNat 64 (24 * (64 * 1 + z)) + BitVec.ofInt 64 (-3072)
      rw [h21, h9, Pass.x9]; bv_omega
    · change s.regs.X8.toBitVec + s.regs.X9.toBitVec =
        gA m0 + BitVec.ofNat 64 (24 * (64 * 1 + z)) + 13824#64
      rw [h8, h9, Pass.x8, Pass.x9]; bv_omega
    · change s.regs.X19.toBitVec + s.regs.X9.toBitVec =
        cA m0 + BitVec.ofNat 64 (24 * (64 * 1 + z)) + BitVec.ofInt 64 (-3072)
      rw [h19, h9, Pass.x9]; bv_omega
  all_goals
    refine match_ofMachine ⟨rfl, nofun, rfl, nofun, trivial⟩ rfl trivial trivial trivial ⟨?_, ?_, ?_, trivial⟩
    all_goals
      simp only [Pass.x8, Pass.x9, Pass.x10, Pass.col] at h8 h9 h10
      simp only [addRegs, Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
      change _ = (colEnv m0 s _ z).base _ + _
      simp only [colEnv_base0, colEnv_base1, Pass.col]
    · change s.regs.X21.toBitVec + s.regs.X10.toBitVec = _
      rw [h21, h10]; bv_omega
    · change s.regs.X9.toBitVec + s.regs.X10.toBitVec = _
      rw [h9, h10]; bv_omega
    · change s.regs.X8.toBitVec + s.regs.X10.toBitVec = _
      rw [h8, h10]; bv_omega

private theorem col_stop {p : Pass} {z : Nat} {s : MachineData} (h : Col m0 ws p z s) :
    p.last.eval (colEnv m0 s p.col z) = (z == 63) := by
  have hz := h.lt
  have h9 := h.x9; have h10 := h.x10
  cases p <;> simp only [Pass.last, SBool.eval, CmpOp.apply, low_W64, Sym.eval, colEnv, Env.ofMachine_regs,
    BinOp.apply, ext_W64] <;> change (_ == _) = (z == 63)
  · change (s.regs.X9.toBitVec == 1#64) = _
    rw [h9, Pass.x9]
    by_cases hz' : z = 63
    · subst z; rfl
    · rw [beq_eq_false_iff_ne.mpr hz', beq_eq_false_iff_ne]; bv_omega
  · change (s.regs.X9.toBitVec + 24#64 == 0#64) = _
    rw [h9, Pass.x9]
    by_cases hz' : z = 63
    · subst z; rfl
    · rw [beq_eq_false_iff_ne.mpr hz', beq_eq_false_iff_ne]; bv_omega
  all_goals
    change (s.regs.X10.toBitVec + 24#64 == 0#64) = _
    rw [h10]
    by_cases hz' : z = 63
    · subst z; rfl
    · rw [beq_eq_false_iff_ne.mpr hz', beq_eq_false_iff_ne]; bv_omega

omit [Host] in
private theorem offset_next (z : Nat) :
    (BitVec.ofNat 64 (24 * z) - 1536#64) + 24#64 = BitVec.ofNat 64 (24 * (z + 1)) - 1536#64 := by
  have e : BitVec.ofNat 64 (24 * (z + 1)) = BitVec.ofNat 64 (24 * z) + 24#64 := by
    rw [show 24#64 = BitVec.ofNat 64 24 from rfl, BitVec.ofNat_add_ofNat, Nat.mul_add, Nat.mul_one]
  rw [e]
  bv_omega

private theorem col_regs {p : Pass} {z : Nat} {s s' : MachineData} {T : SState} (h : Col m0 ws p z s)
    (hm : Match (colEnv m0 s p.col z) T s') (ht : ColCert p T) :
    s'.regs.X8.toBitVec = p.x8 m0 (z + 1) ∧ s'.regs.X9.toBitVec = p.x9 m0 (z + 1) ∧ p.x10 m0 (z + 1) s' := by
  have h8 := h.x8; have h9 := h.x9; have h10 := h.x10
  have r8 := hm.regs .X8 _ ht.x8
  have r9 := hm.regs .X9 _ ht.x9
  have h10' := ht.x10
  cases p
  all_goals try have r10 := hm.regs .X10 _ h10'
  all_goals
    simp only [Pass.next8, Pass.next9] at r8 r9
    sym_simp at r8 r9
    try sym_simp at r10
    simp only [colEnv_regs, colEnv_base1, Pass.col, Nat.mul_zero, Nat.zero_add] at r8 r9
    try simp only [colEnv_regs, colEnv_base0, Pass.col, Nat.mul_zero, Nat.zero_add] at r10
    change s'.regs.X8.toBitVec = _ at r8
    change s'.regs.X9.toBitVec = _ at r9
    try change s'.regs.X10.toBitVec = _ at r10
  · refine ⟨?_, ?_, ?_⟩
    · rw [r8, Pass.x8]; bv_omega
    · change (s.regs.getXReg .X9).toBitVec = _ at h9
      rw [r9, h9, Pass.x9, Pass.x9]
      rw [BitVec.sub_sub, BitVec.ofNat_add_ofNat]
    · change s'.regs.X10.toBitVec = _; rw [r10]; bv_omega
  · refine ⟨r8.trans h8, ?_, trivial⟩
    change (s.regs.getXReg .X9).toBitVec = _ at h9
    rw [r9, h9, Pass.x9, Pass.x9]; exact offset_next z
  all_goals
    refine ⟨r8.trans h8, r9.trans h9, ?_⟩
    change s'.regs.X10.toBitVec = BitVec.ofNat 64 (24 * (z + 1)) - 1536#64
    change (s.regs.getXReg .X10).toBitVec = BitVec.ofNat 64 (24 * z) - 1536#64 at h10
    rw [r10, h10]; exact offset_next z

theorem col_step (hp : Placed code k) (hpre : LinearTransposePre ws m0) {p : Pass} {z : Nat} {s : MachineState}
    (hc : s.pc = Host.addrOf (k + p.head)) (h : Col m0 ws p z s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ (s'.pc = Host.addrOf (k + p.head) ∧ Col m0 ws p (z + 1) s'.data) ∨
      (s'.pc = Host.addrOf (k + p.exit) ∧ ColDone m0 ws p s'.data)) s := by
  have hx : p.col < 5 := by cases p <;> decide
  have hz := h.lt
  have hm := col_match h
  have hwf := col_wf hpre h.ctx.body hx hz
  obtain ⟨T, ht⟩ := col_exec p
  refine exec_at (col_at hp p) ht.step hwf hc hm fun s' hm' hc' ↦ ?_
  obtain ⟨hb, hmem⟩ := col_mem hpre h.ctx.body hx hz h.mem hm hm' hwf ht.mem ht.saved
  have hctx := ctx_keep h.ctx hb (KeccakGkr.Match.regs_keep hm hm' _ ht.ctx)
  simp only [PcOk, SBool.eval, col_stop h] at hc'
  by_cases hlast : z = 63
  · subst z
    simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ite_false] at hc'
    have he : p.head + p.block.length = p.exit := by cases p <;> decide
    rw [Nat.add_assoc, he] at hc'
    exact .done _ (.inr ⟨hc', hctx, hmem⟩)
  · simp only [beq_eq_false_iff_ne.mpr hlast, Bool.not_false, ite_true] at hc'
    obtain ⟨h8, h9, h10⟩ := col_regs h hm' ht
    exact .done _ (.inl ⟨hc'.trans (col_label hp p), hctx, hmem, by omega, h8, h9, h10⟩)

theorem col_loop (hp : Placed code k) (hpre : LinearTransposePre ws m0) {p : Pass} {z : Nat} {s : MachineState}
    (hc : s.pc = Host.addrOf (k + p.head)) (h : Col m0 ws p z s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + p.exit) ∧ ColDone m0 ws p s'.data) s :=
  Sym.loop (fun n s ↦ ∃ z, n = 64 - z ∧ s.pc = Host.addrOf (k + p.head) ∧ Col m0 ws p z s.data)
    (fun _ s ⟨z, hn, hc, h⟩ ↦ (col_step hp hpre hc h).mono fun s' h' ↦ by
      rcases h' with ⟨hc', h'⟩ | he
      · exact .inr ⟨64 - (z + 1), by have := h.lt; omega, z + 1, rfl, hc', h'⟩
      · exact .inl he)
    ⟨z, rfl, hc, h⟩

end

end NativeRustcVmArm.KeccakGkr.LinearTranspose
