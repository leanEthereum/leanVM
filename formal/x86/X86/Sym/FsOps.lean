module

public import X86.ExtLocal
public import X86.Sym.Mem
public import X86.Sym.Bytes

/-!
# Thread-local bytes: `cmpb $0, %fs:l@TPOFF` and `movb $v, %fs:l@TPOFF`

The executor stops at an `%fs:` operand (`baseSym (some .fs) = none`), so a walk leaves such an instruction as a
`stuck` leaf and a proof continues by these lemmas, from Kraken's semantics: the thread-local byte of `l` is at the FS
base plus `l`'s offset from the thread pointer (`fsAddr`). `cmpbFs0_ok`: comparing a zero byte with 0 sets ZF and
changes nothing else; `jcc_fall`: a conditional branch whose condition is false falls through; `movbFs_ok`: the byte
stored, nothing else changed.
-/

namespace X86.Sym

@[expose] public section

/-- The `%fs:l@TPOFF` operand. -/
def fsMem (l : Label) : AddrExpr := ⟨some .fs, none, .tpoff l⟩

/-- `cmpb $0, %fs:l@TPOFF`. -/
def cmpbFsD (l : Label) : Directive := .instr (.regular .W64 .W8 (.cmp (.mem (fsMem l)) (.imm (.int64 0))))

/-- `movb $v, %fs:l@TPOFF`. -/
def movbFsD (l : Label) (v : Int64) : Directive := .instr (.regular .W64 .W8 (.mov (.mem (fsMem l)) (.imm (.int64 v))))

/-- `jcc l`. -/
def jccD (cc : CondCode) (l : Label) : Directive := .instr (.regular .W64 .W64 (.jcc cc l))

/-- The thread-local byte of `l` in `m`. -/
def fsAddr [Labels] (m : MachineData) (l : Label) : BitVec 64 := m.regs.fsBase.toBitVec + (Labels.tpoff l).toBitVec

theorem fsMem_interp [Labels] (l : Label) (s : Reg64s) (p : Std.Rco Int64) :
    (@AddrExpr.interp _ ⟨.W64⟩ (fsMem l) s p).zeroExtend 64 = s.fsBase.toBitVec + (Labels.tpoff l).toBitVec := by
  show BitVec.zeroExtend 64 (BitVec.ofInt 64 (s.fsBase.toBitVec.toInt + 0 + (Labels.tpoff l).toInt)) = _
  rw [ofInt_addr _ _ _ s.fsBase.toBitVec 0 BitVec.ofInt_toInt rfl]
  simp

section
variable [XHostV]

/-- **`cmpb $0` on a zero thread-local byte**: ZF set, nothing else changed. -/
theorem cmpbFs0_ok {k : Nat} {p : Program} {l : Label} (hdp : (cmpbFsD l :: p).IsInfixAt Host.prog k)
    {m : MachineData} (hb : m.dmem.get? (fsAddr m l) = some 0) :
    Eventually stepX (fun st ↦ st.pc = Host.addrOf (k + 1) ∧
      ∃ f : StatusFlags, f.zf = true ∧ st.data = { m with status := f }) ⟨m, Host.addrOf k⟩ := by
  apply X86.eventually_of_interpL (.of_instr hdp rfl) hdp
  show (@Operation.interp _ ⟨.W64⟩ .W8 (.cmp (.mem (fsMem l)) (.imm (.int64 0)))
    ⟨Host.addrOf k, Host.addrOf (k + 1)⟩
    m (fun s' => .done ⟨s', Host.addrOf (k + 1)⟩) (fun a s' => .done ⟨s', a⟩)).All _
  simp only [Operation.interp, RegOrMem.interp, Operand.interp, MachineData.load, fsMem_interp]
  rw [Effects.All_require_read_access]
  have hl : Mem.loadInt m.dmem (fsAddr m l) Width.W8.bytes = some (Int.ofBytes [0]) :=
    loadInt_of_get? _ _ 1 (fun _ => 0) fun i hi => by
      obtain rfl : i = 0 := by omega
      simpa using hb
  simp only [fsAddr] at hl
  rw [hl]
  exact ⟨rfl, _, by simp only [ConstExpr.interp]; decide +kernel, rfl⟩

/-- **A conditional branch not taken.** -/
theorem jcc_fall {k : Nat} {p : Program} {cc : CondCode} {l : Label} (hdp : (jccD cc l :: p).IsInfixAt Host.prog k)
    {m : MachineData} (hc : cc.interp m.status = false) :
    Eventually stepX (fun st ↦ st.pc = Host.addrOf (k + 1) ∧ st.data = m) ⟨m, Host.addrOf k⟩ := by
  apply X86.eventually_of_interpL (.of_instr hdp rfl) hdp
  show (@Operation.interp _ ⟨.W64⟩ .W64 (.jcc cc l) ⟨Host.addrOf k, Host.addrOf (k + 1)⟩
    m (fun s' => .done ⟨s', Host.addrOf (k + 1)⟩) (fun a s' => .done ⟨s', a⟩)).All _
  simp only [Operation.interp, hc, Bool.false_eq_true, ↓reduceIte]
  exact ⟨rfl, rfl⟩

/-- **`movb $v` to a thread-local byte of data memory**: the byte stored, nothing else changed. -/
theorem movbFs_ok {k : Nat} {p : Program} {l : Label} {v : Int64} (hdp : (movbFsD l v :: p).IsInfixAt Host.prog k)
    {m : MachineData} (hb : (m.dmem.get? (fsAddr m l)).isSome) :
    Eventually stepX (fun st ↦ st.pc = Host.addrOf (k + 1) ∧
      st.data = { m with dmem := Mem.storeInt m.dmem (fsAddr m l) 1 (v.toBitVec.truncate 8).toInt })
      ⟨m, Host.addrOf k⟩ := by
  apply X86.eventually_of_interpL (.of_instr hdp rfl) hdp
  show (@Operation.interp _ ⟨.W64⟩ .W8 (.mov (.mem (fsMem l)) (.imm (.int64 v)))
    ⟨Host.addrOf k, Host.addrOf (k + 1)⟩
    m (fun s' => .done ⟨s', Host.addrOf (k + 1)⟩) (fun a s' => .done ⟨s', a⟩)).All _
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hb
  have hl : Mem.loadInt m.dmem (fsAddr m l) Width.W8.bytes = some (Int.ofBytes [y]) :=
    loadInt_of_get? _ _ 1 (fun _ => y) fun i hi => by
      obtain rfl : i = 0 := by omega
      simpa using hy
  simp only [fsAddr] at hl
  simp only [Operation.interp, Operand.interp, MachineData.set, MachineData.store, fsMem_interp]
  rw [Effects.All_require_write_access, hl]
  exact ⟨rfl, rfl⟩

end

end

end X86.Sym
