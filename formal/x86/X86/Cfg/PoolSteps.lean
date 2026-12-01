module

public import X86.Basic
public import X86.Sym.Mem
public import X86.Sym.Bytes
public import X86.Sym.FsOps

/-!
# The pool's shared accesses, one Kraken step each

`dispatch` and `worker_main` touch the pool's static (`POOL+k(%rip)`) with instructions the symbolic executor does not
step (`lock cmpxchg`, `xchg`, `lock inc`, `lock dec`, `lock xadd`, `pause`) or that the concurrent refinement steps
one at a time (plain loads and stores). Each lemma here gives Kraken's step (`step1`, the multithreaded machine's
instruction step) at such an instruction from its semantics: the outcome, given the bytes it reads or writes mapped,
in the pattern of `X86/Sym/FsOps.lean`. Flags are given only by ZF (`zf`), which the branches after them read.

* `step1_at`: one instruction of the program, by its semantics.
* `AddrIs a A`: the memory operand `a` addresses `A` (a RIP-relative label plus a constant: `addrIs_rip`,
  `addrIs_rip0`).
* Loads (`step_load`, `step_loadZx`), stores (`step_storeReg`, `step_storeImm`), `step_xchg`, `step_cmpxchg`,
  `step_lockInc`, `step_lockDec`, `step_xadd`, `step_pause`.
* The thread's `IN_TASK` byte (`%fs:IN_TASK@TPOFF`): `step_cmpbFs0`, `step_movbFs` (`FsOps`' lemmas, one step).
-/

namespace X86.Conc

@[expose] public section

/-- The memory operand `a` addresses `A`, whatever the registers and the instruction's place. -/
def AddrIs [Labels] (a : AddrExpr) (A : BitVec 64) : Prop :=
  ∀ (s : Reg64s) (p : Std.Rco Int64), (@AddrExpr.interp _ ⟨.W64⟩ a s p).zeroExtend 64 = A

/-- `l+k(%rip)`. -/
def ripAdd (l : Label) (k : Int64) : AddrExpr :=
  ⟨some .rip, none, .sub (.add (.label l) (.int64 k)) .after_current_instruction⟩

/-- `l(%rip)`. -/
def rip0 (l : Label) : AddrExpr := ⟨some .rip, none, .sub (.label l) .after_current_instruction⟩

theorem addrIs_rip [Labels] (l : Label) (k : Int64) : AddrIs (ripAdd l k) (Labels.label l + k).toBitVec :=
  fun _ p ↦ Sym.ofInt_rip p.upper (Labels.label l + k)

theorem addrIs_rip0 [Labels] (l : Label) : AddrIs (rip0 l) (Labels.label l).toBitVec :=
  fun _ p ↦ Sym.ofInt_rip p.upper (Labels.label l)

/-- A load of mapped bytes. -/
theorem load_all {m : MachineData} {A : BitVec 64} {w : Width} {v : Int} (h : Mem.loadInt m.dmem A w.bytes = some v)
    {ret : w.type → MachineData → Effects} {P : MachineState → Prop} (hr : (ret (BitVec.ofInt _ v) m).All P) :
    (m.load A w ret).All P := by
  unfold MachineData.load
  rw [Effects.All_require_read_access, h]
  exact hr

/-- A store to mapped bytes. -/
theorem store_all {m : MachineData} {A : BitVec 64} {w : Width} {v : w.type}
    (h : (Mem.loadInt m.dmem A w.bytes).isSome) {ret : MachineData → Effects} {P : MachineState → Prop}
    (hr : (ret { m with dmem := Mem.storeInt m.dmem A w.bytes v.toInt }).All P) : (m.store A v ret).All P := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp h
  unfold MachineData.store
  rw [Effects.All_require_write_access, hy]
  exact hr

variable [Host]

/-- **One instruction of the program, by its semantics**: Kraken's step at its address. -/
theorem step1_at {k : Nat} {i : Instr} {p : Program} (hdp : (.instr i :: p).IsInfixAt Host.prog k)
    {post : MachineState → Prop} {s : MachineData}
    (h : (Directive.interp (.instr i) s ⟨Host.addrOf k, Host.addrOf (k + 1)⟩
      (fun s' => .done ⟨s', Host.addrOf (k + 1)⟩) (fun a s' => .done ⟨s', a⟩)).All post) :
    step1 Host.exe ⟨s, Host.addrOf k⟩ post := by
  have hd : Host.exe.program[k]? =
      some { directive := .instr i, size := Host.layout.size (.instr i) k : Kraken.Sized Directive } := by
    rw [Host.exe_getElem?, hdp.cons.1]
    rfl
  rw [Host.addrOf_succ hdp.cons.1] at h
  obtain ⟨pre, hat, hpre⟩ := Host.directivesAtAddress_addrOf hd (Host.layout.instrSize_pos k)
  have hmem : ∀ c ∈ pre, c ∈ Host.exe.program := fun c hc ↦
    Kraken.Executable.mem_of_mem_directivesAtAddress (hat ▸ List.mem_append_left _ hc)
  unfold step1 Executable.step
  change (Directives.interp (Host.exe.directivesAtAddress (Host.addrOf k)) s (Host.addrOf k) _).All post
  rw [hat]
  clear hat
  induction pre with
  | nil => simpa [Directives.interp] using h
  | cons c pre ih =>
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (hmem c List.mem_cons_self)
    obtain ⟨d', _, rfl⟩ := Option.map_eq_some_iff.mp (Host.exe_getElem? j ▸ hj)
    have hz0 : Host.layout.size d' j = 0 := hpre _ List.mem_cons_self
    simp only [hz0, List.cons_append, Directives.interp, Int64.reduceOfNat, Int64.add_zero, inert_of_size_zero hz0]
    exact ih (fun c' hc' ↦ hpre c' (List.mem_cons_of_mem _ hc')) (fun c' hc' ↦ hmem c' (List.mem_cons_of_mem _ hc'))

/-- The step of an instruction `.regular .W64 w op` at its address, by `op`'s semantics. -/
abbrev OpAll (k : Nat) (w : Width) (op : Operation w) (m : MachineData) (P : MachineState → Prop) : Prop :=
  (@Operation.interp _ ⟨.W64⟩ w op ⟨Host.addrOf k, Host.addrOf (k + 1)⟩ m
    (fun s' => .done ⟨s', Host.addrOf (k + 1)⟩) (fun a s' => .done ⟨s', a⟩)).All P

theorem step1_op {k : Nat} {w : Width} {op : Operation w} {p : Program}
    (hdp : (.instr (.regular .W64 w op) :: p).IsInfixAt Host.prog k) {m : MachineData} {P : MachineState → Prop}
    (h : OpAll k w op m P) : step1 Host.exe ⟨m, Host.addrOf k⟩ P :=
  step1_at hdp h

/-- **A load** `mov a, r`. -/
theorem step_load {k : Nat} {p : Program} {w : Width} {r : Reg w} {a : AddrExpr} {A : BitVec 64}
    (hdp : (.instr (.regular .W64 w (.mov (.reg r) (.regOrMem (.mem a)))) :: p).IsInfixAt Host.prog k)
    (ha : AddrIs a A) {m : MachineData} {v : Int} (hl : Mem.loadInt m.dmem A w.bytes = some v)
    {P : MachineState → Prop} (hP : P ⟨m.setReg r (BitVec.ofInt _ v), Host.addrOf (k + 1)⟩) :
    step1 Host.exe ⟨m, Host.addrOf k⟩ P := by
  refine step1_op hdp ?_
  simp only [OpAll, Operation.interp, Operand.interp, RegOrMem.interp]
  rw [ha]
  exact load_all hl hP

/-- **A zero-extending load** `movzx a, r`. -/
theorem step_loadZx {k : Nat} {p : Program} {w w' : Width} {r : Reg w} {a : AddrExpr} {A : BitVec 64}
    (hdp : (.instr (.regular .W64 w (.movzx (w' := w') (.reg r) (.mem a))) :: p).IsInfixAt Host.prog k)
    (ha : AddrIs a A) {m : MachineData} {v : Int} (hl : Mem.loadInt m.dmem A w'.bytes = some v)
    {P : MachineState → Prop} (hP : P ⟨m.setReg r ((BitVec.ofInt w'.bits v).zeroExtend _), Host.addrOf (k + 1)⟩) :
    step1 Host.exe ⟨m, Host.addrOf k⟩ P := by
  refine step1_op hdp ?_
  simp only [OpAll, Operation.interp, RegOrMem.interp]
  rw [ha]
  exact load_all hl hP

/-- **A store of a register** `mov r, a`. -/
theorem step_storeReg {k : Nat} {p : Program} {w : Width} {r : Reg w} {a : AddrExpr} {A : BitVec 64}
    (hdp : (.instr (.regular .W64 w (.mov (.mem a) (.regOrMem (.reg r)))) :: p).IsInfixAt Host.prog k)
    (ha : AddrIs a A) {m : MachineData} (hb : (Mem.loadInt m.dmem A w.bytes).isSome) {P : MachineState → Prop}
    (hP : P ⟨{ m with dmem := Mem.storeInt m.dmem A w.bytes (m.regs.get r).toInt }, Host.addrOf (k + 1)⟩) :
    step1 Host.exe ⟨m, Host.addrOf k⟩ P := by
  refine step1_op hdp ?_
  simp only [OpAll, Operation.interp, Operand.interp, RegOrMem.interp, MachineData.set]
  rw [ha]
  exact store_all hb hP

/-- **A store of an immediate** `mov $v, a`. -/
theorem step_storeImm {k : Nat} {p : Program} {w : Width} {v : Int64} {a : AddrExpr} {A : BitVec 64}
    (hdp : (.instr (.regular .W64 w (.mov (.mem a) (.imm (.int64 v)))) :: p).IsInfixAt Host.prog k)
    (ha : AddrIs a A) {m : MachineData} (hb : (Mem.loadInt m.dmem A w.bytes).isSome) {P : MachineState → Prop}
    (hP : P ⟨{ m with dmem := Mem.storeInt m.dmem A w.bytes (v.toBitVec.truncate w.bits).toInt },
      Host.addrOf (k + 1)⟩) :
    step1 Host.exe ⟨m, Host.addrOf k⟩ P := by
  refine step1_op hdp ?_
  simp only [OpAll, Operation.interp, Operand.interp, MachineData.set, ConstExpr.interp]
  rw [ha]
  exact store_all hb hP

/-- **`xchg r, a`**: the word stored, the register loaded. -/
theorem step_xchg {k : Nat} {p : Program} {w : Width} {r : Reg w} {a : AddrExpr} {A : BitVec 64}
    (hdp : (.instr (.regular .W64 w (.xchg (.mem a) r)) :: p).IsInfixAt Host.prog k)
    (ha : AddrIs a A) {m : MachineData} {v : Int} (hl : Mem.loadInt m.dmem A w.bytes = some v)
    {P : MachineState → Prop}
    (hP : P ⟨({ m with dmem := Mem.storeInt m.dmem A w.bytes (m.regs.get r).toInt } : MachineData).setReg r
      (BitVec.ofInt _ v), Host.addrOf (k + 1)⟩) :
    step1 Host.exe ⟨m, Host.addrOf k⟩ P := by
  refine step1_op hdp ?_
  simp only [OpAll, Operation.interp, RegOrMem.interp, MachineData.set]
  rw [ha]
  refine load_all hl ?_
  rw [ha]
  exact store_all (by rw [hl]; rfl) hP

/-- **`pause`**: nothing changes. -/
theorem step_pause {k : Nat} {p : Program} {w : Width}
    (hdp : (.instr (.regular .W64 w .pause) :: p).IsInfixAt Host.prog k) {m : MachineData}
    {P : MachineState → Prop} (hP : P ⟨m, Host.addrOf (k + 1)⟩) : step1 Host.exe ⟨m, Host.addrOf k⟩ P :=
  step1_op hdp hP

/-- **`lock inc a`**: the word plus one, ZF from the result. -/
theorem step_lockInc {k : Nat} {p : Program} {w : Width} {a : AddrExpr} {A : BitVec 64}
    (hdp : (.instr (.regular .W64 w (.lockInc (.mem a))) :: p).IsInfixAt Host.prog k)
    (ha : AddrIs a A) {m : MachineData} {v : Int} (hl : Mem.loadInt m.dmem A w.bytes = some v)
    {P : MachineState → Prop}
    (hP : ∀ f : StatusFlags, f.zf = (BitVec.ofInt w.bits v + 1 == BitVec.zero _) →
      P ⟨{ m with status := f, dmem := Mem.storeInt m.dmem A w.bytes (BitVec.ofInt w.bits v + 1).toInt },
        Host.addrOf (k + 1)⟩) :
    step1 Host.exe ⟨m, Host.addrOf k⟩ P := by
  refine step1_op hdp ?_
  simp only [OpAll, Operation.interp, RegOrMem.interp, MachineData.set]
  rw [ha]
  refine load_all hl ?_
  rw [ha]
  exact store_all (by rw [hl]; rfl) (hP _ rfl)

/-- **`lock dec a`**: the word minus one, ZF from the result. -/
theorem step_lockDec {k : Nat} {p : Program} {w : Width} {a : AddrExpr} {A : BitVec 64}
    (hdp : (.instr (.regular .W64 w (.lockDec (.mem a))) :: p).IsInfixAt Host.prog k)
    (ha : AddrIs a A) {m : MachineData} {v : Int} (hl : Mem.loadInt m.dmem A w.bytes = some v)
    {P : MachineState → Prop}
    (hP : ∀ f : StatusFlags, f.zf = (BitVec.ofInt w.bits v - 1 == BitVec.zero _) →
      P ⟨{ m with status := f, dmem := Mem.storeInt m.dmem A w.bytes (BitVec.ofInt w.bits v - 1).toInt },
        Host.addrOf (k + 1)⟩) :
    step1 Host.exe ⟨m, Host.addrOf k⟩ P := by
  refine step1_op hdp ?_
  simp only [OpAll, Operation.interp, RegOrMem.interp, MachineData.set]
  rw [ha]
  refine load_all hl ?_
  rw [ha]
  exact store_all (by rw [hl]; rfl) (hP _ rfl)

/-- **`lock xadd r, a`**: the word plus the register, the register the old word, ZF from the sum. -/
theorem step_xadd {k : Nat} {p : Program} {w : Width} {lk : Bool} {r : Reg w} {a : AddrExpr} {A : BitVec 64}
    (hdp : (.instr (.regular .W64 w (.xadd lk (.mem a) r)) :: p).IsInfixAt Host.prog k)
    (ha : AddrIs a A) {m : MachineData} {v : Int} (hl : Mem.loadInt m.dmem A w.bytes = some v)
    {P : MachineState → Prop}
    (hP : ∀ f : StatusFlags, f.zf = (m.regs.get r + BitVec.ofInt w.bits v == BitVec.zero _) →
      P ⟨({ m with
        status := f
        dmem := Mem.storeInt m.dmem A w.bytes (m.regs.get r + BitVec.ofInt w.bits v).toInt } : MachineData).setReg r
          (BitVec.ofInt _ v), Host.addrOf (k + 1)⟩) :
    step1 Host.exe ⟨m, Host.addrOf k⟩ P := by
  refine step1_op hdp ?_
  simp only [OpAll, Operation.interp, RegOrMem.interp, MachineData.set]
  rw [ha]
  refine load_all hl ?_
  rw [ha]
  exact store_all (by rw [hl]; rfl) (hP _ rfl)

/-- **`lock cmpxchg r, a`**: on a match (ZF set) the register stored; else (ZF clear) the word written back and loaded
into the accumulator. -/
theorem step_cmpxchg {k : Nat} {p : Program} {w : Width} {lk : Bool} {r : Reg w} {a : AddrExpr} {A : BitVec 64}
    (hdp : (.instr (.regular .W64 w (.cmpxchg lk (.mem a) r)) :: p).IsInfixAt Host.prog k)
    (ha : AddrIs a A) {m : MachineData} {v : Int} (hl : Mem.loadInt m.dmem A w.bytes = some v)
    {P : MachineState → Prop}
    (heq : m.regs.get (.low .rax w) = BitVec.ofInt w.bits v → ∀ f : StatusFlags, f.zf = true →
      P ⟨{ m with status := f, dmem := Mem.storeInt m.dmem A w.bytes (m.regs.get r).toInt }, Host.addrOf (k + 1)⟩)
    (hne : m.regs.get (.low .rax w) ≠ BitVec.ofInt w.bits v → ∀ f : StatusFlags, f.zf = false →
      P ⟨({ m with status := f, dmem := Mem.storeInt m.dmem A w.bytes (BitVec.ofInt w.bits v).toInt } :
        MachineData).setReg (.low .rax w) (BitVec.ofInt _ v), Host.addrOf (k + 1)⟩) :
    step1 Host.exe ⟨m, Host.addrOf k⟩ P := by
  refine step1_op hdp ?_
  simp only [OpAll, Operation.interp, RegOrMem.interp]
  rw [ha]
  refine load_all hl ?_
  split
  next h =>
    have e := eq_of_beq h
    simp only [MachineData.set]
    rw [ha]
    refine store_all (by rw [hl]; rfl) (heq e _ ?_)
    simp [StatusFlags.from_result, e]
  next h =>
    have e : m.regs.get (.low .rax w) ≠ BitVec.ofInt w.bits v := fun e ↦ h (beq_iff_eq.mpr e)
    simp only [MachineData.set]
    rw [ha]
    refine store_all (by rw [hl]; rfl) (hne e _ ?_)
    have : m.regs.get (.low .rax w) - BitVec.ofInt w.bits v ≠ 0 := fun h0 ↦ e (by
      have h1 := BitVec.sub_add_cancel (m.regs.get (.low .rax w)) (BitVec.ofInt w.bits v)
      rw [h0] at h1
      exact h1.symm.trans (BitVec.zero_add _))
    simpa [StatusFlags.from_result] using this

/-- **`cmpb $0` on a zero thread-local byte**: ZF set, nothing else changed. -/
theorem step_cmpbFs0 {k : Nat} {p : Program} {l : Label} (hdp : (Sym.cmpbFsD l :: p).IsInfixAt Host.prog k)
    {m : MachineData} (hb : m.dmem.get? (Sym.fsAddr m l) = some 0) {P : MachineState → Prop}
    (hP : ∀ f : StatusFlags, f.zf = true → P ⟨{ m with status := f }, Host.addrOf (k + 1)⟩) :
    step1 Host.exe ⟨m, Host.addrOf k⟩ P := by
  refine step1_op hdp ?_
  simp only [OpAll, Operation.interp, RegOrMem.interp, Operand.interp, MachineData.load, Sym.fsMem_interp]
  rw [Effects.All_require_read_access]
  have hl : Mem.loadInt m.dmem (Sym.fsAddr m l) Width.W8.bytes = some (Int.ofBytes [0]) :=
    Sym.loadInt_of_get? _ _ 1 (fun _ => 0) fun i hi => by
      obtain rfl : i = 0 := by omega
      simpa using hb
  simp only [Sym.fsAddr] at hl
  rw [hl]
  exact hP _ (by simp only [ConstExpr.interp]; decide +kernel)

/-- **`movb $v` to a thread-local byte of data memory**: the byte stored, nothing else changed. -/
theorem step_movbFs {k : Nat} {p : Program} {l : Label} {v : Int64}
    (hdp : (Sym.movbFsD l v :: p).IsInfixAt Host.prog k) {m : MachineData}
    (hb : (m.dmem.get? (Sym.fsAddr m l)).isSome) {P : MachineState → Prop}
    (hP : P ⟨{ m with dmem := Mem.storeInt m.dmem (Sym.fsAddr m l) 1 (v.toBitVec.truncate 8).toInt },
      Host.addrOf (k + 1)⟩) :
    step1 Host.exe ⟨m, Host.addrOf k⟩ P := by
  refine step1_op hdp ?_
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hb
  have hl : Mem.loadInt m.dmem (Sym.fsAddr m l) Width.W8.bytes = some (Int.ofBytes [y]) :=
    Sym.loadInt_of_get? _ _ 1 (fun _ => y) fun i hi => by
      obtain rfl : i = 0 := by omega
      simpa using hy
  simp only [Sym.fsAddr] at hl
  simp only [OpAll, Operation.interp, Operand.interp, MachineData.set, MachineData.store, Sym.fsMem_interp]
  rw [Effects.All_require_write_access, hl]
  exact hP

end

end X86.Conc
