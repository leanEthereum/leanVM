module

public import Elf.X64.Sym.Div
public import Elf.X64.Sym.Sound
public import Bridge.ProverAsm.Statement.Prove
public import Bridge.ProverAsm.StatementX64.Functions
public import Bridge.ProverAsm.StatementX64.Rodata

/-!
# What is proved of the inventory of the x86-64 prover pin

`InventoryChecked parsed tables`: the functions and the read-only tables of the inventory are `parsed` and `tables`,
the two entry points are among the functions, and at each directive of each function the steps of the symbolic
executor are Kraken's.
`Checked.lean` proves it for the lists that `scripts/inventory-gen.py` reads from the pinned assembly.

It says nothing of an instruction that the executor does not run, of a function or a table that the inventory does
not list, of a linked file, or of what the prover computes.
-/

@[expose] public section

namespace ProverAsm.Inventory

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Statement.X64

/-- The two entry points of the pinned prover. -/
inductive Entry where
  | prove | execute

def Entry.label : Entry → Label
  | .prove => ProverAsm.Statement.proveLabel
  | .execute => ProverAsm.Statement.executeLabel

/-- The two entry points are functions of the inventory, each with the code of its own module. -/
def PinnedEntries : Prop :=
  (Entry.prove.label, ProverX64V3Clmul.Prove.LeanvmProverProve.code) ∈ proverFunctions ∧
  (Entry.execute.label, ProverX64V3Clmul.Prove.LeanvmProverExecute.code) ∈ proverFunctions

def Divisor8 (m : MachineData) (r : Reg64) : Nat := (m.regs.get (.low r .W8)).toNat
def Dividend8 (m : MachineData) : Nat := (m.regs.get (.low .rax .W16)).toNat
def Divisor16 (m : MachineData) (r : Reg64) : Nat := (low .W16 (m.regs.get64 r)).toNat
def Dividend16 (m : MachineData) : Nat := divwN (m.regs.get64 .rax) (m.regs.get64 .rdx)

/-- The rules of the symbolic executor for `div` at the directive `d`, in a state `m` that the symbolic state `S`
describes: by a byte register, by a word register, by an operand of 32 or 64 bits that the executor reads, and by a
register of 32 or 64 bits. Each excludes the divide error by its premises: the divisor is not zero and the quotient
fits. The last one holds for any bounds `rd` and `wr` on the addresses that the step reads and writes. -/
def DivSoundAt [_root_.Host] (pc next : Int64) (d : Directive) (S : SState) (env : Env)
    (m : MachineData) : Prop :=
  (∀ r : Reg64, d = divbDir r → Divisor8 m r ≠ 0 → Dividend8 m / Divisor8 m r < 256 →
    Eventually (step1 _root_.Host.exe) (fun st => st.pc = next ∧
      Match env ((S.setReg .rax none).setFlags unknownFlags) st.data ∧
      (st.data.regs.get64 .rax).setWidth 8 = BitVec.ofNat 8 (Dividend8 m / Divisor8 m r) ∧
      ((st.data.regs.get64 .rax) >>> 8).setWidth 8 = BitVec.ofNat 8 (Dividend8 m % Divisor8 m r) ∧
      (st.data.regs.get64 .rax) >>> 16 = (m.regs.get64 .rax) >>> 16 ∧ st.data.dmem = m.dmem) ⟨m, pc⟩) ∧
  (∀ (r : Reg64) (i j : Nat), d = divwDir r → Divisor16 m r ≠ 0 →
    Dividend16 m / Divisor16 m r < 2 ^ 16 →
    env.vars i = (m.regs.get64 .rax).replaceLow (BitVec.ofNat 16 (Dividend16 m / Divisor16 m r)) →
    env.vars j = (m.regs.get64 .rdx).replaceLow (BitVec.ofNat 16 (Dividend16 m % Divisor16 m r)) →
    Eventually (step1 _root_.Host.exe)
      (fun st => st.pc = next ∧ Match env (afterDiv i j S) st.data) ⟨m, pc⟩) ∧
  (∀ (w : Width) (o : RegOrMem w) (v : NativeRustcX64.Sym) (i j : Nat), (w = .W32 ∨ w = .W64) →
    d = .instr (.regular .W64 w (.div o)) →
    S.readRM o = some v → low w (m.regs.get64 .rdx) = 0 → low w (v.eval env) ≠ 0 →
    env.vars i = udivW w (m.regs.get64 .rax) (v.eval env) →
    env.vars j = umodW w (m.regs.get64 .rax) (v.eval env) →
    Eventually (step1 _root_.Host.exe)
      (fun st => st.pc = next ∧ Match env (afterDiv i j S) st.data) ⟨m, pc⟩) ∧
  (∀ (w : Width) (r : Reg64) (i j : Nat), (w = .W32 ∨ w = .W64) →
    d = divDir w r → low w (m.regs.get64 .rdx) = 0 → low w (m.regs.get64 r) ≠ 0 →
    env.vars i = udivW w (m.regs.get64 .rax) (m.regs.get64 r) →
    env.vars j = umodW w (m.regs.get64 .rax) (m.regs.get64 r) →
    ∀ (rd wr : BitVec 64 → Prop), Eventually (step1Acc rd wr _root_.Host.exe)
      (fun st => st.pc = next ∧ Match env (afterDiv i j S) st.data) ⟨m, pc⟩)

/-- The rules of the symbolic executor at the directive `d`, which is the directive `j` of `code`: wherever `code` is
placed, and for each machine state `m` that a symbolic state `S` describes, each rule that gives a result describes
the step of the executable. The rules are `stepD`, `stepCallVal` and `stepJmpVal` (a call and a jump to a computed
address), `stepCmpxchg` (both of its results) and those for `div` (`DivSoundAt`). Where no rule gives a result, it
says nothing. -/
def UsedFormSound (code : Program) (j : Nat) (d : Directive) : Prop :=
  ∀ [_root_.Host] (k : Nat), Placed code k →
    let i := k + j
    let pc := _root_.Host.addrOf i
    let next := _root_.Host.addrOf (i + 1)
    ∀ (S : SState) (env : Env) (m : MachineData), env.WFRo → Match env S m →
      (∀ s x, stepD d S = some (s, x) →
        (∀ l, x = .call l → env.ret = next.toBitVec) →
        Eventually (step1Env env _root_.Host.exe)
          (fun st => Match env s st.data ∧ PcOk env x next st) ⟨m, pc⟩) ∧
      (∀ s v, stepCallVal d S = some (s, v) → env.ret = next.toBitVec →
        Eventually (step1Env env _root_.Host.exe)
          (fun st => Match env s st.data ∧
            st.pc = Int64.ofBitVec (v.eval env) ∧ retOf st.data = next) ⟨m, pc⟩) ∧
      (∀ v, stepJmpVal d S = some v →
        Eventually (step1Env env _root_.Host.exe)
          (fun st => Match env S st.data ∧ st.pc = Int64.ofBitVec (v.eval env)) ⟨m, pc⟩) ∧
      (∀ st sf c, stepCmpxchg d S = some (st, sf, c) →
        Eventually (step1Env env _root_.Host.exe)
          (fun m' => ((Match env st m'.data ∧ c.eval env = true) ∨
            (Match env sf m'.data ∧ c.eval env = false)) ∧ m'.pc = next) ⟨m, pc⟩) ∧
      DivSoundAt pc next d S env m

/-- **The inventory is `parsed` and `tables`, and the symbolic executor is sound on it.** `proverFunctions` is the list
`parsed` of entry labels and programs, and `proverRodata ++ proverRelroLocals` the list `tables` of labels and bytes,
each in the same order; the entry points are among the functions (`PinnedEntries`); and `UsedFormSound` holds at each
directive of each function. -/
def InventoryChecked (parsed : List (Label × Program)) (tables : List (Label × List UInt8)) : Prop :=
  PinnedEntries ∧ proverFunctions = parsed ∧ proverRodata ++ proverRelroLocals = tables ∧
  (∀ f ∈ proverFunctions, ∀ j d, f.2[j]? = some d → UsedFormSound f.2 j d)

end ProverAsm.Inventory
