module

public import Bridge.Elf.X64.Spec.Mem
public import Bridge.ProverAsm.Statement.Runtime.Pool

/-!
# The read-only data the prover's entry points read

A contract of an entry point whose code reads read-only data (the constant pools `.LCPI<n>_<k>`, tables
`.Lanon…`) takes it as a hypothesis: each table, a label and its bytes, holds them at the label's address,
apart from the stack and aligned as the code's loads need (`TableAt`, `TablesAt`). The Keccak contracts
(`Statement/Keccak/Contracts.lean`) and the commitment's (`Statement/Commit/X64.lean`) share these. A contract whose
call allocates or dispatches also takes the data it reads to be none of the runtime's and none of the pool's
(`RodataSafe`), which those calls may write.
-/

@[expose] public section

namespace ProverAsm.Statement

open NativeRustcX64 ProverAsm.Runtime

/-- The alignment a table's address needs: `32` for the tables the code reads with an aligned 32-byte move
(`vmovdqa`, which faults on a misaligned address in Kraken's semantics as on the machine), which the assembly
places in `.rodata.cst32` with `.p2align 5`: Keccak's `.LCPI202_0` to `.LCPI202_2`, `.LCPI203_0`,
`.LCPI203_1`, `twiddle`'s `.LCPI638_0`, the opening's `.LCPI648_2` and `.LCPI660_2`, the bus's `.LCPI384_0`,
`.LCPI384_1`, `.LCPI384_3`, `.LCPI384_5`, `.LCPI384_7`, `.LCPI336_0`, `.LCPI336_6` and `.LCPI308_0`, and the
opening's callees' (`Whir.X64.recCalleeTables`); `16` for those it reads with an aligned 16-byte move, which the
assembly places in `.rodata.cst16` with `.p2align 4`: the opening's `.LCPI648_0`, `.LCPI648_1`, `.LCPI656_0`,
`.LCPI660_0` and `.LCPI660_1`, the bus's `.LCPI384_2`, `.LCPI384_6` and `.LCPI336_5`, and the opening's
callees'; `1` for the others. -/
def tableAlign (l : Label) : Nat :=
  if l ∈ [".LCPI202_0", ".LCPI202_1", ".LCPI202_2", ".LCPI203_0", ".LCPI203_1", ".LCPI638_0", ".LCPI648_2",
      ".LCPI660_2", ".LCPI384_0", ".LCPI384_1", ".LCPI384_3", ".LCPI384_5", ".LCPI384_7", ".LCPI336_0",
      ".LCPI336_6", ".LCPI308_0",
      ".LCPI615_0", ".LCPI615_1", ".LCPI615_2", ".LCPI615_3", ".LCPI615_4", ".LCPI615_5", ".LCPI615_6",
      ".LCPI615_7", ".LCPI615_8", ".LCPI615_9", ".LCPI615_10", ".LCPI615_11", ".LCPI615_12", ".LCPI635_0",
      ".LCPI636_0", ".LCPI637_0", ".LCPI664_1", ".LCPI664_2", ".LCPI664_3", ".LCPI664_4", ".LCPI664_5",
      ".LCPI664_6", ".LCPI664_7", ".LCPI664_8", ".LCPI668_0", ".LCPI669_0", ".LCPI685_0", ".LCPI688_0",
      ".LCPI688_6", ".LCPI690_0", ".LCPI695_0", ".LCPI720_0", ".LCPI723_0", ".LCPI731_0", ".LCPI758_0",
      ".LCPI759_0"] then 32
  else if l ∈ [".LCPI648_0", ".LCPI648_1", ".LCPI660_0", ".LCPI660_1", ".LCPI384_2", ".LCPI384_6",
      ".LCPI336_5",
      ".LCPI656_0", ".LCPI114_0", ".LCPI615_15", ".LCPI664_0", ".LCPI667_0", ".LCPI668_1", ".LCPI670_0",
      ".LCPI672_0", ".LCPI677_0", ".LCPI685_8", ".LCPI686_0", ".LCPI687_0", ".LCPI690_1", ".LCPI693_0",
      ".LCPI720_1", ".LCPI723_1", ".LCPI747_0", ".LCPI758_1", ".LCPI764_1"] then 16 else 1

/-- The lowest address of the `n` bytes below RSP. -/
def stackOf (m : MachineData) (n : Nat) : BitVec 64 := rspOf m - BitVec.ofNat 64 n

section
variable [Labels]

/-- The `len` bytes from `a` are data memory, do not wrap around, and are apart from the `n` bytes
of stack below RSP and the return address. -/
def BufAt (m : MachineData) (n : Nat) (a : BitVec 64) (len : Nat) : Prop :=
  Mapped m.dmem a len ∧ NoWrap a len ∧ Apart a len (stackOf m n) (n + 8)

/-- The table `t` holds its bytes at its label, apart from the stack, aligned to
`tableAlign t.1`. -/
def TableAt (m : MachineData) (n : Nat) (t : Label × List UInt8) : Prop :=
  BytesAt m.dmem (label t.1).toBitVec t.2 ∧ BufAt m n (label t.1).toBitVec t.2.length ∧
    (label t.1).toBitVec.toNat % tableAlign t.1 = 0

/-- Each table of `ts` holds its bytes at its label, apart from the stack. -/
def TablesAt (m : MachineData) (n : Nat) (ts : List (Label × List UInt8)) : Prop :=
  ∀ t ∈ ts, TableAt m n t

/-- The tables' regions: each label's address and its byte count. -/
def tableRegions (ts : List (Label × List UInt8)) : List (BitVec 64 × Nat) :=
  ts.map fun t ↦ ((label t.1).toBitVec, t.2.length)

/-- The `len` bytes from `a`, written, are apart from each of the tables. -/
def ApartTables (a : BitVec 64) (len : Nat) (ts : List (Label × List UInt8)) : Prop :=
  ∀ t ∈ ts, Apart a len (label t.1).toBitVec t.2.length

end

/-- **Read-only data no call can write**: no byte of the regions `rs` (the tables a contract reads,
`GLOBAL_PANIC_COUNT`, the round constants) is the runtime's or the memory of the pool at `pool` with `T` workers at
`wp`, which the allocator's calls (`RtPost`) and a dispatch (`DispatchMem`) may write. -/
def RodataSafe (σ : RtState) (pool wp : BitVec 64) (T : Nat) (d : DataMem) (rs : List (BitVec 64 × Nat)) : Prop :=
  ∀ r ∈ rs, ∀ i < r.2, ¬ σ.own (r.1 + BitVec.ofNat 64 i) ∧ ¬ PoolMem pool wp T d (r.1 + BitVec.ofNat 64 i)

end ProverAsm.Statement

end
