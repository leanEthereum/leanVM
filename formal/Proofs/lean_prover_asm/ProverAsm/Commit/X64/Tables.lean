module

public import Bridge.Elf.X64.Spec.Mem
public import Bridge.ProverAsm.Statement.Commit.X64

/-!
# `twiddle`'s read-only data, until the statement states it

`twiddle` reads six constant pools on its path for a block of `2^24` or more (`.LCPI638_0` to
`.LCPI638_5`). `prover-fv/a` adds them to `TwiddlePre` (`Bridge/ProverAsm/Statement/Tables.lean`,
`twiddleTables` in `Statement/Commit/X64.lean`), on the old Kraken API; this module is a copy of
those definitions on the union Kraken (`Kraken.label!`), which `twiddle_slow` takes as a hypothesis
in the same shape. It goes when the union branch carries the statement's.
-/

@[expose] public section

namespace ProverAsm.Commit.X64

open NativeRustcX64 LeanVM.Protocol.KeccakHash

/-- The alignment a table's address needs: `32` for `twiddle`'s `.LCPI638_0`, which the code reads with an
aligned 32-byte move (`vmovdqa`), `1` for the others. -/
def tableAlign (l : Label) : Nat := if l = ".LCPI638_0" then 32 else 1

/-- The lowest address of the `n` bytes below RSP. -/
def stackOf (m : MachineData) (n : Nat) : BitVec 64 := rspOf m - BitVec.ofNat 64 n

section
variable [Kraken.Labels]

/-- The `len` bytes from `a` are data memory, do not wrap around, and are apart from the `n` bytes
of stack below RSP and the return address. -/
def BufAt (m : MachineData) (n : Nat) (a : BitVec 64) (len : Nat) : Prop :=
  Mapped m.dmem a len ∧ NoWrap a len ∧ Apart a len (stackOf m n) (n + 8)

/-- The table `t` holds its bytes at its label, apart from the stack, aligned to `tableAlign t.1`. -/
def TableAt (m : MachineData) (n : Nat) (t : Label × List UInt8) : Prop :=
  BytesAt m.dmem (Kraken.label! t.1).toBitVec t.2 ∧ BufAt m n (Kraken.label! t.1).toBitVec t.2.length ∧
    (Kraken.label! t.1).toBitVec.toNat % tableAlign t.1 = 0

/-- Each table of `ts` holds its bytes at its label, apart from the stack. -/
def TablesAt (m : MachineData) (n : Nat) (ts : List (Label × List UInt8)) : Prop :=
  ∀ t ∈ ts, TableAt m n t

end

/-- `twiddle`'s read-only data: the lane indices `0..4` and the words `4`, `8`, `12`, `63`, `16`. -/
def twiddleTables : List (Label × List UInt8) :=
  [(".LCPI638_0", [0, 1, 2, 3].flatMap wordBytes), (".LCPI638_1", wordBytes 4), (".LCPI638_2", wordBytes 8),
    (".LCPI638_3", wordBytes 12), (".LCPI638_4", wordBytes 63), (".LCPI638_5", wordBytes 16)]

end ProverAsm.Commit.X64
