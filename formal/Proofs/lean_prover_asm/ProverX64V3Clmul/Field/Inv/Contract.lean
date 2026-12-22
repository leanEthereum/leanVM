module

public import ProverX64V3Clmul.Field.Frobenius
public import Bridge.ProverAsm.Statement.Runtime.Pool

/-!
# `F64::inv`'s contract on x86-64

`F64::inv(v)` (RDI) returns `inv64 v` (`ProverAsm.FieldE.F64`) in RAX, `K`'s inverse of `v`
(`InvPost.kOf_rax`). It reads two statics RIP-relative:

- `FROBENIUS`, its three tables of 256 words (`frobeniusTable 6`, `12`, `24`, each 2048 bytes,
  `FrobeniusAt`), whose addresses it passes to `gf2_64::frobenius`;
- `.LCPI747_0`, the product's 16-byte lookup (`spillBytes`: byte `c` is `c · 27`'s low word),
  which it reads by `vmovdqa`: 16-aligned.

Its stack (`invStack`): its own 88 bytes (two pushes, 72 bytes of locals), a call's return address
and `frobenius`'s 88. The statics are apart from it. It keeps the callee-saved registers and
memory outside its stack (and outside what was not data memory at its entry).
-/

namespace ProverX64V3Clmul.Field.Inv

open NativeRustcX64 ProverAsm.FieldE ProverX64V3Clmul.Field.Frobenius
open ProverX64V3Clmul.Calib.Frobenius (TableAt)
open ProverAsm.Runtime (addrOf)

@[expose] public section

/-- `F64::inv`'s own stack: `push %r14`, `push %rbx`, 72 bytes of locals. -/
def invFrame : Nat := 88

/-- The stack `F64::inv` uses: its frame, a call's return address, `frobenius`'s 88 bytes. -/
def invStack : Nat := invFrame + 8 + 88

/-- The label of `gf2_64::FROBENIUS`. -/
def frobLabel : Label := "_RNvNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field6gf2_649FROBENIUS"

/-- The label of the product's lookup. -/
def spillLabel : Label := ".LCPI747_0"

/-- The lookup's bytes in the pinned assembly: byte `c` is the low byte of `c · 27`, carry-less. -/
def spillBytes : List UInt8 :=
  [0, 27, 54, 45, 108, 119, 90, 65, 216, 195, 238, 245, 180, 175, 130, 153]

/-- The squarings of `FROBENIUS[j]`: 6, 12, 24. -/
def sqCount (j : Nat) : Nat := 6 * 2 ^ j

/-- `FROBENIUS` at `a`: table `j < 3`, `frobeniusTable (sqCount j)`, at `a + 2048 j`. -/
def FrobeniusAt (d : DataMem) (a : BitVec 64) : Prop :=
  ∀ j < 3, TableAt d (a + BitVec.ofNat 64 (2048 * j)) (tableVec (frobeniusTable (sqCount j)))

/-- `F64::inv`'s precondition: its stack, RSP `8` modulo `16` as the System V ABI has it at a
function's entry (the code stores to its locals by `vmovdqa`); `FROBENIUS` and the lookup in memory, not wrapping
around, the lookup 16-aligned, both apart from the stack and its return address. -/
def InvPre [Kraken.Labels] (m : MachineData) : Prop :=
  StackOk m invStack ∧ (rspOf m).toNat % 16 = 8 ∧
    FrobeniusAt m.dmem (addrOf frobLabel) ∧ NoWrap (addrOf frobLabel) 6144 ∧
    Apart (stackBelow m invStack) (invStack + 8) (addrOf frobLabel) 6144 ∧
    BytesAt m.dmem (addrOf spillLabel) spillBytes ∧ (addrOf spillLabel).toNat % 16 = 0 ∧
    NoWrap (addrOf spillLabel) 16 ∧
    Apart (stackBelow m invStack) (invStack + 8) (addrOf spillLabel) 16

/-- `F64::inv`'s postcondition: `inv64` of RDI in RAX, memory the same outside its stack and
outside what was not data memory, the callee-saved registers and data memory kept. -/
def InvPost (m m' : MachineData) : Prop :=
  reg m' .rax = inv64 (reg m .rdi) ∧
    SameOutside m.dmem m'.dmem
      (fun a ↦ InRange (stackBelow m invStack) invStack a ∨ (m.dmem.get? a).isNone) ∧
    Saved m m'

end

public section

/-- **RAX is `K`'s inverse of RDI.** -/
theorem InvPost.kOf_rax {m m' : MachineData} (h : InvPost m m') :
    kOf (reg m' .rax) = (kOf (reg m .rdi))⁻¹ := by
  rw [h.1, kOf_inv64]

end

end ProverX64V3Clmul.Field.Inv
