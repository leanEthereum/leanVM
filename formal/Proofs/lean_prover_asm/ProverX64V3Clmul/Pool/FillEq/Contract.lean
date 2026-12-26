module

public import ProverX64V3Clmul.Pool.FillEq.Exec
public import ProverX64V3Clmul.Pool.FillEq.Acc
public import ProverAsm.Runtime.Sites.FillEqTableModel
public import ProverAsm.FieldE.Batch

/-!
# What the trampoline's vector code is assumed to do (x86-64)

The scalar executor does not follow the trampoline's vector instructions: `b1`'s load of the
constant, a row's six registers of `high[row]` (`b20`), a block's four products (`b21`) and the
epilogue's `vzeroupper` (`b24`). The trampoline's proof states their behaviour as contracts, each a
statement about the machine from a placed address, proved by the symbolic executor (`const_spec`,
`row_spec`, `vz_spec` in `Vec.lean`, `group_spec` in `Group.lean`):

- `ConstSpec k`: from `b1`'s `vmovdqa .LCPI759_0(%rip), %ymm0` with the constant (32-aligned, its
  32 bytes `G_SPILL_256`) in memory, the next directive with `G_SPILL_256` in YMM0, the general
  registers, memory and the direction flag unchanged;
- `RowSpec k`: from `b20`'s first `vmovq` with the 24 bytes at `RDI + 8 R14` holding a word `h`
  and not wrapping around, to
  `b20`'s `movq %rdx, %r14`, with `h`'s limbs packed in YMM1 to YMM3 (each in the low qword of both
  128-bit blocks) and their pairwise `xor`s in YMM4 to YMM6 (`RowRegs h`), YMM0, the general
  registers, memory and the direction flag unchanged;
- `GroupSpec k`: from `L19` with `RowRegs h` and `G_SPILL_256` in YMM0, the four words `l i` of
  24 bytes from `R8 + R15 - 64`, and those 96 bytes and the 96 from `R10 + R15 - 64` apart and
  not wrapping around, to `b21`'s `addq $96, %r15`, with the 96 bytes from
  `R10 + R15 - 64` the four products `fieldMul h (l i)`, every other byte, the general registers,
  YMM0, `RowRegs h` and the direction flag unchanged;
- `VzSpec k`: `b24`'s `vzeroupper`, the general registers, memory and the direction flag
  unchanged.

Each run reads only `Rd` and writes only `Wr`, which hold the bytes it accesses.
-/

namespace ProverX64V3Clmul.Pool.FillEq

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool.Closure0Closure02
open ProverAsm.Runtime (WordAt addrOf fillConst fillConstWord word192 byte192 fieldMul writeBytes)
open ProverAsm.FieldE (pack2)

@[expose] public section

/-- `G_SPILL_256`, the 32 bytes of `.LCPI759_0`. -/
abbrev gSpill : BitVec 256 := BitVec.ofNat 256 fillConstWord

/-- A row's registers: `h`'s limbs packed in YMM1 to YMM3, their pairwise `xor`s in YMM4 to YMM6. -/
def RowRegs (h : BitVec 192) (z : RegZmms) : Prop :=
  let c := ProverAsm.Runtime.F192.ofBV h
  z.get (.ymm .mm1) = pack2 (fun _ ↦ c.c0) ∧ z.get (.ymm .mm2) = pack2 (fun _ ↦ c.c1) ∧
    z.get (.ymm .mm3) = pack2 (fun _ ↦ c.c2) ∧
    z.get (.ymm .mm4) = pack2 (fun _ ↦ c.c0) ^^^ pack2 (fun _ ↦ c.c1) ∧
    z.get (.ymm .mm5) = pack2 (fun _ ↦ c.c0) ^^^ pack2 (fun _ ↦ c.c2) ∧
    z.get (.ymm .mm6) = pack2 (fun _ ↦ c.c1) ^^^ pack2 (fun _ ↦ c.c2)

/-- **`b1`'s load of the constant.** -/
def ConstSpec [Host] (k : Nat) (Rd Wr : BitVec 64 → Prop) : Prop :=
  ∀ st : MachineState, st.pc = Host.addrOf (k + b1Offset + 2) →
    WordAt st.data.dmem (addrOf fillConst) 32 fillConstWord →
    (∀ i < 32, Rd (addrOf fillConst + BitVec.ofNat 64 i)) → (addrOf fillConst).toNat % 32 = 0 →
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + b1Offset + 3) ∧
      (∀ r, reg st'.data r = reg st.data r) ∧ st'.data.dmem = st.data.dmem ∧
      st'.data.df = st.data.df ∧ st'.data.zmms.get (.ymm .mm0) = gSpill) st

/-- **A row's registers** from the 24 bytes of `high[row]`. -/
def RowSpec [Host] (k : Nat) (Rd Wr : BitVec 64 → Prop) : Prop :=
  ∀ (st : MachineState) (h : BitVec 192), st.pc = Host.addrOf (k + b20Offset + 2) →
    WordAt st.data.dmem (reg st.data .rdi + reg st.data .r14 * 8#64) 24 h.toNat →
    (reg st.data .rdi + reg st.data .r14 * 8#64).toNat + 24 ≤ 2 ^ 64 →
    (∀ i < 24, Rd (reg st.data .rdi + reg st.data .r14 * 8#64 + BitVec.ofNat 64 i)) →
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + b20Offset + 11) ∧
      (∀ r, reg st'.data r = reg st.data r) ∧ st'.data.dmem = st.data.dmem ∧
      st'.data.df = st.data.df ∧ st'.data.zmms.get (.ymm .mm0) = st.data.zmms.get (.ymm .mm0) ∧ RowRegs h st'.data.zmms) st

/-- **A block's four products.** -/
def GroupSpec [Host] (k : Nat) (Rd Wr : BitVec 64 → Prop) : Prop :=
  ∀ (st : MachineState) (h : BitVec 192) (l : Nat → BitVec 192),
    st.pc = Host.addrOf (k + b21Offset) → st.data.zmms.get (.ymm .mm0) = gSpill →
    RowRegs h st.data.zmms →
    (∀ i < 4, WordAt st.data.dmem (reg st.data .r8 + reg st.data .r15 - 64#64 +
      BitVec.ofNat 64 (24 * i)) 24 (l i).toNat) →
    Mapped st.data.dmem (reg st.data .r10 + reg st.data .r15 - 64#64) 96 →
    (reg st.data .r8 + reg st.data .r15 - 64#64).toNat + 96 ≤ 2 ^ 64 →
    (reg st.data .r10 + reg st.data .r15 - 64#64).toNat + 96 ≤ 2 ^ 64 →
    Apart (reg st.data .r8 + reg st.data .r15 - 64#64) 96
      (reg st.data .r10 + reg st.data .r15 - 64#64) 96 →
    (∀ i < 96, Rd (reg st.data .r8 + reg st.data .r15 - 64#64 + BitVec.ofNat 64 i)) →
    (∀ i < 96, Rd (reg st.data .r10 + reg st.data .r15 - 64#64 + BitVec.ofNat 64 i) ∧
      Wr (reg st.data .r10 + reg st.data .r15 - 64#64 + BitVec.ofNat 64 i)) →
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + b21Offset + 87) ∧
      (∀ r, reg st'.data r = reg st.data r) ∧ st'.data.df = st.data.df ∧
      st'.data.zmms.get (.ymm .mm0) = gSpill ∧ RowRegs h st'.data.zmms ∧
      st'.data.dmem = writeBytes st.data.dmem (reg st.data .r10 + reg st.data .r15 - 64#64)
        (fun b ↦ byte192 (fieldMul h (l (b / 24))) (b % 24)) 96) st

/-- **The epilogue's `vzeroupper`.** -/
def VzSpec [Host] (k : Nat) (Rd Wr : BitVec 64 → Prop) : Prop :=
  ∀ st : MachineState, st.pc = Host.addrOf (k + b24Offset + 4) →
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + b24Offset + 5) ∧
      (∀ r, reg st'.data r = reg st.data r) ∧ st'.data.dmem = st.data.dmem ∧
      st'.data.df = st.data.df) st

/-- The trampoline's vector code, as the four hypotheses say. -/
structure VecSpecs [Host] (k : Nat) (Rd Wr : BitVec 64 → Prop) : Prop where
  const : ConstSpec k Rd Wr
  row : RowSpec k Rd Wr
  group : GroupSpec k Rd Wr
  vz : VzSpec k Rd Wr

end

end ProverX64V3Clmul.Pool.FillEq
