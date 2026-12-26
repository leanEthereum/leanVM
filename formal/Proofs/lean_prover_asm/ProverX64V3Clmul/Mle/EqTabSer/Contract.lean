module

public import ProverX64V3Clmul.Mle.FillDbl.Contract
public import ProverX64V3Clmul.Shim.Spec
public import Bridge.ProverAsm.Statement.Runtime.Alloc
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearEqTableSerial

/-!
# `eq_table_serial`'s contract (x86-64)

`eq_table_serial(r) -> Vec<F192>` (`primitives::multilinear`): the `Vec`'s 24 bytes `out` at RDI,
`r` at RSI with its length `n` in RDX. It allocates `24 · 2^n` bytes by `malloc` through its GOT
slot and fills them by `fill_eq_doubling(r, ONE, buf)` (`FillDbl.fill_eq_doubling_spec`), then
writes `(capacity, pointer, length) = (2^n, buf, 2^n)` at `out`. It stops only on an allocation
failure (`SpecOrAlloc`): `handle_error` when `malloc` fails. `capacity_overflow`, for
`n & 63 ≥ 59`, is dead below `n < 59`, which the caller owes. The prover's only callers
(`build_eq_split_ext`, inlined in the PCS opening and in WHIR) pass the two parts of a point.

`TabPre rt S σ r`: the runtime's precondition with `S ≥ 152` bytes of stack below the function's
own 64 (`RtPre rt (S + 64) σ`; `fill_eq_doubling` uses 160 of them), the direction flag clear,
`n < 59`, `r` at RSI, and `out`, `r` and `fill_eq_doubling`'s three constants data memory apart
from the stack and from the runtime's memory (`Area`).

`TabPost rt S σ r`: the callee-saved registers and data memory kept; `out` holds
`(2^n, buf, 2^n)` and `buf[x] = eq(r, x)` (`ProverAsm.Mle.eqWeight r x`); `malloc(24 · 2^n)` was
called from `m1` (RSP `64` below the entry's, memory changed only in the frame) and returned
`buf ≠ 0` in `m2` (`Allocated`), and memory changed since only on the stack, at `out` and in the
buffer.
-/

namespace ProverX64V3Clmul.Mle.EqTabSer

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt spillWord)
open ProverX64V3Clmul.Mle.FillDbl (oneConst spill32 spill16 spill32Word)

@[expose] public section

/-- The function's frame: six pushes, `push %rax`, and the return slot of its calls. -/
def frameSize : Nat := 64

/-- The function's frame below the entry's RSP. -/
abbrev Frame (m0 : MachineData) : BitVec 64 → Prop :=
  InRange (rspOf m0 - BitVec.ofNat 64 frameSize) frameSize

/-- The stack below the entry's RSP that the function and its callees use. -/
abbrev Stk (S : Nat) (m0 : MachineData) : BitVec 64 → Prop :=
  InRange (rspOf m0 - BitVec.ofNat 64 (S + frameSize)) (S + frameSize)

/-- `n` bytes at `a` the function reads or writes: data memory, not wrapping, apart from the stack
`m`'s call gives (`S + 64` bytes and the return address) and from the runtime's memory. -/
def Area (S : Nat) (σ : RtState) (m : MachineData) (a : BitVec 64) (n : Nat) : Prop :=
  Mapped m.dmem a n ∧ NoWrap a n ∧
    Apart (rspOf m - BitVec.ofNat 64 (S + frameSize)) (S + frameSize + 8) a n ∧
    ∀ i < n, ¬ σ.own (a + BitVec.ofNat 64 i)

/-- `eq_table_serial`'s precondition. -/
structure TabPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (r : List E)
    (m : MachineData) : Prop where
  rt : RtPre rt (S + frameSize) σ m
  df : m.df = false
  hS : 152 ≤ S
  len : r.length < 59
  rdx : reg m .rdx = BitVec.ofNat 64 r.length
  rAt : EsAt m.dmem (reg m .rsi) r
  rA : Area S σ m (reg m .rsi) (24 * r.length)
  out : Area S σ m (reg m .rdi) 24
  one : WordAt m.dmem (addrOf oneConst) 16 1
  oneA : Area S σ m (addrOf oneConst) 16
  s32 : WordAt m.dmem (addrOf spill32) 32 spill32Word
  s32Al : (addrOf spill32).toNat % 32 = 0
  s32A : Area S σ m (addrOf spill32) 32
  s16 : WordAt m.dmem (addrOf spill16) 16 spillWord
  s16Al : (addrOf spill16).toNat % 16 = 0
  s16A : Area S σ m (addrOf spill16) 16

/-- `eq_table_serial`'s postcondition. -/
def TabPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (r : List E)
    (m m' : MachineData) : Prop :=
  let N := 2 ^ r.length; let out := reg m .rdi
  SavedOff σ.own m m' ∧ ∃ buf : BitVec 64,
    WordAt m'.dmem out 8 N ∧ WordAt m'.dmem (out + 8#64) 8 buf.toNat ∧
    WordAt m'.dmem (out + 16#64) 8 N ∧
    (∀ x < N, EAt m'.dmem (buf + BitVec.ofNat 64 (24 * x)) (ProverAsm.Mle.eqWeight r x)) ∧
    buf ≠ 0 ∧ ∃ (m1 m2 : MachineData) (σ' : RtState),
      reg m1 .rdi = BitVec.ofNat 64 (24 * N) ∧
      rspOf m1 = rspOf m - BitVec.ofNat 64 frameSize ∧ SameOutside m.dmem m1.dmem (Frame m) ∧
      Kept m.dmem m1.dmem ∧ Allocated rt S σ σ' m1 m2 buf (24 * N) (MallocAligned (24 * N)) ∧
      Kept m2.dmem m'.dmem ∧
      SameOutside m2.dmem m'.dmem (fun a ↦ Stk S m a ∨ InRange out 24 a ∨ InRange buf (24 * N) a)

/-- **`eq_table_serial`'s contract**, `S` bytes of stack for `malloc`: for every runtime state and
`r`, it returns as `TabPost` or stops on an allocation failure. -/
def EqTableSerialSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ r, Shim.SpecOrAlloc (Kraken.label! Field.MultilinearEqTableSerial.entryLabel)
    (TabPre rt S σ r) (TabPost rt S σ r)

end

end ProverX64V3Clmul.Mle.EqTabSer
