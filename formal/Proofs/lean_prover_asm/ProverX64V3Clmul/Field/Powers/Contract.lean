module

public import ProverAsm.FieldE.Equiv
public import NativeRustcX64.KeccakF.Bytes
public import Bridge.ProverAsm.Statement.Runtime.Alloc
public import Bridge.ProverAsm.Statement.Runtime.Pool
public import Elf.X64.Sym.Cfg.RtKeep

/-!
# `field::powers`' contract on x86-64

`powers(x, n)` (`crates/prover/primitives/src/field/mod.rs`) returns `[x^0, ..., x^(n-1)]` in a
`Vec<F192>`. On the pinned tier it takes the `Vec`'s 24 bytes `out` (RDI), `&x` (RSI) and `n`
(RDX); with `n > 0` it allocates the buffer by `malloc(24 n)` through its GOT slot, fills it by
the inlined `F192` product, and writes `(capacity, pointer, length) = (n, buf, n)` at `out`. With
`n = 0` the buffer is the dangling pointer `8` and nothing is allocated. Its internal panic,
`capacity_overflow` for `24 n` past `isize::MAX` (`n ≥ 384307168202282326`), is dead below
`PowersPre`'s `n < 2^58`. Its one other stop, `handle_error` when `malloc` fails, is an allocation
failure, so the contract is a `Shim.SpecOrAlloc` (`powers_spec`).

It reads two constants RIP-relative: `.LCPI764_2`, the word `1` (the product's start `F192::ONE`),
and `.LCPI764_1`, `G_SPILL`'s 16 bytes (the reduction's lookup, by `vmovdqa`: 16-aligned).

`PowersPre rt S σ x`: the runtime's precondition with `S` bytes of stack for `malloc` below the
function's own 160 (`RtPre rt (S + 160) σ`), the direction flag clear, RSP `8` modulo `16`
(System V), `n` below `2^58`, `x`'s limbs at RSI, and `out`, `x` and the constants data memory
apart from the stack and from the runtime's memory, `out` apart from the others and from the
runtime's GOT slots.

`PowersPost rt S σ x`: the callee-saved registers kept, and all mapped memory but the runtime's (`σ.own`)
kept, the direction flag clear;
`out` holds `(n, buf, n)`, the `n` elements at `buf` are `x^j` in `E`; for `n = 0`, `buf = 8` and
memory changed only on the stack and at `out`; for `n > 0`, `malloc(24 n)` was called from `m1`
(RSP `160` below the entry's, memory changed only there, mapped memory kept) and returned `buf` in
`m2` (`Allocated`: live, handed out), and memory changed since only on the stack, at `out` and in
the buffer, mapped memory kept.
-/

namespace ProverX64V3Clmul.Field.Powers

open NativeRustcX64 ProverAsm.FieldE ProverAsm.Runtime LeanVM.Parameters
open NativeRustcX64.Sym.Cfg (rtRel)

@[expose] public section

/-- The function's stack: six pushes and 104 bytes of locals, and the return slot of its call. -/
def powersFrame : Nat := 160

/-- `.LCPI764_2`'s label: the word `1`. -/
def oneLabel : Label := ".LCPI764_2"

/-- `.LCPI764_1`'s label: `G_SPILL`'s 16 bytes. -/
def spillLabel : Label := ".LCPI764_1"

/-- `G_SPILL`'s 16 bytes, as the pinned assembly writes them. -/
def spillBytes : List UInt8 := [0, 27, 45, 54, 90, 65, 119, 108, 175, 180, 130, 153, 245, 238, 216, 195]

/-- An `F192`'s three limbs at `a`. -/
def F192At (d : DataMem) (a : BitVec 64) (e : F192) : Prop :=
  KeccakF.WordAt d a e.c0 ∧ KeccakF.WordAt d (a + 8#64) e.c1 ∧ KeccakF.WordAt d (a + 16#64) e.c2

/-- `n` bytes at `a` the function reads or writes: data memory, not wrapping, apart from the stack
`m`'s call gives (`S + 160` bytes and the return address) and from the runtime's memory. -/
def Area (S : Nat) (σ : RtState) (m : MachineData) (a : BitVec 64) (n : Nat) : Prop :=
  Mapped m.dmem a n ∧ NoWrap a n ∧
    Apart (rspOf m - BitVec.ofNat 64 (S + powersFrame)) (S + powersFrame + 8) a n ∧
    ∀ i < n, ¬ σ.own (a + BitVec.ofNat 64 i)

/-- `powers`' precondition: `out` (RDI), `&x` (RSI), `n` (RDX). -/
structure PowersPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (x : F192)
    (m : MachineData) : Prop where
  rt : RtPre rt (S + powersFrame) σ m
  df : m.df = false
  rsp16 : (rspOf m).toNat % 16 = 8
  /-- `24 n` fits `isize`, so `capacity_overflow` is not reached. -/
  nLt : (reg m .rdx).toNat < 2 ^ 58
  out : Area S σ m (reg m .rdi) 24
  outGot : GotApart (reg m .rdi) 24
  xp : Area S σ m (reg m .rsi) 24
  x : F192At m.dmem (reg m .rsi) x
  one : Area S σ m (addrOf oneLabel) 4
  oneBytes : BytesAt m.dmem (addrOf oneLabel) [1, 0, 0, 0]
  spill : Area S σ m (addrOf spillLabel) 16
  spillBytes : BytesAt m.dmem (addrOf spillLabel) spillBytes
  spill16 : (addrOf spillLabel).toNat % 16 = 0
  outX : Apart (reg m .rdi) 24 (reg m .rsi) 24
  outOne : Apart (reg m .rdi) 24 (addrOf oneLabel) 4
  outSpill : Apart (reg m .rdi) 24 (addrOf spillLabel) 16

/-- `powers`' postcondition. -/
def PowersPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (x : F192)
    (m m' : MachineData) : Prop :=
  let n := (reg m .rdx).toNat; let out := reg m .rdi
  let frame := InRange (rspOf m - BitVec.ofNat 64 powersFrame) powersFrame
  SavedRel (rtRel σ.own) m m' ∧ m'.df = false ∧ ∃ buf : BitVec 64,
    KeccakF.WordAt m'.dmem out (reg m .rdx) ∧ KeccakF.WordAt m'.dmem (out + 8#64) buf ∧
    KeccakF.WordAt m'.dmem (out + 16#64) (reg m .rdx) ∧
    (∀ j < n, ∃ e : F192, F192At m'.dmem (buf + BitVec.ofNat 64 (24 * j)) e ∧ e.toE = x.toE ^ j) ∧
    ((n = 0 ∧ buf = 8#64 ∧ SameOutside m.dmem m'.dmem (fun a ↦ frame a ∨ InRange out 24 a)) ∨
      (0 < n ∧ buf ≠ 0 ∧ ∃ (m1 m2 : MachineData) (σ' : RtState),
        reg m1 .rdi = BitVec.ofNat 64 (24 * n) ∧ rspOf m1 = rspOf m - BitVec.ofNat 64 powersFrame ∧
        SameOutside m.dmem m1.dmem frame ∧ Kept m.dmem m1.dmem ∧
        Allocated rt S σ σ' m1 m2 buf (24 * n) (MallocAligned (24 * n)) ∧
        Kept m2.dmem m'.dmem ∧ SameOutside m2.dmem m'.dmem
          (fun a ↦ frame a ∨ InRange out 24 a ∨ InRange buf (24 * n) a)))

end

end ProverX64V3Clmul.Field.Powers
