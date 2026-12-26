module

public import ProverX64V3Clmul.Mle.FillTab.Contract
public import Bridge.ProverAsm.Statement.Runtime.Alloc
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearEqTable

/-!
# `eq_table`'s contract (x86-64)

`eq_table(r) -> Vec<F192>` (`primitives::multilinear`, the parallel table): the `Vec`'s 24 bytes
`out` at RDI, `r` at RSI with its length `n` in RDX. It allocates `24 · 2^n` bytes by `malloc`
through its GOT slot, fills them by `fill_eq_table(r, buf)` (`FillTab.FillTabSpec`), then writes
`(capacity, pointer, length) = (2^n, buf, 2^n)` at `out`. Its panics (`capacity_overflow` for
`n & 63 ≥ 59`, `handle_error` when `malloc` fails, `fill_eq_table`'s) are stop entries, so the
contract is a `SpecOrStop`.

`EqTabPre rt S Sc σ X lines D r`: the runtime's precondition with `S` bytes below the entry's RSP,
`64` for the function's own frame and `fill_eq_table`'s (`FillTab.stackFor`) below; RSP `8` modulo
`16`; `r`, `out` and `fill_eq_doubling`'s constants data memory apart from the stack, the runtime's
memory, its GOT and the dispatch's shared bytes (`FillTab.Area`); the dispatch's shared memory
(`FillTab.DispAt`); `D` holding every byte the dispatch may write (`Disp.W`).

`EqTabPost rt S σ X lines D r`: the callee-saved registers and mapped memory kept, the direction
flag clear; `out` holds `(2^n, buf, 2^n)` and `buf[x] = eq(r, x)` (`ProverAsm.Mle.eqWeight r x`);
the run's effect a `Frame` that writes the stack, `out` and `D`, and hands the runtime only the
workers' scratches' lines (which a pass may regrow); `buf` nonzero and `8`-aligned, its
block live, its bytes the runtime's, unmapped or `D`'s at the entry; the dispatch's shared memory
again, the workers' array as `CallSince` says; no block newly live but `buf`'s and the scratches' new lines (`NewLiveIn`).
-/

namespace ProverX64V3Clmul.Mle.EqTab

open NativeRustcX64 LeanVM.Parameters
open ProverAsm.Runtime hiding Disp
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt spillWord)
open ProverX64V3Clmul.Mle.FillDbl (oneConst spill32 spill16 spill32Word)
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt Area AreaRo stackFor)
open ProverX64V3Clmul.KeccakGkr (Frame)

@[expose] public section

/-- The function's frame: six pushes, `push %rax`, and the return slot of its calls. -/
def frameSize : Nat := 64

/-- **`eq_table`'s precondition.** -/
structure EqTabPre [Kraken.Labels] (rt : Runtime) (S Sc : Nat) (σ : RtState) (X : Disp)
    (lines : Nat → BitVec 64 × Nat) (D : BitVec 64 → Prop) (r : List E) (m : MachineData) :
    Prop where
  rt : RtPre rt S σ m
  df : m.df = false
  rsp16 : (rspOf m).toNat % 16 = 8
  hS : frameSize + stackFor r.length Sc ≤ S
  hSc : 160 ≤ Sc
  len : r.length < 59
  rdx : reg m .rdx = BitVec.ofNat 64 r.length
  rAt : EsAt m.dmem (reg m .rsi) r
  rA : Area S σ X lines m (reg m .rsi) (24 * r.length)
  out : Area S σ X lines m (reg m .rdi) 24
  apOut : Apart (reg m .rdi) 24 (reg m .rsi) (24 * r.length) ∨ r.length = 0
  one : WordAt m.dmem (addrOf oneConst) 16 1
  oneA : AreaRo S σ X lines m (addrOf oneConst) 16
  s32 : WordAt m.dmem (addrOf spill32) 32 spill32Word
  s32Al : (addrOf spill32).toNat % 32 = 0
  s32A : AreaRo S σ X lines m (addrOf spill32) 32
  s16 : WordAt m.dmem (addrOf spill16) 16 spillWord
  s16Al : (addrOf spill16).toNat % 16 = 0
  s16A : AreaRo S σ X lines m (addrOf spill16) 16
  disp : DispAt X σ lines m.dmem
  stack : ∀ q, scratchRet m S q → ¬ X.Shared lines m.dmem q
  /-- With two threads, the pool ready for the dispatch. -/
  there : 2 ≤ X.T → X.There σ lines m.dmem
  dW : ∀ q, X.W lines m.dmem q → D q

/-- **`eq_table`'s postcondition.** -/
def EqTabPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (X : Disp)
    (lines : Nat → BitVec 64 × Nat) (D : BitVec 64 → Prop) (r : List E) (m m' : MachineData) :
    Prop :=
  let N := 2 ^ r.length; let out := reg m .rdi
  SavedOff (RtMem σ X.T lines m.dmem) m m' ∧ m'.df = false ∧ ∃ (σ' : RtState) (buf : BitVec 64),
    Frame rt σ σ' (fun p ↦ scratch m S p ∨ InRange out 24 p ∨ D p)
      (fun p ↦ ∃ i < X.T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 p) m m' ∧
    WordAt m'.dmem out 8 N ∧ WordAt m'.dmem (out + 8#64) 8 buf.toNat ∧
    WordAt m'.dmem (out + 16#64) 8 N ∧
    (∀ x < N, EAt m'.dmem (buf + BitVec.ofNat 64 (24 * x)) (ProverAsm.Mle.eqWeight r x)) ∧
    buf ≠ 0 ∧ buf.toNat % 8 = 0 ∧ (buf, 24 * N) ∈ σ'.live ∧
    (∀ i < 24 * N, σ.own (buf + BitVec.ofNat 64 i) ∨ (m.dmem.get? (buf + BitVec.ofNat 64 i)).isNone) ∧
    (∀ b ∈ σ.live, 0 < b.2 → (∀ i < X.T, b ≠ lineBlock (lines i)) → b ∈ σ'.live) ∧
    ∃ lines', DispAt X σ' lines' m'.dmem ∧
      (∀ i < X.T, ∀ p, InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 p →
        σ.own p ∨ (m.dmem.get? p).isNone ∨ D p) ∧
      (∀ i < X.T, ∀ p, InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 p → ¬ InRange buf (24 * N) p) ∧
      (2 ≤ X.T → CallSince X.T X.p X.wp [] σ lines m.dmem σ' lines' m'.dmem) ∧
      NewLiveIn σ σ' X.T lines lines' [(buf, 24 * N)]

/-- **`eq_table`'s contract** (`EqTableSpec`): for every runtime state, workers' scratches, bytes
`D` the dispatch may write, and `r`. -/
def EqTableSpec [Host] (rt : Runtime) (Sc : Nat) (X : Disp) : Prop :=
  ∀ S σ lines D r, SpecOrStop (Kraken.label! Field.MultilinearEqTable.entryLabel)
    (EqTabPre rt S Sc σ X lines D r) (EqTabPost rt S σ X lines D r)

end

end ProverX64V3Clmul.Mle.EqTab
