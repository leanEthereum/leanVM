module

public import ProverAsm.Runtime.Sites.MleEvalParModel
public import ProverAsm.Runtime.ClaimTls
public import ProverAsm.Runtime.RegsIn

/-!
# The row evaluation's contract (x86-64)

`mle_eval_par`'s trampoline calls the row evaluation `mle_eval_par::{closure#0}` (`mleEval`) once
per row, with RDI a 24-byte slot of its frame, RSI the map closure's captures `mc` and RDX the
row `i`. `EvalSpec S` is its contract, with a stack of `S` bytes: from a memory meeting the job's
invariant (`MleInv`), the row inside the table (`i < rows`) and the output apart from the bytes the
evaluation reads (`EvalJ`), it writes the row's value `mleEv y d i` (`high[i]` times `dot_base` of
`low` and the row, reduced) to the output, as three little-endian words, and changes nothing else
but its scratch stack; the callee-saved registers are kept and the direction flag stays clear. It reads only `EvalJ`, the output
and its stack, and writes only the last two (`EvalIn`).

The trampoline's proof uses the contract; `Eval.lean` proves it of the code.
-/

namespace ProverX64V3Clmul.Pool.MleEvalPar

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

@[expose] public section

/-- The bytes the row evaluation reads: the captures and the vectors' headers (`y.words` from
`mc` on), the byte `low_vars`, `high`, `low`, the table, and the constant `.LCPI756_0`. -/
def EvalJ [Kraken.Labels] (y : MleLayout) (p : BitVec 64) : Prop :=
  y.Reads p ∨ (∃ w ∈ y.words, InRange w.1 8 p) ∨ InRange y.lvp 1 p ∨
    InRange (addrOf mleConst) 16 p

/-- The row evaluation's precondition on the row `i`: RSI the captures, RDX the row, inside the
table; the job's invariant; `S` bytes of stack; the 24 bytes at RDI data memory that does not wrap
around; the output and the stack apart from what the evaluation reads, and from each other; the
direction flag clear. -/
def EvalPre [Kraken.Labels] (y : MleLayout) (S i : Nat) (m : MachineData) : Prop :=
  let out := reg m .rdi
  reg m .rsi = y.mc ∧ (reg m .rdx).toNat = i ∧ i < y.rows ∧ StackOk m S ∧ MleInv y m.dmem ∧
    Mapped m.dmem out 24 ∧ NoWrap out 24 ∧ (∀ p, InRange out 24 p → ¬ EvalJ y p) ∧
    (∀ p, scratchRet m S p → ¬ EvalJ y p ∧ ¬ InRange out 24 p) ∧ m.df = false

/-- The row evaluation's postcondition: the 24 bytes at RDI hold row `i`'s value, memory is the
same elsewhere but for the scratch stack, the callee-saved registers and the mapped memory are
kept, and the direction flag is clear. -/
def EvalPost (y : MleLayout) (S i : Nat) (m m' : MachineData) : Prop :=
  let out := reg m .rdi
  WordAt m'.dmem out 24 (mleEv y m.dmem i).toNat ∧
    SameOutside m.dmem m'.dmem (fun p ↦ InRange out 24 p ∨ scratch m S p) ∧ Saved m m' ∧
    m'.df = false

/-- `Rd` and `Wr` hold what the row evaluation entered at `m` accesses. -/
structure EvalIn [Kraken.Labels] (y : MleLayout) (S : Nat) (m : MachineData) (Rd Wr : BitVec 64 → Prop) : Prop where
  rd : ∀ p, EvalJ y p → Rd p
  out : ∀ p, InRange (reg m .rdi) 24 p → Rd p ∧ Wr p
  stk : ∀ p, scratchRet m S p → Rd p ∧ Wr p

/-- **The row evaluation's contract**, with a stack of `S` bytes, on every layout and row: a run within any `Rd` and `Wr`
that hold what it accesses. -/
def EvalSpec [Host] (S : Nat) : Prop :=
  ∀ (y : MleLayout) (i : Nat) (m : MachineData), EvalPre y S i m → ∀ Rd Wr : BitVec 64 → Prop, EvalIn y S m Rd Wr →
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      EvalPost y S i m st'.data) ⟨m, Kraken.label! mleEval⟩

end

public section

theorem EvalSpec.apply [Host] {S : Nat} (h : EvalSpec S) {y : MleLayout} {i : Nat} {st : MachineState}
    (hpc : st.pc = Kraken.label! mleEval) (hpre : EvalPre y S i st.data) {Rd Wr : BitVec 64 → Prop}
    (ha : EvalIn y S st.data Rd Wr) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ st'.pc = retOf st.data ∧ rspOf st'.data = rspOf st.data + 8#64 ∧
      EvalPost y S i st.data st'.data) st := by
  obtain ⟨m, pc⟩ := st
  cases hpc
  exact h y i m hpre Rd Wr ha

end

end ProverX64V3Clmul.Pool.MleEvalPar
