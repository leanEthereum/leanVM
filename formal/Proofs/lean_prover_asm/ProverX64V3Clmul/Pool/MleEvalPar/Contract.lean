module

public import ProverAsm.Runtime.Sites.MleEvalParModel

/-!
# The row evaluation's contract (x86-64)

`mle_eval_par`'s trampoline calls the row evaluation `mle_eval_par::{closure#0}` (`mleEval`) once
per row, with RDI a 24-byte slot of its frame, RSI the map closure's captures `mc` and RDX the
row `i`. `EvalSpec S` is its contract, with a stack of `S` bytes: from a memory meeting the job's
invariant (`MleInv`), the row inside the table (`i < rows`) and the output apart from the bytes the
evaluation reads (`EvalJ`), it writes the row's value `mleEv y d i` (`high[i]` times `dot_base` of
`low` and the row, reduced) to the output, as three little-endian words, and changes nothing else
but its scratch stack; the callee-saved registers are kept and the direction flag stays clear.

The trampoline's proof uses the contract; `Eval.lean` proves it of the code.
-/

namespace ProverX64V3Clmul.Pool.MleEvalPar

open NativeRustcX64 ProverAsm.Runtime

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

/-- **The row evaluation's contract**, with a stack of `S` bytes, on every layout and row. -/
def EvalSpec [Host] (S : Nat) : Prop :=
  ∀ (y : MleLayout) (i : Nat), Spec (Kraken.label! mleEval) (EvalPre y S i) (EvalPost y S i)

end

end ProverX64V3Clmul.Pool.MleEvalPar
