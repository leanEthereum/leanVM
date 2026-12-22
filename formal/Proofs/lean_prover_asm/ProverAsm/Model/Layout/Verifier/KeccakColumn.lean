module

public import ProverAsm.Model.Layout.Stack
public import ProverAsm.Model.Layout.Verifier.Tables

/-!
# `keccak_column`, as the verifier's Rust computes it

`verifier::layout::keccak_column` (`crates/verifier/src/layout.rs`), which the prover's
`cpu::layout` reads to find each column's words: a `KECCAK` column with no block of its own in the
stack, a slot of `q_keccak` (`qkeccak_slot`, `Stack.lean`'s `qkeccakSlotRs`) or a virtual column
(an output or input word), else `None`.

`keccakColumnRs_eq` proves it the specification's: the slot `keccakSlot` gives, else virtual exactly
on `keccakVirtualColumns`.
-/

@[expose] public section

namespace ProverAsm.Model.Layout.Verifier

open LeanVM LeanVM.Parameters LeanVM.Protocol.Verifier

/-- `layout::KeccakColumn`. -/
inductive KeccakColumnRs where
  /-- `Slot(s)`: the column is slot `s` of `q_keccak`. -/
  | slot (s : Nat)
  /-- `Virtual`: an output or input word, committed nowhere. -/
  | virtual
  deriving DecidableEq, Inhabited

/-- `KeccakColumn::is_virtual`. -/
def KeccakColumnRs.isVirtual (k : KeccakColumnRs) : Bool := k == .virtual

/-- `keccak_column`: the slot, else `Virtual` for a local column in `KECCAK_OUT..KECCAK_CNT` (the
`checked_sub` failing below the table's base). -/
def keccakColumnRs (column : Nat) : Option KeccakColumnRs :=
  match qkeccakSlotRs column with
  | some s => some (.slot s)
  | none =>
    let base := globalColumnBasesRs.getD opKeccakRs 0
    if column < base then none
    else if keccakOutRs ≤ column - base ∧ column - base < keccakCntRs then some .virtual
    else none

private theorem keccakOutRs_eq : keccakOutRs = keccakOut := by decide

private theorem keccakCntRs_eq : keccakCntRs = keccakCnt := by decide

private theorem keccakBaseRs_eq :
    globalColumnBasesRs.getD opKeccakRs 0 = globalColumnBases.getD opKeccak 0 := by decide

/-- **`keccak_column` is the specification's**: the column's slot of `q_keccak` if it has one, else
virtual exactly on the output and input words. -/
theorem keccakColumnRs_eq (column : Nat) :
    keccakColumnRs column =
      match keccakSlot column with
      | some s => some (.slot s)
      | none => if column ∈ keccakVirtualColumns then some .virtual else none := by
  unfold keccakColumnRs
  rw [qkeccakSlotRs_eq]
  cases keccakSlot column with
  | some s => rfl
  | none =>
    simp only [mem_keccakVirtualColumns, keccakBaseRs_eq, keccakOutRs_eq, keccakCntRs_eq]
    generalize globalColumnBases.getD opKeccak 0 = base
    split_ifs <;> first | rfl | (exfalso; omega)

end ProverAsm.Model.Layout.Verifier

end
