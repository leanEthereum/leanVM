/-
  LeanVM.Guest.Complete

  The completeness of the aggregation guest, stated: `NodeRelation`
  within the deployed limits, the caps agreeing, and the node within a budget give a valid execution of the guest that fits the verifier.
-/

module

public import LeanVM.Protocol.LeanVM
public import LeanVM.Guest.Start
public import LeanVM.Guest.Limits
public import LeanVM.Guest.CoreData
public import LeanVM.Guest.ChildShape
public import LeanVM.Semantics.KeccakCells
public import LeanVM.Facts.Verifier
public import Statement.Fast.Keccak
public import FastFields.QuadExt
public import FastFields.FieldWords
public import Statement.LeanVmGuest
public import LeanVM.Guest.AcceptableChild
public import LeanVM.Guest.Data.NameStrings

/-!
# Completeness

**The statement** (`GuestComplete budget`): for every iv, statement `s` and witness `w` with
`NodeRelation bytecode iv s w`, within the deployed limits (`GuestLimits`), every child one the guest
accepts (`ChildrenOk`: its openings agreeing in the guest's Merkle caps, ...) and the node within the budget (`budget s w ≤ 2^30`),
there is a valid execution of the guest on the statement's digest whose committed size is at most
`2^30`, the most the verifier admits; the guest has an opening arm for every stack log the
verifier admits of an execution (`20` to `30`), so no lower bound is needed (the memory is
`2^23` words at least, `Memory.logMem`). The three hypotheses are `Guest/Limits.lean`'s; the budget
is a seventh limit, the size of the run, which the others do not bound. The deployed budget is
linear in the node's work (`Budget`: the words a run allocates and the instructions of each
opcode it executes, each a constant plus a coefficient per declared claim, coverage slot, raw
signature or blob, blob row, child and child's claim, and a function of each child's announced
stack log and rate, the opening arm its `verify_sub` takes, `work s w`), at
`Execution.committedSize`'s formula (`Budget.size`), so the final statement is
`GuestCompleteWithin b`.

`ExecBackendGuest.lean` proves `GuestCompleteWithin` at the deployed budget, from the back end's
completeness of the compiled guest. `aggregate_complete_of` (`LeanVM/Guest/EndRpm.lean`) composes with the
protocol's completeness in the random-permutation model: the honest prover's proof of that execution is rejected
with probability at most the bound of `Completeness`.
-/

namespace LeanVM.Guest.End

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Node
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open scoped ENNReal

@[expose] public section

/-- `main`'s header: the public input's two words. -/
abbrev hdrOf (d : Digest256) : E × E := ((publicInputOf d).word0, (publicInputOf d).word1)

/-! ## The budget -/

/-- A bound linear in the work: a constant and a coefficient per unit, and a charge per child by
its announced stack log and rate. -/
structure Linear where
  base : ℕ
  declared : ℕ
  coverage : ℕ
  rawXmss : ℕ
  rawSphincs : ℕ
  rawDa : ℕ
  rawDaRows : ℕ
  rawDaPad : ℕ
  children : ℕ
  childClaims : ℕ
  childShape : ℕ → ℕ → ℕ

/-- The bound at the work `u`. -/
def Linear.eval (l : Linear) (u : Work) : ℕ :=
  l.base + l.declared * u.declared + l.coverage * u.coverage + l.rawXmss * u.rawXmss +
    l.rawSphincs * u.rawSphincs + l.rawDa * u.rawDa + l.rawDaRows * u.rawDaRows +
    l.rawDaPad * u.rawDaPad + l.children * u.children + l.childClaims * u.childClaims +
    (u.childShapes.map fun p ↦ l.childShape p.1 p.2).sum

/-- **A size budget**: bounds on the words a run allocates and on the instructions of each opcode
it executes. -/
structure Budget where
  /-- The words allocated. -/
  words : Linear
  /-- The instructions of each opcode executed. -/
  instrs : Opcode → Linear

/-- `Execution.committedSize`'s formula for a run of the guest allocating `words` words, on
`2^logMem words` of memory, and executing `instrs op` instructions of each opcode `op`. -/
def sizeOf (words : ℕ) (instrs : Opcode → ℕ) : ℕ :=
  let height (op : Opcode) : ℕ := 2 ^ Nat.clog 2 (instrs op)
  let keccakHeight : ℕ := 2 ^ max (Nat.clog 2 (instrs .keccak)) 9
  3 * 2 ^ Memory.logMem words + 2 ^ guestProgram.logSize +
    13 * height .xor + 13 * height .mulNative + 7 * height .setConstant + 14 * height .deref +
    14 * height .jump + 28 * keccakHeight + 2 ^ 6 * keccakHeight

/-- The committed size of a run within the budget at the work `u`. -/
def Budget.size (b : Budget) (u : Work) : ℕ := sizeOf (b.words.eval u) fun op ↦ (b.instrs op).eval u

theorem logMem_mono {m n : ℕ} (h : m ≤ n) : Memory.logMem m ≤ Memory.logMem n :=
  max_le_max le_rfl (Nat.clog_mono_right 2 h)

theorem sizeOf_mono {w w' : ℕ} {i i' : Opcode → ℕ} (hw : w ≤ w') (hi : ∀ op, i op ≤ i' op) :
    sizeOf w i ≤ sizeOf w' i' := by
  have hh : ∀ op, 2 ^ Nat.clog 2 (i op) ≤ 2 ^ Nat.clog 2 (i' op) := fun op ↦
    Nat.pow_le_pow_right (by norm_num) (Nat.clog_mono_right 2 (hi op))
  have hk : 2 ^ max (Nat.clog 2 (i .keccak)) 9 ≤ 2 ^ max (Nat.clog 2 (i' .keccak)) 9 :=
    Nat.pow_le_pow_right (by norm_num) (max_le_max (Nat.clog_mono_right 2 (hi .keccak)) le_rfl)
  have hm : 2 ^ Memory.logMem w ≤ 2 ^ Memory.logMem w' :=
    Nat.pow_le_pow_right (by norm_num) (logMem_mono hw)
  dsimp only [sizeOf]
  have := hh .xor; have := hh .mulNative; have := hh .setConstant; have := hh .deref
  have := hh .jump
  omega

/-- **A budget's words within its size**: the memory alone commits `3` words per word. -/
theorem words_le_of_size {b : Budget} {u : Work} (h : b.size u ≤ 2 ^ 30) :
    b.words.eval u ≤ 2 ^ 28 := by
  have hm := Memory.le_two_pow_logMem (b.words.eval u)
  have : 3 * 2 ^ Memory.logMem (b.words.eval u) ≤ b.size u := by
    unfold Budget.size; dsimp only [sizeOf]; simp only [Nat.add_assoc]; exact Nat.le_add_right _ _
  have hlt : 2 ^ Memory.logMem (b.words.eval u) < 2 ^ 29 := by omega
  have hle : 2 ^ Memory.logMem (b.words.eval u) ≤ 2 ^ 28 :=
    Nat.pow_le_pow_right (by norm_num) (Nat.lt_succ_iff.mp ((Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt))
  omega

/-- The committed size of a run on `2^logMem n` words is `sizeOf n` at its counts. -/
theorem committedSize_eq_sizeOf {n : ℕ} (L : MemoryImage (Memory.logMem n)) (steps : ℕ) :
    (⟨_, L, steps⟩ : Execution guestProgram).committedSize =
      sizeOf n (⟨_, L, steps⟩ : Execution guestProgram).opcodeCount := rfl

/-! ## The statement -/

/-- **Completeness**, the statement: a witness of `NodeRelation` within the deployed limits, its
children's openings agreeing in the caps, and the node within the budget give a valid execution of the guest on the statement's digest within the
verifier's committed size. -/
def GuestComplete (budget : NodeStatement → NodeWitness → ℕ) : Prop :=
  ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ChildrenOk bytecode iv w → budget s w ≤ 2 ^ 30 →
    ∃ t : Execution guestProgram, ValidExecution guestProgram (publicInputOf (statementDigest iv s)) t ∧
      t.committedSize ≤ 2 ^ 30

/-- **Completeness within a linear budget**, the final statement's form. -/
abbrev GuestCompleteWithin (b : Budget) : Prop := GuestComplete fun s w ↦ b.size (work s w)

end
end LeanVM.Guest.End
