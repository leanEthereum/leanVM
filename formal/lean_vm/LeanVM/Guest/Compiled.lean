/-
  LeanVM.Guest.Compiled

  The guest's code as the compiler lays it out: compiled functions, in chunks, assembled into a
  program. A notion of the proofs, not of the statement, which reads the guest's code as one list
  (`Statement/LeanVmGuest.lean`, `guestProgram`).
-/

module

public import Statement.LeanIsa
public import LeanVM.Guest.Offset
public import Mathlib.Data.Nat.Notation

namespace LeanVM.Guest

open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-- The instructions per chunk of a compiled function's code. -/
def chunkSize : ℕ := 2048

/-- Element `n` of a list, `fallback` past its end; structural, for the kernel. -/
def listElementOrDefault {α : Type} : List α → ℕ → α → α
  | [], _, fallback => fallback
  | a :: _, 0, _ => a
  | _ :: as, n + 1, fallback => listElementOrDefault as n fallback

/-- `listElementOrDefault` by the recursors (`elemR_eq`), for a kernel check: a step of `List.rec` and one of
`Nat.rec` per entry before `n`, where the kernel reduces `listElementOrDefault` through its structural recursion.
Compiled code runs `listElementOrDefault` (`elemR_csimp`). -/
noncomputable def elemR {α : Type} (l : List α) (n : ℕ) (fallback : α) : α :=
  List.rec (motive := fun _ ↦ ℕ → α) (fun _ ↦ fallback) (fun a _ r n ↦ Nat.rec (motive := fun _ ↦ α) a (fun m _ ↦ r m) n) l n

theorem elemR_eq {α : Type} : ∀ (l : List α) (n : ℕ) (fallback : α), elemR l n fallback = listElementOrDefault l n fallback
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: l, n + 1, d => elemR_eq l n d

@[csimp] theorem elemR_csimp : @elemR = @listElementOrDefault := by
  funext α l n d
  exact elemR_eq l n d

theorem elemR_getD {α : Type} : ∀ (l : List α) (n : ℕ) (fallback : α), elemR l n fallback = l.getD n fallback
  | [], _, _ => by simp [elemR]
  | _ :: _, 0, _ => by rw [List.getD_cons_zero]; rfl
  | x :: l, n + 1, d => by
    rw [List.getD_cons_succ, ← elemR_getD l n d]
    rfl

/-- A compiled function: its name (`f__L…` for a specialization), entry pc, number of
instructions, and code in chunks of `chunkSize` instructions (the last shorter). -/
structure CompiledFunction where
  /-- Its name, for a reader of the generated data. -/
  name : String
  /-- The pc of its first instruction. -/
  entryPc : ℕ
  /-- Its number of instructions. -/
  instructionCount : ℕ
  /-- Its code, in chunks of `chunkSize` instructions. -/
  chunks : List (List OffsetInstruction)

/-- The instruction at offset `i`, the padding past the end. -/
def CompiledFunction.instructionAt (f : CompiledFunction) (i : ℕ) : OffsetInstruction :=
  listElementOrDefault (listElementOrDefault f.chunks (i / chunkSize) []) (i % chunkSize) .padding

/-- The instruction at pc `pc` of the functions `functions`, the padding outside them: the first
function whose end exceeds `pc` holds it. It reads the functions as laid out one after another
(`Code.lean`'s `consecutive`, decided for the guest in `Bytecode.lean`). -/
def instructionAtPc : List CompiledFunction → ℕ → OffsetInstruction
  | [], _ => .padding
  | f :: fs, pc => if pc < f.entryPc + f.instructionCount then f.instructionAt (pc - f.entryPc) else
      instructionAtPc fs pc

/-- The program of `2^logSize` slots holding the functions `functions`, padded. -/
def assemble (functions : List CompiledFunction) (logSize : ℕ)
    (logSize_le : logSize ≤ maxLogBytecode) : LeanIsaProgram :=
  ⟨logSize, logSize_le, fun i ↦ (instructionAtPc functions i).toLeanIsaInstruction⟩

/-- `listElementOrDefault` is `List.getD`. -/
theorem listElementOrDefault_eq {α : Type} : ∀ (l : List α) (n : ℕ) (d : α),
    listElementOrDefault l n d = l.getD n d
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: l, n + 1, d => listElementOrDefault_eq l n d

end

end LeanVM.Guest
