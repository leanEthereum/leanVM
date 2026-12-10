/-
  LeanVM.Guest.CoreMode.KeccakOut

  Every `KECCAK` of the guest program writes a cell of its output run.
-/

module

public import LeanVM.Prover.ExecuteSound
public import Statement.LeanVmGuest
public import LeanVM.Guest.Code
public import LeanVM.Guest.Data.Functions
import LeanVM.Guest.Bytecode
import all LeanVM.Guest.Data.Functions
import LeanVM.Guest.B2C.KernelList

/-!
# The guest's `KECCAK`s write their output runs

`functions_outWritten`: every `KECCAK` of every guest function sets `st`, `w0` or `w1` (a stream write sets both),
by one kernel walk of the functions' chunks. The padding is no `KECCAK`, so every slot of the program passes
(`outWritten_instructionAtPc`), and every `KECCAK` the executor decodes from the guest program writes a cell of its
output run (`keccakOut_guest`), which its reference step reads.
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest

@[expose] public section

/-- A `KECCAK` writes a cell of its output run (`st`, `w0` or `w1`); any other instruction passes. -/
noncomputable def outWritten : OffsetInstruction → Bool
  | .keccak _ _ _ _ _ _ _ _ _ _ _ f => f.st || f.w0 || f.w1
  | _ => true

/-- **Every `KECCAK` of every guest function writes a cell of its output run**, by one kernel walk of the
functions' chunks. -/
theorem functions_outWritten : Data.functions.all (fun f ↦ f.chunks.all (·.all outWritten)) = true := by
  have h : ListK.allK Data.functions
      (fun f ↦ ListK.allK f.chunks (fun c ↦ ListK.allK c outWritten)) = true := by
    decide +kernel
  simpa only [ListK.allK_eq] using h

private theorem listElementOrDefault_of {α : Type} {p : α → Prop} {d : α} (hd : p d) :
    ∀ (l : List α) (n : ℕ), (∀ x ∈ l, p x) → p (listElementOrDefault l n d)
  | [], _, _ => hd
  | a :: _, 0, h => h a (List.mem_cons_self ..)
  | _ :: as, n + 1, h => listElementOrDefault_of hd as n fun x hx ↦ h x (List.mem_cons_of_mem _ hx)

theorem outWritten_instructionAt {f : CompiledFunction} (hf : f.chunks.all (·.all outWritten) = true) (i : ℕ) :
    outWritten (f.instructionAt i) = true := by
  unfold CompiledFunction.instructionAt
  refine listElementOrDefault_of (p := fun x ↦ outWritten x = true) rfl _ _ ?_
  refine listElementOrDefault_of (p := fun c ↦ ∀ x ∈ c, outWritten x = true) (fun _ h ↦ absurd h
    List.not_mem_nil) _ _ fun c hc ↦ ?_
  exact List.all_eq_true.mp (List.all_eq_true.mp hf c hc)

/-- **Every slot of a layout of such functions writes a cell of its output run**, if a `KECCAK`. -/
theorem outWritten_instructionAtPc :
    ∀ (fns : List CompiledFunction), fns.all (fun f ↦ f.chunks.all (·.all outWritten)) = true →
      ∀ pc, outWritten (instructionAtPc fns pc) = true
  | [], _, _ => rfl
  | f :: fs, h, pc => by
    rw [List.all_cons, Bool.and_eq_true] at h
    unfold instructionAtPc
    split
    · exact outWritten_instructionAt h.1 _
    · exact outWritten_instructionAtPc fs h.2 pc

/-- **Every `KECCAK` the executor decodes from the guest program writes a cell of its output run**: under `st`, `w0`
or `w1`. -/
theorem keccakOut_guest : ∀ (adv : Prover.Exec.Advice) (C : Prover.Exec.Ctx),
    Prover.Exec.Ctx.of guestProgram adv = .ok C →
    ∀ (pc : ℕ) (ins : Array ℕ) (out : ℕ) (imm : K) (f : KeccakFlags),
      C.ops[pc]? = some (.keccak ins out imm f) → (f.st || f.w0 || f.w1) = true := by
  intro adv C hC pc ins out imm f hop
  obtain ⟨hsize, hdec⟩ := Prover.Exec.ctx_of_spec hC
  obtain ⟨hpc, hop'⟩ := Array.getElem?_eq_some_iff.mp hop
  have hpc2 : pc < 2 ^ guestProgram.logSize := hsize ▸ hpc
  have hO := hdec pc hpc2 hpc
  rw [hop'] at hO
  have key : ∀ (P : LeanIsaProgram), P = assemble Data.functions 19 (by decide) → ∀ i : Fin (2 ^ P.logSize),
      P.instructions i = (instructionAtPc Data.functions i.val).toLeanIsaInstruction := by
    intro P hP i; subst hP; rfl
  rw [key _ guestProgram_eq ⟨pc, hpc2⟩] at hO
  have hw := outWritten_instructionAtPc _ functions_outWritten pc
  generalize instructionAtPc Data.functions pc = oi at hO hw
  cases oi <;> simp only [OffsetInstruction.toLeanIsaInstruction, Prover.Exec.OpOf] at hO
  obtain ⟨-, rfl, -⟩ := hO
  simpa [outWritten] using hw

end

end LeanVM.Guest.CoreMode
