/-
  LeanVM.Guest.ExecDecodable

  Every instruction of the guest program decodes: its operands are powers below `2^28`.
-/

module

public import LeanVM.Guest.Mode.InvCert
import LeanVM.Guest.Bytecode
import all LeanVM.Guest.Data.Functions
import LeanVM.Guest.B2C.KernelList

/-!
# The guest program decodes

`functions_offSmall`: every instruction of every guest function has its operands below `2^28`
(`offSmall`, one kernel walk over the functions' data). The padding does too, so every slot of the
program does (`offSmall_instructionAtPc`), and every slot decodes (`guest_decodable`), as
`execute_complete` asks.
-/

namespace LeanVM.Guest.Mode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest
open LeanVM.Prover.Exec

@[expose] public section

/-- `x < 2^28`, on the kernel's own comparison. -/
private noncomputable def lt28 (x : ℕ) : Bool := Nat.blt x (2 ^ 28)

/-- `offSmall` on the kernel's own comparisons, a `KECCAK`'s run by its last cell. -/
private noncomputable def offSmallR : OffsetInstruction → Bool
  | .xor a b c => lt28 a && lt28 b && lt28 c
  | .mul a b c => lt28 a && lt28 b && lt28 c
  | .set o _ _ => lt28 o
  | .deref a b c _ => lt28 a && lt28 b && lt28 c
  | .jump a b c => lt28 a && lt28 b && lt28 c
  | .keccak m0 m1 m2 m3 m4 m5 run b8 tok out _ _ =>
    lt28 m0 && lt28 m1 && lt28 m2 && lt28 m3 && lt28 m4 && lt28 m5 && lt28 (Nat.add run 1) &&
      lt28 b8 && lt28 tok && lt28 out

private theorem offSmall_of_offSmallR {ins : OffsetInstruction} (h : offSmallR ins = true) :
    offSmall ins = true := by
  cases ins
  case keccak =>
    simp only [offSmallR, offSmall, lt28, Nat.blt_eq, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, keccakMsgs, List.mem_map, List.mem_range, Nat.add_eq] at h ⊢
    refine ⟨⟨?_, h.1.2⟩, h.2⟩
    rintro _ ⟨c, hc, rfl⟩
    simp only [keccakMsgOff]
    split_ifs <;> omega
  all_goals simp_all [offSmallR, offSmall, lt28]

/-- **Every instruction of every guest function has its operands below `2^28`**, by one kernel
walk of the functions' chunks (`offSmallR`). -/
theorem functions_offSmall : Data.functions.all (fun f ↦ f.chunks.all (·.all offSmall)) = true := by
  have h : ListK.allK Data.functions
      (fun f ↦ ListK.allK f.chunks (fun c ↦ ListK.allK c offSmallR)) = true := by
    decide +kernel
  simp only [ListK.allK_eq, List.all_eq_true] at h ⊢
  exact fun f hf c hc ins hi ↦ offSmall_of_offSmallR (h f hf c hc ins hi)

theorem listElementOrDefault_of {α : Type} {p : α → Prop} {d : α} (hd : p d) :
    ∀ (l : List α) (n : ℕ), (∀ x ∈ l, p x) → p (listElementOrDefault l n d)
  | [], _, _ => hd
  | a :: _, 0, h => h a (List.mem_cons_self ..)
  | _ :: as, n + 1, h => listElementOrDefault_of hd as n fun x hx ↦ h x (List.mem_cons_of_mem _ hx)

theorem offSmall_instructionAt {f : CompiledFunction} (hf : f.chunks.all (·.all offSmall) = true)
    (i : ℕ) : offSmall (f.instructionAt i) = true := by
  unfold CompiledFunction.instructionAt
  refine listElementOrDefault_of (p := fun x ↦ offSmall x = true) (by decide) _ _ ?_
  refine listElementOrDefault_of (p := fun c ↦ ∀ x ∈ c, offSmall x = true) (fun _ h ↦ absurd h
    List.not_mem_nil) _ _ fun c hc ↦ ?_
  exact List.all_eq_true.mp (List.all_eq_true.mp hf c hc)

/-- **Every slot of a layout of such functions has its operands below `2^28`.** -/
theorem offSmall_instructionAtPc :
    ∀ (fns : List CompiledFunction), fns.all (fun f ↦ f.chunks.all (·.all offSmall)) = true →
      ∀ pc, offSmall (instructionAtPc fns pc) = true
  | [], _, _ => rfl
  | f :: fs, h, pc => by
    rw [List.all_cons, Bool.and_eq_true] at h
    unfold instructionAtPc
    split
    · exact offSmall_instructionAt h.1 _
    · exact offSmall_instructionAtPc fs h.2 pc

theorem isOff_of {a : ℕ} (h : a < 2 ^ 28) : IsOff (addressOfIndex a) := ⟨a, h, rfl⟩

/-- **An instruction whose operands are below `2^28` decodes.** -/
theorem decodable_of_offSmall {ins : OffsetInstruction} (h : offSmall ins = true) :
    Decodable ins.toLeanIsaInstruction := by
  cases ins with
  | xor a b c =>
    simp only [offSmall, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨isOff_of h.1.1, isOff_of h.1.2, isOff_of h.2⟩
  | mul a b c =>
    simp only [offSmall, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨isOff_of h.1.1, isOff_of h.1.2, isOff_of h.2⟩
  | set o k0 k1 =>
    simp only [offSmall, decide_eq_true_eq] at h
    exact isOff_of h
  | deref a b c mode =>
    simp only [offSmall, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨isOff_of h.1.1, isOff_of h.1.2, isOff_of h.2⟩
  | jump a b c =>
    simp only [offSmall, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨isOff_of h.1.1, isOff_of h.1.2, isOff_of h.2⟩
  | keccak m0 m1 m2 m3 m4 m5 run b8 tok out imm flags =>
    simp only [offSmall, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    refine ⟨fun c ↦ ?_, isOff_of h.1.2, isOff_of h.2⟩
    rw [keccakMessageOffset_gpow]
    refine isOff_of (h.1.1 _ ?_)
    exact List.mem_map.mpr ⟨c.val, List.mem_range.mpr c.isLt, rfl⟩

/-- **Every instruction of the guest program decodes.** -/
theorem guest_decodable : ∀ i, Decodable (guestProgram.instructions i) := by
  rw [guestProgram_eq]
  exact fun i ↦ decodable_of_offSmall (offSmall_instructionAtPc _ functions_offSmall i.val)

end

end LeanVM.Guest.Mode
