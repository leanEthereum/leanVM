/-
  LeanVM.Guest.Fast.KeccakRan

  A signature check's command whose `KECCAK` ran holds with its step's hinted value.
-/

module

public import LeanVM.Guest.B1.Sig.WotsRef
public import LeanVM.Guest.Logic
import LeanVM.Semantics.Lemmas

/-!
# A command that ran

`KeccakRan prog L free pc fp ρ c`: the instruction at `g^pc` is the offset-form `KECCAK` with the
command `c`'s immediate and flags, the run reaches it at `fp` and halts after it, and the cells it
reads and writes hold the command's words at `ρ`. `cmdFits_of_ran`: then the command holds with the
hinted value at `(g^pc, fp)` (`CmdFits`), the value `executeWith` checked the step with.
-/

namespace LeanVM.Guest.Fast

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Ref LeanVM.Guest.B1.Sig

@[expose] public section

/-- A halting step from a fetched non-`JUMP` instruction holds. -/
theorem holds_of_reached {κ : ℕ} {prog : LeanIsaProgram} {L : MemoryImage κ}
    {free : Registers K → Vector UInt8 18} {pc k : ℕ} {fp : K} {ins : OffsetInstruction}
    (hf : prog.fetch (addressOfIndex pc) = some ins.toLeanIsaInstruction) (hj : ins.isJump = false)
    (h : SafeReached prog L free (k + 1) ⟨addressOfIndex pc, fp⟩) : Holds L free pc fp ins := by
  obtain ⟨-, r, hr, -⟩ := safe_succ_iff.mp h.1
  rw [step_of_fetch_eq_some hf] at hr
  exact ((execute_iff_holds hj).mp hr).1

/-- **A `KECCAK` ran at `(g^pc, fp)` as the command `c`**: the instruction there is the offset-form
`KECCAK` with the command's immediate and flags, reached on a run that halts after it, its read
cells hold the command's read words, and its output cells its output words (two under a stream
write, which writes both). -/
def KeccakRan {X : Type} {κ : ℕ} (prog : LeanIsaProgram) (L : MemoryImage κ)
    (free : Registers K → Vector UInt8 18) (pc : ℕ) (fp : K) (ρ : X → E) (c : Cmd X) : Prop :=
  match c with
  | .keccak ins outs imm flags =>
    ∃ (k m0 m1 m2 m3 m4 m5 run b8 cap out : ℕ),
      prog.fetch (addressOfIndex pc) =
        some (OffsetInstruction.keccak m0 m1 m2 m3 m4 m5 run b8 cap out imm flags).toLeanIsaInstruction ∧
      SafeReached prog L free (k + 1) ⟨addressOfIndex pc, fp⟩ ∧
      (∀ c : Fin 13, flags.unread c = false → ∀ w,
        L.read (fp * addressOfIndex (keccakInOff m0 m1 m2 m3 m4 m5 run b8 cap c.val)) = some w →
          w = (ins.map (Tm.eval ρ)).getD c.val 0) ∧
      (flags.st = true → ∀ n < 13, ∀ w, L.read (fp * addressOfIndex (out + n)) = some w →
        w = (outs.map (Tm.eval ρ)).getD n 0) ∧
      ((flags.sw.isSome || flags.w0) = true → ∀ w, L.read (fp * addressOfIndex out) = some w →
        w = (outs.map (Tm.eval ρ)).getD 0 0) ∧
      ((flags.sw.isSome || flags.w1) = true → ∀ w, L.read (fp * addressOfIndex (out + 1)) = some w →
        w = (outs.map (Tm.eval ρ)).getD 1 0) ∧
      (flags.sw.isNone || flags.w1) = true
  | _ => False

/-- **A command that ran holds with its step's hinted value.** -/
theorem cmdFits_of_ran {X : Type} {κ : ℕ} {prog : LeanIsaProgram} {L : MemoryImage κ}
    {free : Registers K → Vector UInt8 18} {pc : ℕ} {fp : K} {ρ : X → E} {c : Cmd X}
    (h : KeccakRan prog L free pc fp ρ c) : CmdFits ρ c (free ⟨addressOfIndex pc, fp⟩) := by
  cases c with
  | keccak ins outs imm flags =>
    obtain ⟨k, m0, m1, m2, m3, m4, m5, run, b8, cap, out, hf, hs, hin, hst, h0, h1, hsw⟩ := h
    obtain ⟨cells, hr, input, hinp, hw⟩ := holds_of_reached hf rfl hs
    have hc : Core.cellsOf flags (ins.map (Tm.eval ρ)) = cells := by
      funext c
      have hrc := hr c
      unfold Core.cellsOf Core.cells13
      split_ifs at hrc ⊢ with hu
      · exact hrc.symm
      · exact (hin c (by simpa using hu) _ hrc).symm
    refine ⟨input, hc ▸ hinp, ?_⟩
    unfold KeccakWritesAt at hw
    unfold Core.KeccakWrites
    cases hst' : flags.st
    · simp only [hst', Bool.false_eq_true, ↓reduceIte] at hw ⊢
      cases hs' : flags.sw with
      | some c =>
        rw [hs'] at hw
        obtain ⟨a, ha, b, hb, hab⟩ := hw
        rw [← h0 (by simp [hs']) a ha, ← h1 (by simp [hs']) b hb]
        exact hab
      | none =>
        rw [hs'] at hw
        refine ⟨fun hw0 ↦ ?_, fun hw1 ↦ ?_⟩
        · exact (h0 (by simp [hw0]) _ (hw.1 hw0)).symm
        · exact (h1 (by simp [hw1]) _ (hw.2 hw1)).symm
    · simp only [hst', ↓reduceIte] at hw ⊢
      intro c
      exact (hst hst' c.val c.isLt _ (hw c)).symm
  | _ => exact h.elim

end
end LeanVM.Guest.Fast
