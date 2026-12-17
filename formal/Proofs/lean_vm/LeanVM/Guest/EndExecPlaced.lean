/-
  LeanVM.Guest.EndExecPlaced

  A placed write's fresh cells on the reference: the frame walk's premise `CoreMode.PlacedZ` from the reference's
  words of the cells the walk does not know written.
-/

module

public import LeanVM.Guest.EndExecDefs
public import LeanVM.Guest.Memory.PlacedBytes
public import LeanVM.Guest.CoreMode.FramePass
import LeanVM.Prover.ExecuteOp

/-!
# The placed writes' fresh cells

A placed `KECCAK` merges its value into its cells as they are, zero where not written. On the reference, a cell
the executor has written holds the reference's word (`Agree`); one it has not is one the frame walk does not know
written there (`CoreMode.KnownW`, `CoreMode.knownW_false_of_unwritten`), whose reference word must be zero past the
value (`PlacedZeroRef`, from the honest memory). `placedZAll_of`: then the walk's premise `PlacedZAll` holds
(`Memory.placed_bytes_ok`).
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Core LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Prover.Exec

@[expose] public section

/-- **A placed write's cells the frame walk does not know written are zero past its value on the reference**: at
each state of the run at an offset of a function on the core route whose instruction is a placed `KECCAK`. -/
def PlacedZeroRef (Ks : List Mode.Cert) (X : Ref → St → Prop) : Prop :=
  ∀ r, r.Ok → ∀ K ∈ Ks, ∀ Cf, CoreMode.CfOk Cf → Cf.frame.entry = K.F.entry → ∀ s i, OnRun X r s →
    i < K.code.length → s.pc = K.F.entry + i → CoreMode.FrameAcc Cf.frame K.code →
    ∀ m0 m1 m2 m3 tail b8 cap out x0 x1 f c,
      K.code[i]? = some (.keccak m0 m1 m2 m3 tail b8 cap out x0 x1 f) → f.place = some c →
      ∀ j < placedCells c, CoreMode.KnownW Cf.frame K.code i (out + j) = false →
        PastZero c.val j (refMem r.img (s.fp + (out + j)))

/-- **The frame walk's premise on the placed writes**, from the reference's fresh cells. -/
theorem placedZAll_of {Ks : List Mode.Cert} {X : Ref → St → Prop} (h : PlacedZeroRef Ks X) :
    PlacedZAll Ks X := by
  intro r hr K hK Cf hCf he s i hY hi hpc hacc m0 m1 m2 m3 tail b8 cap out x0 x1 f hcode s' hfp hag hun c hc
  have hwr : f.written = placedCells c := by simp [KeccakFlagBits.written, hc]
  have hpr : ∀ j < placedCells c,
      PriorOk c.val j (s'.mem.peek (s'.fp + (out + j))) (refMem r.img (s'.fp + (out + j))) := by
    intro j hj
    cases hw : s'.mem.written (s'.fp + (out + j))
    · refine Or.inr ⟨?_, ?_⟩
      · simp only [Mem.written, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hw
        simp [Mem.peek, hw]
      · rw [hfp] at hw ⊢
        exact h r hr K hK Cf hCf he s i hY hi hpc hacc m0 m1 m2 m3 tail b8 cap out x0 x1 f c hcode hc j hj
          (hun j (hwr ▸ hj) hw)
    · obtain ⟨v, hv⟩ := Mem.get_of_written hw
      exact Or.inl (by rw [Mem.peek_of_get hv, hag.get _ _ hv])
  have := placed_bytes_ok (a := fun j ↦ refMem r.img (s'.fp + (out + j)))
    (a' := fun j ↦ s'.mem.peek (s'.fp + (out + j))) hpr
  dsimp only
  rw [List.flatMap_map, List.flatMap_map]
  exact this

end

end LeanVM.Guest.EndExec
