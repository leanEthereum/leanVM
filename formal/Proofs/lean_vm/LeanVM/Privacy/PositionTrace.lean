module

public import LeanVM.Privacy.Recover
public import LeanVM.Prover.Keccak.Reduction
public import LeanVM.Protocol.Keccak.LayerSum

/-!
# Position rounds of the executable prover

For a public list of challenges and optional roots, run `posRound` and `posFold`.
Given the claim at the cut, the retained powers recover the original scalar sequence
and the incoming claim. The array at the cut can determine the remaining rounds.
Each omitted linear coefficient requires a nonzero root in the translated variable.
-/

@[expose] public section

namespace LeanVM.Privacy.Coordinates

open LeanVM.Parameters LeanVM.Prover LeanVM.Prover.KeccakGkr
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr

noncomputable section

/-- A root is required only when the corresponding first power is omitted. -/
def Roots (κ : E) : PosState → List (E × Option E) → Prop
  | _, [] => True
  | st, (x, root) :: rest =>
    (∀ ρ ∈ root, ρ ≠ 0 ∧ polyEval (posRound κ st) (x + ρ) = 0) ∧
      Roots κ (posFold st x) rest

/-- Retained translated coefficients up to the cut. -/
def posPackets (κ : E) : PosState → List (E × Option E) → List Packet
  | _, [] => []
  | st, (x, root) :: rest =>
    shifted x root (posRound κ st) :: posPackets κ (posFold st x) rest

/-- The ordinary transmitted positions, without using the optional roots. -/
def posWires (κ : E) : PosState → List E → List E
  | _, [] => []
  | st, x :: xs => wire none (posRound κ st) ++ posWires κ (posFold st x) xs

/-- All the translated coefficients together reconstruct the ordinary wire data.
The final evaluation may come from the retained table at any cut. -/
theorem recover_pos {T : States} {P : ℕ} {s : E} {w c pre : List E} {st : PosState}
    (ds : List (E × Option E)) (h : PosInv T P s w c pre st)
    (hlen : pre.length + ds.length ≤ 11) (hz : Roots (kappaAt s) st ds) :
    recover (posPackets (kappaAt s) st ds) (FX T P s w c (pre ++ ds.map Prod.fst)) =
      (FX T P s w c pre, posWires (kappaAt s) st (ds.map Prod.fst)) := by
  induction ds generalizing pre st with
  | nil => simp [posPackets, posWires, recover]
  | cons d ds ih =>
    obtain ⟨x, root⟩ := d
    rw [Roots] at hz
    rw [List.length_cons] at hlen
    have hl : pre.length < 11 := by omega
    have tail := ih (posInv_fold h hl x) (by simp; omega) hz.2
    have head := restore_shifted x root _ (length_posRound (kappaAt s) st) hz.1
    have he := posRound_eval h hl
    have split := (FX_plainFamily P s w (fun _ : Unit ↦ T) c () pre hl).2
    rw [he 0, he 1, he x, ← split] at head
    rw [List.append_assoc, List.singleton_append] at tail
    simp only [posPackets, List.map_cons, recover, tail, head, posWires]

/-- A list with every cubic power retained has no root obligations. -/
theorem roots_none (κ : E) (st : PosState) (xs : List E) :
    Roots κ st (xs.map fun x ↦ (x, none)) := by
  induction xs generalizing st with
  | nil => trivial
  | cons x xs ih => simp [Roots, ih]

end

end LeanVM.Privacy.Coordinates
