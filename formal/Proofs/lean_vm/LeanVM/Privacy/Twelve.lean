module

public import LeanVM.Privacy.LayerView

/-!
# The twelve consecutive layers of the executable reduction

A public reader starts from the incoming claim and takes one compact view per
layer. It passes the returned claim to the next layer. The result consists of
all the ordinary scalars and the claim for the opening. The lemma concerns the
layer script only. It does not draw the compact views or compare their laws.
-/

@[expose] public section

namespace LeanVM.Privacy.Coordinates

open LeanVM.Parameters LeanVM.Prover.KeccakGkr LeanVM.Protocol.Verifier

noncomputable section

/-- Public tests in order, indexed by the label of the first tape. -/
def validTapes : ℕ → List Tape → Prop
  | _, [] => True
  | d, u :: us => u.Good d ∧ validTapes (d + 1) us

/-- Measure successive labels at the claim supplied by the previous readout. -/
def measureAll (col : ℕ → K) : ℕ → KeccakClaim → List Tape → List LayerView
  | _, _, [] => []
  | d, c, u :: us =>
    let z := measure col d c u
    z :: measureAll col (d + 1) (read d c u z).2 us

/-- The reader sees only the incoming claim, tapes and compact views. -/
def readAll : ℕ → KeccakClaim → List Tape → List LayerView → List E × KeccakClaim
  | d, c, u :: us, z :: zs =>
    let head := read d c u z
    let tail := readAll (d + 1) head.2 us zs
    (head.1 ++ tail.1, tail.2)
  | _, c, _, _ => ([], c)

/-- A passing layer supplies a valid old point for the next one. -/
theorem next_ready {d : ℕ} {u : Tape} (h : u.Good d) (c : KeccakClaim) (z : LayerView) :
    Ready (read d c u z).2 (d + 1) := by
  refine ⟨h.1, ?_, fun e ↦ by omega⟩
  change u.packs.headD 0 ≠ 0
  have hl := h.1
  have hi := h.2.2.1
  generalize u.packs = xs at hl hi ⊢
  cases xs with
  | nil => contradiction
  | cons x xs => exact left_ne_zero_of_mul (hi x List.mem_cons_self)

/-- The script for an interval of layers agrees with the reconstructed messages. -/
theorem readAll_emits (col : ℕ → K) (us : List Tape) {c : KeccakClaim} {d : ℕ}
    (hc : Ready c d) (hu : validTapes d us) (hl : d + us.length ≤ 12) :
    let out := readAll d c us (measureAll col d c us)
    Emits (layersProve col 18 (List.range' d us.length) c) (us.flatMap Tape.draws)
      out.1 out.2 := by
  induction us generalizing c d with
  | nil => exact .done _
  | cons u us ih =>
    rw [validTapes] at hu
    rw [List.length_cons] at hl
    dsimp only [List.length_cons, List.flatMap_cons, measureAll, readAll]
    rw [List.range'_succ, layersProve]
    refine (read_emits col (by omega) hc hu.1).bind ?_
    exact ih (next_ready hu.1 c _) hu.2 (by omega)

/-- The actual twelve-label list used by `keccakProve`. This gives all scalars
of the layer portion and the last claim from the public decoder. -/
theorem twelve (col : ℕ → K) (c : KeccakClaim) (us : List Tape)
    (hc : Ready c 0) (hu : validTapes 0 us) (hl : us.length = 12) :
    let out := readAll 0 c us (measureAll col 0 c us)
    Emits (layersProve col 18 (List.range' 0 12) c) (us.flatMap Tape.draws) out.1 out.2 := by
  have h := readAll_emits col us hc hu (by omega)
  rwa [hl] at h

end

end LeanVM.Privacy.Coordinates
