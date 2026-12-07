/-
  LeanVM.Guest.DecodeR.BytesFast

  The walk of the verifier's skeleton, each phase's nodes visited once.
-/

module

public import LeanVM.Guest.DecodeR.Bytes
public import LeanVM.Protocol.OpenDecodeFast

/-!
# The walk, a pass a level

`skelBytesF` is `skelBytes` with a phase's bytes computed a level at a time (`prunedOfOpeningsF`):
**`skelBytesF_eq`**, and `decoderBytesF_eq` for the deferring verifier's walk.
-/

@[expose] public section

namespace LeanVM.Guest.DecodeR

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Guest.B1

/-- **The proof's bytes along a skeleton, a pass a level** (`skelBytes`). -/
def skelBytesF :
    List Op → List (Digest256 × ℕ × ℕ × ℕ) → List E → List (List Opening) → Bytes × Bytes
  | [], _, _, _ => ([], [])
  | .read :: sk, roots, x :: xs, os =>
    (x.toBytes ++ (skelBytesF sk roots xs os).1, (skelBytesF sk roots xs os).2)
  | .sample :: sk, roots, xs, os => skelBytesF sk roots xs os
  | .grind _ :: sk, roots, n :: xs, os =>
    (n.toBytes ++ (skelBytesF sk roots xs os).1, (skelBytesF sk roots xs os).2)
  | .commit h w r :: sk, roots, x0 :: x1 :: xs, os =>
    (x0.toBytes ++ x1.toBytes ++
        (skelBytesF sk (roots ++ [(digestFromHalves (x0, x1), h, w, r)]) xs os).1,
      (skelBytesF sk (roots ++ [(digestFromHalves (x0, x1), h, w, r)]) xs os).2)
  | .query i _ _ :: sk, roots, xs, phase :: os => match roots[i]? with
    | some (_, h, _, r) =>
      ((skelBytesF sk roots xs os).1, (skelBytesF sk roots xs os).2 ++ prunedOfOpeningsF h r phase)
    | none => ([], [])
  | _, _, _, _ => ([], [])

/-- **The walk a pass a level is the walk.** -/
theorem skelBytesF_eq (H : Bytes → Digest256) : ∀ (sk : List Op)
    (roots : List (Digest256 × ℕ × ℕ × ℕ)) (xs : List E) (os : List (List Opening)),
    skelBytesF sk roots xs os = skelBytes H sk roots xs os := by
  intro sk
  induction sk with
  | nil => intro roots xs os; rw [skelBytesF, skelBytes]
  | cons op sk ih =>
    intro roots xs os
    cases op with
    | read =>
      rcases xs with _ | ⟨x, xs⟩
      · simp [skelBytesF, skelBytes]
      · rw [skelBytesF, skelBytes, ih]
    | sample => rw [skelBytesF, skelBytes, ih]
    | grind bits =>
      rcases xs with _ | ⟨x, xs⟩
      · simp [skelBytesF, skelBytes]
      · rw [skelBytesF, skelBytes, ih]
    | commit ht w r =>
      rcases xs with _ | ⟨x0, _ | ⟨x1, xs⟩⟩
      · simp [skelBytesF, skelBytes]
      · simp [skelBytesF, skelBytes]
      · rw [skelBytesF, skelBytes, ih]
    | query i depth count =>
      rcases os with _ | ⟨phase, os⟩
      · simp [skelBytesF, skelBytes]
      · rw [skelBytesF, skelBytes]
        rcases roots[i]? with _ | ⟨root, ht, w, r⟩
        · rfl
        · dsimp only
          rw [prunedOfOpeningsF_eq H root, ih]

/-- `decoderBytes`, a pass a level. -/
def decoderBytesF (bytecode : List K) (xs : List E) (os : List (List Opening)) : Bytes :=
  (skelBytesF (decoderSkel bytecode xs) [] xs os).1 ++
    (skelBytesF (decoderSkel bytecode xs) [] xs os).2

theorem decoderBytesF_eq (bytecode : List K) (xs : List E) (os : List (List Opening)) :
    decoderBytesF bytecode xs os = decoderBytes bytecode xs os := by
  rw [decoderBytesF, decoderBytes, skelBytesF_eq keccak256]

end LeanVM.Guest.DecodeR

end
