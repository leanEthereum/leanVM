module

public import ProverAsm.Model.Orch.End
public import Common.Lanes

/-!
# The public input's words and the statement's digest

The Rust holds the public input as two `F192` halves (`[F192; 2]`); the statement as the digest of
its four lanes (`publicInputDigest`). `prove_execution` seeds the transcript with
`Digest(public_input_bytes(&public_input)).words()`, and its claims read the halves:

* `digestWords_publicInputBytes`: the words of `public_input_bytes` are the halves' low limbs;
* `digestHalves_digestWords`: a digest's halves (`digestHalves`, the form the claims read) are the
  Rust's halves, whose top limbs are zero (`public_input_bytes`' assertion);
* `digestWords_publicInput`, `digestHalves_publicInputDigest`: for the halves of a statement's
  public input (`PublicInput.word0`, `word1`), the words are `publicInputDigest` and its halves
  are the halves;
* `specProve_eq_runScript_halves`: `specProve_eq_runScript` with the Rust's halves, the seed and
  the verifier's statement taken from `public_input_bytes`' words as `prove_execution` takes them.
-/

namespace ProverAsm.Model.Orch

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash

@[expose] public section

/-- **`public_input_bytes`** (`cpu/mod.rs`): the two low limbs of each half, each as its eight
little-endian bytes. The Rust asserts that each half's top limb is zero. -/
def publicInputBytes (publicInput : E × E) : List UInt8 :=
  [publicInput.1.c0, publicInput.1.c1, publicInput.2.c0, publicInput.2.c1].flatMap
    fun k ↦ wordBytes k.lane

/-- **`Digest::words`** (`verifier/src/hash.rs`): the four little-endian words of a digest's
bytes, word `i` from byte `8i`. -/
def digestWords (bytes : List UInt8) : Digest256 :=
  Vector.ofFn fun i : Fin 4 ↦ LeanVM.RpmVcv.bytesLane (bytes.drop (8 * i.val))

private theorem drop_wordBytes (w : UInt64) (rest : List UInt8) :
    (wordBytes w ++ rest).drop 8 = rest := by
  rw [List.drop_append_of_le_length (by rw [LeanVM.RpmVcv.wordBytes_len]),
    List.drop_eq_nil_of_le (by rw [LeanVM.RpmVcv.wordBytes_len]), List.nil_append]

theorem digestWords_publicInputBytes (publicInput : E × E) :
    digestWords (publicInputBytes publicInput) =
      #v[publicInput.1.c0.lane, publicInput.1.c1.lane, publicInput.2.c0.lane,
        publicInput.2.c1.lane] := by
  simp only [digestWords, publicInputBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  ext i hi
  simp only [Vector.getElem_ofFn]
  match i, hi with
  | 0, _ => exact LeanVM.RpmVcv.bytesLane_wordBytes_append _ _
  | 1, _ => rw [show 8 * 1 = 8 from rfl, drop_wordBytes]
            exact LeanVM.RpmVcv.bytesLane_wordBytes_append _ _
  | 2, _ => rw [show 8 * 2 = 8 + 8 from rfl, ← List.drop_drop, drop_wordBytes, drop_wordBytes]
            exact LeanVM.RpmVcv.bytesLane_wordBytes_append _ _
  | 3, _ => rw [show 8 * 3 = 8 + (8 + 8) from rfl, ← List.drop_drop, ← List.drop_drop,
              drop_wordBytes, drop_wordBytes, drop_wordBytes, ← List.append_nil (wordBytes _)]
            exact LeanVM.RpmVcv.bytesLane_wordBytes_append _ []

/-- **The halves of the seeded words are the Rust's halves**, whose top limbs are zero. -/
theorem digestHalves_digestWords (publicInput : E × E) (h₁ : publicInput.1.c2 = 0)
    (h₂ : publicInput.2.c2 = 0) :
    digestHalves (digestWords (publicInputBytes publicInput)) = publicInput := by
  obtain ⟨⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩⟩ := publicInput
  simp only at h₁ h₂
  subst h₁ h₂
  rw [digestWords_publicInputBytes]
  rfl

/-- The halves of a statement's public input are seeded as its digest. -/
theorem digestWords_publicInput (input : PublicInput) :
    digestWords (publicInputBytes (input.word0, input.word1)) = publicInputDigest input := by
  rw [digestWords_publicInputBytes]
  rfl

/-- A statement's digest's halves are its public input's halves. -/
theorem digestHalves_publicInputDigest (input : PublicInput) :
    digestHalves (publicInputDigest input) = (input.word0, input.word1) := rfl

/-- **The specification's prover runs `prove_execution` on the Rust's public input**: on the halves
`(word0, word1)` of the statement's public input, the transcript is seeded, and the verifier run,
with the words of `public_input_bytes` (`ProverState::new`'s second argument). -/
theorem specProve_eq_runScript_halves {T : Types} (C : Callees T) {m : Type → Type} [Monad m]
    (F : KeccakState → m KeccakState) {prog : LeanIsaProgram} {input : PublicInput}
    {t : LeanVM.Semantics.Execution prog} {W : LeanVM.Prover.Witness} {ρ : Nat}
    (hW : LeanVM.Prover.witness? prog input t = some W) (hρ : 1 ≤ ρ ∧ ρ ≤ 4) {logBytecode : Nat}
    {program : T.Program} {w : Witness T} {busOf : LeanVM.Protocol.Verifier.BusResult → BusProof}
    (h : Contracts C logBytecode program w W ρ busOf) :
    let pi := (input.word0, input.word1)
    LeanVM.Prover.prove F prog input t ρ =
      LeanVM.Protocol.Verifier.spongeSeedWith F (bytecodeWords prog)
          (digestWords (publicInputBytes pi)) >>= fun s ↦
        LeanVM.Prover.runScript F
          (LeanVM.Protocol.Verifier.verifyExecution LeanVM.Protocol.Verifier.computedBytecodeValue
            (bytecodeWords prog) (digestWords (publicInputBytes pi)))
          (proveScript C logBytecode program w pi ρ) s := by
  intro pi
  rw [digestWords_publicInput, specProve_eq_runScript C F hW hρ h, digestHalves_publicInputDigest]

end

end ProverAsm.Model.Orch
