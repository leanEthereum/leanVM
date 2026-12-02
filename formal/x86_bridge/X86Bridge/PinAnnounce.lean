module

public import X86Bridge.PinMoves

/-!
# P5: `ProverState::new` and the announcement

* `seed_rel`: `ProverState::new(iv, public_input)` (`Prove2Model.seed`) holds `formal/`'s seed state
  (`PState.init` of the permuted `seedInput`), given the IV's and the statement's words are the digests'.
* `match_sendAll`: sends of scalars `xs` match a verifier program that reads their values and returns `a`
  (`ReadsTo`), beside the script's sends of those values. The announcement is its instance: the model sends
  `announce(log_mem, rows, rate)`, `formal/`'s verifier reads `Witness.announce` and returns the layout and the rate.
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover
open LeanVM.Protocol.Verifier (spongeSeedWith fiatShamirIvWith)
open LeanVM.FvEntry.Phases (PState)
open X86Bridge.Hash (kf fsOfT fsNew)
open X86Bridge.BatchAD (vE)
open X86.Model (V)
open X86.Pilot.ProverTr (T stT)
open X86.Pilot.StackOpenModel (Mv PS)

/-! ## The seed -/

/-- `ProverState::new`'s Fiat-Shamir state is `fsNew` of its words. -/
theorem seed_fs (iv pw : List (BitVec 64)) :
    fsOfT (X86.Pilot.Prove2Model.seed iv pw).t none = fsNew (fun j => iv.getD j 0) (fun j => pw.getD j 0) := by
  refine X86.Pilot.SampleVecModel.Fs.ext ?_ rfl rfl
  show stT (X86.Pilot.Prove2Model.seed iv pw).t = X86.Pilot.SampleVecModel.zeroRate
    (X86.Model.Keccak.keccakF1600 (X86Bridge.Hash.seedW (fun j => iv.getD j 0) (fun j => pw.getD j 0)))
  unfold X86.Pilot.Prove2Model.seed stT X86.Pilot.SampleVecModel.zeroRate
  dsimp only
  refine congrArg Vector.ofFn (funext fun j => ?_)
  by_cases hj : j.val < 16
  · simp only [hj, ↓reduceIte]
    rfl
  · simp only [hj, ↓reduceIte, UInt64.ofBitVec_toBitVec]
    rfl

/-- **`ProverState::new` holds the seed's state**: the IV's words `iv` and the statement's `pw` those of the digests
`div` and `dpu`. -/
theorem seed_rel (iv pw : List (BitVec 64)) (div dpu : LeanVM.Protocol.Digest)
    (hiv : ∀ j < 4, div[j]! = UInt64.ofBitVec (iv.getD j 0)) (hpu : ∀ j < 4, dpu[j]! = UInt64.ofBitVec (pw.getD j 0)) :
    Rel (X86.Pilot.Prove2Model.seed iv pw) (PState.init (keccakF1600 (seedInput div dpu))) := by
  refine ⟨?_, Nat.zero_le _⟩
  show X86Bridge.Transcript.PRel (fsOfT (X86.Pilot.Prove2Model.seed iv pw).t none) [] _
  rw [seed_fs]
  exact ⟨X86Bridge.Hash.fsNew_rel _ _ div dpu hiv hpu, Nat.zero_le _, rfl⟩

/-- `formal/`'s seed is the permuted `seedInput` of the IV and the statement. -/
theorem spongeSeed_kf (bytecode : List K) (pd : LeanVM.Protocol.Digest) :
    Id.run (spongeSeedWith kf bytecode pd) = keccakF1600 (seedInput (Id.run (fiatShamirIvWith kf bytecode)) pd) :=
  rfl

/-! ## Sends beside reads -/

/-- **The verifier's program reads `xs`, then returns `a`.** -/
def ReadsTo {γ : Type} : VerifierProgram γ → List E → γ → Prop
  | .read k, x :: xs, a => ReadsTo (k x) xs a
  | .ret a', [], a => a' = a
  | _, _, _ => False

/-- **Sends match reads**: the model's sends of `xs` beside the script's sends of their values, against a program
that reads those values and returns `a`. -/
theorem match_sendAll {γ : Type} {nt : Trees} {a : γ} :
    ∀ (xs : List V) (P : VerifierProgram γ), ReadsTo P (xs.map vE) a →
      Match (fun (_ : Unit) a' (_ : Unit) ts => a' = a ∧ ts = nt) nt false (Mv.sendAll xs) P
        (Script.sendList (xs.map vE))
  | [], P, h => by
    cases P with
    | ret a' => exact Match.ret ⟨h, rfl⟩
    | _ => exact absurd h id
  | x :: xs, P, h => by
    cases P with
    | read k => exact Match.send rfl (match_sendAll xs (k (vE x)) h)
    | _ => exact absurd h id

end X86Bridge.Pin

end
