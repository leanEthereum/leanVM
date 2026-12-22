/-
  LeanVM.Guest.B1.Pcs.Run

  Runs of the sponge alone are the same in leanVM's typed run and in leanPCS's: a program that reads
  no commitment and opens nothing.
-/

module

public import LeanVM.Guest.B1.Pcs.Programs
public import LeanVM.Guest.B1.Common.Run

/-!
# Runs of the sponge alone

leanVM's typed run (`B1.runTyped`) and leanPCS's (`LeanPcs.runTyped`) differ in their trees only:
the digests of their roots and the openings of their queries. A program that reads no commitment
and opens nothing (`SpongeOnly`) reads the stream and moves the sponge alike in both
(`runTyped_spongeOnly`), so every run lemma of leanVM's sponge serves leanPCS:
`RunsTo.of_b1` turns a `B1.RunsTo` of such a program into leanPCS's `RunsTo`.

* `SpongeOnly`, with its closure under `bind` and the programs it holds of: reads, samples, grinds,
  a sumcheck's round polynomial, `sumcheck`, `LeanPcs.foldRounds`.
* `B1.RunsToG.bind`: leanVM's runs composed through a grind's ground challenge.
-/

@[expose] public section

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile (Bytes VerifierProgram Sponge dsObserve dsPowNonce powOk)
open LeanPcs (Digest320)

/-! ## Programs of the sponge alone -/

/-- A program of the sponge alone: it reads no commitment and opens nothing. -/
inductive SpongeOnly {α : Type} : VerifierProgram α → Prop
  | ret (a : α) : SpongeOnly (.ret a)
  | fail : SpongeOnly .fail
  | read {k : E → VerifierProgram α} (h : ∀ x, SpongeOnly (k x)) : SpongeOnly (.read k)
  | sample {k : E → VerifierProgram α} (h : ∀ x, SpongeOnly (k x)) : SpongeOnly (.sample k)
  | grind (bits : ℕ) {k : VerifierProgram α} (h : SpongeOnly k) : SpongeOnly (.grind bits k)

theorem SpongeOnly.bind {α β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β}
    (hp : SpongeOnly p) (hf : ∀ a, SpongeOnly (f a)) : SpongeOnly (p.bind f) := by
  induction hp with
  | ret a => exact hf a
  | fail => exact .fail
  | read _ ih => exact .read ih
  | sample _ ih => exact .sample ih
  | grind bits _ ih => exact .grind bits ih

theorem spongeOnly_readScalar : SpongeOnly VerifierProgram.readScalar := .read fun x ↦ .ret x

theorem spongeOnly_sampleChallenge : SpongeOnly VerifierProgram.sampleChallenge :=
  .sample fun x ↦ .ret x

theorem spongeOnly_readScalars : ∀ n, SpongeOnly (VerifierProgram.readScalars n)
  | 0 => .ret []
  | n + 1 => spongeOnly_readScalar.bind fun x ↦
      (spongeOnly_readScalars n).bind fun xs ↦ .ret (x :: xs)

theorem spongeOnly_grindProofOfWork (bits : ℕ) :
    SpongeOnly (VerifierProgram.grindProofOfWork bits) := by
  unfold VerifierProgram.grindProofOfWork
  split
  · exact .ret ()
  · exact .grind bits (.ret ())

theorem spongeOnly_sumcheckRoundPoly (count : ℕ) (claim : E) :
    ∀ eq : Option E, SpongeOnly (sumcheckRoundPoly count claim eq)
  | none => spongeOnly_readScalar.bind fun c ↦
      (spongeOnly_readScalars (count - 2)).bind fun t ↦ .ret (c :: (claim + sumE t) :: t)
  | some e => (spongeOnly_readScalars (count - 1)).bind fun t ↦ .ret ((claim + e * sumE t) :: t)

theorem spongeOnly_sumcheck (count : ℕ) :
    ∀ (eqs : List (Option E)) (claim : E), SpongeOnly (sumcheck claim count eqs)
  | [], claim => .ret ([], claim)
  | eq :: eqs, claim => (spongeOnly_sumcheckRoundPoly count claim eq).bind fun msg ↦
      spongeOnly_sampleChallenge.bind fun c ↦
        (spongeOnly_sumcheck count eqs (polyEval msg c)).bind fun r ↦ by
          obtain ⟨point, final⟩ := r
          exact .ret (c :: point, final)

theorem spongeOnly_foldRounds (bits : ℕ) :
    ∀ (rounds : ℕ) (claim : E), SpongeOnly (LeanPcs.foldRounds bits rounds claim)
  | 0, claim => .ret ([], claim)
  | rounds + 1, claim => (spongeOnly_sumcheckRoundPoly 3 claim none).bind fun msg ↦
      (spongeOnly_grindProofOfWork bits).bind fun _ ↦
        spongeOnly_sampleChallenge.bind fun c ↦
          (spongeOnly_foldRounds bits rounds (polyEval msg c)).bind fun r ↦ by
            obtain ⟨point, final⟩ := r
            exact .ret (c :: point, final)

/-! ## One run for both trees -/

/-- leanPCS's grind, at any hash and permutation, as `B1.runWithHash_grind`. -/
private theorem pcs_grind (H : Bytes → Id Digest320) (F : KeccakState → KeccakState) (bits : ℕ)
    {α : Type} (k : VerifierProgram α) (st : KeccakState) (p : List (E × ℕ)) (n : E)
    (rest : List E) (os : List (List LeanPcs.Opening)) (roots : List (Digest320 × ℕ × ℕ × ℕ)) :
    LeanPcs.runTyped (m := Id) H F (.grind bits k) ⟨⟨st, p, none⟩, n :: rest, os, roots⟩ =
      if powOk bits (Keccak.lane (F (Compile.duplexInput
          (Id.run (Compile.absorb (m := Id) F ⟨st, p, none⟩ n dsPowNonce)))) 3) = true then
        LeanPcs.runTyped (m := Id) H F k ⟨⟨F (Compile.duplexInput
          (Id.run (Compile.absorb (m := Id) F ⟨st, p, none⟩ n dsPowNonce))), [],
          some (Compile.challengeOf (F (Compile.duplexInput
            (Id.run (Compile.absorb (m := Id) F ⟨st, p, none⟩ n dsPowNonce)))))⟩, rest, os, roots⟩
      else none := rfl

/-- **A program of the sponge alone runs alike in both trees**: leanPCS's typed run is leanVM's,
the openings and the roots left as they were. Stated over any hashes and permutation, so that no
step evaluates Keccak-f. -/
theorem runTyped_spongeOnly (H : List UInt8 → Digest256) (H' : Bytes → Id Digest320)
    (F : KeccakState → KeccakState) {α : Type} {p : VerifierProgram α} (hp : SpongeOnly p) :
    ∀ (sp : Sponge) (xs : List E) (os : List (List Compile.Opening))
      (roots : List (Digest256 × ℕ × ℕ × ℕ)) (os' : List (List LeanPcs.Opening))
      (roots' : List (Digest320 × ℕ × ℕ × ℕ)),
      LeanPcs.runTyped (m := Id) H' F p ⟨sp, xs, os', roots'⟩ =
        (B1.runTyped (m := Id) H F p ⟨sp, xs, os, roots⟩).map
          fun r ↦ (r.1, (⟨r.2.sponge, r.2.stream, os', roots'⟩ : LeanPcs.TypedState)) := by
  induction hp with
  | ret a => intros; rfl
  | fail => intros; rfl
  | read _ ih =>
    intro sp xs os roots os' roots'
    obtain ⟨st, pend, g⟩ := sp
    rcases xs with _ | ⟨x, xs⟩
    · rfl
    · cases g with
      | none => exact ih x _ _ _ _ _ _
      | some c => rfl
  | sample _ ih =>
    intro sp xs os roots os' roots'
    obtain ⟨st, pend, g⟩ := sp
    cases g with
    | none => exact ih _ _ _ _ _ _ _
    | some c => exact ih _ _ _ _ _ _ _
  | grind bits _ ih =>
    intro sp xs os roots os' roots'
    obtain ⟨st, pend, g⟩ := sp
    rcases xs with _ | ⟨x, xs⟩
    · rfl
    · cases g with
      | none =>
        rw [pcs_grind, runWithHash_grind]
        split
        · exact ih _ _ _ _ _ _
        · rfl
      | some c => rfl

/-! ## From leanVM's runs to leanPCS's -/

/-- **A run of the sponge alone in leanVM's typed run is one in leanPCS's.** -/
theorem RunsTo.of_b1 {α : Type} {p : VerifierProgram α} (hp : SpongeOnly p) {s s' : Fs}
    {xs : List E} {a : α} (h : B1.RunsTo p s xs a s') : RunsTo p s xs a s' := by
  intro roots sp hs rest orest
  obtain ⟨sp', hs', hr⟩ := h sp hs rest [] []
  have hr' : B1.runTyped (m := Id) keccak256 keccakF1600 p ⟨sp, xs ++ rest, [], []⟩ =
      some (a, ⟨sp', rest, [], []⟩) := hr
  refine ⟨sp', hs', ?_⟩
  rw [List.nil_append, runPcs, runTyped_spongeOnly keccak256 _ keccakF1600 hp sp (xs ++ rest) [] []
    orest roots, hr']
  rfl

/-! ## Through a ground challenge -/

/-- A run ending at a grind's ground challenge, then a run starting there. -/
theorem _root_.LeanVM.Guest.B1.RunsToG.bind {α β : Type} {p : VerifierProgram α}
    {f : α → VerifierProgram β} {s s2 : Fs}
    {xs ys : List E} {a : α} {b : β} {S : KeccakState} {c : E} (h1 : RunsToG p s xs a S c)
    (h2 : RunsFromG (f a) S c ys b s2) : B1.RunsTo (p >>= f) s (xs ++ ys) b s2 := by
  intro sp hs rest os roots
  obtain ⟨sp1, hs1, e1⟩ := h1 sp hs (ys ++ rest) os roots
  obtain ⟨sp2, hs2, e2⟩ := h2 sp1 hs1 rest os roots
  refine ⟨sp2, hs2, ?_⟩
  rw [prog_bind_eq, run_bind, List.append_assoc, e1]
  exact e2

end LeanVM.Guest.B1.Pcs

end
