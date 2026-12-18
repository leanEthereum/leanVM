module

public import LeanVM.Pcs.Sound.Engine

/-!
# What an accepted opening says of the log

The verifier of an opening (`pcsV`), every query answered by a log `ℓ`
(`Compile.Rom.lookImpl`), is the verifier with the log's hash and permutation answers
(`pcsV_look`). If it accepts (`accepts_of_pcsV_look`):

* the shape has levels;
* the log answers both out-of-domain points of the commitment's root, the `2n` Keccak-256 calls of
  `oodPointsWithHash`: they are the points `partialPoint` reads off the log, complete
  (`partialPoint_of_oodPoints`). This is the part of `GoodLog` that the verifier's run gives, and
  no part of the ghost program, where the points are the statement's;
* the log answers the claim's hash and the seed's permutation;
* the run of `verifyWhir` on the three claims, from the seed and the commitment's root, accepts
  and reads the whole proof.
-/

@[expose] public section

open OracleComp OracleSpec

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier LeanVM.RpmVcv
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom

/-- A list mapped through answers that are all there. -/
theorem map_eq_map_some_of_mapM {α β : Type} {f : α → Option β} {l : List α} {bs : List β}
    (h : l.mapM f = some bs) : l.map f = bs.map some := by
  rw [List.mapM_eq_some_iff_forall₂] at h
  induction h with
  | nil => rfl
  | cons hab _ ih => rw [List.map_cons, List.map_cons, hab, ih]

/-- **The out-of-domain points the verifier computes are the points the answers hold**, complete:
if `oodPointsWithHash` returns `o` under the answers `H`, every coordinate of both points of the
root is answered, and `partialPoint` reads `o`. -/
theorem partialPoint_of_oodPoints {H : Bytes → Option Digest256} {shape : Shape}
    {root : Digest256} {o : List E × List E}
    (h : oodPointsWithHash (m := Option) H shape root = some o) :
    partialPoint H shape root 0 = o.1.map some ∧ partialPoint H shape root 1 = o.2.map some := by
  have hc : ∀ index b : ℕ, (H (oodInput shape root index b) >>= fun digest ↦
      pure (elementOfBytes ((digestBytes digest).drop (32 - 24)))) =
      (H (oodInput shape root index b)).map oodCoordinate := fun index b ↦ by
    cases H (oodInput shape root index b) <;> rfl
  unfold oodPointsWithHash at h
  simp only [hc] at h
  obtain ⟨first, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨second, h2, h⟩ := Option.bind_eq_some_iff.mp h
  obtain rfl : (first, second) = o := Option.some.inj h
  exact ⟨map_eq_map_some_of_mapM h1, map_eq_map_some_of_mapM h2⟩

/-- **The verifier with every query answered by a log** is the verifier with the log's hash and
permutation answers. -/
theorem pcsV_look (ℓ : Log) (a : ExtractionInput) :
    simulateQ (lookImpl ℓ) (pcsV a) =
      verifyWithHash (m := Option) (lookH ℓ) (lookF ℓ) a.shape a.commitment a.claim a.proof :=
  simulateQ_pcsVerifierWithHash (lookImpl ℓ) a.shape a.commitment a.claim a.proof

/-- **An accepted opening, under answers in `Option`**: the shape has levels, the answers hold
both out-of-domain points `o` of the root and the seed, and the run of `verifyWhir` on the three
claims from the seed, the root of level `0` as commitment `0`, accepts and reads the whole
proof. -/
theorem accepts_of_verifyWithHash {H : Bytes → Option Digest256}
    {F : KeccakState → Option KeccakState} {shape : Shape} {commitment : Commitment}
    {claim : PcsClaim shape.n} {proof : Proof}
    (h : verifyWithHash (m := Option) H F shape commitment claim proof = some true) :
    ∃ (first : Level) (rest : List Level) (o : List E × List E) (seed : KeccakState)
      (r : List (List E)) (s : VerifierProgramState),
      ladder shape.n shape.logInvRate = some (first :: rest) ∧
      oodPointsWithHash (m := Option) H shape commitment.root = some o ∧
      claimSeedWithHash (m := Option) H F shape commitment claim = some seed ∧
      pcsRunWithHash H F (verifyWhir (first :: rest) (inputClaims commitment claim o))
        ⟨⟨seed, [], none⟩, proof,
          [(commitment.root, first.logDomain, shape.lanes, shape.lanes)], {}⟩ =
        some (some (r, s)) ∧ s.proof.isEmpty = true := by
  unfold verifyWithHash at h
  split at h
  · rename_i levels first rest hl
    obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨seed, hseed, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨res, hres, h⟩ := Option.bind_eq_some_iff.mp h
    rcases res with _ | ⟨r, s⟩
    · cases h
    · exact ⟨first, rest, o, seed, r, s, hl, ho, hseed, hres, Option.some.inj h⟩
  · cases h

/-- **An accepted opening says of the log**: the shape has a level `0`, and the log answers both
out-of-domain points of the commitment's root, complete. -/
theorem points_of_pcsV_look {ℓ : Log} {a : ExtractionInput}
    (h : simulateQ (lookImpl ℓ) (pcsV a) = some true) :
    ∃ (level : Level) (o : List E × List E), levelZero a.shape = some level ∧
      oodPointsWithHash (m := Option) (lookH ℓ) a.shape a.commitment.root = some o ∧
      partialPoint (lookH ℓ) a.shape a.commitment.root 0 = o.1.map some ∧
      partialPoint (lookH ℓ) a.shape a.commitment.root 1 = o.2.map some := by
  rw [pcsV_look] at h
  obtain ⟨first, rest, o, -, -, -, hl, ho, -⟩ := accepts_of_verifyWithHash h
  exact ⟨first, o, by rw [levelZero, hl]; rfl, ho, partialPoint_of_oodPoints ho⟩

end LeanPcs

end
