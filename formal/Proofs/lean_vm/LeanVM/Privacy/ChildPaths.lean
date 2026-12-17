module

public import LeanVM.Privacy.Native
public import LeanVM.Privacy.PathReplay
import LeanVM.Protocol.WithHashBridge

/-!
# Reading out a child proof for its full public statement

The fixed guest checks the bytecode evaluation itself. This module uses the
typed run of that verifier, with the actual seed and announcement. The proof
obtained from it is accepted by `leanVmVerifier` and has the eight requested
sizes. The link from a machine execution to the typed run is a separate step.
-/

@[expose] public section

namespace LeanVM.Privacy.Paths

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Guest.B1
open LeanVM.Arithmetization

private theorem read_header (H : Bytes → Digest256) (F : KeccakState → KeccakState)
    (xs : List E) (suffix : Bytes) (sp : Sponge) (rd : Read) (hg : sp.ground = none) :
    ∃ last, runWithHash (m := Id) H F (VerifierProgram.readScalars xs.length)
      ⟨sp, xs.flatMap E.toBytes ++ suffix, [], rd⟩ = some (xs, last) := by
  induction xs generalizing sp rd with
  | nil => exact ⟨_, rfl⟩
  | cons x xs ih =>
    let sp' := absorb (m := Id) F sp x dsObserve
    have hg' : sp'.ground = none := by
      simp only [sp', absorb, bind, pure, duplex]
      split <;> exact hg
    obtain ⟨last, hr⟩ := ih sp' { rd with scalars := rd.scalars ++ [x] } hg'
    rw [List.length_cons, List.flatMap_cons, List.append_assoc]
    refine ⟨last, (runWithHash_read_eq_some_iff H F
      (fun y ↦ (VerifierProgram.readScalars xs.length).bind fun ys ↦ .ret (y :: ys)) _ _).mpr
      ⟨x, xs.flatMap E.toBytes ++ suffix, takeScalar_toBytes_append _ _, hg, ?_⟩⟩
    rw [runWithHash_bind, hr]
    rfl

/-- The public shape parser reads exactly the eight scalar encodings. -/
theorem announcement_prefix (sizes : Vector K 8) (suffix : Bytes) :
    announcement ((sizes.toList.map ofK).flatMap E.toBytes ++ suffix) =
      some (sizes.toList.map ofK) := by
  obtain ⟨last, h⟩ := read_header (fun _ ↦ default) (fun _ ↦ default)
    (sizes.toList.map ofK) suffix ⟨default, [], none⟩ {} rfl
  rw [List.length_map, Vector.length_toList] at h
  rw [announcement, runPure_eq_withHash, h]
  rfl

private theorem starts_verify (bytecode : List K) (input : Digest256) :
    StartsWithReads 8 (verifyExecution computedBytecodeValue bytecode input) := by
  have hs : StartsWithReads 8 (readAnnouncedSizes bytecode) := by
    unfold readAnnouncedSizes
    apply StartsWithReads.bind
    exact startsWithReads_readScalars 8
  unfold verifyExecution
  apply StartsWithReads.bind
  exact hs

private theorem verify_of_decoded (F : KeccakState → KeccakState)
    {bytecode : List K} {input : Digest256} {proof : Proof} {last : VerifierProgramState}
    (hr : runWithHash (m := Id) (keccak256With (m := Id) F) F
        (verifyExecution computedBytecodeValue bytecode input)
        ⟨⟨spongeSeedWith (m := Id) F bytecode input, [], none⟩, proof, [], {}⟩ =
        some ((), last)) (he : last.proof = []) :
    verifyWith (m := Id) F bytecode input proof = true := by
  rw [← run_eq_withHash] at hr
  simp only [verifyWith, runProof, bind, hr, he, pure, List.isEmpty_nil]

/-- The scalar and path advice passes the typed verifier with its true seed,
including the final evaluation of the public child's stacked bytecode. -/
def Replays (s : ChildStatement) (xs : List E) (os : List (List Opening)) : Prop :=
  let bytecode := bytecodeWords s.program
  let input := publicInputDigest s.input
  ∃ last, runTyped (m := Id) keccak256 keccakF1600
    (verifyExecution computedBytecodeValue bytecode input)
    ⟨⟨spongeSeedWith (m := Id) keccakF1600 bytecode input, [], none⟩, xs, os, []⟩ =
      some ((), last)

/-- A successful replay and the adjacent path checks give a child proof in the
existing byte format. Its prefix contains the exact announced sizes. -/
theorem accepts_of_replay {s : ChildStatement} {xs : List E} {os : List (List Opening)}
    (hsize : xs.take 8 = s.sizes.toList.map ofK)
    (hr : Replays s xs os) (hpaths : ∀ phase ∈ os, Routed keccak256 phase) :
    ∃ suffix, s.Accepts ((s.sizes.toList.map ofK).flatMap E.toBytes ++ suffix) := by
  obtain ⟨last, h⟩ := hr
  obtain ⟨suffix, st, hrun, he⟩ := decode _ _ 8 {} (starts_verify _ _) h
    (fun phase hp ↦ (hpaths phase hp).agrees)
  refine ⟨suffix, ?_, announcement_prefix _ _⟩
  have hv := verify_of_decoded keccakF1600 hrun he
  dsimp only at hv
  rw [hsize] at hv
  exact hv

end LeanVM.Privacy.Paths

end
