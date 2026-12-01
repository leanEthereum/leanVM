module

public import X86Bridge.PinProve
public import X86Bridge.PinCommit
public import X86Bridge.WireProof
public import LeanVM.Protocol.Verifier.Load

/-!
# O2: `into_proof` is `PState.proof`

`ProverState::into_proof` (`proofOf`: the stream's scalars as limb pairs, the Merkle hints phase by phase with their
siblings as bytes) read as `formal/`'s `Proof` is the last state's `PState.proof`: the stream by `Rel`
(`proofOf_stream`, `ProveObl.stream`'s content), the openings by the hints' relation to `σ.openings` (`HintsRel`,
`proofOf_openings`). A hint reads as an opening with the siblings' digests their words (`hintOf_eq`,
`digestOfBytes_hashBytes`): a sibling is `formal/`'s node where its words are the node's lanes (`RootOk`), the
relation O1 proves phase by phase. `openings_of`: `ProvePhases.openings` from `HintsRel` on the runs' last states.
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Semantics
open LeanVM.Protocol.Compile LeanVM.Node LeanVM.Guest
open LeanVM.FvEntry.Phases (PState)
open X86.Pilot.NodeAggModel (Guest)
open X86.Pilot.StackOpenModel (PS Path Hash)
open X86.Model.LeanVmCore.Prover (Deps proofOf pathB hashBytes)
open X86Bridge.Transcript (eOfL)
open X86Bridge.Wit (Honest guestProof)

/-! ## A digest's bytes -/

theorem leBytesOf_wordBytes (v : BitVec 64) : X86.leBytesOf 8 v = wordBytes (UInt64.ofBitVec v) := by
  unfold X86.leBytesOf wordBytes
  refine List.map_congr_left fun i hi => ?_
  have hi' := List.mem_range.mp hi
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_ofNat', UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt64.toNat_ofBitVec,
    show (8 * i).toUInt64.toNat % 64 = 8 * i by simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega,
    Nat.shiftRight_eq_div_pow]

theorem leBytesOf_length (v : BitVec 64) : (X86.leBytesOf 8 v).length = 8 := by
  simp [X86.leBytesOf]

theorem laneOfBytes_le (v : BitVec 64) (rest : List UInt8) :
    laneOfBytes (X86.leBytesOf 8 v ++ rest) = UInt64.ofBitVec v := by
  rw [leBytesOf_wordBytes, laneOfBytes_wordBytes_append]

/-- **A model hash's bytes decode to the digest whose lanes are its words.** -/
theorem digestOfBytes_hashBytes {h : Hash} {d : Digest} (hr : RootOk h d) : digestOfBytes (hashBytes h) = d := by
  have e : hashBytes h = X86.leBytesOf 8 (h.getD 0 0) ++ (X86.leBytesOf 8 (h.getD 1 0) ++
      (X86.leBytesOf 8 (h.getD 2 0) ++ (X86.leBytesOf 8 (h.getD 3 0) ++ []))) := rfl
  have l8 := leBytesOf_length
  apply Vector.ext
  intro j hj
  unfold digestOfBytes
  rw [Vector.getElem_ofFn]
  show laneOfBytes ((hashBytes h).drop (8 * j)) = d[j]
  rw [e, ← (UInt64.ofBitVec_toBitVec d[j]), ← hr j hj]
  interval_cases j
  · exact laneOfBytes_le _ _
  · rw [List.drop_left' (l8 _)]
    exact laneOfBytes_le _ _
  · rw [show 8 * 2 = 8 + 8 from rfl, ← List.drop_drop, List.drop_left' (l8 _), List.drop_left' (l8 _)]
    exact laneOfBytes_le _ _
  · rw [show 8 * 3 = 8 + (8 + 8) from rfl, ← List.drop_drop, ← List.drop_drop, List.drop_left' (l8 _),
      List.drop_left' (l8 _), List.drop_left' (l8 _)]
    exact laneOfBytes_le _ _

/-! ## The proof -/

/-- A Merkle hint as `formal/`'s opening. -/
def hintOf (p : Path) : Opening := X86Bridge.Wire.openingOf (pathB p)

theorem hintOf_eq (p : Path) :
    hintOf p = ⟨p.index, p.leaf.map BF64.ofBitVec, p.siblings.map fun h => digestOfBytes (hashBytes h)⟩ := by
  unfold hintOf X86Bridge.Wire.openingOf pathB
  rw [List.map_map]
  rfl

/-- **O2's openings relation**: the model's Merkle hints, phase by phase, are `formal/`'s openings. -/
def HintsRel (s : PS) (σ : PState) : Prop := s.merkle.map (·.map hintOf) = σ.openings

/-- **The proof's stream** is `formal/`'s, from related states. -/
theorem proofOf_stream {s : PS} {σ : PState} (h : Rel s σ) :
    (proofOf s).stream.map (fun e => X86Bridge.Hash.eOf e.1 e.2) = σ.proof.stream := by
  rw [X86Bridge.Transcript.proof_of_rel h.1]
  unfold proofOf
  rw [List.map_map]
  rfl

/-- **The proof's openings** are `formal/`'s, from the hints' relation. -/
theorem proofOf_openings {s : PS} {σ : PState} (h : HintsRel s σ) :
    (proofOf s).phases.map (·.map X86Bridge.Wire.openingOf) = σ.proof.openings := by
  unfold HintsRel at h
  unfold proofOf PState.proof
  rw [← h, List.map_map]
  refine List.map_congr_left fun ph _ => ?_
  show (ph.map pathB).map X86Bridge.Wire.openingOf = ph.map hintOf
  rw [List.map_map]
  rfl

/-- **`ProvePhases.openings` from the hints' relation** on the last states of the runs `prove_agree` relates. -/
theorem openings_of {D : Deps} {G : Guest} (P : ProvePhases D G)
    (hH : ∀ hints pi rate s w t s9 σ9, Honest hints pi s w → guestExecution guestProgram s w = .ok t →
      X86.Model.LeanVmCore.Prover.prove D G hints pi rate = some (proofOf s9) →
      guestProof s t rate = some σ9.proof → Rel s9 σ9 → HintsRel s9 σ9) :
    ∀ hints pi rate s w t pv p, Honest hints pi s w → guestExecution guestProgram s w = .ok t →
      X86.Model.LeanVmCore.Prover.prove D G hints pi rate = some pv → guestProof s t rate = some p →
      pv.phases.map (·.map X86Bridge.Wire.openingOf) = p.openings := by
  intro hints pi rate s w t pv p hh hx hpv hp
  rcases prove_agree P hints pi rate s w t hh hx with ⟨h1, -⟩ | ⟨s9, σ9, h1, h2, h3⟩
  · rw [h1] at hpv
    cases hpv
  · rw [h1] at hpv
    rw [h2] at hp
    cases hpv
    cases hp
    exact proofOf_openings (hH hints pi rate s w t s9 σ9 hh hx h1 h2 h3)

end X86Bridge.Pin

end
