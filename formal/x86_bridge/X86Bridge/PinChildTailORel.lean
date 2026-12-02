module

public import X86Bridge.PinChildTailWhirL
public import X86Bridge.PinChildReplayChild
public import X86.Model.Aggregation.NodeChildRead4

/-!
# C7's openings on a machine holding the child's values

`orel_holds`: on a machine holding a child's values (`Node.Holds`), the proof record's openings in memory are the
proof's phases (`ORel`), from `NodeChildRead4`'s reads. `tailAgr_holds`: C5 to C7's `TailAgr` there, given
`derive_config`'s query table in memory (`TabRel`, an image fact).
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.FvEntry
open X86.Pilot.FvPModel (proofV ProofW)
open X86.Model.Aggregation.Node (Holds phW)

section
variable {hHost : X86.XHost} {m : MachineData} {i nT : ℕ} {iv : List UInt8} {kb : ℕ} {pi : List X86.Model.V}
  {q : ProofW}

theorem word_ofNat_toNat {w : BitVec 64} {n : ℕ} (h : w.toNat = n) : w = BitVec.ofNat 64 n := by
  rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem add_ofNat (a : BitVec 64) (x y : ℕ) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-- **The proof record's openings in memory are the proof's phases.** -/
theorem orel_holds (h : Holds m i nT iv kb pi (proofV q)) :
    ORel (X86.Pilot.NewCall0CModel.cIn m i) (EndDecode.proofOf q).toProof.proof.openings := by
  have hlen : (EndDecode.proofOf q).toProof.proof.openings.length = (proofV q).phases.length := by
    simp [Decode.ProofW.toProof, EndDecode.proofOf, proofV]
  have hph : ∀ o (ho : o < (EndDecode.proofOf q).toProof.proof.openings.length),
      ((EndDecode.proofOf q).toProof.proof.openings[o]).length = ((proofV q).phases[o]'(hlen ▸ ho)).length := by
    intro o ho
    simp [Decode.ProofW.toProof, EndDecode.proofOf, proofV]
  have hpath : ∀ o (ho : o < (EndDecode.proofOf q).toProof.proof.openings.length) j
      (hj : j < ((EndDecode.proofOf q).toProof.proof.openings[o]).length),
      ((EndDecode.proofOf q).toProof.proof.openings[o][j]).leaf.length =
          (((proofV q).phases[o]'(hlen ▸ ho))[j]'((hph o ho) ▸ hj)).leaf.length ∧
        ((EndDecode.proofOf q).toProof.proof.openings[o][j]).path.length =
          (((proofV q).phases[o]'(hlen ▸ ho))[j]'((hph o ho) ▸ hj)).sibs.length ∧
        ((EndDecode.proofOf q).toProof.proof.openings[o][j]).leafIndex =
          (((proofV q).phases[o]'(hlen ▸ ho))[j]'((hph o ho) ▸ hj)).idx := by
    intro o ho j hj
    simp [Decode.ProofW.toProof, EndDecode.proofOf, proofV, Decode.PathW.toOpening, EndDecode.pathOf,
      X86.Pilot.FvPModel.pathT]
  have hidx : ∀ o (ho : o < (EndDecode.proofOf q).toProof.proof.openings.length) j
      (hj : j < ((EndDecode.proofOf q).toProof.proof.openings[o]).length),
      ((EndDecode.proofOf q).toProof.proof.openings[o][j]).leafIndex < 2 ^ 64 := by
    intro o ho j hj
    simp only [Decode.ProofW.toProof, EndDecode.proofOf, List.getElem_map, Decode.PathW.toOpening,
      EndDecode.pathOf]
    exact BitVec.isLt _
  have hread : ∀ o (ho : o < (EndDecode.proofOf q).toProof.proof.openings.length) j
      (hj : j < ((EndDecode.proofOf q).toProof.proof.openings[o]).length),
      X86.Pilot.ToBytes.pathAt m.dmem ((wp0 (X86.Pilot.NewCall0CModel.cIn m i)).pp o + BitVec.ofNat 64 (56 * j)) =
        ((proofV q).phases[o]'(hlen ▸ ho))[j]'((hph o ho) ▸ hj) := fun o ho j hj =>
    h.pathW (hlen ▸ ho) ((hph o ho) ▸ hj)
  refine ⟨(oc_holds h).trans rfl, fun o ho => ?_, fun o ho j hj => ?_, fun o ho j hj => ?_, fun o ho j hj => ?_⟩
  · rw [hph o ho]
    exact h.phLenW (hlen ▸ ho)
  · have e := congrArg (fun p => p.leaf.length) (hread o ho j hj)
    simp only [X86.Pilot.ToBytes.pathAt, List.length_map, List.length_range] at e
    rw [← add_ofNat, (hpath o ho j hj).1, ← e]
    exact ⟨word_ofNat_toNat rfl, BitVec.isLt _⟩
  · have e := congrArg (fun p => p.sibs.length) (hread o ho j hj)
    simp only [X86.Pilot.ToBytes.pathAt, List.length_map, List.length_range] at e
    rw [← add_ofNat, (hpath o ho j hj).2.1, ← e]
    exact ⟨word_ofNat_toNat rfl, BitVec.isLt _⟩
  · have e := congrArg (fun p => p.idx) (hread o ho j hj)
    simp only [X86.Pilot.ToBytes.pathAt] at e
    rw [← add_ofNat, (hpath o ho j hj).2.2, ← e]
    exact ⟨word_ofNat_toNat rfl, BitVec.isLt _⟩

/-- **C5 to C7 on a holding machine**, given `derive_config`'s query table in memory. -/
theorem tailAgr_holds {hV : X86.XHostV} (h : Holds m i nT iv kb pi (proofV q)) (htab : TabRel hV m.dmem) :
    TailAgr hV (X86.Pilot.NewCall0CModel.cIn m i) (EndDecode.proofOf q).toProof.proof.stream
      (EndDecode.proofOf q).toProof.proof.openings :=
  tailAgr_of (zrel_holds h) (orel_holds h) htab

/-- **C4 on a holding machine.** -/
theorem busAgr_holds (h : Holds m i nT iv kb pi (proofV q)) :
    BusAgr (X86.Pilot.NewCall0CModel.cIn m i).z (EndDecode.proofOf q).toProof.proof.stream
      (EndDecode.proofOf q).toProof.proof.openings :=
  bus_agr (zrel_holds h)

end

end X86Bridge.Pin

end
