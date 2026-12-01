module

public import X86Bridge.PinChild
public import X86Bridge.HashAbsorb
public import X86.Model.Aggregation.NodeChildRead

/-!
# C1: the child's replay starts from `formal/`'s seed

`verifier::replay_unchecked` starts from `Transcript::new(iv, public_input)`: `NewCall0CModel.s0`, Keccak-f of the IV's
four words and the statement's. On a machine holding the child's values (`Node.Holds`) those are the words of the
values (`Holds.s0`), so the sponge is the one `formal/`'s `Replay.replayUnchecked` starts from,
`⟨keccakF1600 (seedInput iv publicInput), [], none⟩`, wherever the digests' words are the values' (`s0_pin`; at the
node, the IV's from `GFacts.iv` and the statement's from `eV pi = digestCells pd`).
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM.Protocol (Digest)
open LeanVM.Protocol.Compile (Sponge seedInput)
open X86.Pilot.NodeAggModel (ProofV)
open X86.Model.LeanVmCore.Prover (ivWords piWords)
open X86.Model.Aggregation.Node (Holds)

/-- **C1: `Transcript::new`'s sponge is `formal/`'s replay seed** where the digests' words are the IV's and the
statement's. -/
theorem s0_pin {hHost : X86.XHost} {m : MachineData} {i nT : ℕ} {iv : List UInt8} {kb : ℕ}
    {pi : List X86.Model.V} {pv : ProofV} (h : Holds m i nT iv kb pi pv) {div dpu : Digest}
    (hiv : ∀ j < 4, div[j]! = UInt64.ofBitVec ((ivWords iv).getD j 0))
    (hpu : ∀ j < 4, dpu[j]! = UInt64.ofBitVec ((piWords pi).getD j 0)) :
    Hash.toSponge (X86.Pilot.NewCall0CModel.s0 m i) =
      (⟨LeanVM.Semantics.keccakF1600 (seedInput div dpu), [], none⟩ : Sponge) := by
  have e0 : X86.Pilot.ADModel.seedW (fun j => (ivWords iv).getD j 0) (fun j => (piWords pi).getD j 0) =
      Hash.seedW (fun j => (ivWords iv).getD j 0) (fun j => (piWords pi).getD j 0) := rfl
  have e := e0.trans (Hash.seedW_eq (fun j => (ivWords iv).getD j 0) (fun j => (piWords pi).getD j 0) div dpu hiv hpu)
  rw [h.s0, e]
  simp only [Hash.toSponge, List.map_nil, Option.map_none]
  rw [Hash.keccakF1600_eq]

end X86Bridge.Pin

end
