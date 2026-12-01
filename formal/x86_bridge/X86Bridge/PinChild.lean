module

public import X86Bridge.WitMatchIn8
public import X86.Model.Aggregation.NodeChild

/-!
# The child task's pin, split per holding machine

The node's child task is `Node.childTask` (`WitPinned.witC_pinned`): `NewCall0CModel.chRes` on a machine that holds
the child's values (`Node.Holds`), chosen. `witCPin_model` proves `Wit.WitCPin` of it from three statements about
every such machine, so no congruence between machines is needed on this side (that is the x86 side's `ChCongr`).
`ChildRoom` and `ChildRet` (as `WitCPin.ret`) speak of proofs whose Merkle siblings are 32 bytes each (`SibsW`): what
the decoder reads, and the only proofs a machine can hold (`ToBytes.pathAt` reads 32 bytes per sibling), while
`childOf` reads a sibling through `digestOfBytes`, blind to trailing zero bytes.

- `ChildRoom` (C0): some machine holds an accepted child's values (the proof's record, stream, openings, the guest's
  words and the statement laid out beside the image, as `WitRoom.room_of` does for a signer's element);
- `ChildRet` (C1 to C8, C10 to C13): on a machine holding an accepted child's values, `chRes` returns `formal/`'s fresh
  point and `childHints`;
- `ChildAcc` (every failure path of C2 to C7, C9, C10's cap): where `chRes` returns, `childOf` accepts.
-/

@[expose] public section

namespace X86Bridge.Pin

open X86 LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.FvEntry LeanVM.Node
open LeanVM.Protocol.Verifier LeanVM.Guest.Prover
open X86.Pilot.NodeAggModel (Fns)
open X86.Pilot.FvPModel (proofV ProofW)
open X86.Pilot.NewCall0CModel (chRes)
open X86.Model.Aggregation.Node (Holds childTask fresh childTask_of childTask_isSome)
open X86Bridge.BatchAD (vE)
open X86Bridge.Wit (WitCPin childStmt eV strmE pushStrm SibsW)

section
variable (hHost : XHost) (bytecode : List K) (table : Array K) (seed : Digest) (nT : ℕ) (iv : List UInt8) (kb : ℕ)

/-- **Some machine holds an accepted child's values.** -/
def ChildRoom : Prop :=
  ∀ (cl : AggregateClaims) (q : ProofW) (pi : List X86.Model.V) (x : Child × Array E × Array E),
    SibsW (proofV q) → childOf bytecode table seed (cl, (EndDecode.proofOf q).toProof) = .ok x →
    eV pi = digestCells (statementDigest seed x.1.statement) →
    ∃ p : MachineData × ℕ, Holds p.1 p.2 nT iv kb pi (proofV q)

/-- **On a machine holding an accepted child's values, the arm returns `formal/`'s point and hints.** -/
def ChildRet : Prop :=
  ∀ (cl : AggregateClaims) (q : ProofW) (pi : List X86.Model.V) (x : Child × Array E × Array E)
    (m : MachineData) (i : ℕ), Holds m i nT iv kb pi (proofV q) → SibsW (proofV q) →
    childOf bytecode table seed (cl, (EndDecode.proofOf q).toProof) = .ok x →
    eV pi = digestCells (statementDigest seed x.1.statement) →
    ∃ pt hs, chRes m i = some (pt, hs) ∧ (pt.map fun e => e.2 ++ e.1).map vE = x.1.freshClaim.bytecodePoint ∧
      pt.length = Nat.log2 table.size ∧ strmE hs = pushStrm (childHints bytecode x.1)

/-- **Where the arm returns on a machine holding a child's values, `childOf` accepts the child.** -/
def ChildAcc : Prop :=
  ∀ (cl : AggregateClaims) (q : ProofW) (pi : List X86.Model.V) (m : MachineData) (i : ℕ),
    Holds m i nT iv kb pi (proofV q) →
    (EndDecode.proofOf q).toProof.bytecodePoint.length = Nat.log2 table.size →
    eV pi = digestCells (statementDigest seed (childStmt table (cl, (EndDecode.proofOf q).toProof))) →
    (chRes m i).isSome → ∃ x, childOf bytecode table seed (cl, (EndDecode.proofOf q).toProof) = .ok x

end

/-- **Every proof a machine holds has 32-byte siblings** (`ToBytes.pathAt`), so `SibsW` excludes no proof `Holds` can
name. -/
theorem sibsW_proofOf (d : DataMem) (o : BitVec 64) : SibsW (X86.Pilot.NodeAggCallees.proofOf d o) := by
  intro ph hph p hp s hs
  simp only [X86.Pilot.NodeAggCallees.proofOf, List.mem_map, List.mem_range] at hph
  obtain ⟨k, -, rfl⟩ := hph
  simp only [List.mem_map, List.mem_range] at hp
  obtain ⟨j, -, rfl⟩ := hp
  simp only [X86.Pilot.ToBytes.pathAt, List.mem_map, List.mem_range] at hs
  obtain ⟨i, -, rfl⟩ := hs
  simp [bytesOf]

section
variable {hHost : XHost} {bytecode : List K} {table : Array K} {seed : Digest} {nT : ℕ} {iv : List UInt8} {kb : ℕ}

/-- **The child task's pin** from the three statements over holding machines. -/
theorem witCPin_model {F : Fns} (hF : F.witC = childTask) (hroom : ChildRoom hHost bytecode table seed nT iv kb)
    (hret : ChildRet hHost bytecode table seed nT iv kb) (hacc : ChildAcc hHost bytecode table seed nT iv kb) :
    WitCPin F bytecode table seed nT iv kb where
  ret cl q pi x hsb hx hpi := by
    obtain ⟨p, hp, he⟩ := childTask_of (hroom cl q pi x hsb hx hpi)
    obtain ⟨pt, hs, h1, h2, h3, h4⟩ := hret cl q pi x p.1 p.2 hp hsb hx hpi
    refine ⟨pt.map fun e => e.2 ++ e.1, hs, ?_, h2, by rw [List.length_map, h3], h4⟩
    rw [hF, he, h1]
    rfl
  acc cl q pi hlen hpi hs := by
    rw [hF] at hs
    obtain ⟨p, hp, hs'⟩ := childTask_isSome hs
    exact hacc cl q pi p.1 p.2 hp hlen hpi hs'

end

end X86Bridge.Pin

end
