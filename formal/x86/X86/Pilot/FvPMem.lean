module

public import X86.Pilot.FvPDefs

/-!
# `leanvm_fv_prove`: the model's values in memory

The decoders the cuts state the function's partial results with:

- `ProgAt`: a `Program` (232 bytes) whose stacked bytecode's vector is at 104 (its pointer at 112, its length at 120,
  the table the node reads) and whose Fiat-Shamir IV is at 128;
- `ChildAt`: a decoded child (160 bytes), the layout the node reads (`NodeAggDefs.childOf`): the claims' two vectors
  of 64-byte claims at 0 and 24, the DA root's tag at 48 and root at 49, the proof's point at 88 and `verifier::Proof`
  at 112 (`NodeAggCallees.ProofAt`);
- `SignerAt`: a signer's element, its key and message first (what the node reads of it);
- `VecOf`: a vector whose first elements decode to a list (`VecAt`, its length, each element);
- `BytesVec`: a byte vector holding given bytes (`to_bytes`'s results).

The signers' signatures and a program's compiled part (what `Program::from`'s callers and the drops read) are to be
added as the steps that need them are proved.
-/

namespace X86.Pilot.FvPMem

open X86 X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees X86.Pilot.NodeAggModel
open X86.Pilot.NodeAggCallees X86.Pilot.FvPModel

@[expose] public section

section
variable [AllocModel]

/-- **A program at `p`** with the node's values `v`. -/
def ProgAt (d : DataMem) (p : BitVec 64) (v : ProgV) : Prop :=
  VecAt d (p + 104#64) 8 ∧ lenAt d (p + 104#64) = v.nTable ∧ bytesAt d (p + 128#64) 32 = v.iv

/-- A Merkle path as `to_bytes` reads it. -/
def pathT (q : PathW) : ToBytes.Path := ⟨q.leafIndex.toNat, q.leaf, q.siblings⟩

/-- A decoded proof as the node's model holds it. -/
def proofV (p : ProofW) : ProofV := ⟨p.stream, p.openings.map (·.map pathT)⟩

/-- **A decoded child at `a`**. -/
def ChildAt (d : DataMem) (a : BitVec 64) (c : ClaimsW × ProofW) : Prop :=
  VecAt d a 64 ∧ claimsV d a = c.1.xmss.map claimOf ∧ VecAt d (a + 24#64) 64 ∧
    claimsV d (a + 24#64) = c.1.sphincs.map claimOf ∧ daAt d (a + 48#64) = c.1.da ∧
    (d.get? (a + 48#64)).getD 0 ≤ 1 ∧ VecAt d (a + 88#64) 16 ∧ vecV d (a + 88#64) = c.2.point.map toV ∧
    ProofAt d (a + 112#64) (proofV c.2)

/-- **A signer's element at `a`**: its key and message. -/
def SignerAt (d : DataMem) (a : BitVec 64) (s : List UInt8 × List UInt8 × List UInt8) : Prop :=
  bytesAt d a 64 = signerClaim s

/-- **The vector at `v` holds `xs`**: elements of `e` bytes, element `j` satisfying `P` with `xs[j]`. -/
def VecOf {α : Type} (P : DataMem → BitVec 64 → α → Prop) (e : Nat) (d : DataMem) (v : BitVec 64) (xs : List α) :
    Prop :=
  VecAt d v e ∧ lenAt d v = xs.length ∧
    ∀ j (h : j < xs.length), P d (ptrAt d v + BitVec.ofNat 64 (e * j)) xs[j]

/-- **The byte vector at `v` holds `bs`**. -/
def BytesVec (d : DataMem) (v : BitVec 64) (bs : List UInt8) : Prop :=
  VecAt d v 1 ∧ lenAt d v = bs.length ∧ bytesAt d (ptrAt d v) bs.length = bs

end

end

end X86.Pilot.FvPMem
