module

public import NativeRustcX64.SphincsVerify.Basic
public import NativeRustcX64.Code.Sphincs.WotsLeaf.Names
public import NativeRustcX64.Code.Sphincs.TreeFold.Names

/-!
# `sphincs_verify`'s regions

The states between the regions and the region statements, each a `RegionSpec`: placed at `r.k`,
given the shared callees' contracts (`Callees`), that every step keeps the direction flag
(`DfKept`) and the run's precondition (`Run.Pre`), from block `bN`'s directive in a state `P r` the
machine inevitably reaches the next region's block in a state `Q r`. All states carry the frame's
invariant (`Run.Frame`) and the key and parsed signature (`Run.Inputs`).

| region | from | to | owner of the statement's proof |
| --- | --- | --- | --- |
| `ParseSpec` | `b0`, the entry | `b29`, `AtHMsg` | prologue, copies of the raw signature into `sigImage`, the `H_msg` input |
| `DigestSpec` | `b29`, `AtHMsg` | `b34`, `AtFors` | `keccak256::hash`, `digest_fields`, the copy of the leaves |
| `ForsSpec` | `b34`, `AtFors` | `b76`, `AtLayers` | 17 trees, the FORS key `th` |
| `LayersSpec` | `b76`, `AtLayers` | returned | three `wots_leaf` and `tree_fold` calls, the comparison, the epilogue |

`LayersSpec` takes the contracts of `wots_leaf` and `tree_fold` too (`LayerCallees`). `DigestSpec`
starts with the direction flag clear (`Run.Pre`, kept through the parse by `DfKept`,
`Compose.lean`).
-/

namespace NativeRustcX64.SphincsVerifyProof

open NativeRustc NativeRustc.Keccak NativeRustc.Sphincs LeanVM.Protocol.KeccakHash Native.Keccak

@[expose] public section

namespace Run

variable (r : Run)

/-- The words of the index the layers read: `112` the index, `120` the bottom layer's tree
(`idx >> 5`), and at `108` the low four bytes of its leaf (`idx & 31`). They are written by the
digest and untouched until the layers. -/
def Spills (m : MachineData) : Prop :=
  r.WordAt m 112 r.idx ∧ r.WordAt m 120 (r.idx >>> (5 : UInt64)) ∧
    BytesAt m.dmem (r.off 108) ((wordBytes (r.idx &&& (31 : UInt64))).take 4)

/-- **At `b29`**, after the parse and the `H_msg` input, at the call of `keccak256::hash`: the key
at `40`, the parsed signature at `1568`, the `H_msg` input (`hmsgInput`, 120 bytes) at `8344`, R14
its address, RBX the address `9944` where the FORS leaves go, R13 `0` (the digest loop's counter). -/
def AtHMsg [Labels] (m : MachineData) : Prop :=
  r.Frame m ∧ r.Inputs m ∧ RegIs m .r14 (r.off 8344) ∧ RegIs m .rbx (r.off 9944) ∧ RegIs m .r13 0 ∧
    BytesAt m.dmem (r.off 8344) r.hmsgInput

/-- **At `b34`, tree 0**, after the digest: R13 the tree counter `0`, R12 hasher A (`9944`), RBX the
seed's address (`40`), R15 `memcpy`, RBP `memset`, R14 the tree word of layer 0's key as `be64`'s
bytes (`128` also), R10 the leaf word (`92`: `be32`, then four zero bytes in the register); the 17
FORS leaves at `16096`, the index's words (`Spills`). -/
def AtFors [Labels] (m : MachineData) : Prop :=
  r.Frame m ∧ r.Inputs m ∧ RegIs m .r13 0 ∧ RegIs m .r12 (r.off 9944) ∧
    RegIs m .rbx (r.off 40) ∧ RegIs m .r15 (Labels.label "memcpy").toBitVec ∧
    RegIs m .rbp (Labels.label "memset").toBitVec ∧
    wordBytes (UInt64.ofBitVec (reg m .r14)) = be64 (r.key 0).tree ∧
    wordBytes (UInt64.ofBitVec (reg m .r10)) = be32 (r.key 0).leaf ++ [0, 0, 0, 0] ∧
    BytesAt m.dmem (r.off 128) (be64 (r.key 0).tree) ∧ BytesAt m.dmem (r.off 92) (be32 (r.key 0).leaf) ∧
    BytesAt m.dmem (r.off 16096) (wordsBytes (r.leaves.map Nat.toUInt64)) ∧
    r.Spills m

/-- **At `b76`**, after the FORS key: R14 the seed's address (`40`), RBX the message's (`8344`, the
20 bytes of the FORS key, the first layer's message), the index's words (`Spills`). -/
def AtLayers [Labels] (m : MachineData) : Prop :=
  r.Frame m ∧ r.Inputs m ∧ RegIs m .r14 (r.off 40) ∧ RegIs m .rbx (r.off 8344) ∧
    BytesAt m.dmem (r.off 8344) r.forsPk ∧ r.Spills m

end Run

/-! ## The callees' contracts and the regions -/

section
variable [Host]

/-- **`wots_leaf`'s and `tree_fold`'s contracts**, each at its entry. -/
def LayerCallees : Prop :=
  Spec (label NativeRustcX64.Sphincs.WotsLeaf.entryLabel) WotsLeafPre WotsLeafPost ∧
    Spec (label NativeRustcX64.Sphincs.TreeFold.entryLabel) TreeFoldPre TreeFoldPost

/-- **A region**: placed at `r.k`, given the callees' contracts, that every step keeps the direction
flag and the run's precondition, from directive `j` of the function in a state `P r` the machine
inevitably reaches `Q r`. -/
def RegionSpec (P : Run → MachineData → Prop) (j : Nat) (Q : Run → MachineState → Prop) : Prop :=
  ∀ r : Run, Placed Sphincs.SphincsVerify.code r.k → Callees → DfKept → r.Pre → ∀ m, P r m →
    Eventually (step1 Host.exe) (Q r) ⟨m, Host.addrOf (r.k + j)⟩

/-- **Region 1, the parse**: from the entry to `b29`. -/
def ParseSpec : Prop :=
  RegionSpec (fun r m ↦ m = r.m0) Sphincs.SphincsVerify.b0Offset fun r st ↦
    st.pc = r.pc Sphincs.SphincsVerify.b29Offset ∧ r.AtHMsg st.data

/-- **Region 2, the digest**: from `b29`, with the direction flag clear, to `b34`. -/
def DigestSpec : Prop :=
  RegionSpec (fun r m ↦ r.AtHMsg m ∧ m.df = false) Sphincs.SphincsVerify.b29Offset fun r st ↦
    st.pc = r.pc Sphincs.SphincsVerify.b34Offset ∧ r.AtFors st.data

/-- **Region 3, the FORS recovery**: from `b34` to `b76`. -/
def ForsSpec : Prop :=
  RegionSpec (fun r ↦ r.AtFors) Sphincs.SphincsVerify.b34Offset fun r st ↦
    st.pc = r.pc Sphincs.SphincsVerify.b76Offset ∧ r.AtLayers st.data

/-- **Region 4, the layers**: from `b76` the machine returns what verification gives from the
layers on, given the contracts of `wots_leaf` and `tree_fold`. -/
def LayersSpec : Prop :=
  ∀ r : Run, Placed Sphincs.SphincsVerify.code r.k → Callees → LayerCallees → DfKept → r.Pre →
    ∀ m, r.AtLayers m → Eventually (step1 Host.exe) (r.Done (r.resultFrom 0 r.forsPk))
      ⟨m, Host.addrOf (r.k + Sphincs.SphincsVerify.b76Offset)⟩

end

end

end NativeRustcX64.SphincsVerifyProof
