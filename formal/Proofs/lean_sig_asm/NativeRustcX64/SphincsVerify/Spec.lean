module

public import NativeRustcX64.SphincsVerify.Basic
public import Bridge.NativeRustcX64.Code.Sphincs.WotsLeaf.Names
public import Bridge.NativeRustcX64.Code.Sphincs.TreeFold.Names

/-!
# `sphincs_verify`'s regions

The states between the regions and the region statements, each a `RegionSpec`: placed at `r.k`,
given the shared callees' contracts (`Callees`), that every step keeps the direction flag
(`DfKept`) and the run's precondition (`Run.Pre`), from block `bN`'s directive in a state `P r` the
machine inevitably reaches the next region's block in a state `Q r`. All states carry the frame's
invariant (`Run.Frame`) and the key and parsed signature (`Run.Inputs`).

| region | from | to | owner of the statement's proof |
| --- | --- | --- | --- |
| `ParseSpec` | `b0`, the entry | `b28`, `AtHMsg` | prologue, copies of the raw signature into `sigImage`, the `H_msg` input |
| `DigestSpec` | `b28`, `AtHMsg` | `b32`, `AtFors` | `keccak256::hash`, `digest_fields`, the `rep movsq` |
| `ForsSpec` | `b32`, `AtFors` | `b73`, `AtLayers` | 16 trees, the FORS key `th` |
| `LayersSpec` | `b73`, `AtLayers` | returned | three `wots_leaf` and `tree_fold` calls, the comparison, the epilogue |

`LayersSpec` takes the contracts of `wots_leaf` and `tree_fold` too (`LayerCallees`). The `rep movsq`
of the digest region needs the direction flag clear: `DigestSpec` starts with it clear
(`Run.Pre`, kept through the parse by `DfKept`, `Compose.lean`) and keeps it across its own calls by
`DfKept`.
-/

namespace NativeRustcX64.SphincsVerifyProof

open NativeRustc NativeRustc.Keccak NativeRustc.Sphincs LeanVM.Protocol.KeccakHash Native.Keccak

@[expose] public section

namespace Run

variable (r : Run)

/-- The words of the index the layers read: `808` the bottom layer's tree (`idx >> 5`), `800` its
leaf (`idx & 31`), `792` the tree shifted left by 5. They are written by the digest and untouched
until the layers. -/
def Spills (m : MachineData) : Prop :=
  r.WordAt m 808 (r.idx >>> (5 : UInt64)) ∧ r.WordAt m 800 (r.idx &&& (31 : UInt64)) ∧
    r.WordAt m 792 ((r.idx >>> (5 : UInt64)) <<< (5 : UInt64))

/-- **At `b28`**, after the parse and the `H_msg` input, at the call of `keccak256::hash`: the key
at `40`, the parsed signature at `8696`, the `H_msg` input (`hmsgInput`, 132 bytes) at `120`, RBX
its address, R14 the address `2000` of hasher A, R12 `0`. -/
def AtHMsg [Labels] (m : MachineData) : Prop :=
  r.Frame m ∧ r.Inputs m ∧ RegIs m .rbx (r.off 120) ∧ RegIs m .r14 (r.off 2000) ∧ RegIs m .r12 0 ∧
    BytesAt m.dmem (r.off 120) r.hmsgInput

/-- **At `b32`, tree 0**, after the digest: RDI the tree counter `0`, R13 hasher A (`2000`), R15 its
buffer (`2200`), R14 `memset`, R12 `memcpy`, RBX the tree word of layer 0's key as `be64`'s bytes
(`816` also), RBP the leaf word (`780`: `be32`, then four zero bytes in the register); the index
at `8048`, the 16 FORS leaves at `8056`, the index's words (`Spills`). -/
def AtFors [Labels] (m : MachineData) : Prop :=
  r.Frame m ∧ r.Inputs m ∧ RegIs m .rdi 0 ∧ RegIs m .r13 (r.off 2000) ∧ RegIs m .r15 (r.off 2200) ∧
    RegIs m .r14 (Labels.label "memset").toBitVec ∧ RegIs m .r12 (Labels.label "memcpy").toBitVec ∧
    wordBytes (UInt64.ofBitVec (reg m .rbx)) = be64 (r.key 0).tree ∧
    wordBytes (UInt64.ofBitVec (reg m .rbp)) = be32 (r.key 0).leaf ++ [0, 0, 0, 0] ∧
    BytesAt m.dmem (r.off 816) (be64 (r.key 0).tree) ∧ BytesAt m.dmem (r.off 780) (be32 (r.key 0).leaf) ∧
    r.WordAt m 8048 r.idx ∧ BytesAt m.dmem (r.off 8056) (wordsBytes (r.leaves.map Nat.toUInt64)) ∧
    r.Spills m

/-- **At `b73`**, after the FORS key: RBX the seed's address (`40`), R15 the message's (`80`, the 18
bytes of the FORS key, the first layer's message), the index's words (`Spills`). -/
def AtLayers [Labels] (m : MachineData) : Prop :=
  r.Frame m ∧ r.Inputs m ∧ RegIs m .rbx (r.off 40) ∧ RegIs m .r15 (r.off 80) ∧
    BytesAt m.dmem (r.off 80) r.forsPk ∧ r.Spills m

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

/-- **Region 1, the parse**: from the entry to `b28`. -/
def ParseSpec : Prop :=
  RegionSpec (fun r m ↦ m = r.m0) Sphincs.SphincsVerify.b0Offset fun r st ↦
    st.pc = r.pc Sphincs.SphincsVerify.b28Offset ∧ r.AtHMsg st.data

/-- **Region 2, the digest**: from `b28`, with the direction flag clear, to `b32`. -/
def DigestSpec : Prop :=
  RegionSpec (fun r m ↦ r.AtHMsg m ∧ m.df = false) Sphincs.SphincsVerify.b28Offset fun r st ↦
    st.pc = r.pc Sphincs.SphincsVerify.b32Offset ∧ r.AtFors st.data

/-- **Region 3, the FORS recovery**: from `b32` to `b73`. -/
def ForsSpec : Prop :=
  RegionSpec (fun r ↦ r.AtFors) Sphincs.SphincsVerify.b32Offset fun r st ↦
    st.pc = r.pc Sphincs.SphincsVerify.b73Offset ∧ r.AtLayers st.data

/-- **Region 4, the layers**: from `b73` the machine returns what verification gives from the
layers on, given the contracts of `wots_leaf` and `tree_fold`. -/
def LayersSpec : Prop :=
  ∀ r : Run, Placed Sphincs.SphincsVerify.code r.k → Callees → LayerCallees → DfKept → r.Pre →
    ∀ m, r.AtLayers m → Eventually (step1 Host.exe) (r.Done (r.resultFrom 0 r.forsPk))
      ⟨m, Host.addrOf (r.k + Sphincs.SphincsVerify.b73Offset)⟩

end

end

end NativeRustcX64.SphincsVerifyProof
