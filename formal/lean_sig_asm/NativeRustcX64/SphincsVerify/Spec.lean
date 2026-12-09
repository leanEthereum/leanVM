module

public import NativeRustcX64.SphincsVerify.Basic
public import NativeRustcX64.Code.Sphincs.WotsLeaf.Names
public import NativeRustcX64.Code.Sphincs.TreeFold.Names

/-!
# `sphincs_verify`'s regions

The states between the regions and the region statements, each a `RegionSpec`: placed at `r.k`,
given the shared callees' contracts (`Callees`) and the run's precondition (`Run.Pre`), from block
`bN`'s directive in a state `P r` the machine inevitably reaches the next region's block in a state
`Q r`. All states carry the frame's invariant (`Run.Frame`) and the key and parsed signature
(`Run.Inputs`).

| region | from | to | owner of the statement's proof |
| --- | --- | --- | --- |
| `ParseSpec` | `b0`, the entry | `b34`, `AtHMsg` | prologue, copies of the raw signature into `sigImage` |
| `DigestSpec` | `b34`, `AtHMsg` | `b44`, `AtFors` | the `H_msg` input, two hashes, `digest_fields` |
| `ForsSpec` | `b44`, `AtFors` | `b86`, `AtLayers` | 28 trees, the FORS key `th` |
| `LayersSpec` | `b86`, `AtLayers` | returned | three `wots_leaf` and `tree_fold` calls, the comparison, the epilogue |

`LayersSpec` takes the contracts of `wots_leaf` and `tree_fold` too (`LayerCallees`).
-/

namespace NativeRustcX64.SphincsVerifyProof

open NativeRustc NativeRustc.Keccak NativeRustc.Sphincs LeanVM.Protocol.KeccakHash Native.Keccak

@[expose] public section

namespace Run

variable (r : Run)

/-- The words of the index the layers read: `160` the tree word of layer 0 (`idx >> 8`), `152` its
leaf (`idx & 255`), `144` the same tree word shifted left by 8, and `136` a word whose bits
`16 .. 25` are the index's. They are written by the digest and untouched until the layers. -/
def Spills (m : MachineData) : Prop :=
  r.WordAt m 160 (r.idx >>> (8 : UInt64)) ∧ r.WordAt m 152 (r.idx &&& (255 : UInt64)) ∧
    r.WordAt m 144 ((r.idx >>> (8 : UInt64)) <<< (8 : UInt64)) ∧
    ∃ w : UInt64, r.WordAt m 136 w ∧
      (w >>> (16 : UInt64)) &&& (1023 : UInt64) = (r.idx >>> (16 : UInt64)) &&& (1023 : UInt64)

/-- **At `b34`**, after the parse: the key at `16`, the parsed signature at `14508`, R15 the raw
signature, R14 `memcpy`, the message's pointer at `8`. -/
def AtHMsg [Labels] (m : MachineData) : Prop :=
  r.Frame m ∧ r.Inputs m ∧ RegIs m .r15 r.sigPtr ∧ RegIs m .r14 (Labels.label "memcpy").toBitVec ∧
    r.WordAt m 8 (UInt64.ofBitVec r.msgPtr)

/-- **At `b44`, tree 0**, after the digest: R13 the tree counter `0`, RBX the seed's address, RCX
`memset`, R14 `memcpy`, R15 hasher A (`3272`), R12 the tree word of layer 0's key as `be64`'s
bytes (`168` also), RBP the leaf word (`132`: `be32`, then four zero bytes in the register); the
index at `10112`, the 28 FORS leaves at `10120`, the index's words (`Spills`). -/
def AtFors [Labels] (m : MachineData) : Prop :=
  r.Frame m ∧ r.Inputs m ∧ RegIs m .r13 0 ∧ RegIs m .rbx (r.off 16) ∧
    RegIs m .rcx (Labels.label "memset").toBitVec ∧ RegIs m .r14 (Labels.label "memcpy").toBitVec ∧
    RegIs m .r15 (r.off 3272) ∧
    wordBytes (UInt64.ofBitVec (reg m .r12)) = be64 (r.key 0).tree ∧
    wordBytes (UInt64.ofBitVec (reg m .rbp)) = be32 (r.key 0).leaf ++ [0, 0, 0, 0] ∧
    BytesAt m.dmem (r.off 168) (be64 (r.key 0).tree) ∧ BytesAt m.dmem (r.off 132) (be32 (r.key 0).leaf) ∧
    r.WordAt m 10112 r.idx ∧ BytesAt m.dmem (r.off 10120) (wordsBytes (r.leaves.map Nat.toUInt64)) ∧
    r.Spills m

/-- **At `b86`**, after the FORS key: RBX the seed's address, R15 the message's (`72`, the 18 bytes
of the FORS key, the first layer's message), the index's words (`Spills`). -/
def AtLayers [Labels] (m : MachineData) : Prop :=
  r.Frame m ∧ r.Inputs m ∧ RegIs m .rbx (r.off 16) ∧ RegIs m .r15 (r.off 72) ∧
    BytesAt m.dmem (r.off 72) r.forsPk ∧ r.Spills m

end Run

/-! ## The callees' contracts and the regions -/

section
variable [Host]

/-- **`wots_leaf`'s and `tree_fold`'s contracts**, each at its entry. -/
def LayerCallees : Prop :=
  Spec (label NativeRustcX64.Sphincs.WotsLeaf.entryLabel) WotsLeafPre WotsLeafPost ∧
    Spec (label NativeRustcX64.Sphincs.TreeFold.entryLabel) TreeFoldPre TreeFoldPost

/-- **A region**: placed at `r.k`, given the callees' contracts and the run's precondition, from
directive `j` of the function in a state `P r` the machine inevitably reaches `Q r`. -/
def RegionSpec (P : Run → MachineData → Prop) (j : Nat) (Q : Run → MachineState → Prop) : Prop :=
  ∀ r : Run, Placed Sphincs.SphincsVerify.code r.k → Callees → r.Pre → ∀ m, P r m →
    Eventually (step1 Host.exe) (Q r) ⟨m, Host.addrOf (r.k + j)⟩

/-- **Region 1, the parse**: from the entry to `b34`. -/
def ParseSpec : Prop :=
  RegionSpec (fun r m ↦ m = r.m0) Sphincs.SphincsVerify.b0Offset fun r st ↦
    st.pc = r.pc Sphincs.SphincsVerify.b34Offset ∧ r.AtHMsg st.data

/-- **Region 2, the digest**: from `b34` to `b44`. -/
def DigestSpec : Prop :=
  RegionSpec (fun r ↦ r.AtHMsg) Sphincs.SphincsVerify.b34Offset fun r st ↦
    st.pc = r.pc Sphincs.SphincsVerify.b44Offset ∧ r.AtFors st.data

/-- **Region 3, the FORS recovery**: from `b44` to `b86`. -/
def ForsSpec : Prop :=
  RegionSpec (fun r ↦ r.AtFors) Sphincs.SphincsVerify.b44Offset fun r st ↦
    st.pc = r.pc Sphincs.SphincsVerify.b86Offset ∧ r.AtLayers st.data

/-- **Region 4, the layers**: from `b86` the machine returns what verification gives from the
layers on, given the contracts of `wots_leaf` and `tree_fold`. -/
def LayersSpec : Prop :=
  ∀ r : Run, Placed Sphincs.SphincsVerify.code r.k → Callees → LayerCallees → r.Pre → ∀ m,
    r.AtLayers m → Eventually (step1 Host.exe) (r.Done (r.resultFrom 0 r.forsPk))
      ⟨m, Host.addrOf (r.k + Sphincs.SphincsVerify.b86Offset)⟩

end

end

end NativeRustcX64.SphincsVerifyProof
