module

public import NativeRustcX64.WotsLeaf.Bswap
public import NativeRustcX64.WotsLeaf.Basic

/-!
# `wots_leaf`'s chains: the region's statement (x86-64)

From `b7` with chain 0 (RAX zero), the codeword `x` (40 digits, each at most 15) at the frame's
offset 8 and the key's address words kept (`AtChains`), the machine reaches `b42` with the 40
chain ends `chainEnd` at `1560` (`AtEnds`): **`ChainsSpec`**. Each chain walks `15 - x_i` steps of the
inlined hasher from the signature's value.
-/

namespace NativeRustcX64.WotsLeafProof

open NativeRustc NativeRustc.Sphincs NativeRustcX64.WotsLeafProof.Run LeanVM.Protocol.KeccakHash

@[expose] public section

namespace Run

variable (r : Run)

/-- Chain `i`'s end: `15 - x_i` steps from the signature's value. -/
def chainEnd (x : List UInt8) (i : Nat) : List UInt8 :=
  chain r.seed r.key i (x.getD i 0).toNat (15 - (x.getD i 0).toNat) (r.sig.getD i [])

/-- The 40 chain ends, concatenated. -/
def chainEnds (x : List UInt8) : List UInt8 := ((List.range 40).map (r.chainEnd x)).flatten

/-- What the chains read and the leaf keeps: the codeword at `8`, the signature's, the output's and
`PK.seed`'s addresses, the key's layer byte (`7`, `160`), leaf (`BE32` at `144`, `180`) and tree
(`BE64` at `152`, `224`). -/
def ChainKeep (x : List UInt8) (m : MachineData) : Prop :=
  BytesAt m.dmem (r.off 8) x ∧ r.WordAt m 352 r.sigPtr.toNat.toUInt64 ∧
    r.WordAt m 184 r.outPtr.toNat.toUInt64 ∧ r.WordAt m 192 r.seedPtr.toNat.toUInt64 ∧
    BytesAt m.dmem (r.off 7) [r.key.layer.toUInt8] ∧
    BytesAt m.dmem (r.off 160) [r.key.layer.toUInt8] ∧
    BytesAt m.dmem (r.off 144) (be32 r.key.leaf) ∧ BytesAt m.dmem (r.off 180) (be32 r.key.leaf) ∧
    BytesAt m.dmem (r.off 152) (be64 r.key.tree) ∧ BytesAt m.dmem (r.off 224) (be64 r.key.tree)

/-- **At `b7`, chain 0**: the frame, what is kept, RAX zero, RBX `memset`, R12 `memcpy`, R14 the
hasher. -/
def AtChains [Kraken.Labels] (x : List UInt8) (m : MachineData) : Prop :=
  x.length = 40 ∧ (∀ b ∈ x, b.toNat ≤ 15) ∧ r.Frame m ∧ r.ChainKeep x m ∧ RegIs m .rax 0 ∧
    RegIs m .rbx (Kraken.Labels.label! "memset").toBitVec ∧
    RegIs m .r12 (Kraken.Labels.label! "memcpy").toBitVec ∧ RegIs m .r14 (r.off 728)

/-- **At `b42`**: the frame, what is kept, the chain ends at `1560`. -/
def AtEnds [Kraken.Labels] (x : List UInt8) (m : MachineData) : Prop :=
  r.Frame m ∧ r.ChainKeep x m ∧ BytesAt m.dmem (r.off 1560) (r.chainEnds x)

end Run

section
variable [Host]

/-- **The chains' region**: from `b7` to `b42`. -/
def ChainsSpec : Prop :=
  ∀ (x : List UInt8) (r : Run), Placed Sphincs.WotsLeaf.code r.k → Callees → r.Pre →
    ∀ m, r.AtChains x m → Eventually (step1 Host.exe)
      (fun st ↦ st.pc = Host.addrOf (r.k + NativeRustcX64.Sphincs.WotsLeaf.b42Offset) ∧
        r.AtEnds x st.data)
      ⟨m, Host.addrOf (r.k + NativeRustcX64.Sphincs.WotsLeaf.b7Offset)⟩

end

end

end NativeRustcX64.WotsLeafProof
