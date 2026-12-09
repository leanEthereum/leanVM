module

public import NativeRustcX64.SphincsVerify.Spec

/-!
# One FORS tree: the statement of its region

The tree loop `b44 .. b80` of `sphincs_verify` handles tree `c`: the leaf `th` of its secret
(`b44 .. b48`), ten levels of `th` of the children pair (`b50 .. b79`, the inlined hasher) and the
root's store at `11408 + 18 c` (`b80`). `TreeSpec`: from `AtTree c` at `b44` the machine reaches
`AtTree (c + 1)` at `b44`, or, after the last tree, `AtRoots` at `b81`. The roots stored so far are
`forsRoots c`, tree `c`'s root is `forsRoot c`, the root `forsRecover` hashes.
-/

namespace NativeRustcX64.SphincsVerifyProof

open NativeRustc NativeRustc.Keccak NativeRustc.Sphincs LeanVM.Protocol.KeccakHash Native.Keccak

@[expose] public section

namespace Run

variable (r : Run)

/-- **Tree `c`'s root**: its opening's leaf `th`, folded up its path (`forsRecover`'s). -/
def forsRoot (c : Nat) : List UInt8 :=
  pathFold (forsLeaf r.seed r.idx c (r.leaves.getD c 0) (r.sig.fors.getD c ⟨[], []⟩).secret)
    (r.leaves.getD c 0) (r.sig.fors.getD c ⟨[], []⟩).path fun z j pair ↦
      forsNode r.seed r.idx c z j pair

/-- The roots of the first `n` trees, concatenated. -/
def forsRoots (n : Nat) : List UInt8 := ((List.range n).map r.forsRoot).flatten

/-- **At `b44`, tree `c`**: R13 the tree counter, RBX the seed's address, RCX `memset`, R14
`memcpy`, R15 hasher A (`3272`), R12 the tree word of layer 0's key as `be64`'s bytes (`168`
also), RBP the leaf word (`132`: `be32`, then four zero bytes in the register); the index at
`10112`, the 28 FORS leaves at `10120`, the index's words (`Spills`), the first `c` roots at
`11408`. -/
def AtTree [Labels] (c : Nat) (m : MachineData) : Prop :=
  c < 28 ∧ r.Frame m ∧ r.Inputs m ∧ RegIs m .r13 (BitVec.ofNat 64 c) ∧ RegIs m .rbx (r.off 16) ∧
    RegIs m .rcx (Labels.label "memset").toBitVec ∧ RegIs m .r14 (Labels.label "memcpy").toBitVec ∧
    RegIs m .r15 (r.off 3272) ∧
    wordBytes (UInt64.ofBitVec (reg m .r12)) = be64 (r.key 0).tree ∧
    wordBytes (UInt64.ofBitVec (reg m .rbp)) = be32 (r.key 0).leaf ++ [0, 0, 0, 0] ∧
    BytesAt m.dmem (r.off 168) (be64 (r.key 0).tree) ∧ BytesAt m.dmem (r.off 132) (be32 (r.key 0).leaf) ∧
    r.WordAt m 10112 r.idx ∧ BytesAt m.dmem (r.off 10120) (wordsBytes (r.leaves.map Nat.toUInt64)) ∧
    r.Spills m ∧ BytesAt m.dmem (r.off 11408) (r.forsRoots c)

/-- **At `b81`**, after the 28 trees: the key's tree word in R12 (`be64`'s bytes) and its leaf word
in RBP, the 28 roots at `11408`, the index's words (`Spills`). -/
def AtRoots [Labels] (m : MachineData) : Prop :=
  r.Frame m ∧ r.Inputs m ∧ wordBytes (UInt64.ofBitVec (reg m .r12)) = be64 (r.key 0).tree ∧
    wordBytes (UInt64.ofBitVec (reg m .rbp)) = be32 (r.key 0).leaf ++ [0, 0, 0, 0] ∧
    BytesAt m.dmem (r.off 11408) (r.forsRoots 28) ∧ r.Spills m

/-- The first tree's head is `AtFors`. -/
theorem AtTree.of_fors [Labels] {m : MachineData} (h : r.AtFors m) : r.AtTree 0 m := by
  obtain ⟨hF, hI, h13, hbx, hcx, h14, h15, h12, hbp, h168, h132, hidx, hl, hS⟩ := h
  exact ⟨by decide, hF, hI, h13, hbx, hcx, h14, h15, h12, hbp, h168, h132, hidx, hl, hS,
    fun i hi ↦ absurd hi (by simp [forsRoots])⟩

end Run

section
variable [Host]

/-- **One FORS tree**: from `b44` of tree `c`, the next tree's `b44`, or after the last tree
`b81`. -/
def TreeSpec : Prop :=
  ∀ r : Run, Placed Sphincs.SphincsVerify.code r.k → Callees → r.Pre → ∀ (c : Nat) (m : MachineData),
    r.AtTree c m → Eventually (step1 Host.exe)
      (fun st ↦ (c + 1 < 28 ∧ st.pc = r.pc Sphincs.SphincsVerify.b44Offset ∧ r.AtTree (c + 1) st.data) ∨
        (c + 1 = 28 ∧ st.pc = r.pc Sphincs.SphincsVerify.b81Offset ∧ r.AtRoots st.data))
      ⟨m, r.pc Sphincs.SphincsVerify.b44Offset⟩

end

end

end NativeRustcX64.SphincsVerifyProof
