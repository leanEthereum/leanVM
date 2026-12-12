module

public import NativeRustcX64.SphincsVerify.Spec

/-!
# One FORS tree: the statement of its region

The tree loop `b32 .. b66` of `sphincs_verify` handles tree `c`: the leaf `th` of its secret
(`b32 .. b36`), ten levels of `th` of the children pair (`b38 .. b66`, the inlined hasher) and the
root's store at `6464 + 18 c` (`b67`). `TreeSpec`: from `AtTree c` at `b32` the machine reaches
`AtTree (c + 1)` at `b32`, or, after the last tree, `AtRoots` at `b68`. The roots stored so far are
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

/-- **At `b32`, tree `c`**: RDI the tree counter, R13 hasher A (`2000`), R15 its buffer (`2200`),
R14 `memset`, R12 `memcpy`, RBX the tree word of layer 0's key as `be64`'s bytes (`816` also), RBP
the leaf word (`780`: `be32`, then four zero bytes in the register); the index at `8048`, the 16
FORS leaves at `8056`, the index's words (`Spills`), the first `c` roots at `6464`. -/
def AtTree [Labels] (c : Nat) (m : MachineData) : Prop :=
  c < 16 ∧ r.Frame m ∧ r.Inputs m ∧ RegIs m .rdi (BitVec.ofNat 64 c) ∧ RegIs m .r13 (r.off 2000) ∧
    RegIs m .r15 (r.off 2200) ∧ RegIs m .r14 (Labels.label "memset").toBitVec ∧
    RegIs m .r12 (Labels.label "memcpy").toBitVec ∧
    wordBytes (UInt64.ofBitVec (reg m .rbx)) = be64 (r.key 0).tree ∧
    wordBytes (UInt64.ofBitVec (reg m .rbp)) = be32 (r.key 0).leaf ++ [0, 0, 0, 0] ∧
    BytesAt m.dmem (r.off 816) (be64 (r.key 0).tree) ∧ BytesAt m.dmem (r.off 780) (be32 (r.key 0).leaf) ∧
    r.WordAt m 8048 r.idx ∧ BytesAt m.dmem (r.off 8056) (wordsBytes (r.leaves.map Nat.toUInt64)) ∧
    r.Spills m ∧ BytesAt m.dmem (r.off 6464) (r.forsRoots c)

/-- **At `b68`**, after the 16 trees: the key's tree word in RBX (`be64`'s bytes) and its leaf word
in RBP, the 16 roots at `6464`, the index's words (`Spills`). -/
def AtRoots [Labels] (m : MachineData) : Prop :=
  r.Frame m ∧ r.Inputs m ∧ wordBytes (UInt64.ofBitVec (reg m .rbx)) = be64 (r.key 0).tree ∧
    wordBytes (UInt64.ofBitVec (reg m .rbp)) = be32 (r.key 0).leaf ++ [0, 0, 0, 0] ∧
    BytesAt m.dmem (r.off 6464) (r.forsRoots 16) ∧ r.Spills m

/-- The first tree's head is `AtFors`. -/
theorem AtTree.of_fors [Labels] {m : MachineData} (h : r.AtFors m) : r.AtTree 0 m := by
  obtain ⟨hF, hI, hdi, h13, h15, h14, h12, hbx, hbp, h816, h780, hidx, hl, hS⟩ := h
  exact ⟨by decide, hF, hI, hdi, h13, h15, h14, h12, hbx, hbp, h816, h780, hidx, hl, hS,
    fun i hi ↦ absurd hi (by simp [forsRoots])⟩

end Run

section
variable [Host]

/-- **One FORS tree**: from `b32` of tree `c`, the next tree's `b32`, or after the last tree
`b68`. -/
def TreeSpec : Prop :=
  ∀ r : Run, Placed Sphincs.SphincsVerify.code r.k → Callees → r.Pre → ∀ (c : Nat) (m : MachineData),
    r.AtTree c m → Eventually (step1 Host.exe)
      (fun st ↦ (c + 1 < 16 ∧ st.pc = r.pc Sphincs.SphincsVerify.b32Offset ∧ r.AtTree (c + 1) st.data) ∨
        (c + 1 = 16 ∧ st.pc = r.pc Sphincs.SphincsVerify.b68Offset ∧ r.AtRoots st.data))
      ⟨m, r.pc Sphincs.SphincsVerify.b32Offset⟩

end

end

end NativeRustcX64.SphincsVerifyProof
