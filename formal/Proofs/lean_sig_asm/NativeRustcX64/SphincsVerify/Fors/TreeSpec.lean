module

public import NativeRustcX64.SphincsVerify.Spec

/-!
# One FORS tree: the statement of its region

The tree loop `b34 .. b68` of `sphincs_verify` handles tree `c`: the leaf `th` of its secret
(`b34 .. b38`), ten levels of `th` of the children pair (`b40 .. b68`, the inlined hasher) and the
root's store at `8344 + 20 c` (`b69`). `TreeSpec`: from `AtTree c` at `b34` the machine reaches
`AtTree (c + 1)` at `b34`, or, after the last tree, `AtRoots` at `b70`. The roots stored so far are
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

/-- **At `b34`, tree `c`**: R13 the tree counter, R12 hasher A (`9944`), RBX the seed's address
(`40`), R15 `memcpy`, RBP `memset`, R14 the tree word of layer 0's key as `be64`'s bytes (`128`
also), R10 the leaf word (`92`: `be32`, then four zero bytes in the register); the 17 FORS leaves
at `16096`, the index's words (`Spills`), the first `c` roots at `8344`. -/
def AtTree [Kraken.Labels] (c : Nat) (m : MachineData) : Prop :=
  c < 17 ∧ r.Frame m ∧ r.Inputs m ∧ RegIs m .r13 (BitVec.ofNat 64 c) ∧ RegIs m .r12 (r.off 9944) ∧
    RegIs m .rbx (r.off 40) ∧ RegIs m .r15 (Kraken.Labels.label! "memcpy").toBitVec ∧
    RegIs m .rbp (Kraken.Labels.label! "memset").toBitVec ∧
    wordBytes (UInt64.ofBitVec (reg m .r14)) = be64 (r.key 0).tree ∧
    wordBytes (UInt64.ofBitVec (reg m .r10)) = be32 (r.key 0).leaf ++ [0, 0, 0, 0] ∧
    BytesAt m.dmem (r.off 128) (be64 (r.key 0).tree) ∧ BytesAt m.dmem (r.off 92) (be32 (r.key 0).leaf) ∧
    BytesAt m.dmem (r.off 16096) (wordsBytes (r.leaves.map Nat.toUInt64)) ∧
    r.Spills m ∧ BytesAt m.dmem (r.off 8344) (r.forsRoots c)

/-- **At `b70`**, after the 17 trees: the key's tree word in R14 (`be64`'s bytes) and its leaf word
in R10, the 17 roots at `8344`, the index's words (`Spills`). -/
def AtRoots [Kraken.Labels] (m : MachineData) : Prop :=
  r.Frame m ∧ r.Inputs m ∧ wordBytes (UInt64.ofBitVec (reg m .r14)) = be64 (r.key 0).tree ∧
    wordBytes (UInt64.ofBitVec (reg m .r10)) = be32 (r.key 0).leaf ++ [0, 0, 0, 0] ∧
    BytesAt m.dmem (r.off 8344) (r.forsRoots 17) ∧ r.Spills m

/-- The first tree's head is `AtFors`. -/
theorem AtTree.of_fors [Kraken.Labels] {m : MachineData} (h : r.AtFors m) : r.AtTree 0 m := by
  obtain ⟨hF, hI, h13, h12, hbx, h15, hbp, h14, h10, h128, h92, hl, hS⟩ := h
  exact ⟨by decide, hF, hI, h13, h12, hbx, h15, hbp, h14, h10, h128, h92, hl, hS,
    fun i hi ↦ absurd hi (by simp [forsRoots])⟩

end Run

section
variable [Host]

/-- **One FORS tree**: from `b34` of tree `c`, the next tree's `b34`, or after the last tree
`b70`. -/
def TreeSpec : Prop :=
  ∀ r : Run, Placed Sphincs.SphincsVerify.code r.k → Callees → r.Pre → ∀ (c : Nat) (m : MachineData),
    r.AtTree c m → Eventually (step1 Host.exe)
      (fun st ↦ (c + 1 < 17 ∧ st.pc = r.pc Sphincs.SphincsVerify.b34Offset ∧ r.AtTree (c + 1) st.data) ∨
        (c + 1 = 17 ∧ st.pc = r.pc Sphincs.SphincsVerify.b70Offset ∧ r.AtRoots st.data))
      ⟨m, r.pc Sphincs.SphincsVerify.b34Offset⟩

end

end

end NativeRustcX64.SphincsVerifyProof
