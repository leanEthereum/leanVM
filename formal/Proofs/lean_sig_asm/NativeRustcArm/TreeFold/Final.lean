module

public import NativeRustcArm.TreeFold.B7

/-!
# `tree_fold`

**`tree_fold_spec`**: rustc's `lean_sphincs::scheme::tree_fold`, placed anywhere in the program,
meets its contract (`TreeFoldPre`, `TreeFoldPost`) given the contracts of the shared functions
(`Callees`). The prologue (`b0`) opens the frame; each level (`iter_spec`) builds the children and
the address, hashes them with three `Hasher::update` calls and `Hasher::finalize` and keeps the
first 20 bytes; the epilogue (`b7`) copies the root to the output.
-/

namespace NativeRustcArm.TreeFold

open NativeRustc NativeRustc.Keccak NativeRustcArm.Sym NativeRustcArm NativeRustcArm.Hasher
  NativeRustcArm.Sphincs.TreeFold

set_option linter.unusedSectionVars false

@[expose] public section

/-- The value after `z` levels, from the inputs at the entry. -/
def rootTo (m0 : MachineData) (z : Nat) : List UInt8 :=
  foldTo (bytesOf m0.dmem m0.regs.X1.toBitVec 20) (keyOf m0) (bytesOf m0.dmem m0.regs.X3.toBitVec 20)
    (digestsOfMem m0.dmem m0.regs.X4.toBitVec m0.regs.X5.toNat) z

theorem length_rootTo (m0 : MachineData) (z : Nat) : (rootTo m0 z).length = 20 := by
  induction z with
  | zero => exact length_bytesOf ..
  | succ z _ => rw [rootTo, foldTo_succ]; exact length_fstep ..

section
variable [Host] {k : Nat}

/-- **`tree_fold` meets its contract.** -/
theorem tree_fold_spec (hp : Placed code k) (hc : Callees) :
    Spec (Kraken.Labels.label! entryLabel) TreeFoldPre TreeFoldPost := by
  intro m0 hpre
  have hg := geo_of hpre
  have hpre' := hpre
  have hlbl : Kraken.Labels.label! entryLabel = Host.addrOf (k + b0Offset) := hp.label entry_at
  rw [hlbl]
  refine Eventually.bind (b0_stage hp hg hpre (st := ⟨m0, Host.addrOf (k + b0Offset)⟩) rfl rfl)
    fun st1 ⟨hpc1, hctx1, hcur1⟩ => ?_
  let Q : MachineState → Prop := fun s => s.pc = Host.addrOf (k + b7Offset) ∧
    Ctx m0 s.data (m0.regs.X4.toBitVec + BitVec.ofNat 64 (20 * m0.regs.X5.toNat))
      (BitVec.ofNat 64 m0.regs.X5.toNat) ∧
    BytesAt s.data.dmem (fAt m0 + BitVec.ofNat 64 16) (rootTo m0 m0.regs.X5.toNat)
  have hloop : Eventually (step1 Host.exe) Q st1 :=
    Sym.loop (tr := step1 Host.exe) (Q := Q)
      (fun n s => ∃ z, z < m0.regs.X5.toNat ∧ n = m0.regs.X5.toNat - z ∧
        s.pc = Host.addrOf (k + b1Offset) ∧
        Ctx m0 s.data (m0.regs.X4.toBitVec + BitVec.ofNat 64 (20 * z)) (BitVec.ofNat 64 z) ∧
        BytesAt s.data.dmem (fAt m0 + BitVec.ofNat 64 16) (rootTo m0 z))
      (fun n s ⟨z, hz, hn, hpc, hctx, hcur⟩ => by
        refine Eventually.mono (iter_spec hp hc hpre hg hz (length_rootTo m0 z) hpc hctx hcur)
          fun s' ⟨h1, h2, h3⟩ => ?_
        have h3' : BytesAt s'.data.dmem (fAt m0 + BitVec.ofNat 64 16) (rootTo m0 (z + 1)) := by
          rw [rootTo, foldTo_succ]; exact h3
        by_cases hnz : m0.regs.X5.toNat = z + 1
        · left
          rw [ite_pos' hnz] at h1
          rw [← hnz] at h2 h3'
          exact ⟨h1, h2, h3'⟩
        · right
          rw [ite_neg' hnz] at h1
          exact ⟨m0.regs.X5.toNat - (z + 1), by omega, z + 1, by omega, by omega, h1, h2, h3'⟩)
      (n := m0.regs.X5.toNat) (s := st1)
      ⟨0, by have := hg.n1; omega, by omega, hpc1, hctx1, hcur1⟩
  refine Eventually.bind hloop fun st2 ⟨hpc2, hctx2, hcur2⟩ => ?_
  refine Eventually.mono (b7_stage hp hg hpre hctx2 hcur2 (length_rootTo m0 _) hpc2 rfl)
    fun st3 ⟨h1, h2, h3, h4⟩ => ⟨h1, ?_, h3, h4⟩
  have : Sphincs.treeFold (bytesOf m0.dmem m0.regs.X1.toBitVec 20) (keyOfMem m0.dmem m0.regs.X2.toBitVec)
      (bytesOf m0.dmem m0.regs.X3.toBitVec 20)
      (digestsOfMem m0.dmem m0.regs.X4.toBitVec m0.regs.X5.toNat) = rootTo m0 m0.regs.X5.toNat := by
    rw [treeFold_eq]
    simp [digestsOfMem, rootTo, keyOf]
  rw [this]
  exact h2

end

end

end NativeRustcArm.TreeFold
