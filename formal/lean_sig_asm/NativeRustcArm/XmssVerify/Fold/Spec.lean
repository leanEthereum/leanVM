module

public import NativeRustcArm.XmssVerify.Fold.Exit

/-!
# Region 6, the fold up the path

From `b46` at level 0 with the leaf, each level (`level`: the loop head, the node's hash) takes the
value after `z` levels (`foldUpTo`) to the value after `z + 1`; the loop test goes back to `b46`
below level 31, and after the 32nd level the code compares the node with the key's root and
returns the result (`fold_from`). The value after 32 levels is the root `path_fold` reaches
(`root_eq_foldUpTo`): `fold_spec`.
-/

namespace NativeRustcArm.XmssVerifyProof

open NativeRustc NativeRustc.Xmss NativeRustcArm.Xmss.XmssVerify Fold

public section

variable [NativeRustcArm.Host] {r : Run}

namespace Fold

/-- **A level**: from the loop head at level `z` with the value `cur` to the loop test with the
node above it. -/
theorem level (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {z : Nat} {cur : List UInt8}
    {m : MachineData} (h : r.AtFold z cur m) :
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun st ↦ st.pc = r.pc b51Offset ∧ AtNode r z (foldStep r cur z) st.data)
      ⟨m, r.pc b46Offset⟩ :=
  Eventually.bind (head hp hc hpre h) fun _ ⟨hpc, hH⟩ ↦ pc_at hpc (hash hp hc hpre hH)

/-- **The fold from level `z`** with the value after `z` levels from `leaf`: the comparison of
the value after 32 levels with the key's root returned. -/
theorem fold_from (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) (leaf : List UInt8) :
    ∀ n z, z + n = 31 → ∀ m, r.AtFold z (foldUpTo r leaf z) m →
      Eventually (step1 NativeRustcArm.Host.exe) (r.Done (foldUpTo r leaf 32 == r.pk.merkleRoot))
        ⟨m, r.pc b46Offset⟩ := by
  intro n
  induction n with
  | zero =>
    intro z hz m h
    obtain rfl : z = 31 := by omega
    refine Eventually.bind (level hp hc hpre h) fun st ⟨hpc, hN⟩ ↦ pc_at hpc ?_
    refine Eventually.bind (next hp hpre (length_foldStep _ _ _) hN) fun st' hst ↦ ?_
    rcases hst with ⟨hlt, -⟩ | ⟨-, hpc', hC⟩
    · omega
    · rw [foldUpTo_succ]
      exact pc_at hpc' (cmp_from hp hpre _ 18 0 rfl st'.data hC fun _ h ↦ absurd h (by omega))
  | succ n ih =>
    intro z hz m h
    refine Eventually.bind (level hp hc hpre h) fun st ⟨hpc, hN⟩ ↦ pc_at hpc ?_
    refine Eventually.bind (next hp hpre (length_foldStep _ _ _) hN) fun st' hst ↦ ?_
    rcases hst with ⟨-, hpc', hA⟩ | ⟨hz', -⟩
    · refine pc_at hpc' (ih (z + 1) (by omega) _ ?_)
      rw [foldUpTo_succ]
      exact hA
    · omega

end Fold

/-- **Region 6, the fold**: from `b46` at level 0 with the leaf, the comparison of the root
`path_fold` reaches with the key's returned. -/
theorem fold_spec : FoldSpec := by
  intro leaf r hp hc hpre m h
  show Eventually _ (r.Done (root r.pp r.e r.sig.path leaf == r.pk.merkleRoot)) ⟨m, r.pc b46Offset⟩
  rw [root_eq_foldUpTo]
  exact fold_from hp hc hpre leaf 31 0 rfl m h

end

end NativeRustcArm.XmssVerifyProof
