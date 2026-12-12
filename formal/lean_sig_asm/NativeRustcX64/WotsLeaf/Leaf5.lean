module

public import NativeRustcX64.WotsLeaf.Leaf4

/-!
# The leaf: the digest (x86-64)

`stage6` (`b46`): `Hasher::finalize(1344, hasher)`, the leaf's hash at `1344`.
-/

namespace NativeRustcX64.WotsLeafProof

open NativeRustc NativeRustc.Keccak LeanVM.Protocol.KeccakHash NativeRustcX64.Sym
  NativeRustc.Sphincs

public section

section
variable [Host] {r : Run}

/-- **`b46`**: `Hasher::finalize` of the hasher into `1344`. -/
theorem stage6 (hp : Placed Sphincs.WotsLeaf.code r.k) (hc : Callees) (hpre : r.Pre)
    {x E A : List UInt8} {m : MachineData} (hF : r.Frame m) (hR : r.LeafR x E m)
    (hH : Keccak.HasherHolds (bytesOf m.dmem (r.off 1376) 344) A) :
    Eventually (step1 Host.exe) (fun st ↦
      st.pc = Host.addrOf (r.k + NativeRustcX64.Sphincs.WotsLeaf.b47Offset) ∧ r.Frame st.data ∧
        r.LeafK x st.data ∧ BytesAt st.data.dmem (r.off 1344) (hashBytes A))
      ⟨m, Host.addrOf (r.k + NativeRustcX64.Sphincs.WotsLeaf.b46Offset)⟩ := by
  refine leaf_block r hp hpre Sphincs.WotsLeaf.b46_in_code (List.cons_ne_nil _ _) run_b46 hF
    ⟨hR.rbx.trans (eval_ptr' 328).symm, hR.r15.trans (eval_ptr' 1376).symm,
      trivial⟩ fun st1 hwf1 hm1 hpc1 ↦ ?_
  have hc1 := Run.AtCall.of_match r hpre hF hm1 hwf1 rfl rfl
  have hR1 := hR.of_block hpre hm1 hwf1 (by decide) rfl rfl (by decide) (by decide)
  have h0 : Run.RegIs st1.data .rdi (r.off 1344) := (hm1.regs .rdi _ rfl).trans (eval_ptr' 1344)
  have h1 : Run.RegIs st1.data .rsi (r.off 1376) := (hm1.regs .rsi _ rfl).trans (eval_ptr' 1376)
  have hmap := (r.frame_mapped hpre hF.2.2.2 (a := 1376) (n := 344) (by decide)).1
  have hH1 : Keccak.HasherHolds (bytesOf st1.data.dmem (r.off 1376) 344) A := by
    have := bytesOf_eq (r.bytesAt_kept hpre hm1 hwf1 (by rw [Hasher.length_bytesOf]; decide)
      (Hasher.bytesAt_bytesOf hmap) (by rw [Hasher.length_bytesOf]; decide))
      (Hasher.length_bytesOf _ _ _)
    rw [this]
    exact hH
  refine Eventually.bind (Spec.apply hc.2.2.2.1 hpc1.1
    (r.finalize_pre hpre hc1 h0 h1 (by decide) (by decide) (Or.inl (by decide)) ⟨_, hH1⟩))
    fun st2 h' ↦ ?_
  obtain ⟨hD, hout, hS⟩ := r.finalize_out h0 h1 h'.2.2
  have hR2 := hR1.of_call hpre hc1 hS (a := 1344) (n := 32) (by decide) (by decide) (le_refl _)
    (by decide) (Or.inl (by decide)) hout
  refine .done _ ⟨?_, r.frame_of_call hpre hc1 hS h'.2.1 (by decide) (le_refl _) hout, hR2.keep, ?_⟩
  · rw [h'.1, hpc1.2]
    exact pc_after' NativeRustcX64.Sphincs.WotsLeaf.b46_next
  · rw [finalize_eq hH1] at hD
    exact hD

end

end

end NativeRustcX64.WotsLeafProof
