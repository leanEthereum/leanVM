module

public import NativeRustcX64.WotsLeaf.Leaf4

/-!
# The leaf: the digest and the digits copied (x86-64)

`stage6` (`b47`): `Hasher::finalize(1016, hasher)`, the leaf's hash at `1016`. `stage7` (`b48`):
`memcpy(2344, 8, 72)`, the digits copied after.
-/

namespace NativeRustcX64.WotsLeafProof

open NativeRustc NativeRustc.Keccak LeanVM.Protocol.KeccakHash NativeRustcX64.Sym
  NativeRustc.Sphincs

public section

section
variable [Host] {r : Run}

/-- **`b47`**: `Hasher::finalize` of the hasher into `1016`. -/
theorem stage6 (hp : Placed Sphincs.WotsLeaf.code r.k) (hc : Callees) (hpre : r.Pre)
    {x E A : List UInt8} {m : MachineData} (hF : r.Frame m) (hR : r.LeafR x E m)
    (hH : Keccak.HasherHolds (bytesOf m.dmem (r.off 2344) 344) A) :
    Eventually (step1 Host.exe) (fun st ↦
      st.pc = Host.addrOf (r.k + NativeRustcX64.Sphincs.WotsLeaf.b48Offset) ∧ r.Frame st.data ∧
        r.LeafK x st.data ∧ BytesAt st.data.dmem (r.off 1016) (hashBytes A))
      ⟨m, Host.addrOf (r.k + NativeRustcX64.Sphincs.WotsLeaf.b47Offset)⟩ := by
  refine leaf_block r hp hpre Sphincs.WotsLeaf.b47_in_code (List.cons_ne_nil _ _) run_b47 hF
    ⟨hR.keep.r12, hR.rbx.trans (eval_ptr' 1048).symm, hR.r15.trans (eval_ptr' 2344).symm,
      trivial⟩ fun st1 hwf1 hm1 hpc1 ↦ ?_
  have hc1 := Run.AtCall.of_match r hpre hF hm1 hwf1 rfl rfl
  have hR1 := hR.of_block hpre hm1 hwf1 (by decide) rfl rfl rfl (by decide) (by decide)
  have h0 : Run.RegIs st1.data .rdi (r.off 1016) := (hm1.regs .rdi _ rfl).trans (eval_ptr' 1016)
  have h1 : Run.RegIs st1.data .rsi (r.off 2344) := (hm1.regs .rsi _ rfl).trans (eval_ptr' 2344)
  have hmap := (r.frame_mapped hpre hF.2.2.2 (a := 2344) (n := 344) (by decide)).1
  have hH1 : Keccak.HasherHolds (bytesOf st1.data.dmem (r.off 2344) 344) A := by
    have := bytesOf_eq (r.bytesAt_kept hpre hm1 hwf1 (by rw [Hasher.length_bytesOf]; decide)
      (Hasher.bytesAt_bytesOf hmap) (by rw [Hasher.length_bytesOf]; decide))
      (Hasher.length_bytesOf _ _ _)
    rw [this]
    exact hH
  refine Eventually.bind (Spec.apply hc.2.2.2.1 hpc1.1
    (r.finalize_pre hpre hc1 h0 h1 (by decide) (by decide) (Or.inl (by decide)) ⟨_, hH1⟩))
    fun st2 h' ↦ ?_
  obtain ⟨hD, hout, hS⟩ := r.finalize_out h0 h1 h'.2.2
  have hR2 := hR1.of_call hpre hc1 hS (a := 1016) (n := 32) (by decide) (by decide) (le_refl _)
    (by decide) (Or.inr (by decide)) hout
  refine .done _ ⟨?_, r.frame_of_call hpre hc1 hS h'.2.1 (by decide) (le_refl _) hout, hR2.keep, ?_⟩
  · rw [h'.1, hpc1.2]
    exact pc_after' NativeRustcX64.Sphincs.WotsLeaf.b47_next
  · rw [finalize_eq hH1] at hD
    exact hD

/-- **`b48`**: the digits copied to `2344`, RBX that address. -/
theorem stage7 (hp : Placed Sphincs.WotsLeaf.code r.k) (hc : Callees) (hpre : r.Pre)
    {x D : List UInt8} {m : MachineData} (hF : r.Frame m) (hK : r.LeafK x m)
    (hD : BytesAt m.dmem (r.off 1016) D) (hDl : D.length = 32) :
    Eventually (step1 Host.exe) (fun st ↦
      st.pc = Host.addrOf (r.k + NativeRustcX64.Sphincs.WotsLeaf.b49Offset) ∧ r.Frame st.data ∧
        r.LeafK x st.data ∧ Run.RegIs st.data .rbx (r.off 2344) ∧
        BytesAt st.data.dmem (r.off 2344) x ∧ BytesAt st.data.dmem (r.off 1016) D)
      ⟨m, Host.addrOf (r.k + NativeRustcX64.Sphincs.WotsLeaf.b48Offset)⟩ := by
  refine leaf_block r hp hpre Sphincs.WotsLeaf.b48_in_code (List.cons_ne_nil _ _) run_b48 hF
    ⟨hK.r12, trivial⟩ fun st1 hwf1 hm1 hpc1 ↦ ?_
  have hc1 := Run.AtCall.of_match r hpre hF hm1 hwf1 rfl rfl
  have hK1 := hK.of_block hpre hm1 hwf1 (by decide) rfl
  have h0 : Run.RegIs st1.data .rdi (r.off 2344) := (hm1.regs .rdi _ rfl).trans (eval_ptr' 2344)
  have h1 : Run.RegIs st1.data .rsi (r.off 8) := (hm1.regs .rsi _ rfl).trans (eval_ptr' 8)
  have h2 : (reg st1.data .rdx).toNat = 72 := regIs_toNat' (hm1.regs .rdx _ rfl) (by decide)
  have hD1 : BytesAt st1.data.dmem (r.off 1016) D :=
    r.bytesAt_kept hpre hm1 hwf1 (by omega) hD (by rw [hDl]; decide)
  have hx1 : BytesAt st1.data.dmem (r.off 8) x :=
    r.bytesAt_kept hpre hm1 hwf1 (by have := hK.len; omega) hK.digits
      (by rw [hK.len]; decide)
  refine Eventually.bind (Spec.apply hc.1 hpc1.1
    (r.memcpy_pre hpre hc1 h0 h1 h2 (by decide) (by decide) (Or.inr (by decide)))) fun st2 h' ↦ ?_
  obtain ⟨hB, hout, hS⟩ := r.memcpy_out h0 h1 h2 h'.2.2
  refine .done _ ⟨?_, r.frame_of_call hpre hc1 hS h'.2.1 (by decide) (Nat.zero_le _) hout,
    hK1.of_call hpre hc1 hS (by decide) (by decide) (Nat.zero_le _) hout,
    regIs_of_saved' rfl ((hm1.regs .rbx _ rfl).trans (eval_ptr' 2344)) hS, ?_,
    r.bytesAt_of_call hpre hc1 (by decide) (Nat.zero_le _) hout (by rw [hDl]; decide)
      (by rw [hDl]; decide) hD1⟩
  · rw [h'.1, hpc1.2]
    exact pc_after' NativeRustcX64.Sphincs.WotsLeaf.b48_next
  · rw [bytesOf_eq hx1 hK.len] at hB
    exact hB

end

end

end NativeRustcX64.WotsLeafProof
