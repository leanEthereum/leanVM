module

public import NativeRustcX64.WotsLeaf.Leaf1

/-!
# The leaf: the address and the hasher (x86-64)

`stage2`: `b42`, the address at `1144` and the hasher at `1376` zeroed.
-/

namespace NativeRustcX64.WotsLeafProof

open NativeRustc NativeRustc.Keccak LeanVM.Protocol.KeccakHash NativeRustcX64.Sym
  NativeRustc.Sphincs

public section

section
variable [Host] {r : Run}

/-- **`b42` and `memset`**: the address at `1144`, the hasher at `1376` zeroed. -/
theorem stage2 (hp : Placed Sphincs.WotsLeaf.code r.k) (hc : Callees) (hpre : r.Pre)
    {x E : List UInt8} (hEl : E.length = 648) {m : MachineData} (hF : r.Frame m)
    (hK : r.LeafK x m) (hbx : Run.RegIs m .rbx (r.off 328))
    (hE : BytesAt m.dmem (r.off 328) E) :
    Eventually (step1 Host.exe) (fun st ↦
      st.pc = Host.addrOf (r.k + NativeRustcX64.Sphincs.WotsLeaf.b43Offset) ∧ r.Frame st.data ∧
        r.LeafK x st.data ∧ Run.RegIs st.data .rbx (r.off 328) ∧
        Run.RegIs st.data .r15 (r.off 1376) ∧ BytesAt st.data.dmem (r.off 328) E ∧
        BytesAt st.data.dmem (r.off 1144) (r.key.adrs 1 0 0) ∧
        BytesAt st.data.dmem (r.off 1376) Keccak.new)
      ⟨m, Host.addrOf (r.k + NativeRustcX64.Sphincs.WotsLeaf.b42Offset)⟩ := by
  refine leaf_block r hp hpre Sphincs.WotsLeaf.b42_in_code (List.cons_ne_nil _ _) run_b42 hF
    ⟨(hbx.trans (eval_ptr' 328).symm), trivial⟩ fun st1 hwf1 hm1 hpc1 ↦ ?_
  have hc1 := Run.AtCall.of_match r hpre hF hm1 hwf1 rfl rfl
  have hK1 := hK.of_block hpre hm1 hwf1 (by decide)
  have h0 : Run.RegIs st1.data .rdi (r.off 1376) := (hm1.regs .rdi _ rfl).trans (eval_ptr' 1376)
  have h1 : reg st1.data .rsi = 0 := hm1.regs .rsi _ rfl
  have h2 : (reg st1.data .rdx).toNat = 344 := regIs_toNat' (hm1.regs .rdx _ rfl) (by decide)
  have hE1 : BytesAt st1.data.dmem (r.off 328) E :=
    r.bytesAt_kept hpre hm1 hwf1 (by omega) hE (by rw [hEl]; decide)
  have hadr : BytesAt st1.data.dmem (r.off 1144) (r.key.adrs 1 0 0) := by
    rw [adrs1_eq]
    have e0 := regs0' (r := r) m (fun _ ↦ 0) (Host.addrOf (r.k + NativeRustcX64.Sphincs.WotsLeaf.b42Offset + NativeRustcX64.Sphincs.WotsLeaf.b42.length)).toBitVec
    refine bytesAt_cat' (n := 1) (by simp) ?_ (bytesAt_cat' (n := 8) (by simp [be64]) ?_
      (bytesAt_cat' (n := 1) (by simp) ?_ (bytesAt_cat' (n := 4) (by simp [be32]) ?_ ?_)))
    · exact frame_write_tz hm1 e0 (o := 1144) (o' := 11) (n := 1) (by decide) (w := .W8) rfl
        (by decide) (by decide +kernel) rfl (by decide) hK.layer
    · exact frame_write_load hm1 e0 (o := 1145) (o' := 224) (n := 8) (by decide)
        (by decide +kernel) (by simp [be64]) (by decide) hK.tree
    · have := frame_write_val hm1 e0 (o := 1153) (n := 1) (by decide) (v := .lit 1) (by decide +kernel)
      convert this using 1
      simp only [Sym.eval]
      decide
    · exact frame_write_load hm1 e0 (o := 1154) (o' := 180) (n := 4) (by decide)
        (by decide +kernel) (by simp [be32]) (by decide) hK.leaf
    · have := frame_write_val hm1 e0 (o := 1158) (n := 8) (by decide) (v := .lit 0) (by decide +kernel)
      convert this using 1
      simp only [Sym.eval]
      decide
  refine Eventually.bind (Spec.apply hc.2.1 hpc1.1 (r.memset_pre hpre hc1 h0 h2 (by decide)))
    fun st2 h' ↦ ?_
  obtain ⟨hZ, hout, hS⟩ := r.memset_out h0 h2 h'.2.2
  refine .done _ ⟨?_, r.frame_of_call hpre hc1 hS h'.2.1 (by decide) (Nat.zero_le _) hout,
    hK1.of_call hpre hc1 (m' := st2.data) (by decide) (by decide) (Nat.zero_le _) hout,
    regIs_of_saved' rfl ((hm1.regs .rbx _ rfl).trans (eval_ptr' 328)) hS,
    regIs_of_saved' (x := .r15) rfl ((hm1.regs .r15 _ rfl).trans (eval_ptr' 1376)) hS,
    r.bytesAt_of_call hpre hc1 (by decide) (Nat.zero_le _) hout (by rw [hEl]; decide)
      (by rw [hEl]; decide) hE1,
    r.bytesAt_of_call hpre hc1 (by decide) (Nat.zero_le _) hout (by rw [length_keyAdrs]; decide)
      (by rw [length_keyAdrs]; decide) hadr, ?_⟩
  · rw [h'.1, hpc1.2]
    exact pc_after' NativeRustcX64.Sphincs.WotsLeaf.b42_next
  · have : UInt8.ofNat (reg st1.data .rsi).toNat = 0 := by rw [h1]; rfl
    rw [this] at hZ
    exact hZ

end

end

end NativeRustcX64.WotsLeafProof
