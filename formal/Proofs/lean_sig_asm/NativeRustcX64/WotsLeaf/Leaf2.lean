module

public import NativeRustcX64.WotsLeaf.Leaf1
public meta import NativeRustcX64.WotsLeaf.Bytes
public meta import NativeRustcX64.WotsLeaf.Leaf1

/-!
# The leaf: the address and the hasher (x86-64)

`stage2`: `b43`, the address at `1328` and the hasher at `1560` zeroed.
-/

namespace NativeRustcX64.WotsLeafProof

open NativeRustc NativeRustc.Keccak LeanVM.Protocol.KeccakHash NativeRustcX64.Sym
  NativeRustc.Sphincs

public section

section
variable [Host] {r : Run}

/-- **`b43` and `memset`**: the address at `1328`, the hasher at `1560` zeroed. -/
theorem stage2 (hp : Placed Sphincs.WotsLeaf.code r.k) (hc : Callees) (hpre : r.Pre)
    {x E : List UInt8} (hEl : E.length = 800) {m : MachineData} (hF : r.Frame m)
    (hK : r.LeafK x m) (hbx : Run.RegIs m .rbx (r.off 528))
    (hE : BytesAt m.dmem (r.off 528) E) :
    Eventually (step1 Host.exe) (fun st ↦
      st.pc = Host.addrOf (r.k + NativeRustcX64.Sphincs.WotsLeaf.b44Offset) ∧ r.Frame st.data ∧
        r.LeafK x st.data ∧ Run.RegIs st.data .rbx (r.off 528) ∧
        Run.RegIs st.data .r15 (r.off 1560) ∧ BytesAt st.data.dmem (r.off 528) E ∧
        BytesAt st.data.dmem (r.off 1328) (r.key.adrs 1 0 0) ∧
        BytesAt st.data.dmem (r.off 1560) Keccak.new)
      ⟨m, Host.addrOf (r.k + NativeRustcX64.Sphincs.WotsLeaf.b43Offset)⟩ := by
  refine leaf_block r hp hpre Sphincs.WotsLeaf.b43_in_code (List.cons_ne_nil _ _) run_b43 hF
    ⟨(hbx.trans (eval_ptr' 528).symm), trivial⟩ fun st1 hwf1 hm1 hpc1 ↦ ?_
  have hc1 := Run.AtCall.of_match r hpre hF hm1 hwf1 rfl rfl
  have hK1 := hK.of_block hpre hm1 hwf1 (by native_decide)
  have h0 : Run.RegIs st1.data .rdi (r.off 1560) := (hm1.regs .rdi _ rfl).trans (eval_ptr' 1560)
  have h1 : reg st1.data .rsi = 0 := hm1.regs .rsi _ rfl
  have h2 : (reg st1.data .rdx).toNat = 344 := regIs_toNat' (hm1.regs .rdx _ rfl) (by native_decide)
  have hE1 : BytesAt st1.data.dmem (r.off 528) E :=
    r.bytesAt_kept hpre hm1 hwf1 (by omega) hE (by rw [hEl]; native_decide)
  have hadr : BytesAt st1.data.dmem (r.off 1328) (r.key.adrs 1 0 0) := by
    rw [adrs1_eq]
    have e0 := regs0' (r := r) m (fun _ ↦ 0) (Host.addrOf (r.k + NativeRustcX64.Sphincs.WotsLeaf.b43Offset + NativeRustcX64.Sphincs.WotsLeaf.b43.length)).toBitVec
    refine bytesAt_cat' (n := 1) (by simp) ?_ (bytesAt_cat' (n := 8) (by simp [be64]) ?_
      (bytesAt_cat' (n := 1) (by simp) ?_ (bytesAt_cat' (n := 4) (by simp [be32]) ?_ ?_)))
    · exact frame_write_tz hm1 e0 (o := 1328) (o' := 7) (n := 1) (by native_decide) (w := .W8) rfl
        (by native_decide) (by native_decide) rfl (by native_decide) hK.layer
    · exact frame_write_load hm1 e0 (o := 1329) (o' := 224) (n := 8) (by native_decide)
        (by native_decide) (by simp [be64]) (by native_decide) hK.tree
    · have := frame_write_val hm1 e0 (o := 1337) (n := 1) (by native_decide) (v := .lit 1) (by native_decide)
      convert this using 1
      simp only [Sym.eval]
      native_decide
    · exact frame_write_load hm1 e0 (o := 1338) (o' := 180) (n := 4) (by native_decide)
        (by native_decide) (by simp [be32]) (by native_decide) hK.leaf
    · have := frame_write_val hm1 e0 (o := 1342) (n := 8) (by native_decide) (v := .lit 0) (by native_decide)
      convert this using 1
      simp only [Sym.eval]
      native_decide
  refine Eventually.bind (Spec.apply hc.2.1 hpc1.1 (r.memset_pre hpre hc1 h0 h2 (by native_decide)))
    fun st2 h' ↦ ?_
  obtain ⟨hZ, hout, hS⟩ := r.memset_out h0 h2 h'.2.2
  refine .done _ ⟨?_, r.frame_of_call hpre hc1 hS h'.2.1 (by native_decide) (Nat.zero_le _) hout,
    hK1.of_call hpre hc1 (m' := st2.data) (by native_decide) (by native_decide) (Nat.zero_le _) hout,
    regIs_of_saved' rfl ((hm1.regs .rbx _ rfl).trans (eval_ptr' 528)) hS,
    regIs_of_saved' (x := .r15) rfl ((hm1.regs .r15 _ rfl).trans (eval_ptr' 1560)) hS,
    r.bytesAt_of_call hpre hc1 (by native_decide) (Nat.zero_le _) hout (by rw [hEl]; native_decide)
      (by rw [hEl]; native_decide) hE1,
    r.bytesAt_of_call hpre hc1 (by native_decide) (Nat.zero_le _) hout (by rw [length_keyAdrs]; native_decide)
      (by rw [length_keyAdrs]; native_decide) hadr, ?_⟩
  · rw [h'.1, hpc1.2]
    exact pc_after' NativeRustcX64.Sphincs.WotsLeaf.b43_next
  · have : UInt8.ofNat (reg st1.data .rsi).toNat = 0 := by rw [h1]; rfl
    rw [this] at hZ
    exact hZ

end

end

end NativeRustcX64.WotsLeafProof
