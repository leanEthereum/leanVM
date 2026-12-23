module

public import NativeRustcX64.SphincsVerify.Layers.Layer0

/-!
# Layer 1 (`b79` to `b81`, x86-64)

`b79` copies layer 0's root (`9944`) to `8344`, builds layer 1's key at `768` (layer `1`, the tree
`idx >> 10` from the index's word at `112`, the leaf `(idx >> 5) & 31` from R12 `= idx >> 5`) and
calls `wots_leaf`; `b80` tests the tag; `b81` calls `tree_fold` with layer 1's path.
-/

namespace NativeRustcX64.SphincsVerifyProof.Layers

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym NativeRustcX64.Sphincs.SphincsVerify
  LeanVM.Protocol.KeccakHash

public section

variable (r : Run) [Host]

/-- **Layer 1's `wots_leaf`** from `b79`, and the tag's test. -/
theorem wots1 (hp : Placed code r.k) (hpre : r.Pre) (hlc : LayerCallees) {m : MachineData}
    {s : List UInt8} (hLI : LI r m) (hs : s.length = 20) (hroot : BytesAt m.dmem (r.off 9944) s)
    (hbx : Run.RegIs m .rbx (r.off 40)) (h14 : Run.RegIs m .r14 (r.off 768))
    (h15 : Run.RegIs m .r15 (r.off 9985)) (h12 : Run.RegIs m .r12 (r.idx >>> (5 : UInt64)).toBitVec) :
    Eventually (step1 Host.exe)
      (WotsOut r 1 s b81Offset fun m ↦ Run.RegIs m .r15 (r.off 9985) ∧
        Run.RegIs m .r12 (r.idx >>> (5 : UInt64)).toBitVec) ⟨m, r.pc b79Offset⟩ := by
  obtain ⟨-, -, h144, -, -⟩ := id hLI
  refine wots_stage r hp hpre hlc (l := 1) (by native_decide) b79_in_code (jn := b80Offset) (jt := b81Offset)
    rfl run_b79 (by native_decide) rfl (by native_decide) rfl rfl rfl rfl rfl rfl b80_in_code rfl run_b80
    (by native_decide) rfl hLI
    ⟨hbx.trans (eval_base r rfl 40).symm, h14.trans (eval_base r rfl 768).symm, trivial⟩ trivial hs
    (fun m m' h ⟨h15, h12⟩ ↦ ⟨(h .r15 (by simp)).trans h15, (h .r12 (by simp)).trans h12⟩)
    fun m₁ hm₁ ↦ ?_
  refine ⟨?_, ?_, fun m₂ hS ↦ ?_⟩
  · exact copy hm₁ (r := 0) (o := 8344) (r' := 0) (o' := 9944) (n := 20) rfl (by native_decide) (by native_decide) hs
      (by rw [Run.env_base0]; exact hroot)
  · rw [show r.key 1 = _ from key1_eq r.idx]
    refine bytesAt_keyBytes r ?_ ?_ ?_
    · exact bytesAt_lit hm₁ (r := 0) (o := 768) rfl (by native_decide) (c := 1) (by native_decide)
    · have := bytesAt_val hm₁ (r := 0) (o := 776) rfl (by native_decide)
        (v := .bin .shr .W32 (.load 0 112 8) (.lit 10)) (by native_decide)
      rw [show Sym.eval (r.env m (fun _ ↦ 0) (r.pc b80Offset).toBitVec)
        (.bin .shr .W32 (.load 0 112 8) (.lit 10)) =
        ((r.idx >>> (5 : UInt64)) >>> (5 : UInt64)).toBitVec from
          tree1_val r.idx (idx_lt r) _ (load_word_eq _ (by rw [Run.env_base0]; exact h144))] at this
      exact this
    · exact bytesAt_low hm₁ (r := 0) (o := 784) (sz := 16944)
        (v := .bin .and .W32 (.un .trunc .W32 (.reg .r12)) (.lit 31)) rfl (by native_decide) (by native_decide)
        (leaf1_low r.idx _ h12)
  · exact ⟨regIs_saved hS rfl ((hm₁.regs .r15 _ rfl).trans h15),
      regIs_saved hS rfl ((hm₁.regs .r12 _ rfl).trans h12)⟩

/-- **Layer 1's `tree_fold`** from `b81`: the root at `9944`, the registers `b82` and `b84` read. -/
theorem tree1 (hp : Placed code r.k) (hpre : r.Pre) (hlc : LayerCallees) {m : MachineData}
    (hLI : LI r m) (h15 : Run.RegIs m .r15 (r.off 9985))
    (h12 : Run.RegIs m .r12 (r.idx >>> (5 : UInt64)).toBitVec) {leaf : List UInt8}
    (hleaf : BytesAt m.dmem (r.off 9985) leaf) (hlen : leaf.length = 20)
    (hkey : BytesAt m.dmem (r.off 768) (keyBytes (r.key 1))) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b82Offset ∧
      TreeOut r (treeFold r.seed (r.key 1) leaf (r.sig.path 1))
        (fun m ↦ Run.RegIs m .rbx (r.off 40) ∧ Run.RegIs m .r14 (r.off 768) ∧
          Run.RegIs m .r15 (r.off 9985) ∧ Run.RegIs m .r12 (r.idx >>> (5 : UInt64)).toBitVec) st.data)
      ⟨m, r.pc b81Offset⟩ :=
  tree_stage r hp hpre hlc (l := 1) (n := 5) (by native_decide) rfl b81_in_code (jn := b82Offset) rfl
    run_b81 (by native_decide) rfl (by native_decide) (by native_decide) (by native_decide) rfl rfl rfl rfl rfl rfl hLI
    ⟨h15.trans (eval_base r rfl 9985).symm, trivial⟩ trivial hleaf hlen hkey fun m₁ hm₁ m₂ hS ↦
    ⟨regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ rfl), regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ rfl),
      regIs_saved hS rfl ((hm₁.regs .r15 _ rfl).trans (eval_base r rfl 9985)),
      regIs_saved hS rfl ((hm₁.regs .r12 _ rfl).trans h12)⟩

end

end NativeRustcX64.SphincsVerifyProof.Layers
