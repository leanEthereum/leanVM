module

public import NativeRustcX64.SphincsVerify.Layers.Layer1

/-!
# Layer 2 (`b81` to `b83`, x86-64)

`b81` copies layer 1's root (`9168`) to `80`, builds layer 2's key at `792` (layer `2`, tree `0`,
the leaf `idx >> 10`, R12 `= idx >> 5` shifted by 5 in 32 bits) and calls `wots_leaf`; `b82` tests
the tag; `b83` calls `tree_fold` with layer 2's path of 20 nodes.
-/

namespace NativeRustcX64.SphincsVerifyProof.Layers

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym NativeRustcX64.Sphincs.SphincsVerify
  LeanVM.Protocol.KeccakHash

public section

variable (r : Run) [Host]

/-- **Layer 2's `wots_leaf`** from `b81`, and the tag's test. -/
theorem wots2 (hp : Placed code r.k) (hpre : r.Pre) (hlc : LayerCallees) {m : MachineData}
    {s : List UInt8} (hLI : LI r m) (hs : s.length = 20) (hroot : BytesAt m.dmem (r.off 9168) s)
    (hbx : Run.RegIs m .rbx (r.off 40)) (h14 : Run.RegIs m .r14 (r.off 792))
    (h15 : Run.RegIs m .r15 (r.off 9209)) (h12 : Run.RegIs m .r12 (r.idx >>> (5 : UInt64)).toBitVec) :
    Eventually (step1 Host.exe)
      (WotsOut r 2 s b83Offset fun m ↦ Run.RegIs m .r15 (r.off 9209)) ⟨m, r.pc b81Offset⟩ := by
  refine wots_stage r hp hpre hlc (l := 2) (by decide) b81_in_code (jn := b82Offset) (jt := b83Offset)
    rfl run_b81 (by decide) rfl (by decide) rfl rfl rfl rfl rfl rfl b82_in_code rfl run_b82
    (by decide) rfl hLI
    ⟨hbx.trans (eval_base r rfl 40).symm, h14.trans (eval_base r rfl 792).symm, trivial⟩ trivial hs
    (fun m m' h h15 ↦ (h .r15 (by simp)).trans h15) fun m₁ hm₁ ↦ ?_
  refine ⟨?_, ?_, fun m₂ hS ↦ ?_⟩
  · exact copy hm₁ (r := 0) (o := 80) (r' := 0) (o' := 9168) (n := 20) rfl (by decide) (by decide) hs
      (by rw [Run.env_base0]; exact hroot)
  · rw [show r.key 2 = _ from key2_eq r.idx, tree2_zero r.idx (idx_lt r)]
    refine bytesAt_keyBytes r ?_ ?_ ?_
    · exact bytesAt_lit hm₁ (r := 0) (o := 792) rfl (by decide) (c := 2) (by decide)
    · exact bytesAt_lit hm₁ (r := 0) (o := 800) rfl (by decide) (c := 0) (by decide)
    · exact bytesAt_low hm₁ (r := 0) (o := 808) (sz := 17312)
        (v := .bin .shr .W32 (.reg .r12) (.lit 5)) rfl (by decide) (by decide)
        (leaf2_low r.idx (idx_lt r) _ h12)
  · exact regIs_saved hS rfl ((hm₁.regs .r15 _ rfl).trans h15)

/-- **Layer 2's `tree_fold`** from `b83`: the root at `9168`. -/
theorem tree2 (hp : Placed code r.k) (hpre : r.Pre) (hlc : LayerCallees) {m : MachineData}
    (hLI : LI r m) (h15 : Run.RegIs m .r15 (r.off 9209)) {leaf : List UInt8}
    (hleaf : BytesAt m.dmem (r.off 9209) leaf) (hlen : leaf.length = 20)
    (hkey : BytesAt m.dmem (r.off 792) (keyBytes (r.key 2))) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b84Offset ∧
      TreeOut r (treeFold r.seed (r.key 2) leaf (r.sig.path 2)) (fun _ ↦ True) st.data)
      ⟨m, r.pc b83Offset⟩ :=
  tree_stage r hp hpre hlc (l := 2) (n := 20) (by decide) rfl b83_in_code (jn := b84Offset) rfl
    run_b83 (by decide) rfl (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl hLI
    ⟨h15.trans (eval_base r rfl 9209).symm, trivial⟩ trivial hleaf hlen hkey fun _ _ _ _ ↦ trivial

end

end NativeRustcX64.SphincsVerifyProof.Layers
