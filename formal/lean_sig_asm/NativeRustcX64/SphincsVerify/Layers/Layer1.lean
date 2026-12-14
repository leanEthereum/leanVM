module

public import NativeRustcX64.SphincsVerify.Layers.Layer0

/-!
# Layer 1 (`b76` to `b78`, x86-64)

`b76` copies layer 0's root (`2000`) to `80`, builds layer 1's key at `120` (layer `1`, the tree
`idx >> 10` and the leaf `(idx >> 5) & 31` from R12 `= idx >> 5`) and calls `wots_leaf`; `b77`
tests the tag; `b78` calls `tree_fold` with layer 1's path.
-/

namespace NativeRustcX64.SphincsVerifyProof.Layers

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym NativeRustcX64.Sphincs.SphincsVerify
  LeanVM.Protocol.KeccakHash

public section

variable (r : Run) [Host]

/-- **Layer 1's `wots_leaf`** from `b76`, and the tag's test. -/
theorem wots1 (hp : Placed code r.k) (hpre : r.Pre) (hlc : LayerCallees) {m : MachineData}
    {s : List UInt8} (hLI : LI r m) (hs : s.length = 18) (hroot : BytesAt m.dmem (r.off 2000) s)
    (hbx : Run.RegIs m .rbx (r.off 40)) (h14 : Run.RegIs m .r14 (r.off 120))
    (h15 : Run.RegIs m .r15 (r.off 2037)) (h12 : Run.RegIs m .r12 (r.idx >>> (5 : UInt64)).toBitVec) :
    Eventually (step1 Host.exe)
      (WotsOut r 1 s b78Offset fun m ↦ Run.RegIs m .r15 (r.off 2037)) ⟨m, r.pc b76Offset⟩ := by
  refine wots_stage r hp hpre hlc (l := 1) (by decide) b76_in_code (jn := b77Offset) (jt := b78Offset)
    rfl run_b76 (by decide) rfl (by decide) rfl rfl rfl rfl rfl rfl b77_in_code rfl run_b77
    (by decide) rfl hLI
    ⟨hbx.trans (eval_base r rfl 40).symm, h14.trans (eval_base r rfl 120).symm,
      h15.trans (eval_base r rfl 2037).symm, trivial⟩ trivial hs
    (fun m m' h h15 ↦ (h .r15 (by simp)).trans h15) fun m₁ hm₁ ↦ ?_
  refine ⟨?_, ?_, fun m₂ hS ↦ ?_⟩
  · exact copy hm₁ (r := 0) (o := 80) (r' := 0) (o' := 2000) (n := 18) rfl (by decide) (by decide) hs
      (by rw [Run.env_base0]; exact hroot)
  · rw [show r.key 1 = _ from key1_eq r.idx]
    refine bytesAt_keyBytes r ?_ ?_ ?_
    · exact bytesAt_lit hm₁ (r := 0) (o := 120) rfl (by decide) (c := 1) (by decide)
    · have := bytesAt_val hm₁ (r := 0) (o := 128) rfl (by decide)
        (v := .bin .shr .W32 (.un .trunc .W32 (.reg .r12)) (.lit 5)) (by decide)
      rw [show Sym.eval (r.env m (fun _ ↦ 0) (r.pc b77Offset).toBitVec)
        (.bin .shr .W32 (.un .trunc .W32 (.reg .r12)) (.lit 5)) =
        ((r.idx >>> (5 : UInt64)) >>> (5 : UInt64)).toBitVec from tree1_val r.idx (idx_lt r) _ h12] at this
      exact this
    · exact bytesAt_low hm₁ (r := 0) (o := 136) (sz := 14400)
        (v := .bin .and .W32 (.reg .r12) (.lit 31)) rfl (by decide) (by decide)
        (leaf1_low r.idx (idx_lt r) _ h12)
  · exact regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ rfl)

/-- **Layer 1's `tree_fold`** from `b78`: the root at `2000`, the registers `b79` and `b81` read. -/
theorem tree1 (hp : Placed code r.k) (hpre : r.Pre) (hlc : LayerCallees) {m : MachineData}
    (hLI : LI r m) (h15 : Run.RegIs m .r15 (r.off 2037)) {leaf : List UInt8}
    (hleaf : BytesAt m.dmem (r.off 2037) leaf) (hlen : leaf.length = 18)
    (hkey : BytesAt m.dmem (r.off 120) (keyBytes (r.key 1))) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b79Offset ∧
      TreeOut r (treeFold r.seed (r.key 1) leaf (r.sig.path 1))
        (fun m ↦ Run.RegIs m .rbx (r.off 40) ∧ Run.RegIs m .r14 (r.off 120) ∧
          Run.RegIs m .r15 (r.off 2037)) st.data) ⟨m, r.pc b78Offset⟩ :=
  tree_stage r hp hpre hlc (l := 1) (n := 5) (by decide) rfl b78_in_code (jn := b79Offset) rfl
    run_b78 (by decide) rfl (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl hLI
    ⟨h15.trans (eval_base r rfl 2037).symm, trivial⟩ trivial hleaf hlen hkey fun m₁ hm₁ m₂ hS ↦
    ⟨regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ rfl), regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ rfl),
      regIs_saved hS rfl ((hm₁.regs .r15 _ rfl).trans
        ((eval_base r rfl 2037)))⟩

end

end NativeRustcX64.SphincsVerifyProof.Layers
