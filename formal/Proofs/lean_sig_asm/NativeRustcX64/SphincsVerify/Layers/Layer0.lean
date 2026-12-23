module

public import NativeRustcX64.SphincsVerify.Layers.Tree
public import NativeRustcX64.SphincsVerify.Layers.Num

/-!
# Layer 0 (`b76` to `b78`, x86-64)

`b76` builds layer 0's key at `768` (layer `0`, the tree `idx >> 5` from `120`, the leaf `idx & 31`
from `108`) and calls `wots_leaf` on the FORS key at `8344`; `b77` tests the tag; `b78` calls
`tree_fold` on the leaf with layer 0's path. R12 keeps the tree word `idx >> 5` for layers 1 and 2.
-/

namespace NativeRustcX64.SphincsVerifyProof.Layers

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym NativeRustcX64.Sphincs.SphincsVerify
  LeanVM.Protocol.KeccakHash

public section

variable (r : Run) [Host]

/-- **Layer 0's `wots_leaf`** from `b76`, and the tag's test. -/
theorem wots0 (hp : Placed code r.k) (hpre : r.Pre) (hlc : LayerCallees) {m : MachineData}
    (hLI : LI r m) (h14 : Run.RegIs m .r14 (r.off 40)) (hbx : Run.RegIs m .rbx (r.off 8344))
    (hmsg : BytesAt m.dmem (r.off 8344) r.forsPk) :
    Eventually (step1 Host.exe)
      (WotsOut r 0 r.forsPk b78Offset fun m ↦ Run.RegIs m .r12 (r.idx >>> (5 : UInt64)).toBitVec)
      ⟨m, r.pc b76Offset⟩ := by
  obtain ⟨hF, -, -, h152, h128⟩ := id hLI
  refine wots_stage r hp hpre hlc (l := 0) (by native_decide) b76_in_code (jn := b77Offset) (jt := b78Offset)
    rfl run_b76 (by native_decide) rfl (by native_decide) rfl rfl rfl rfl rfl rfl b77_in_code rfl run_b77
    (by native_decide) rfl hLI
    ⟨h14.trans (eval_base r rfl 40).symm, hbx.trans (eval_base r rfl 8344).symm, trivial⟩ trivial
    (length_forsPk r)
    (fun m m' h h12 ↦ (h .r12 (by simp)).trans h12) fun m₁ hm₁ ↦ ?_
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) (r.pc b77Offset).toBitVec
  refine ⟨r.bytesAt_kept hpre hm₁ hwf (by rw [length_forsPk]; omega) hmsg
    (by rw [length_forsPk]; native_decide), ?_, fun m₂ hS ↦ ?_⟩
  · rw [show r.key 0 = _ from key0_eq r.idx]
    refine bytesAt_keyBytes r ?_ ?_ ?_
    · exact bytesAt_lit hm₁ (r := 0) (o := 768) rfl (by native_decide) (c := 0) (by native_decide)
    · exact copy hm₁ (r := 0) (o := 776) (r' := 0) (o' := 120) (n := 8) rfl (by native_decide) (by native_decide)
        (length_wordBytes _) (by rw [Run.env_base0]; exact h152)
    · rw [← take4_wordBytes]
      exact copy hm₁ (r := 0) (o := 784) (r' := 0) (o' := 108) (n := 4) rfl (by native_decide) (by native_decide)
        (by simp [length_wordBytes]) (by rw [Run.env_base0]; exact h128)
  · exact regIs_saved hS rfl ((hm₁.regs .r12 _ rfl).trans
      (load_word_eq _ (by rw [Run.env_base0]; exact h152)))

/-- **Layer 0's `tree_fold`** from `b78`: the root at `9944`, the registers `b79` reads. -/
theorem tree0 (hp : Placed code r.k) (hpre : r.Pre) (hlc : LayerCallees) {m : MachineData}
    (hLI : LI r m) (h12 : Run.RegIs m .r12 (r.idx >>> (5 : UInt64)).toBitVec) {leaf : List UInt8}
    (hleaf : BytesAt m.dmem (r.off 9985) leaf) (hlen : leaf.length = 20)
    (hkey : BytesAt m.dmem (r.off 768) (keyBytes (r.key 0))) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b79Offset ∧
      TreeOut r (treeFold r.seed (r.key 0) leaf (r.sig.path 0))
        (fun m ↦ Run.RegIs m .rbx (r.off 40) ∧ Run.RegIs m .r14 (r.off 768) ∧
          Run.RegIs m .r15 (r.off 9985) ∧ Run.RegIs m .r12 (r.idx >>> (5 : UInt64)).toBitVec) st.data)
      ⟨m, r.pc b78Offset⟩ :=
  tree_stage r hp hpre hlc (l := 0) (n := 5) (by native_decide) rfl b78_in_code (jn := b79Offset) rfl
    run_b78 (by native_decide) rfl (by native_decide) (by native_decide) (by native_decide) rfl rfl rfl rfl rfl rfl hLI trivial
    trivial hleaf hlen hkey fun m₁ hm₁ m₂ hS ↦
    ⟨regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ rfl), regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ rfl),
      regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ rfl),
      regIs_saved hS rfl ((hm₁.regs .r12 _ rfl).trans h12)⟩

end

end NativeRustcX64.SphincsVerifyProof.Layers
