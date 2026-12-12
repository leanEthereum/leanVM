module

public import NativeRustcX64.SphincsVerify.Layers.Tree
public import NativeRustcX64.SphincsVerify.Layers.Num

/-!
# Layer 0 (`b73` to `b75`, x86-64)

`b73` builds layer 0's key at `120` (layer `0`, the tree `idx >> 5` from `808`, the leaf `idx & 31`
from `800`) and calls `wots_leaf` on the FORS key at `80`; `b74` tests the tag; `b75` calls
`tree_fold` on the leaf with layer 0's path. R12 keeps the tree word `idx >> 5` for layer 1.
-/

namespace NativeRustcX64.SphincsVerifyProof.Layers

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym NativeRustcX64.Sphincs.SphincsVerify
  LeanVM.Protocol.KeccakHash

public section

variable (r : Run) [Host]

/-- **Layer 0's `wots_leaf`** from `b73`, and the tag's test. -/
theorem wots0 (hp : Placed code r.k) (hpre : r.Pre) (hlc : LayerCallees) {m : MachineData}
    (hLI : LI r m) (hbx : Run.RegIs m .rbx (r.off 40)) (h15 : Run.RegIs m .r15 (r.off 80))
    (hmsg : BytesAt m.dmem (r.off 80) r.forsPk) :
    Eventually (step1 Host.exe)
      (WotsOut r 0 r.forsPk b75Offset fun m ↦ Run.RegIs m .r12 (r.idx >>> (5 : UInt64)).toBitVec)
      ⟨m, r.pc b73Offset⟩ := by
  obtain ⟨hF, -, h808, h800, -⟩ := id hLI
  refine wots_stage r hp hpre hlc (l := 0) (by decide) b73_in_code (jn := b74Offset) (jt := b75Offset)
    rfl run_b73 (by decide) rfl (by decide) rfl rfl rfl rfl rfl rfl b74_in_code rfl run_b74
    (by decide) rfl hLI
    ⟨hbx.trans (eval_base r rfl 40).symm, h15.trans (eval_base r rfl 80).symm, trivial⟩ trivial
    (length_forsPk r)
    (fun m m' h h12 ↦ (h .r12 (by simp)).trans h12) fun m₁ hm₁ ↦ ?_
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) (r.pc b74Offset).toBitVec
  refine ⟨r.bytesAt_kept hpre hm₁ hwf (by rw [length_forsPk]; omega) hmsg
    (by rw [length_forsPk]; decide), ?_, fun m₂ hS ↦ ?_⟩
  · rw [show r.key 0 = _ from key0_eq r.idx]
    refine bytesAt_keyBytes r ?_ ?_ ?_
    · exact bytesAt_lit hm₁ (r := 0) (o := 120) rfl (by decide) (c := 0) (by decide)
    · exact copy hm₁ (r := 0) (o := 128) (r' := 0) (o' := 808) (n := 8) rfl (by decide) (by decide)
        (length_wordBytes _) (by rw [Run.env_base0]; exact h808)
    · exact bytesAt_low hm₁ (r := 0) (o := 136) (sz := 14400) (v := .un .trunc .W32 (.load 0 800 8))
        rfl (by decide) (by decide)
        (low4_trunc_load _ (load_word_eq _ (by rw [Run.env_base0]; exact h800)))
  · exact regIs_saved hS rfl ((hm₁.regs .r12 _ rfl).trans
      (load_word_eq _ (by rw [Run.env_base0]; exact h808)))

/-- **Layer 0's `tree_fold`** from `b75`: the root at `2000`, the registers `b76` reads. -/
theorem tree0 (hp : Placed code r.k) (hpre : r.Pre) (hlc : LayerCallees) {m : MachineData}
    (hLI : LI r m) (h12 : Run.RegIs m .r12 (r.idx >>> (5 : UInt64)).toBitVec) {leaf : List UInt8}
    (hleaf : BytesAt m.dmem (r.off 2037) leaf) (hlen : leaf.length = 18)
    (hkey : BytesAt m.dmem (r.off 120) (keyBytes (r.key 0))) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b76Offset ∧
      TreeOut r (treeFold r.seed (r.key 0) leaf (r.sig.path 0))
        (fun m ↦ Run.RegIs m .rbx (r.off 40) ∧ Run.RegIs m .r14 (r.off 120) ∧
          Run.RegIs m .r15 (r.off 2037) ∧ Run.RegIs m .r12 (r.idx >>> (5 : UInt64)).toBitVec) st.data)
      ⟨m, r.pc b75Offset⟩ :=
  tree_stage r hp hpre hlc (l := 0) (n := 5) (by decide) rfl b75_in_code (jn := b76Offset) rfl
    run_b75 (by decide) rfl (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl hLI trivial
    trivial hleaf hlen hkey fun m₁ hm₁ m₂ hS ↦
    ⟨regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ rfl), regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ rfl),
      regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ rfl),
      regIs_saved hS rfl ((hm₁.regs .r12 _ rfl).trans h12)⟩

end

end NativeRustcX64.SphincsVerifyProof.Layers
