module

public import NativeRustcX64.SphincsVerify.Layers.Wots

/-!
# A layer's `tree_fold` (x86-64)

`tree_stage`: a block of the frame that copies the one-time leaf (`9985`, 20 bytes) to `9144` and
calls `tree_fold` on the seed (`40`), the layer's key (`768`), the leaf and the layer's path
(`1568 + 100 l`, `n` nodes): the root is at `9944`. What the block must supply for the layer is the
registers it leaves.
-/

namespace NativeRustcX64.SphincsVerifyProof.Layers

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym NativeRustcX64.Sphincs.SphincsVerify
  LeanVM.Protocol.KeccakHash

@[expose] public section

/-- **After a layer's `tree_fold`**: the root `s` at `9944` and the registers `P`. -/
def TreeOut (r : Run) [Labels] (s : List UInt8) (P : MachineData → Prop) (m : MachineData) : Prop :=
  LI r m ∧ BytesAt m.dmem (r.off 9944) s ∧ s.length = 20 ∧ P m

end

public section

variable (r : Run) [Host]

set_option linter.constructorNameAsVariable false in
/-- **A layer's `tree_fold`**: from the block at `jd`, the machine reaches `jn` with the root of
the leaf's path at `9944`. -/
theorem tree_stage (hp : Placed code r.k) (hpre : r.Pre) (hlc : LayerCallees) {l n : Nat}
    (hl : l < 3) (hn : n = layerHeights.getD l 0)
    {ds : List Directive} {jd jn : Nat} (hb : ds.IsInfixAt code jd) (hjn : jd + ds.length = jn)
    {k : List (Reg64 × Sym)} {bd : List (Sym × Nat)} {S' : SState}
    (hx : exec ds (fS k bd) = some (S', .call NativeRustcX64.Sphincs.TreeFold.entryLabel))
    (hfw : Run.frameWrites S' = true) (hrsp : S'.reg .rsp = some (.ptr 0 (-8)))
    (hkeep : liKeep S' = true) (hnk : Run.noWriteIn S' 768 20 = true)
    (hcp : copies S'.mem 0 9144 0 9985 20 = true)
    (hrdi : S'.reg .rdi = some (.ptr 0 9944)) (hrsi : S'.reg .rsi = some (.ptr 0 40))
    (hrdx : S'.reg .rdx = some (.ptr 0 768)) (hrcx : S'.reg .rcx = some (.ptr 0 9144))
    (hr8 : S'.reg .r8 = some (.ptr 0 ((1568 + 100 * l : Nat) : Int)))
    (hr9 : S'.reg .r9 = some (.lit n)) {m : MachineData} (hLI : LI r m)
    (hk : AllOf (fun p ↦ m.regs.get64 p.1 = p.2.eval (r.env m (fun _ ↦ 0) (r.pc jn).toBitVec)) k)
    (hbd : AllOf (fun p ↦ (p.1.eval (r.env m (fun _ ↦ 0) (r.pc jn).toBitVec)).toNat < p.2) bd)
    {leaf : List UInt8} (hleaf : BytesAt m.dmem (r.off 9985) leaf) (hlen : leaf.length = 20)
    (hkey : BytesAt m.dmem (r.off 768) (keyBytes (r.key l))) {P : MachineData → Prop}
    (hlay : ∀ m₁, Match (r.env m (fun _ ↦ 0) (r.pc jn).toBitVec) S' m₁ →
      ∀ m₂, Saved m₁ m₂ → P m₂) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc jn ∧
        TreeOut r (treeFold r.seed (r.key l) leaf (r.sig.path l)) P st.data) ⟨m, r.pc jd⟩ := by
  obtain ⟨hF, hH⟩ := hLI
  have hn1 : n = 5 ∨ n = 20 := by
    subst hn
    interval_cases l <;> simp [layerHeights]
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) (r.pc jn).toBitVec
  refine tree_block r hp hpre hlc hb hjn hx hfw hrsp hF hk hbd
    (o := 9944) (sd := 40) (kk := 768) (l := 9144) (p := 1568 + 100 * l) (n := n)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) fun m₁ hm₁ ↦ ⟨regIs_ptr0 r rfl hm₁ hrdi, regIs_ptr0 r rfl hm₁ hrsi,
      regIs_ptr0 r rfl hm₁ hrdx, regIs_ptr0 r rfl hm₁ hrcx, regIs_ptr0 r rfl hm₁ hr8, ?_,
      fun m₂ hF₂ hS hc₁ hout hpost ↦ ?_⟩
  · have h9 : reg m₁ .r9 = BitVec.ofNat 64 n := hm₁.regs .r9 _ hr9
    rw [h9, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hH₁ : Held r m₁ := Held.of_block r hpre hH hm₁ hwf hkeep
  have hkey₁ : BytesAt m₁.dmem (r.off 768) (keyBytes (r.key l)) :=
    r.bytesAt_kept hpre hm₁ hwf (by rw [length_keyBytes]; omega) hkey
      (by rw [length_keyBytes]; exact hnk)
  have hleaf₁ : BytesAt m₁.dmem (r.off 9144) leaf :=
    copy hm₁ (r := 0) (o := 9144) (r' := 0) (o' := 9985) (n := 20) rfl (by native_decide) hcp hlen
      (by rw [Run.env_base0]; exact hleaf)
  obtain ⟨⟨hpk₁, hsig₁⟩, hsp₁⟩ := id hH₁
  have hseed : bytesOf m₁.dmem (r.off 40) 20 = r.seed := by
    rw [bytesOf_take hpk₁ 20 (by rw [r.hpk]; omega)]
    rfl
  have hkeyb : keyOfMem m₁.dmem (r.off 768) = r.key l :=
    keyOfMem_eq hkey₁ (by show l < 256; omega)
  have hleafb : bytesOf m₁.dmem (r.off 9144) 20 = leaf := by
    have := hleaf₁.bytesOf
    rwa [hlen] at this
  have hdig : digestsOfMem m₁.dmem (r.off (1568 + 100 * l)) n = r.sig.path l := by
    subst hn
    exact path_digests r hsig₁ hl
  rw [hseed, hkeyb, hleafb, hdig] at hpost
  exact .done _ ⟨rfl, ⟨hF₂, Held.of_call r hpre hc₁ (a := 9944) (n := 20) (N := treeFoldStack)
    (by omega) (by native_decide) hout (by omega) (by omega) (by omega) hH₁⟩, hpost,
    length_treeFold _ _ _ _ hlen, hlay m₁ hm₁ m₂ hS⟩

end

end NativeRustcX64.SphincsVerifyProof.Layers
