module

public import NativeRustcX64.SphincsVerify.Layers.Wots1

/-!
# Layers 1 and 2's `tree_fold` (`b91`, `b94`, x86-64)

Each copies the one-time leaf (`3345`, 18 bytes) to `1976` and calls `tree_fold` on the seed, the
key (`680`), the leaf and the layer's path (`24096`, 8 nodes; `24240`, 10 nodes): the root is at
`3272`.
-/

namespace NativeRustcX64.SphincsVerifyProof.Layers

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym NativeRustcX64.SphincsVerifyProof.Parse
  NativeRustcX64.Sphincs.SphincsVerify LeanVM.Protocol.KeccakHash

public section

variable (r : Run) [Host]
/-- **Layer 1's `tree_fold`** from `b88`: the root at `3272`. -/
theorem tree1 (hp : Placed code r.k) (hpre : r.Pre) (hl : LayerCallees) {m : MachineData} {w : UInt64}
    {s x leaf : List UInt8}
    (hres : wotsLeaf r.seed (r.key 1) s (ctrOf r 1) (chainsOf r 1) = some (x, leaf))
    (hF : r.Frame m) (h15 : Run.RegIs m .r15 (r.off 3345)) (h12 : Run.RegIs m .r12 (r.idx >>> 8).toBitVec)
    (hL : Facts r m.dmem (LB r w ++ KF r 1 ++ [(3272, 91, 1 :: (x ++ leaf))])) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b92Offset ∧
      TS r w (treeFold r.seed (r.key 1) leaf (r.sig.path 1)) st.data) ⟨m, r.pc b91Offset⟩ := by
  have hlen := length_wotsLeaf hres
  have hsig : BytesAt m.dmem (r.off 14508) (sigImage r.sig) :=
    hL.get (o := 14508) (n := 9930) (bs := sigImage r.sig) (by simp [LB])
  have hsp := sigParts r.hsig (sb := r.sigB) hsig
  have hout : BytesAt m.dmem (r.off 3272) (1 :: (x ++ leaf)) :=
    hL.get (o := 3272) (n := 91) (by simp)
  have hleaf : BytesAt m.dmem (r.off 3345) leaf := by
    obtain ⟨-, h1⟩ := bytesAt_split (xs := [1]) (ys := x ++ leaf) hout
    obtain ⟨-, h2⟩ := bytesAt_split h1
    rw [Run.off_add] at h1
    simp only [List.length_cons, List.length_nil] at h2
    rw [Sym.addr_add, hlen.1] at h2
    rw [Run.off_add] at h2
    exact h2
  refine tree_block r hp hpre hl b91_in_code (jn := b92Offset) rfl run_b91 (by decide) rfl hF
    ⟨h15.trans (eval_base r rfl 3345).symm, trivial⟩ trivial (o := 3272) (sd := 16) (kk := 680) (l := 1976) (p := 24096) (n := 8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) fun m₁ hm₁ ↦ ⟨regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl,
      regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl,
      by have h9 : reg m₁ .r9 = BitVec.ofNat 64 8 := hm₁.regs .r9 _ rfl
         rw [h9]; rfl,
      fun m₂ hF₂ hS hc₁ hout₂ hpost ↦ ?_⟩
  have hL₁ : Facts r m₁.dmem (LB r w ++ KF r 1 ++ [(3272, 91, 1 :: (x ++ leaf))]) :=
    Facts.of_block r rfl hm₁ hL (by facts_decL)
  have hsig₁ : BytesAt m₁.dmem (r.off 14508) (sigImage r.sig) :=
    hL₁.get (o := 14508) (n := 9930) (bs := sigImage r.sig) (by simp [LB])
  have hsp₁ := sigParts r.hsig (sb := r.sigB) hsig₁
  have hpk₁ : BytesAt m₁.dmem (r.off 16) r.pkB := hL₁.get (o := 16) (n := 36) (by simp [LB])
  have hkey : KeyAt m₁.dmem (r.off 680) (r.key 1) :=
    keyAt_of r (o := 680) (hL₁.get (o := 680) (n := 8) (by simp [KF]))
      (hL₁.get (o := 688) (n := 8) (by simp [KF])) (hL₁.get (o := 696) (n := 4) (by simp [KF]))
  have hleaf₁ : BytesAt m₁.dmem (r.off 1976) leaf :=
    copy hm₁ (r := 0) (o := 1976) (r' := 0) (o' := 3345) (n := 18) rfl (by decide) (by decide)
      hlen.2 (by rw [Run.env_base0]; exact hleaf)
  have hseed : bytesOf m₁.dmem (r.off 16) 18 = r.seed := by
    rw [bytesOf_take hpk₁ 18 (by rw [r.hpk]; omega)]
    rfl
  have hkeyb : keyOfMem m₁.dmem (r.off 680) = r.key 1 :=
    keyOfMem_eq hkey (by show (OtsKey.ofIndex 1 r.idx).layer < 256; rw [key1_eq]; exact (by decide : (1 : Nat) < 256))
  have hleafb : bytesOf m₁.dmem (r.off 1976) 18 = leaf := by
    have := hleaf₁.bytesOf
    rwa [hlen.2] at this
  have hdig : digestsOfMem m₁.dmem (r.off 24096) 8 = r.sig.path 1 := by
    have hc : BytesAt m₁.dmem (r.off 24096) (slice r.sigB 8306 (18 * 8)) := by
      have := hsp₁.p1
      rw [Run.off_add] at this
      exact this
    rw [digestsOfMem_eq (S := r.sigB) (b := 8306) (n := 8) (by simp [r.hsig]) hc]
    rfl
  have hT : treeFold (bytesOf m₁.dmem (r.off 16) 18) (keyOfMem m₁.dmem (r.off 680))
      (bytesOf m₁.dmem (r.off 1976) 18) (digestsOfMem m₁.dmem (r.off 24096) 8) =
      treeFold r.seed (r.key 1) leaf (r.sig.path 1) := by
    rw [hseed, hkeyb, hleafb, hdig]
  rw [hT] at hpost
  have hLB₂ : Facts r m₂.dmem (LB r w) :=
    Facts.of_call r hpre hc₁ (by decide) (by decide) hout₂ (((facts_append r _ _ _).1 ((facts_append r _ _ _).1 hL₁).1).1) (by facts_decL)
  refine .done _ ⟨rfl, hF₂, ?_, regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .rbx) rfl),
    regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .r14) rfl),
    regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .r15) rfl),
    regIs_saved hS rfl ((hm₁.regs .r12 _ rfl).trans h12)⟩
  rw [facts_append]
  exact ⟨hLB₂, ⟨length_treeFold _ _ _ _ hlen.2, hpost⟩, trivial⟩
/-- **Layer 2's `tree_fold`** from `b88`: the root at `3272`. -/
theorem tree2 (hp : Placed code r.k) (hpre : r.Pre) (hl : LayerCallees) {m : MachineData} {w : UInt64}
    {s x leaf : List UInt8}
    (hres : wotsLeaf r.seed (r.key 2) s (ctrOf r 2) (chainsOf r 2) = some (x, leaf))
    (hF : r.Frame m) (hbx : Run.RegIs m .rbx (r.off 16)) (h14 : Run.RegIs m .r14 (r.off 680))
    (h15 : Run.RegIs m .r15 (r.off 3345)) (h12 : Run.RegIs m .r12 (r.idx >>> 8).toBitVec)
    (hL : Facts r m.dmem (LB r w ++ KF r 2 ++ [(3272, 91, 1 :: (x ++ leaf))])) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b95Offset ∧
      TS r w (treeFold r.seed (r.key 2) leaf (r.sig.path 2)) st.data) ⟨m, r.pc b94Offset⟩ := by
  have hlen := length_wotsLeaf hres
  have hsig : BytesAt m.dmem (r.off 14508) (sigImage r.sig) :=
    hL.get (o := 14508) (n := 9930) (bs := sigImage r.sig) (by simp [LB])
  have hsp := sigParts r.hsig (sb := r.sigB) hsig
  have hout : BytesAt m.dmem (r.off 3272) (1 :: (x ++ leaf)) :=
    hL.get (o := 3272) (n := 91) (by simp)
  have hleaf : BytesAt m.dmem (r.off 3345) leaf := by
    obtain ⟨-, h1⟩ := bytesAt_split (xs := [1]) (ys := x ++ leaf) hout
    obtain ⟨-, h2⟩ := bytesAt_split h1
    rw [Run.off_add] at h1
    simp only [List.length_cons, List.length_nil] at h2
    rw [Sym.addr_add, hlen.1] at h2
    rw [Run.off_add] at h2
    exact h2
  refine tree_block r hp hpre hl b94_in_code (jn := b95Offset) rfl run_b94 (by decide) rfl hF
    ⟨h15.trans (eval_base r rfl 3345).symm, trivial⟩ trivial (o := 3272) (sd := 16) (kk := 680) (l := 1976) (p := 24240) (n := 10)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) fun m₁ hm₁ ↦ ⟨regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl,
      regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl,
      by have h9 : reg m₁ .r9 = BitVec.ofNat 64 10 := hm₁.regs .r9 _ rfl
         rw [h9]; rfl,
      fun m₂ hF₂ hS hc₁ hout₂ hpost ↦ ?_⟩
  have hL₁ : Facts r m₁.dmem (LB r w ++ KF r 2 ++ [(3272, 91, 1 :: (x ++ leaf))]) :=
    Facts.of_block r rfl hm₁ hL (by facts_decL)
  have hsig₁ : BytesAt m₁.dmem (r.off 14508) (sigImage r.sig) :=
    hL₁.get (o := 14508) (n := 9930) (bs := sigImage r.sig) (by simp [LB])
  have hsp₁ := sigParts r.hsig (sb := r.sigB) hsig₁
  have hpk₁ : BytesAt m₁.dmem (r.off 16) r.pkB := hL₁.get (o := 16) (n := 36) (by simp [LB])
  have hkey : KeyAt m₁.dmem (r.off 680) (r.key 2) :=
    keyAt_of r (o := 680) (hL₁.get (o := 680) (n := 8) (by simp [KF]))
      (hL₁.get (o := 688) (n := 8) (by simp [KF])) (hL₁.get (o := 696) (n := 4) (by simp [KF]))
  have hleaf₁ : BytesAt m₁.dmem (r.off 1976) leaf :=
    copy hm₁ (r := 0) (o := 1976) (r' := 0) (o' := 3345) (n := 18) rfl (by decide) (by decide)
      hlen.2 (by rw [Run.env_base0]; exact hleaf)
  have hseed : bytesOf m₁.dmem (r.off 16) 18 = r.seed := by
    rw [bytesOf_take hpk₁ 18 (by rw [r.hpk]; omega)]
    rfl
  have hkeyb : keyOfMem m₁.dmem (r.off 680) = r.key 2 :=
    keyOfMem_eq hkey (by show (OtsKey.ofIndex 2 r.idx).layer < 256; rw [key2_eq]; exact (by decide : (2 : Nat) < 256))
  have hleafb : bytesOf m₁.dmem (r.off 1976) 18 = leaf := by
    have := hleaf₁.bytesOf
    rwa [hlen.2] at this
  have hdig : digestsOfMem m₁.dmem (r.off 24240) 10 = r.sig.path 2 := by
    have hc : BytesAt m₁.dmem (r.off 24240) (slice r.sigB 9750 (18 * 10)) := by
      have := hsp₁.p2
      rw [Run.off_add] at this
      exact this
    rw [digestsOfMem_eq (S := r.sigB) (b := 9750) (n := 10) (by simp [r.hsig]) hc]
    rfl
  have hT : treeFold (bytesOf m₁.dmem (r.off 16) 18) (keyOfMem m₁.dmem (r.off 680))
      (bytesOf m₁.dmem (r.off 1976) 18) (digestsOfMem m₁.dmem (r.off 24240) 10) =
      treeFold r.seed (r.key 2) leaf (r.sig.path 2) := by
    rw [hseed, hkeyb, hleafb, hdig]
  rw [hT] at hpost
  have hLB₂ : Facts r m₂.dmem (LB r w) :=
    Facts.of_call r hpre hc₁ (by decide) (by decide) hout₂ (((facts_append r _ _ _).1 ((facts_append r _ _ _).1 hL₁).1).1) (by facts_decL)
  refine .done _ ⟨rfl, hF₂, ?_, regIs_saved hS rfl ((hm₁.regs .rbx _ rfl).trans hbx),
    regIs_saved hS rfl ((hm₁.regs .r14 _ rfl).trans h14),
    regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .r15) rfl),
    regIs_saved hS rfl ((hm₁.regs .r12 _ rfl).trans h12)⟩
  rw [facts_append]
  exact ⟨hLB₂, ⟨length_treeFold _ _ _ _ hlen.2, hpost⟩, trivial⟩

end

end NativeRustcX64.SphincsVerifyProof.Layers
