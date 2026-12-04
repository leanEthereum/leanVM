/-
  Rv64mcFaithful.ProofF.Layout.BuildLayout.BMem

  **Stores reordered and frame slots written**: two stores at different addresses commute, so a store to `used`
  made after stores to frame slots can be moved next to the allocation it pays for; and `Post1` is kept through a
  store to a scratch slot that no cut after the blocks reads.

  ## Main results

  * `setMem_comm`
  * `post1_slot`, `post0_slot`, `post0_store`, `cx_post0`
-/

import Rv64mcFaithful.ProofF.Layout.BuildLayout.BKeep

namespace Rv64mc.ProofF.Layout.BuildLayout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout.Tables (HeapAt sl)

/-- **Two stores at different addresses commute.** -/
theorem setMem_comm (m : MachineState) {a b : Word} (h : a ≠ b) (x y : Word) :
    (m.setMem a x).setMem b y = (m.setMem b y).setMem a x := by
  simp only [MachineState.setMem]
  congr 1
  funext c
  by_cases hb : c = b
  · subst hb; simp [Ne.symm h]
  · by_cases ha : c = a
    · subst ha; simp [h]
    · simp [ha, hb]

/-- **`Post1` through a store to a scratch slot** outside `p0slots`. -/
theorem post1_slot {V : Frame.Ent} {need : Nat} {fd : Lfundef (Op Reg) Reg} (hC : Frame.Ctx lay V need fd)
    {rows : List Word} {D : Nat} {Bt : List Hole} {r r' : Reg → Word} {M : MachineState} {g : LHeap}
    {lv : List Hole} (hP : Post1 V.env V.sp V.R0 V.m0 V.live V.τ rows D Bt r M g lv) {o : Nat} (ho1 : 0x20 ≤ o)
    (ho2 : o + 8 ≤ 0x1d8) (hno : o ∉ p0slots) (v : Word) (h2 : r' .x2 = V.sp) (h20 : r' .x20 = r .x20)
    (h21 : r' .x21 = r .x21) (h22 : r' .x22 = r .x22) :
    Post1 V.env V.sp V.R0 V.m0 V.live V.τ rows D Bt r' (M.setMem (sl V.sp o) v) g lv := by
  obtain ⟨bK, hP0, -⟩ := id hP
  obtain ⟨bh, bT, bu, bl, bc, ⟨hB0, -⟩, -⟩ := id hP0
  have hA := hB0.heap.1
  have hfr := hC.fr
  have hso := Frame.sl_toNat hC (Λ := lay) (o := o) (show o < 0x240 by omega)
  have hf : FrameW (Frame.FW V o (o + 8)) M (M.setMem (sl V.sp o) v) :=
    (FrameW.refl _ _).setMem (by unfold Frame.FW; omega)
  have hP' := post1_trans (Bn := []) (r' := r') (M' := M.setMem (sl V.sp o) v) (D' := D) (g' := g) (lv' := lv) hP
    (fun B _ hB => by
      simpa using Frame.base_keep hC hB hf (by omega) (by omega) (by simp) h2
        trivial)
    (fun o' ho' => by
      have hne : o' ≠ o := fun h => hno (h ▸ ho')
      have : o' < 0x240 := by simp only [p0slots, List.mem_cons, List.not_mem_nil, or_false] at ho'; omega
      have := Frame.sl_toNat hC (Λ := lay) (o := o') this
      exact MachineState.getMem_setMem_ne fun h => by rw [h] at this; omega)
    (fun c hc _ y hy => by
      have := Frame.blk_heap hC hA hc
      exact MachineState.getMem_setMem_ne fun h => by
        subst h; simp only [Hole.Mem, Hole.stop] at hy; simp only [lay] at *; omega)
    h20 h21 h22
  simpa using hP'

/-- **`Post0` through a store to a scratch slot** outside `p0slots`. -/
theorem post0_slot {V : Frame.Ent} {need : Nat} {fd : Lfundef (Op Reg) Reg} (hC : Frame.Ctx lay V need fd)
    {rows : List Word} {D : Nat} {Bt : List Hole} {r r' : Reg → Word} {M : MachineState} {g : LHeap}
    {lv : List Hole} (hP : Post0 V.env V.sp V.R0 V.m0 V.live V.τ rows D Bt r M g lv) {o : Nat} (ho1 : 0x20 ≤ o)
    (ho2 : o + 8 ≤ 0x1d8) (hno : o ∉ p0slots) (v : Word) (h2 : r' .x2 = V.sp) :
    Post0 V.env V.sp V.R0 V.m0 V.live V.τ rows D Bt r' (M.setMem (sl V.sp o) v) g lv := by
  obtain ⟨bh, bT, bu, bl, bc, ⟨hB0, -⟩, -⟩ := id hP
  have hA := hB0.heap.1
  have hfr := hC.fr
  have hso := Frame.sl_toNat hC (Λ := lay) (o := o) (show o < 0x240 by omega)
  have hf : FrameW (Frame.FW V o (o + 8)) M (M.setMem (sl V.sp o) v) :=
    (FrameW.refl _ _).setMem (by unfold Frame.FW; omega)
  have hP' := post0_trans (Bn := []) (r' := r') (M' := M.setMem (sl V.sp o) v) (D' := D) (g' := g) (lv' := lv) hP
    (fun B _ hB => by
      simpa using Frame.base_keep hC hB hf (by omega) (by omega) (by simp) h2 trivial)
    (fun o' ho' => by
      have hne : o' ≠ o := fun h => hno (h ▸ ho')
      have : o' < 0x240 := by simp only [p0slots, List.mem_cons, List.not_mem_nil, or_false] at ho'; omega
      have := Frame.sl_toNat hC (Λ := lay) (o := o') this
      exact MachineState.getMem_setMem_ne fun h => by rw [h] at this; omega)
    (fun c hc _ y hy => by
      have := Frame.blk_heap hC hA hc
      exact MachineState.getMem_setMem_ne fun h => by
        subst h; simp only [Hole.Mem, Hole.stop] at hy; simp only [lay] at *; omega)
  simpa using hP'

/-- **`Post0` through a store into one of its extra blocks.** -/
theorem post0_store {V : Frame.Ent} {need : Nat} {fd : Lfundef (Op Reg) Reg} (hC : Frame.Ctx lay V need fd)
    {rows : List Word} {D : Nat} {Bt : List Hole} {r r' : Reg → Word} {M : MachineState} {g : LHeap}
    {lv : List Hole} (hP : Post0 V.env V.sp V.R0 V.m0 V.live V.τ rows D Bt r M g lv) {b : Hole} (hb : b ∈ Bt)
    {a : Word} (ha : b.Mem a.toNat) (v : Word) (h2 : r' .x2 = V.sp) :
    Post0 V.env V.sp V.R0 V.m0 V.live V.τ rows D Bt r' (M.setMem a v) g lv := by
  obtain ⟨-, hin⟩ := post0_blocks hP
  have hbl := (hin b hb).1
  obtain ⟨bh, bT, bu, bl, bc, ⟨hB0, -⟩, -⟩ := id hP
  have hA := hB0.heap.1
  have hf : FrameW (fun x => b.Mem x.toNat) M (M.setMem a v) := (FrameW.refl _ _).setMem ha
  have hP' := post0_trans (Bn := []) (r' := r') (M' := M.setMem a v) (D' := D) (g' := g) (lv' := lv) hP
    (fun B hBt hB => by simpa using Frame.base_storeB hC hB (hBt b hb) hf (by simp) h2 trivial)
    (fun o ho => by
      have : o < 0x240 := by simp only [p0slots, List.mem_cons, List.not_mem_nil, or_false] at ho; omega
      exact slot_keepB hC hA hbl hf this)
    (fun c hc hn y hy => MachineState.getMem_setMem_ne (store_out hA hbl hc (fun h => hn (h ▸ hb)) ha hy))
  simpa using hP'

/-- **`CX` carried to `Post0`**: as `post0_trans`, from `CX` (no extra block yet), with table `5`'s height now at
`sp + 0xf0`. -/
theorem cx_post0 {env : EnvH} {sp : Word} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {τ : Nat}
    {rows : List Word} {D D' : Nat} {Bn : List Hole} {r r' : Reg → Word} {M M' : MachineState} {g g' : LHeap}
    {lv lv' : List Hole} (hP : CX env sp R0 m0 live τ rows D r M g lv)
    (hB : ∀ B, Frame.BaseG lay env sp R0 m0 live τ D B r M g lv →
      Frame.BaseG lay env sp R0 m0 live τ D' (B ++ Bn) r' M' g' lv')
    (hs : ∀ o ∈ p0slots, o ≠ 0xf0 → M'.getMem (sl sp o) = M.getMem (sl sp o))
    (hk : ∀ c ∈ lv, ∀ y : Word, c.Mem y.toNat → M'.getMem y = M.getMem y)
    (hf0 : M'.getMem (sl sp 0xf0) = BitVec.ofNat 64 ((hts rows).getD 5 0)) :
    Post0 env sp R0 m0 live τ rows D' Bn r' M' g' lv' := by
  obtain ⟨bh, bT, bu, bl, bc, ⟨hB0, hFix, hHts⟩, hTl, hV, s1, s2, s3, -⟩ := hP
  have hin : ∀ c ∈ bh ++ bT ++ bu ++ bl ++ bc, c ∈ lv := fun c hc =>
    hB0.heap.2.1.symm.subset (List.mem_append_left _ (by simpa using hc))
  have hK : ∀ X, (∀ c ∈ X, c ∈ bh ++ bT ++ bu ++ bl ++ bc) → Multilinear.ExtendClaims.BK M M' X :=
    fun X hX y ⟨c, hc, hm⟩ => hk c (hin c (hX c hc)) y hm
  simp only [p0slots, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hs
  obtain ⟨e20, e30, e38, e48, e70, e68, e100, e108, e110, e28, e40, e50, e60, ef8, e118, e58, e88, e120, e130, e138,
    e148, e150, e128, e140, e158, -⟩ := hs
  obtain ⟨hG, hl6, f20, f30, f38, f48, f70⟩ := hFix
  refine ⟨bh, bT, bu, bl, bc, ⟨?_, ⟨hG, hl6, (e20 (by decide)).trans f20, (e30 (by decide)).trans f30,
    (e38 (by decide)).trans f38, (e48 (by decide)).trans f48, (e70 (by decide)).trans f70⟩, ?_⟩,
    tl_keep hTl ?_ (hK _ fun c hc => by simp [hc]), vecs_keep hV ?_ (hK _ fun c hc => ?_),
    (e128 (by decide)).trans s1, (e140 (by decide)).trans s2, (e158 (by decide)).trans s3, hf0⟩
  · have := hB _ hB0; simpa using this
  · unfold Hts; rw [e68 (by decide)]; exact bufW_keep uEl_keep hHts (hK _ fun c hc => by simp [hc])
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨e100 (by decide), e108 (by decide), e110 (by decide), e28 (by decide), e40 (by decide),
      e50 (by decide), e60 (by decide), ef8 (by decide)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨e118 (by decide), e58 (by decide), e88 (by decide), e120 (by decide), e130 (by decide),
      e138 (by decide), e148 (by decide), e150 (by decide)⟩
  · simp only [List.mem_append] at hc ⊢; rcases hc with (h | h) | h <;> simp [h]

end Rv64mc.ProofF.Layout.BuildLayout

/-- info: 'Rv64mc.ProofF.Layout.BuildLayout.post1_slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.BuildLayout.post1_slot
