/-
  Rv64mcFaithful.ProofF.Layout.BuildLayout.BKeep

  **What the back half of `build_layout`'s parts keep**: the cuts' buffers (`BufW`) read, extended by one element and
  kept under writes that miss their blocks; the blocks of a cut's base pairwise disjoint; and `Post0`, `Post1`
  kept under stores into one of their extra blocks `Bt`.

  ## Main results

  * `bufW_get`, `bufW_push`, `bufW_keep`, `uEl_keep`, `oEl_keep`
  * `base_disj`, `disj_notMem`, `slot_keepB`
  * `post0_storeB`, `post1_storeB`
-/

import Rv64mcFaithful.ProofF.Layout.BuildLayout.Lemmas
import Rv64mcFaithful.ProofF.Layout.Frame.Alloc
import Rv64mcFaithful.ProofF.Multilinear.ExtendClaims.Basic

namespace Rv64mc.ProofF.Layout.BuildLayout


open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout.Tables (HeapAt sl)
open Rv64mc.ProofF.Layout (InBlocks)
open Rv64mc.ProofF.Multilinear.ExtendClaims (WK busBlock_move table_move vec_move optPl_move)

/-! ## Buffers -/

section Buf

variable {α : Type} {sz : Nat} {El : MachineState → Word → α → List Hole → Prop}

/-- **Element `k` of a buffer.** -/
theorem bufW_get {M : MachineState} {ptr : Word} {c : Nat} {xs : List α} {bs : List Hole}
    (h : BufW sz El M ptr c xs bs) {k : Nat} (hk : k < xs.length) :
    ∃ eb, El M (ptr + BitVec.ofNat 64 (sz * k)) xs[k] eb ∧ ∀ b ∈ eb, b ∈ bs := by
  obtain ⟨buf, ebs, -, -, -, -, hl, he, rfl⟩ := h
  exact ⟨ebs[k]'(hl ▸ hk), he k hk (hl ▸ hk), fun b hb =>
    List.mem_append_right _ (List.mem_flatten.2 ⟨_, List.getElem_mem _, hb⟩)⟩

/-- A `usize` buffer's element `k`. -/
theorem bufU_get {M : MachineState} {ptr : Word} {c : Nat} {xs : List Nat} {bs : List Hole}
    (h : BufW 8 UEl M ptr c xs bs) {k : Nat} (hk : k < xs.length) :
    M.getMem (ptr + BitVec.ofNat 64 (8 * k)) = BitVec.ofNat 64 xs[k] := by
  obtain ⟨eb, he, -⟩ := bufW_get h hk
  exact he.2.1

/-- **A buffer kept** where its blocks' words are, given each element kept by its words and its own blocks. -/
theorem bufW_keep (hEl : ∀ M M' p x eb, El M p x eb → p.toNat + sz < 2 ^ 64 →
      (∀ y : Word, p.toNat ≤ y.toNat → y.toNat < p.toNat + sz → M'.getMem y = M.getMem y) →
      (∀ y, InBlocks eb y → M'.getMem y = M.getMem y) → El M' p x eb)
    {M M' : MachineState} {ptr : Word} {c : Nat} {xs : List α} {bs : List Hole}
    (h : BufW sz El M ptr c xs bs) (hb : Multilinear.ExtendClaims.BK M M' bs) : BufW sz El M' ptr c xs bs := by
  obtain ⟨buf, ebs, hle, hc, hw, hbuf, hl, he, rfl⟩ := h
  refine ⟨buf, ebs, hle, hc, hw, hbuf, hl, fun k hk hk' => ?_, rfl⟩
  have hkc : sz * k + sz ≤ sz * c := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
  have hpk : (ptr + BitVec.ofNat 64 (sz * k)).toNat = ptr.toNat + sz * k := toNat_add_ofNat (by omega)
  refine hEl _ _ _ _ _ (he k hk hk') (by omega) (fun y h1 h2 => ?_) (fun y ⟨b, hbm, hm⟩ => hb y ⟨b,
    List.mem_append_right _ (List.mem_flatten.2 ⟨_, List.getElem_mem hk', hbm⟩), hm⟩)
  rcases hbuf with ⟨h0, -⟩ | ⟨-, bl, rfl, ha, hs⟩
  · exact absurd h0 (by have := Nat.mul_le_mul_left sz (show k + 1 ≤ c by omega); rw [Nat.mul_succ] at this; omega)
  · have := le_alignSize (sz * c)
    exact hb y ⟨bl, by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩

/-- **A buffer with one more element** at its length, below its capacity, an element owning no block. -/
theorem bufW_push {M : MachineState} {ptr : Word} {c : Nat} {xs : List α} {bs : List Hole}
    (h : BufW sz El M ptr c xs bs) (hlt : xs.length < c) {x : α} {M' : MachineState}
    (hold : ∀ k (hk : k < xs.length) eb, El M (ptr + BitVec.ofNat 64 (sz * k)) xs[k] eb →
      El M' (ptr + BitVec.ofNat 64 (sz * k)) xs[k] eb)
    (hnew : El M' (ptr + BitVec.ofNat 64 (sz * xs.length)) x []) : BufW sz El M' ptr c (xs ++ [x]) bs := by
  obtain ⟨buf, ebs, hle, hc, hw, hbuf, hl, he, rfl⟩ := h
  refine ⟨buf, ebs ++ [[]], by simp; omega, hc, hw, hbuf, by simp [hl], fun k hk hk' => ?_, by simp⟩
  by_cases hkx : k < xs.length
  · rw [List.getElem_append_left hkx, List.getElem_append_left (by omega)]
    exact hold k hkx _ (he k hkx (by omega))
  · have e : k = xs.length := by simp at hk; omega
    subst e
    rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
    simpa [hl] using hnew

/-- **A buffer with element `k` replaced**, by an element owning the old one's blocks. -/
theorem bufW_set {M : MachineState} {ptr : Word} {c : Nat} {xs : List α} {bs : List Hole}
    (h : BufW sz El M ptr c xs bs) {k : Nat} (hk : k < xs.length) {x : α} {M' : MachineState}
    (hold : ∀ j (hj : j < xs.length) eb, j ≠ k → El M (ptr + BitVec.ofNat 64 (sz * j)) xs[j] eb →
      El M' (ptr + BitVec.ofNat 64 (sz * j)) xs[j] eb)
    (hnew : ∀ eb, El M (ptr + BitVec.ofNat 64 (sz * k)) xs[k] eb → El M' (ptr + BitVec.ofNat 64 (sz * k)) x eb) :
    BufW sz El M' ptr c (xs.set k x) bs := by
  obtain ⟨buf, ebs, hle, hc, hw, hbuf, hl, he, rfl⟩ := h
  refine ⟨buf, ebs, by simp; omega, hc, hw, hbuf, by simp [hl], fun j hj hj' => ?_, rfl⟩
  have hj2 : j < xs.length := by simpa using hj
  by_cases hjk : j = k
  · subst hjk; simpa using hnew _ (he j hj2 hj')
  · rw [List.getElem_set_ne (Ne.symm hjk)]; exact hold j hj2 _ hjk (he j hj2 hj')

theorem uEl_keep : ∀ (M M' : MachineState) (p : Word) (x : Nat) (eb : List Hole), UEl M p x eb →
    p.toNat + 8 < 2 ^ 64 → (∀ y : Word, p.toNat ≤ y.toNat → y.toNat < p.toNat + 8 → M'.getMem y = M.getMem y) →
    (∀ y, InBlocks eb y → M'.getMem y = M.getMem y) → UEl M' p x eb :=
  fun _ _ _ _ _ h _ hk _ => ⟨h.1, (hk _ (le_refl _) (by omega)).trans h.2.1, h.2.2⟩

theorem oEl_keep : ∀ (M M' : MachineState) (p : Word) (x : Option (BitVec 64)) (eb : List Hole), OEl M p x eb →
    p.toNat + 16 < 2 ^ 64 → (∀ y : Word, p.toNat ≤ y.toNat → y.toNat < p.toNat + 16 → M'.getMem y = M.getMem y) →
    (∀ y, InBlocks eb y → M'.getMem y = M.getMem y) → OEl M' p x eb := by
  intro M M' p x eb h hp hk _
  have e8 : (p + 8#64).toNat = p.toNat + 8 := toNat_add_ofNat (by omega)
  cases x with
  | none => exact ⟨h.1, (hk _ (le_refl _) (by omega)).trans h.2⟩
  | some v =>
    exact ⟨h.1, (hk _ (le_refl _) (by omega)).trans h.2.1, (hk _ (by omega) (by omega)).trans h.2.2⟩

theorem wEl_keep : ∀ (M M' : MachineState) (p : Word) (x : Word) (eb : List Hole),
    (fun M a w eb => M.getMem a = w ∧ eb = []) M p x eb →
    p.toNat + 8 < 2 ^ 64 → (∀ y : Word, p.toNat ≤ y.toNat → y.toNat < p.toNat + 8 → M'.getMem y = M.getMem y) →
    (∀ y, InBlocks eb y → M'.getMem y = M.getMem y) → (fun M a w eb => M.getMem a = w ∧ eb = []) M' p x eb :=
  fun _ _ _ _ _ h _ hk _ => ⟨(hk _ (le_refl _) (by omega)).trans h.1, h.2⟩

theorem pEl_keep : ∀ (M M' : MachineState) (p : Word) (x : Option PlacementRust) (eb : List Hole), PEl M p x eb →
    p.toNat + 24 < 2 ^ 64 → (∀ y : Word, p.toNat ≤ y.toNat → y.toNat < p.toNat + 24 → M'.getMem y = M.getMem y) →
    (∀ y, InBlocks eb y → M'.getMem y = M.getMem y) → PEl M' p x eb :=
  fun _ _ _ _ _ h hp hk _ => ⟨optPl_move h.1 (WK.of_rk hk hp), h.2⟩

theorem bbEl_keep : ∀ (M M' : MachineState) (p : Word) (x : BusBlock) (eb : List Hole), BusBlockAtH M p x eb →
    p.toNat + 48 < 2 ^ 64 → (∀ y : Word, p.toNat ≤ y.toNat → y.toNat < p.toNat + 48 → M'.getMem y = M.getMem y) →
    (∀ y, InBlocks eb y → M'.getMem y = M.getMem y) → BusBlockAtH M' p x eb :=
  fun _ _ _ _ _ h hp hk hb => busBlock_move h (WK.of_rk hk hp) hb

theorem tEl_keep : ∀ (M M' : MachineState) (p : Word) (x : TableRust) (eb : List Hole), TableAtH M p x eb →
    p.toNat + 80 < 2 ^ 64 → (∀ y : Word, p.toNat ≤ y.toNat → y.toNat < p.toNat + 80 → M'.getMem y = M.getMem y) →
    (∀ y, InBlocks eb y → M'.getMem y = M.getMem y) → TableAtH M' p x eb :=
  fun _ _ _ _ _ h hp hk hb => table_move h (WK.of_rk hk hp) hb

end Buf

/-! ## Disjoint blocks -/

/-- **The blocks a base lists are pairwise disjoint.** -/
theorem base_disj {env : EnvH} {sp : Word} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {τ D : Nat}
    {B : List Hole} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Frame.BaseG lay env sp R0 m0 live τ D B r M g lv) : B.Pairwise Disj := by
  obtain ⟨hA, hp, -, -⟩ := hB.heap
  have h1 : lv.Pairwise Disj := (List.pairwise_append.1 hA.1.2.2.1.disj).2.1
  have h2 : (B ++ live).Pairwise Disj := (List.Perm.pairwise_iff (fun h => Disj.symm h) hp).1 h1
  exact (List.pairwise_append.1 h2).1

/-- A word of one of two disjoint blocks is not in the other. -/
theorem disj_notMem {c b : Hole} (h : Disj c b) {y : Word} (hc : c.Mem y.toNat) : ¬ b.Mem y.toNat := by
  unfold Disj at h; simp only [Hole.Mem, Hole.stop] at *; omega

/-- **Words outside a block kept**: the blocks `X` of a base listed before `Y`, a write into a block of `Y`. -/
theorem bk_of_disj {X Y : List Hole} (hd : (X ++ Y).Pairwise Disj) {b : Hole} (hb : b ∈ Y) {M M' : MachineState}
    (hf : FrameW (fun a => b.Mem a.toNat) M M') : Multilinear.ExtendClaims.BK M M' X :=
  fun y ⟨c, hc, hm⟩ => hf y (disj_notMem ((List.pairwise_append.1 hd).2.2 c hc b hb) hm)

/-- **A frame slot is kept** by a write into a block in use. -/
theorem slot_keepB {V : Frame.Ent} {need : Nat} {fd : Lfundef (Op Reg) Reg} (hC : Frame.Ctx lay V need fd)
    {M0 M M' : MachineState} {g : LHeap} {lv : List Hole} (hA : AllocAt V.env.alloc M0 g lv) {b : Hole} (hb : b ∈ lv)
    (hf : FrameW (fun a => b.Mem a.toNat) M M') {o : Nat} (ho : o < 0x240) :
    M'.getMem (sl V.sp o) = M.getMem (sl V.sp o) := by
  have := Frame.blk_heap hC hA hb
  have := Frame.sl_toNat hC (Λ := lay) ho
  have hfr := hC.fr
  exact hf _ fun hm => by simp only [Hole.Mem, Hole.stop] at hm; simp only [lay] at *; omega

/-! ## The cuts' common parts kept -/

theorem vecs_keep {sp : Word} {M M' : MachineState} {cu cl cc : Nat} {u l c : List BusBlock} {bu bl bc : List Hole}
    (h : Vecs sp M cu cl cc u l c bu bl bc) (hs : ∀ o ∈ [0x118, 0x58, 0x88, 0x120, 0x130, 0x138, 0x148, 0x150],
      M'.getMem (sl sp o) = M.getMem (sl sp o)) (hb : Multilinear.ExtendClaims.BK M M' (bu ++ bl ++ bc)) :
    Vecs sp M' cu cl cc u l c bu bl bc := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hs
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := hs
  refine ⟨e1.trans h1, e2.trans h2, by rw [e3, e4, h3], ?_, e5.trans h5, ?_, e7.trans h7, ?_⟩
  · rw [e4]
    exact bufW_keep bbEl_keep h4 (fun y hy => hb y (by obtain ⟨b, hb', hm⟩ := hy; exact ⟨b, by simp [hb'], hm⟩))
  · rw [e6]
    exact bufW_keep bbEl_keep h6 (fun y hy => hb y (by obtain ⟨b, hb', hm⟩ := hy; exact ⟨b, by simp [hb'], hm⟩))
  · rw [e8]
    exact bufW_keep bbEl_keep h8 (fun y hy => hb y (by obtain ⟨b, hb', hm⟩ := hy; exact ⟨b, by simp [hb'], hm⟩))

theorem tl_keep {sp : Word} {M M' : MachineState} {bT : List Hole} (h : Tl sp M bT)
    (hs : ∀ o ∈ [0x100, 0x108, 0x110, 0x28, 0x40, 0x50, 0x60, 0xf8], M'.getMem (sl sp o) = M.getMem (sl sp o))
    (hb : Multilinear.ExtendClaims.BK M M' bT) : Tl sp M' bT := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hs
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := hs
  refine ⟨vec_move (sz := 80) tEl_keep (by decide) h1
    (fun o ho _ => ?_) hb, e4.trans h2, e5.trans h3, e6.trans h4, by rw [e7, e2, h5], e8.trans h6⟩
  have : o = 0 ∨ o = 8 ∨ o = 16 := by omega
  rcases this with rfl | rfl | rfl
  · simpa [sl] using e1
  · simpa [sl, BitVec.add_assoc] using e2
  · simpa [sl, BitVec.add_assoc] using e3

/-- The frame slots `Post0` reads. -/
def p0slots : List Nat :=
  [0x20, 0x30, 0x38, 0x48, 0x70, 0x68, 0x100, 0x108, 0x110, 0x28, 0x40, 0x50, 0x60, 0xf8, 0x118, 0x58, 0x88,
    0x120, 0x130, 0x138, 0x148, 0x150, 0x128, 0x140, 0x158, 0xf0]

/-- A block listed in a base twice is impossible: blocks listed before `Y` are not in `Y`. -/
theorem not_mem_of_disj {X Y : List Hole} (hd : (X ++ Y).Pairwise Disj) (hpos : ∀ c ∈ X, 0 < c.size) {c : Hole}
    (hc : c ∈ X) : c ∉ Y := fun hy => by
  have := (List.pairwise_append.1 hd).2.2 c hc c hy
  have := hpos c hc
  unfold Disj at *; simp only [Hole.stop] at *; omega

/-- **`Post0` carried to a new state**: the base carried with blocks `Bn` added, `Post0`'s slots kept, the words of
every block in use outside `Bt` kept. -/
theorem post0_trans {env : EnvH} {sp : Word} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {τ : Nat}
    {rows : List Word} {D D' : Nat} {Bt Bn : List Hole} {r r' : Reg → Word} {M M' : MachineState} {g g' : LHeap}
    {lv lv' : List Hole} (hP : Post0 env sp R0 m0 live τ rows D Bt r M g lv)
    (hB : ∀ B, (∀ x ∈ Bt, x ∈ B) → Frame.BaseG lay env sp R0 m0 live τ D B r M g lv →
      Frame.BaseG lay env sp R0 m0 live τ D' (B ++ Bn) r' M' g' lv')
    (hs : ∀ o ∈ p0slots, M'.getMem (sl sp o) = M.getMem (sl sp o))
    (hk : ∀ c ∈ lv, c ∉ Bt → ∀ y : Word, c.Mem y.toNat → M'.getMem y = M.getMem y) :
    Post0 env sp R0 m0 live τ rows D' (Bt ++ Bn) r' M' g' lv' := by
  obtain ⟨bh, bT, bu, bl, bc, ⟨hB0, hFix, hHts⟩, hTl, hV, s1, s2, s3, s4⟩ := hP
  have hd := base_disj hB0
  have eX : bh ++ (bT ++ bu ++ bl ++ bc ++ Bt) = (bh ++ bT ++ bu ++ bl ++ bc) ++ Bt := by simp
  rw [eX] at hd
  have hin : ∀ c ∈ bh ++ bT ++ bu ++ bl ++ bc, c ∈ lv := fun c hc =>
    hB0.heap.2.1.symm.subset (List.mem_append_left _ (by rw [eX]; exact List.mem_append_left _ hc))
  have hpos : ∀ c ∈ bh ++ bT ++ bu ++ bl ++ bc, 0 < c.size := fun c hc => by
    have := hB0.heap.1.1.2.2.1.block c (hin c hc); simp only [minSize] at this; omega
  have hK : ∀ X, (∀ c ∈ X, c ∈ bh ++ bT ++ bu ++ bl ++ bc) → Multilinear.ExtendClaims.BK M M' X :=
    fun X hX y ⟨c, hc, hm⟩ => hk c (hin c (hX c hc)) (not_mem_of_disj hd hpos (hX c hc)) y hm
  simp only [p0slots, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hs
  obtain ⟨e20, e30, e38, e48, e70, e68, e100, e108, e110, e28, e40, e50, e60, ef8, e118, e58, e88, e120, e130, e138,
    e148, e150, e128, e140, e158, ef0⟩ := hs
  obtain ⟨hG, hl6, f20, f30, f38, f48, f70⟩ := hFix
  refine ⟨bh, bT, bu, bl, bc, ⟨?_, ⟨hG, hl6, e20.trans f20, e30.trans f30, e38.trans f38, e48.trans f48,
    e70.trans f70⟩, ?_⟩, tl_keep hTl ?_ (hK _ fun c hc => by simp [hc]), vecs_keep hV ?_ (hK _ fun c hc => ?_),
    e128.trans s1, e140.trans s2, e158.trans s3, ef0.trans s4⟩
  · have := hB _ (fun x hx => by simp [hx]) hB0; simpa using this
  · unfold Hts; rw [e68]; exact bufW_keep uEl_keep hHts (hK _ fun c hc => by simp [hc])
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨e100, e108, e110, e28, e40, e50, e60, ef8⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨e118, e58, e88, e120, e130, e138, e148, e150⟩
  · simp only [List.mem_append] at hc ⊢; tauto

/-- **`Post0`'s extra blocks** are pairwise disjoint blocks in use. -/
theorem post0_blocks {env : EnvH} {sp : Word} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {τ : Nat}
    {rows : List Word} {D : Nat} {Bt : List Hole} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hP : Post0 env sp R0 m0 live τ rows D Bt r M g lv) : Bt.Pairwise Disj ∧ ∀ c ∈ Bt, c ∈ lv ∧ 0 < c.size := by
  obtain ⟨bh, bT, bu, bl, bc, ⟨hB0, -, -⟩, -⟩ := hP
  have hd := base_disj hB0
  have eX : bh ++ (bT ++ bu ++ bl ++ bc ++ Bt) = (bh ++ bT ++ bu ++ bl ++ bc) ++ Bt := by simp
  rw [eX] at hd
  have hin : ∀ c ∈ Bt, c ∈ lv := fun c hc =>
    hB0.heap.2.1.symm.subset (List.mem_append_left _ (by rw [eX]; exact List.mem_append_right _ hc))
  refine ⟨(List.pairwise_append.1 hd).2.1, fun c hc => ⟨hin c hc, ?_⟩⟩
  have := hB0.heap.1.1.2.2.1.block c (hin c hc); simp only [minSize] at this; omega

/-- **`Post1` carried to a new state**, as `post0_trans`, the kappas' registers kept. -/
theorem post1_trans {env : EnvH} {sp : Word} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {τ : Nat}
    {rows : List Word} {D D' : Nat} {Bt Bn : List Hole} {r r' : Reg → Word} {M M' : MachineState} {g g' : LHeap}
    {lv lv' : List Hole} (hP : Post1 env sp R0 m0 live τ rows D Bt r M g lv)
    (hB : ∀ B, (∀ x ∈ Bt, x ∈ B) → Frame.BaseG lay env sp R0 m0 live τ D B r M g lv →
      Frame.BaseG lay env sp R0 m0 live τ D' (B ++ Bn) r' M' g' lv')
    (hs : ∀ o ∈ p0slots, M'.getMem (sl sp o) = M.getMem (sl sp o))
    (hk : ∀ c ∈ lv, c ∉ Bt → ∀ y : Word, c.Mem y.toNat → M'.getMem y = M.getMem y)
    (h20 : r' .x20 = r .x20) (h21 : r' .x21 = r .x21) (h22 : r' .x22 = r .x22) :
    Post1 env sp R0 m0 live τ rows D' (Bt ++ Bn) r' M' g' lv' := by
  obtain ⟨bK, hP0, hK, e22, e20⟩ := hP
  obtain ⟨hd, hin⟩ := post0_blocks hP0
  refine ⟨bK, by simpa using (post0_trans hP0 (fun B hBt => hB B fun x hx => hBt x (List.mem_append_right _ hx)) hs
      fun c hc hn => hk c hc fun h => hn (List.mem_append_right _ h)),
    ?_, h22.trans e22, h20.trans e20⟩
  rw [h21]
  refine bufW_keep uEl_keep hK fun y ⟨c, hc, hm⟩ => hk c (hin c (List.mem_append_left _ hc)).1
    (not_mem_of_disj hd (fun c hc => (hin c (List.mem_append_left _ hc)).2) hc) y hm

/-- **An access inside a buffer whose blocks are in use**: its address, its window, its alignment, no code there,
and the buffer's block holding it. -/
theorem buf_acc {α : Type} {sz : Nat} {El : MachineState → Word → α → List Hole → Prop} {env : EnvH} {top : Word}
    {M M' : MachineState} {g : LHeap} {lv : List Hole} (hW : WindowsH env top M') {ptr : Word} {c : Nat}
    {xs : List α} {bs : List Hole} (h : BufW sz El M ptr c xs bs) (hA : AllocAt env.alloc M g lv)
    (hbl : ∀ b ∈ bs, b ∈ lv) {t : Nat} (ht : t + 8 ≤ sz * c) :
    (ptr + BitVec.ofNat 64 t).toNat = ptr.toNat + t ∧ inWindow (ptr + BitVec.ofNat 64 t) 8 = true ∧
      (t % 8 = 0 → (ptr + BitVec.ofNat 64 t).toNat % 8 = 0) ∧ noCodeAt M' (ptr + BitVec.ofNat 64 t) 8 = true ∧
      ∃ b ∈ bs, b ∈ lv ∧ b.Mem (ptr + BitVec.ofNat 64 t).toNat := by
  obtain ⟨buf, ebs, -, -, hw, hbuf, -, -, rfl⟩ := h
  rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, ha, hs⟩
  · omega
  have hb : b ∈ [b] ++ ebs.flatten := by simp
  have hk := hA.1.2.2.1.block b (hbl b hb)
  have hbot := hA.1.1
  have htp := hA.1.2.1
  have hal := le_alignSize (sz * c)
  have hwt := hW.top_le
  simp only [Hole.stop] at hk
  have e : (ptr + BitVec.ofNat 64 t).toNat = ptr.toNat + t := toNat_add_ofNat (by omega)
  have hlo : env.alloc.bottom ≤ (ptr + BitVec.ofNat 64 t).toNat := by omega
  have hhi : (ptr + BitVec.ofNat 64 t).toNat + 8 ≤ env.alloc.top := by omega
  have hwin := hW.heap hlo hhi
  refine ⟨e, hwin, fun h8 => by omega, hW.noCodeAt hwin (by decide), b, hb, hbl b hb, ?_⟩
  simp only [Hole.Mem, Hole.stop]; omega

/-- **A word stored inside a block in use** is outside every other block in use. -/
theorem store_out {env : EnvH} {M : MachineState} {g : LHeap} {lv : List Hole} (hA : AllocAt env.alloc M g lv)
    {b c : Hole} (hb : b ∈ lv) (hc : c ∈ lv) (hne : c ≠ b) {a y : Word} (ha : b.Mem a.toNat)
    (hy : c.Mem y.toNat) : y ≠ a := by
  have h1 : lv.Pairwise Disj := (List.pairwise_append.1 hA.1.2.2.1.disj).2.1
  have : Std.Symm Disj := ⟨fun _ _ h => Disj.symm h⟩
  have := h1.forall hc hb hne
  rintro rfl
  exact disj_notMem this hy ha

/-- **`Post1` through a store into one of its extra blocks.** -/
theorem post1_store {V : Frame.Ent} {need : Nat} {fd : Lfundef (Op Reg) Reg} (hC : Frame.Ctx lay V need fd)
    {rows : List Word} {D : Nat} {Bt : List Hole} {r r' : Reg → Word} {M : MachineState} {g : LHeap}
    {lv : List Hole} (hP : Post1 V.env V.sp V.R0 V.m0 V.live V.τ rows D Bt r M g lv) {b : Hole} (hb : b ∈ Bt)
    {a : Word} (ha : b.Mem a.toNat) (v : Word) (h2 : r' .x2 = V.sp) (h20 : r' .x20 = r .x20)
    (h21 : r' .x21 = r .x21) (h22 : r' .x22 = r .x22) :
    Post1 V.env V.sp V.R0 V.m0 V.live V.τ rows D Bt r' (M.setMem a v) g lv := by
  obtain ⟨bK, hP0, -⟩ := id hP
  obtain ⟨-, hin⟩ := post0_blocks hP0
  have hbl := (hin b (List.mem_append_right _ hb)).1
  obtain ⟨bh, bT, bu, bl, bc, ⟨hB0, -⟩, -⟩ := id hP0
  have hA := hB0.heap.1
  have hf : FrameW (fun x => b.Mem x.toNat) M (M.setMem a v) := (FrameW.refl _ _).setMem ha
  have hP' := post1_trans (Bn := []) (r' := r') (M' := M.setMem a v) (D' := D) (g' := g) (lv' := lv) hP
    (fun B hBt hB => by simpa using Frame.base_storeB hC hB (hBt b hb) hf (by simp) h2 trivial)
    (fun o ho => by
      have : o < 0x240 := by simp only [p0slots, List.mem_cons, List.not_mem_nil, or_false] at ho; omega
      exact slot_keepB hC hA hbl hf this)
    (fun c hc hn y hy => MachineState.getMem_setMem_ne (store_out hA hbl hc (fun h => hn (h ▸ hb)) ha hy))
    h20 h21 h22
  simpa using hP'

/-! ## Words -/

theorem shl3 (n : Nat) (h : 8 * n < 2 ^ 64) : BitVec.ofNat 64 n <<< 3 = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have : n < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt this, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h]; omega

theorem shl4 (n : Nat) (h : 16 * n < 2 ^ 64) : BitVec.ofNat 64 n <<< 4 = BitVec.ofNat 64 (16 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have : n < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt this, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h]; omega

/-- A counter decremented. -/
theorem dec_ofNat {n : Nat} (h1 : 1 ≤ n) (h2 : n < 2 ^ 64) :
    BitVec.ofNat 64 n + 18446744073709551615#64 = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

theorem ofNat_eq_zero {n : Nat} (h : n < 2 ^ 64) (h0 : BitVec.ofNat 64 n = 0#64) : n = 0 := by
  have := congrArg BitVec.toNat h0; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at this; simpa using this

theorem ofNat_le_ofNat {m n : Nat} (hm : m < 2 ^ 64) (hn : n < 2 ^ 64) (h : BitVec.ofNat 64 m ≤ BitVec.ofNat 64 n) :
    m ≤ n := by
  rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hn] at h; exact h

theorem sub8_ofNat {n : Nat} (h1 : 8 ≤ n) (h2 : n < 2 ^ 64) :
    BitVec.ofNat 64 n + 18446744073709551608#64 = BitVec.ofNat 64 (n - 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

theorem add_ofNat_inj {p : Word} {m n : Nat} (hm : m < 2 ^ 64) (hn : n < 2 ^ 64)
    (h : p + BitVec.ofNat 64 m = p + BitVec.ofNat 64 n) : m = n := by
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
  have := p.isLt
  omega

/-! ## Model facts -/

theorem nbk_val : nbk = 94 := by decide +kernel

theorem bks_length {K : List Nat} (hK : K.length = 158) : (bks K).length = nbk := by
  simp [bks, hK, nbk]

theorem bks_get {K : List Nat} (hK : K.length = 158) {i : Nat} (hi : i < (bks K).length) :
    (bks K)[i] = K.getD ((stackedBlocksRust 158)[i]'(by simp [bks, hK] at hi; exact hi)) 0 := by
  simp [bks, hK]

theorem ofs_length (K : List Nat) (i : Nat) : (ofs K i).length = K.length := by
  have h : ∀ (l : List (Nat × BitVec 64)) (o : List (Option (BitVec 64))),
      (l.foldl (fun o (p : Nat × BitVec 64) => o.set p.1 (some p.2)) o).length = o.length := by
    intro l; induction l with
    | nil => intro o; rfl
    | cons p ps ih => intro o; rw [List.foldl_cons, ih, List.length_set]
  unfold ofs; rw [h, List.length_replicate]

theorem sb_length : (stackedBlocksRust 158).length = nbk := rfl

/-- **Block `i`'s offset placed**: `ofs` one block further. -/
theorem ofs_succ {K : List Nat} (hK : K.length = 158) {i : Nat} (hi : i < nbk) :
    ofs K (i + 1) = (ofs K i).set ((stackedBlocksRust 158)[i]'(sb_length ▸ hi))
      (some ((stackOffsetsRust (bks K)).1[i]'(by rw [stackOffsetsRust_length, bks_length hK]; exact hi))) := by
  have hz : i < ((stackedBlocksRust K.length).zip (stackOffsetsRust (bks K)).1).length := by
    rw [List.length_zip, stackOffsetsRust_length, bks_length hK, hK]
    exact Nat.lt_min.2 ⟨hi, hi⟩
  unfold ofs
  rw [List.take_succ_eq_append_getElem hz, List.foldl_append]
  simp [hK]

theorem kapE_le {V : Frame.Ent} {rows : List Word} {M : MachineState}
    (hF : Fix V.sp V.R0 V.m0 rows M) : ∀ k ∈ kapE V.R0 V.m0 rows 6, k ≤ 40 := kap_le hF.1

end Rv64mc.ProofF.Layout.BuildLayout
