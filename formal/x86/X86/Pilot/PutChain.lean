module

public import X86.Pilot.PutReg

/-!
# `Mem::put`: the `Mem` through a chain's emptying

`chain_write`: writing `(NO_EDGE, NO_EDGE)` over `chains[i]`, and bytes missing the header, the `Mem`'s blocks and the
registry, is the model's `chains` update; the invariant, the blocks and every other field kept; an effect.
-/

namespace X86.Pilot.Put

open X86 X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsKeep
  X86.Pilot.ExecScalarsMemCall

@[expose] public section

variable [AllocModel] {d d' : DataMem} {M : BitVec 64}

omit [AllocModel] in
/-- `chains`' block apart from the other `lb` blocks. -/
theorem chains_apart (h : apartL (lb d M)) :
    ∀ b ∈ [(GPowX.mP d (at' M 24), 24 * GPowX.mN d (at' M 24)), vblk d (at' M 80) 8,
      vblk d (at' M 104) 4],
      (vblk d (at' M 56) 8).2 ≠ 0 → b.2 ≠ 0 →
        Apart b.1 b.2 (vblk d (at' M 56) 8).1 (vblk d (at' M 56) 8).2 := by
  unfold apartL lb at h
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  obtain ⟨⟨h1, -, -⟩, ⟨h2, h3⟩, -⟩ := h
  intro b hb hc h0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · exact h1 h0 hc
  · exact apart_symm (h2 hc h0)
  · exact apart_symm (h3 hc h0)

/-- **A chain's emptying**: see the module doc. -/
theorem chain_write (hi : MemInv d M) (hhd : HdrApart d M) (hMn : NoWrap M 144) {i : Nat}
    (hil : i < lenAt d (at' M 56)) {Z : BitVec 64 → Prop}
    (hf : SameOutside d d' fun q => InRange (ptrAt d (at' M 56) + BitVec.ofNat 64 (8 * i)) 8 q ∨ Z q)
    (hZ : ∀ q, Z q → ¬Near d M q) (hk : Kept d d')
    (w0 : ExecScalarsDec.u32 d' (at' (ptrAt d (at' M 56)) (8 * i)) = ExecScalarsModel.noEdge)
    (w4 : ExecScalarsDec.u32 d' (at' (ptrAt d (at' M 56)) (8 * i + 4)) = ExecScalarsModel.noEdge)
    {X : BitVec 64 → Prop} (hZX : ∀ q, Z q → X q) :
    MemInv d' M ∧ HdrApart d' M ∧ memBlocks d' M = memBlocks d M ∧
      memOf d' M = { memOf d M with chains := upd (memOf d M).chains i (noEdge, noEdge) } ∧ Eff d d' M X := by
  have hC := vec_part hi.chains
  have hc0 : (vblk d (at' M 56) 8).2 ≠ 0 := by omega
  have hCn := (hi.own _ mem_chains hc0).2
  have hCv : (vblk d (at' M 56) 8).1 = ptrAt d (at' M 56) := rfl
  have hsub : ∀ {q}, InRange (ptrAt d (at' M 56) + BitVec.ofNat 64 (8 * i)) 8 q →
      InRange (vblk d (at' M 56) 8).1 (vblk d (at' M 56) 8).2 q := fun h =>
    h.widen (by omega) hCn (by decide)
  have agB : ∀ {r : BitVec 64} {n : Nat}, NoWrap r n → (n ≠ 0 → Apart r n (vblk d (at' M 56) 8).1
      (vblk d (at' M 56) 8).2) → (∀ j < n, Near d M (r + BitVec.ofNat 64 j)) → Agree d d' r n :=
    fun hrn hA hN j hj => hf _ fun h => h.elim
      (fun h1 => not_inRange_of_apart (hA (by omega)) hrn hCn hj (hsub h1)) fun h2 => hZ _ h2 (hN j hj)
  have blkB : ∀ b ∈ memBlocks d M, (b.2 ≠ 0 → Apart b.1 b.2 (vblk d (at' M 56) 8).1 (vblk d (at' M 56) 8).2) →
      Agree d d' b.1 b.2 := fun b hb hA j hj =>
    agB (hi.own b hb (by omega)).2 hA (fun j hj => .inr (.inl (inMem_of hi hb hj))) j hj
  obtain ⟨sA1, sA2, sA3⟩ := split_apart hi.apart
  have cA := chains_apart sA2
  have hh : Agree d d' M 144 := agB hMn (fun _ => apart_symm (hhd _ mem_chains hc0))
    fun j hj => .inl (inRange_self hMn hj)
  have harB : Agree d d' (vblk d M 24).1 (vblk d M 24).2 := blkB _ mem_arr fun h0 =>
    sA1 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) h0 hc0
  have ha : Agree d d' (ptrAt d M) (24 * lenAt d M) := agree_mono harB (vec_part hi.pages.vec)
  have ht : Agree d d' (GPowX.mP d (at' M 24)) (24 * GPowX.mN d (at' M 24)) :=
    blkB _ mem_links fun h0 => cA _ (List.mem_cons_self ..) hc0 h0
  have hed : Agree d d' (ptrAt d (at' M 80)) (8 * lenAt d (at' M 80)) := agree_mono (blkB _ mem_edges fun h0 =>
    cA _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) hc0 h0) (vec_part hi.edges)
  have hun : Agree d d' (ptrAt d (at' M 104)) (4 * lenAt d (at' M 104)) := agree_mono (blkB _ mem_unread fun h0 =>
    cA _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) hc0 h0) (vec_part hi.unread)
  have hpg : ∀ j < lenAt d M, Agree d d' (pptr d M j) 1572864 := fun j hj =>
    blkB _ (mem_page hj) fun h0 => sA3 j hj _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) hc0
  have hl : ∀ q, live d' q = live d q := fun q => congrFun (live_congr fun j hj => agB base_nw
    (fun _ => apart_symm (hi.gh _ mem_chains hc0)) (fun j hj => .inr (.inr (inRange_self base_nw hj))) j hj) q
  obtain ⟨hi', eB⟩ := inv_agree hi hh ha ht hl hk
  have hlen : lenAt d' M = lenAt d M := by unfold lenAt; rw [Agree.atR hh (o := 16) (by decide)]
  have hp : ptrAt d' M = ptrAt d M := hh.atR (o := 8) (by decide)
  have hpp : ∀ j < lenAt d M, pptr d' M j = pptr d M j := fun j hj => by
    unfold pptr; rw [hp]; exact ha.atR (o := 24 * j + 8) (by omega)
  have hel : ∀ j, j ≠ i → j < lenAt d (at' M 56) →
      Agree d d' (at' (ptrAt d (at' M 56)) (8 * j)) 8 := fun j hne hj t ht => by
    have ht' : 8 * j + t < (vblk d (at' M 56) 8).2 := by omega
    rw [show at' (ptrAt d (at' M 56)) (8 * j) = ptrAt d (at' M 56) + BitVec.ofNat 64 (8 * j) from rfl,
      BitVec.add_assoc, ← BitVec.ofNat_add]
    refine hf _ fun h => h.elim (fun h1 => ?_) fun h2 => hZ _ h2 (.inr (.inl (inMem_of hi mem_chains ht')))
    have hCn' : (ptrAt d (at' M 56)).toNat + (vblk d (at' M 56) 8).2 ≤ 2 ^ 64 := hCn
    rw [X86.Sym.inRange_iff (by rw [X86.Sym.toNat_add_ofNat _ _ (by omega)]; omega),
      X86.Sym.toNat_add_ofNat _ _ (by omega), X86.Sym.toNat_add_ofNat _ _ (by omega)] at h1
    omega
  refine ⟨hi', fun b hb => by rw [eB] at hb; exact hhd b hb, eB, ?_, ⟨hf.mono fun q h => ?_,
    fun b hb j hj => by rw [eB] at hb; exact .inl (inMem_of hi hb hj), fun q n _ hq _ _ => by rw [hl]; exact hq,
    fun q _ hs => hk q hs⟩⟩
  · refine memW_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · funext c'
      show (if c' / 65536 < lenAt d' M then cellOf d' (cellAddr d' M c') else .unw) =
        (if c' / 65536 < lenAt d M then cellOf d (cellAddr d M c') else .unw)
      rw [hlen]
      by_cases hc' : c' / 65536 < lenAt d M
      · have ec : cellAddr d' M c' = cellAddr d M c' := by unfold cellAddr; rw [hpp _ hc']
        simp only [hc', ↓reduceIte, ec]
        have hr : c' % 65536 < 65536 := Nat.mod_lt _ (by decide)
        exact cellOf_congr (Agree.sub (hpg _ hc') (o := 24 * (c' % 65536)) (k := 24) (by omega))
      · simp only [hc', ↓reduceIte]
    · show usedAt d' M = usedAt d M
      unfold usedAt; rw [Agree.atR hh (o := 128) (by decide)]
    · exact Agree.u4 hh (o := 136) (by decide)
    · exact mapOf_congr (Agree.sub hh (o := 24) (k := 32) (by decide)) ht
    · show pairAt d' (ptrAt d' (at' M 56)) (lenAt d' (at' M 56)) = upd (pairAt d (ptrAt d (at' M 56))
        (lenAt d (at' M 56))) i (noEdge, noEdge)
      rw [ptr_eq hh (o := 56) (by decide), len_eq hh (o := 56) (by decide)]
      funext j
      unfold upd pairAt
      by_cases hj : j = i
      · subst hj
        simp only [hil, ↓reduceIte, w0, w4]
      · simp only [hj, ↓reduceIte]
        by_cases hjl : j < lenAt d (at' M 56)
        · simp only [hjl, ↓reduceIte]
          have e := hel j hj hjl
          have e0 := Agree.u4 e (o := 0) (by decide)
          rw [at_add, Nat.add_zero] at e0
          have e4 := Agree.u4 e (o := 4) (by decide)
          rw [at_add] at e4
          rw [e0, e4]
        · simp only [hjl, ↓reduceIte]
    · exact len_eq hh (o := 56) (by decide)
    · show pairAt d' (ptrAt d' (at' M 80)) (lenAt d' (at' M 80)) = pairAt d (ptrAt d (at' M 80)) (lenAt d (at' M 80))
      rw [ptr_eq hh (o := 80) (by decide), len_eq hh (o := 80) (by decide)]
      funext j; exact pairAt_congr hed j
    · exact len_eq hh (o := 80) (by decide)
    · show u32s d' (ptrAt d' (at' M 104)) (lenAt d' (at' M 104)) =
        u32s d (ptrAt d (at' M 104)) (lenAt d (at' M 104))
      rw [ptr_eq hh (o := 104) (by decide), len_eq hh (o := 104) (by decide)]
      exact u32s_congr hun
  · rcases h with h | h
    · exact .inr (.inl ⟨_, mem_chains, hsub h⟩)
    · exact .inr (.inr (.inl (hZX q h)))

end

end X86.Pilot.Put
