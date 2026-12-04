/-
  Rv64mcFaithful.ProofF.Whir.NovelEval.Store

  **A store into the function's own heap block** (the products' buffer at label 383): the blocks of `Hp` lie apart,
  so such a store is in the call's write set, keeps the ghost allocator, the frame, the arguments and every other
  buffer; and a store of product `t` extends the products' buffer to `t + 1` words.

  ## Main results

  * `hp_pairwise`, `own_apart`, `own_live`, `kbuf_in`
  * `own_wr`, `hp_store`, `sm_heap`, `lf_store`, `kbuf_store`, `ps_store`
-/

import Rv64mcFaithful.ProofF.Whir.NovelEval.Slots

namespace Rv64mc.ProofF.Whir.NovelEval

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts Rv64mc.ProofF.Whir Rv64mc.ProofF.Auto Rv64mc.ProofF.Heap

variable {X : Ctx} {need : Nat} {ret top : Word}

/-- **The blocks of `Hp` lie pairwise apart.** -/
theorem hp_pairwise {M : MachineState} {own : List Hole} {δ : Nat} (hH : Hp X M own δ) :
    (own ++ X.live).Pairwise Disj := by
  obtain ⟨g, lv, hA, hp, -, -⟩ := hH
  have h1 : lv.Pairwise Disj := hA.1.2.2.1.disj.sublist (List.sublist_append_right _ _)
  exact (List.Perm.pairwise_iff (fun h => Disj.symm h) hp).1 h1

theorem own_apart {M : MachineState} {bs1 bs2 : List Hole} {δ : Nat} {b1 b2 : Hole} (hH : Hp X M (bs1 ++ bs2) δ)
    (h1 : b1 ∈ bs1) (h2 : b2 ∈ bs2) : Disj b1 b2 := by
  have := hp_pairwise hH
  rw [List.append_assoc, List.pairwise_append] at this
  exact this.2.2 b1 h1 b2 (List.mem_append_left _ h2)

theorem own_live {M : MachineState} {own : List Hole} {δ : Nat} {b c : Hole} (hH : Hp X M own δ) (h1 : b ∈ own)
    (h2 : c ∈ X.live) : Disj b c := by
  have := hp_pairwise hH
  rw [List.pairwise_append] at this
  exact this.2.2 b h1 c h2

/-- **A buffer's block**: a nonempty `KBuf`'s bytes lie in its one block. -/
theorem kbuf_in {M : MachineState} {ptr : Word} {cap t : Nat} {ks : List Word} {bs : List Hole}
    (h : KBuf M ptr cap ks t bs) (hc : 0 < cap) :
    ∃ c, bs = [c] ∧ ptr.toNat = c.addr ∧ ptr.toNat + 8 * cap ≤ c.stop := by
  obtain ⟨hB, -⟩ := h
  rcases hB with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
  · simp only [kb8] at h0; omega
  have := le_alignSize (GenF.Layouts.K.byteSize * cap)
  simp only [kb8] at this hbs
  exact ⟨b, rfl, hba.symm, by simp only [Hole.stop]; omega⟩

/-- **A word of an own block is in the call's write set.** -/
theorem own_wr {M : MachineState} {own : List Hole} {δ : Nat} {b : Hole} {a : Word} (hH : Hp X M own δ)
    (hb : b ∈ own) (hm : b.Mem a.toNat) : X.Wr a := by
  obtain ⟨g, lv, hA, hp, -, -⟩ := id hH
  obtain ⟨h1, h2, -⟩ := block_heap hA (hp.mem_iff.2 (List.mem_append_left _ hb))
  unfold Hole.Mem Hole.stop at hm
  unfold Hole.stop at h2
  refine .inr (.inr (.inr ⟨by omega, by omega, ?_⟩))
  rintro ⟨c, hc, -, hcm⟩
  have := own_live hH hb hc
  unfold Disj Hole.Mem Hole.stop at *
  omega

/-- **A store into an own block keeps the ghost allocator.** -/
theorem hp_store {M : MachineState} {own : List Hole} {δ : Nat} {b : Hole} {a v : Word} (hH : Hp X M own δ)
    (hb : b ∈ own) (hm : b.Mem a.toNat) (hh : X.env.alloc.top ≤ X.env.alloc.heap) : Hp X (M.setMem a v) own δ := by
  obtain ⟨g, lv, hA, hp, hf, hhi⟩ := hH
  have hbl := hp.mem_iff.2 (List.mem_append_left _ hb)
  obtain ⟨-, h2, -⟩ := block_heap hA hbl
  unfold Hole.Mem Hole.stop at hm
  unfold Hole.stop at h2
  exact ⟨g, lv, allocAt_setMem hA (keepA_live hA.1 (.inl (by omega)) hbl ⟨hm.1, hm.2⟩), hp, hf, hhi⟩

/-- A slot of the frame, kept by a store below the stack. -/
theorem sm_heap (hsl : X.env.stackLimit.toNat + 0x1c0 ≤ (X.regs .x2).toNat) {M : MachineState} {a v : Word}
    (ha : a.toNat < X.env.stackLimit.toNat) {o : Nat} (ho : o < 0x1c0) :
    (M.setMem a v).getMem (X.at_ o) = M.getMem (X.at_ o) :=
  MachineState.getMem_setMem_ne fun e => by
    have := congrArg BitVec.toNat e
    simp only [Ctx.at_] at this
    rw [fr_toNat (by omega) ho] at this
    omega

/-- **The passes' frame kept** by a store into an own block apart from the basis'. -/
theorem lf_store (hE : Entry X need ret top) (hsl : X.env.stackLimit.toNat + 0x1c0 ≤ (X.regs .x2).toNat)
    {k : Nat} {bB own : List Hole} {δ : Nat} {r r' : Reg → Word} {M : MachineState} {b : Hole} {a v : Word}
    (h : LF X k bB r M) (hH : Hp X M own δ) (hb : b ∈ own) (hm : b.Mem a.toNat) (h8 : a.toNat + 8 ≤ b.stop)
    (hap : ∀ c ∈ bB, Disj b c) (h2 : r' .x2 = X.sp) : LF X k bB r' (M.setMem a v) := by
  obtain ⟨hFr, hAr, hSl, hMk, hP, hk, hB⟩ := h
  obtain ⟨g, lv, hA, hp, -, -⟩ := id hH
  obtain ⟨-, hb2, -⟩ := block_heap hA (hp.mem_iff.2 (List.mem_append_left _ hb))
  have hl := X.env.layout
  have ha : a.toNat < X.env.stackLimit.toNat := by unfold Hole.Mem Hole.stop at *; omega
  have hW : FrameW X.Wr M (M.setMem a v) := (FrameW.refl _ M).setMem (own_wr hH hb hm)
  have sl : ∀ o, o < 0x1c0 → (M.setMem a v).getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho => sm_heap hsl ha ho
  have hS : X.env.Static (M.setMem a v) :=
    EnvH.static_setMem hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (.inl (by unfold Hole.Mem Hole.stop at *; omega))
  have hpk := pow_le_capK k
  have := Nat.one_le_two_pow (n := k)
  refine ⟨fr_keep hFr hW (fun o _ ho => sl o ho) hS (MachineState.code_setMem ..) h2, ar_keep hE hAr hW, ?_, ?_, hP,
    hk, ?_⟩
  · obtain ⟨s8, s20, s28⟩ := hSl
    exact ⟨(sl _ (by omega)).trans s8, (sl _ (by omega)).trans s20, (sl _ (by omega)).trans s28⟩
  · obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11⟩ := hMk
    exact ⟨(sl _ (by omega)).trans m1, (sl _ (by omega)).trans m2, (sl _ (by omega)).trans m3,
      (sl _ (by omega)).trans m4, (sl _ (by omega)).trans m5, (sl _ (by omega)).trans m6, (sl _ (by omega)).trans m7,
      (sl _ (by omega)).trans m8, (sl _ (by omega)).trans m9, (sl _ (by omega)).trans m10,
      (sl _ (by omega)).trans m11⟩
  · obtain ⟨b1, b2, b3⟩ := hB
    refine ⟨(sl _ (by omega)).trans b1, (sl _ (by omega)).trans b2, ?_⟩
    rw [sl _ (by omega)]
    obtain ⟨c, rfl, hc1, hc2⟩ := kbuf_in b3 (by omega)
    have hd := hap c (by simp)
    unfold Disj Hole.Mem Hole.stop at *
    exact kbuf_out b3 (by omega)

/-- **Product `t` stored**: the buffer's first `t + 1` words. -/
theorem kbuf_store {M : MachineState} {ptr v : Word} {cap t : Nat} {ks : List Word} {bs : List Hole}
    (h : KBuf M ptr cap ks t bs) (ht : t < ks.length) (hv : v = ks[t]) :
    KBuf (M.setMem (ptr + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * t)) v) ptr cap ks (t + 1) bs := by
  unfold KBuf at *
  obtain ⟨hb, hlt, hl, hw⟩ := h
  simp only [kb8] at hlt hw ⊢
  refine ⟨hb, hlt, hl, fun j hj hjt => ?_⟩
  by_cases hjt' : j = t
  · subst hjt'; rw [MachineState.getMem_setMem_eq, hv]
  · rw [MachineState.getMem_setMem_ne fun e => hjt' (by
      have := congrArg BitVec.toNat e
      rw [add_toNat (by omega), add_toNat (by omega)] at this
      omega)]
    exact hw j hj (by omega)

/-- **A pass' slots after product `t` stored.** -/
theorem ps_store (hsl : X.env.stackLimit.toNat + 0x1c0 ≤ (X.regs .x2).toNat) {k t : Nat} {bD : List Hole}
    {M : MachineState} {v : Word} (h : PS X k t bD M) (ht : t < 2 ^ k)
    (ha : (M.getMem (X.at_ 0x38) + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * t)).toNat < X.env.stackLimit.toNat)
    (hv : v = (dblW X k)[t]'(by rw [dblW_length]; exact ht)) :
    PS X k (t + 1) bD (M.setMem (M.getMem (X.at_ 0x38) + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * t)) v) := by
  obtain ⟨hc, hK, p40, p48, p50, p58, p60, p68, p70, p78, p80, p88, p100, p108, p110⟩ := h
  have sl : ∀ o, o < 0x1c0 → (M.setMem (M.getMem (X.at_ 0x38) + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * t)) v).getMem
      (X.at_ o) = M.getMem (X.at_ o) := fun o ho => sm_heap hsl ha ho
  refine ⟨hc, ?_, (sl _ (by omega)).trans p40, (sl _ (by omega)).trans p48, (sl _ (by omega)).trans p50, ?_,
    (sl _ (by omega)).trans p60, (sl _ (by omega)).trans p68, (sl _ (by omega)).trans p70, (sl _ (by omega)).trans p78,
    (sl _ (by omega)).trans p80, (sl _ (by omega)).trans p88, (sl _ (by omega)).trans p100,
    (sl _ (by omega)).trans p108, (sl _ (by omega)).trans p110⟩
  · rw [sl _ (by omega)]
    exact kbuf_store hK (by rw [dblW_length]; exact ht) hv
  · rw [sl _ (by omega), sl _ (by omega)]; exact p58

end Rv64mc.ProofF.Whir.NovelEval
