module

public import X86.Pilot.NodeAggXDone4

/-!
# `Node::__aggregate_with`: from 349 to 383, what the steps keep

`m362_of`: 349's memory, the leanSPHINCS claims' block's address written at 104, is `M362`. `m362_keep`: `M362`
through a copy turn into the leanSPHINCS claims' block (`CpX`).
-/

namespace X86.Pilot.NodeAggRaw

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists X86.Pilot.NodeAggSortEnd

@[expose] public section

variable [XHost] [AllocModel] {F : Fns} {K Kc : Nat} {m : MachineData}

/-- The frame bytes `[lo, hi)`, data memory at the entry. -/
def FrB (m : MachineData) (lo hi : Nat) (q : BitVec 64) : Prop :=
  (m.dmem.get? q).isSome ∧ (G m).toNat + lo ≤ q.toNat ∧ q.toNat < (G m).toNat + hi

theorem frB_byte (hpre : Pre K Kc F m) {lo hi o : Nat} (ho : o < 1376) (hok : o < lo ∨ hi ≤ o) :
    ¬FrB m lo hi (fa m o) := fun h => by
  have := h.2
  rw [fa_nat hpre (by omega)] at this
  omega

theorem frB_word (hpre : Pre K Kc F m) {lo hi : Nat} {d d' : DataMem} (hf : SameOutside d d' (FrB m lo hi))
    {o : Nat} (ho : o + 8 ≤ 1376) (hok : o + 8 ≤ lo ∨ hi ≤ o) : word d' (fa m o) = word d (fa m o) :=
  hf.word fun i hi' => by rw [fa_add]; exact frB_byte hpre (by omega) (by omega)

theorem frB_reg (hpre : Pre K Kc F m) {lo hi : Nat} (hh : hi ≤ 1376) :
    ∀ i < size, ¬FrB m lo hi (base + BitVec.ofNat 64 i) := by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  intro i hi' h
  obtain ⟨-, a, b⟩ := h
  exact win_reg hpre (q := base + BitVec.ofNat 64 i) (by omega) (by omega) i hi' rfl

omit [XHost] in
/-- A byte data memory at the entry misses a block the function allocated. -/
theorem old_out {d : DataMem} {p q : BitVec 64} {n : Nat} (hb : Blk m d p n) (hq : (m.dmem.get? q).isSome) :
    ¬InRange p n q :=
  notIn_new hb.fr hq

/-- **362's memory from 349's**, the word at 104 written (the leanSPHINCS claims' block's address). -/
theorem m362_of (hpre : Pre K Kc F m) {d d' : MachineData} (h : L349 m d)
    (hf : SameOutside d.dmem d'.dmem (FrB m 104 112)) (hk : Kept d.dmem d'.dmem)
    (w104 : word d'.dmem (fa m 104) = ptrAt d.dmem (fa m 928)) : M362 m d'.dmem (d.regs.get64 .rbp) := by
  have hlv : ∀ q, live d'.dmem q = live d.dmem q := live_eq hf (frB_reg hpre (by omega))
  have hL : word d'.dmem (fa m 312) = word d.dmem (fa m 312) := frB_word hpre hf (by omega) (by omega)
  have hP : ptrAt d'.dmem (fa m 928) = ptrAt d.dmem (fa m 928) := by
    unfold ptrAt; rw [fa_add]; exact frB_word hpre hf (by omega) (by omega)
  have nL : ∀ q, FrB m 104 112 q → ¬InRange (word d.dmem (fa m 312)) (48 * nCh m) q := fun q hx hin => by
    by_cases h0 : nCh m = 0
    · rw [h0, Nat.mul_zero] at hin; unfold InRange at hin; omega
    · exact old_out (h.blk h0) hx.1 hin
  have nB : ∀ q, FrB m 104 112 q → ¬InAny (lBlks d.dmem (word d.dmem (fa m 312)) (nCh m)) q :=
    fun q hx ⟨r, hr, hin⟩ => notIn_new (h.ls.new r hr) hx.1 hin
  have hlb : lBlks d'.dmem (word d.dmem (fa m 312)) (nCh m) = lBlks d.dmem (word d.dmem (fa m 312)) (nCh m) :=
    lBlks_keep (Nat.le_refl _) (l_nw h.blk) hf nL
  refine ⟨?_, fun h0 => blk_keep (h.xblk h0) hk (hlv _), fun t ht i hi => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hL, hP]
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | hp
    · exact (frB_word hpre hf (by omega) (by omega)).trans (h.ws _ (by simp))
    · exact (frB_word hpre hf (by omega) (by omega)).trans (h.ws _ (by simp))
    · exact (frB_word hpre hf (by omega) (by omega)).trans (h.ws _ (by simp))
    · exact (frB_word hpre hf (by omega) (by omega)).trans (h.ws _ (by simp))
    · exact (frB_word hpre hf (by omega) (by omega)).trans (h.ws _ (by simp))
    · exact w104
    · have hp' : p ∈ (8, word d.dmem (fa m 312)) :: (16, reg m .rcx) :: (32, rxH m) :: (48, rsH m) ::
          (80, outOf m) :: (120, BitVec.ofNat 64 (nRx m)) :: (304, reg m .rcx) :: (320, reg m .rcx) :: ws66 m := by
        simp only [List.mem_cons]; exact .inr (.inr (.inr (.inr (.inr hp))))
      have ho : (p.1 + 8 ≤ 104 ∨ 112 ≤ p.1) ∧ p.1 + 8 ≤ 1376 := by
        simp only [ws66, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega)
      exact (frB_word hpre hf ho.2 ho.1).trans (h.ws p hp')
  · have hb := h.xblk (by omega)
    have hnw := hb.nw
    unfold NoWrap at hnw
    rw [hf _ fun hx => old_out hb hx.1 (by rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]; omega)]
    exact h.xraw t ht i hi
  · unfold capAt; rw [frB_word hpre hf (by omega) (by omega)]; exact h.cap
  · have := h.len
    unfold lenAt at this ⊢
    rw [fa_add] at this ⊢
    rw [frB_word hpre hf (by omega) (by omega)]
    exact this
  · rw [hP]; exact fun h0 => blk_keep (h.vblk h0) hk (hlv _)
  · rw [hP, hL, hlb]; exact h.vsep
  · rw [hf _ (frB_byte hpre (by omega) (by omega))]; exact h.ne
  · rw [daFr_keep hf fun o ho => frB_byte hpre (by omega) (by omega)]; exact h.da
  · rw [hL]
    exact lists_keep h.ls (Nat.le_refl _) (l_nw h.blk) hf hk (fun q hx => ⟨nL q hx, nB q hx⟩) fun r _ _ => hlv _
  · rw [hL]; exact fun h0 => blk_keep (h.blk h0) hk (hlv _)

/-- **`M362` through a copy turn** into the raw leanSPHINCS claims' block. -/
theorem m362_keep (hpre : Pre K Kc F m) {d d' : DataMem} {P : BitVec 64} (hM : M362 m d P)
    (hf : SameOutside d d' (CpX m (ptrAt d (fa m 928)) (64 * nRs m))) (hk : Kept d d') : M362 m d' P := by
  have hnz : 64 * nRs m ≠ 0 → nRs m ≠ 0 := fun h e => h (by rw [e])
  have hsz : 64 * nRs m ≠ 0 → (if nRs m = 0 then 0 else 64 * nRs m) = 64 * nRs m := fun h =>
    ite_eq_right (hnz h)
  have hfr : 64 * nRs m ≠ 0 → ∀ i < 64 * nRs m, m.dmem.get? (ptrAt d (fa m 928) + BitVec.ofNat 64 i) = none :=
    fun h0 => (hM.vblk (hnz h0)).fr
  have hlv : ∀ q, live d' q = live d q :=
    live_eq hf (cp_reg hpre fun h0 => ⟨(hM.vblk (hnz h0)).ag, (hM.vblk (hnz h0)).nw⟩)
  have hL : word d' (fa m 312) = word d (fa m 312) := cp_word hpre hfr hf (by omega) (by omega)
  have hP : ptrAt d' (fa m 928) = ptrAt d (fa m 928) := by
    unfold ptrAt; rw [fa_add]; exact cp_word hpre hfr hf (by omega) (by omega)
  -- The block's range apart from the others'.
  have hap : ∀ r ∈ (P, if nRx m = 0 then 0 else 64 * nRx m) :: (word d (fa m 312), 48 * nCh m) ::
      lBlks d (word d (fa m 312)) (nCh m), 64 * nRs m ≠ 0 → r.2 ≠ 0 →
      Apart (ptrAt d (fa m 928)) (64 * nRs m) r.1 r.2 := fun r hr h1 h0 => by
    have := sep_head hM.vsep hr (by dsimp only; rw [hsz h1]; exact h1) h0
    dsimp only at this
    rwa [hsz h1] at this
  have nL : ∀ q, CpX m (ptrAt d (fa m 928)) (64 * nRs m) q → ¬InRange (word d (fa m 312)) (48 * nCh m) q := by
    intro q hx hin
    by_cases h0 : nCh m = 0
    · rw [h0, Nat.mul_zero] at hin; unfold InRange at hin; omega
    rcases hx with h | ⟨h1, h⟩
    · exact old_out (hM.blk h0) (cpF_some hpre h) hin
    · exact ap_out (hap _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) h1 (by dsimp only; omega))
        (hM.vblk (hnz h1)).nw (hM.blk h0).nw h hin
  have nB : ∀ q, CpX m (ptrAt d (fa m 928)) (64 * nRs m) q → ¬InAny (lBlks d (word d (fa m 312)) (nCh m)) q := by
    rintro q hx ⟨r, hr, hin⟩
    have h0 : r.2 ≠ 0 := fun e => by unfold InRange at hin; rw [e] at hin; omega
    rcases hx with h | ⟨h1, h⟩
    · exact notIn_new (hM.ls.new r hr) (cpF_some hpre h) hin
    · exact ap_out (hap r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)) h1 h0) (hM.vblk (hnz h1)).nw
        (lists_blk hM.ls r hr h0).2.1 h hin
  have nX : ∀ q, CpX m (ptrAt d (fa m 928)) (64 * nRs m) q → nRx m ≠ 0 → ¬InRange P (64 * nRx m) q := by
    intro q hx hx0 hin
    rcases hx with h | ⟨h1, h⟩
    · exact old_out (hM.xblk hx0) (cpF_some hpre h) hin
    · have a := hap _ (List.mem_cons_self ..) h1 (by dsimp only; rw [ite_eq_right hx0]; omega)
      dsimp only at a
      rw [ite_eq_right hx0] at a
      exact ap_out a (hM.vblk (hnz h1)).nw (hM.xblk hx0).nw h hin
  have hlb : lBlks d' (word d (fa m 312)) (nCh m) = lBlks d (word d (fa m 312)) (nCh m) :=
    lBlks_keep (Nat.le_refl _) (l_nw hM.blk) hf nL
  refine ⟨?_, fun h0 => blk_keep (hM.xblk h0) hk (hlv _), fun t ht i hi => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hL, hP]
    intro p hp
    have ho : p.1 + 8 ≤ 384 ∨ (416 ≤ p.1 ∧ p.1 + 8 ≤ 704) := by
      simp only [ws66, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl <;> (dsimp only; omega)
    exact (cp_word hpre hfr hf (by omega) (by omega)).trans (hM.ws p hp)
  · have hx0 : nRx m ≠ 0 := by omega
    have hnw := (hM.xblk hx0).nw
    unfold NoWrap at hnw
    rw [hf _ fun hx => nX _ hx hx0 (by rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]; omega)]
    exact hM.xraw t ht i hi
  · unfold capAt; rw [cp_word hpre hfr hf (by omega) (by omega)]; exact hM.cap
  · have := hM.len
    unfold lenAt at this ⊢
    rw [fa_add] at this ⊢
    rw [cp_word hpre hfr hf (by omega) (by omega)]
    exact this
  · rw [hP]; exact fun h0 => blk_keep (hM.vblk h0) hk (hlv _)
  · rw [hP, hL, hlb]; exact hM.vsep
  · rw [hf _ (cp_byte hpre hfr (by omega) (by omega))]; exact hM.ne
  · rw [daFr_keep hf fun o ho => cp_byte hpre hfr (by omega) (by omega)]; exact hM.da
  · rw [hL]
    exact lists_keep hM.ls (Nat.le_refl _) (l_nw hM.blk) hf hk (fun q hx => ⟨nL q hx, nB q hx⟩)
      fun r _ _ => hlv _
  · rw [hL]; exact fun h0 => blk_keep (hM.blk h0) hk (hlv _)

end

end X86.Pilot.NodeAggRaw
