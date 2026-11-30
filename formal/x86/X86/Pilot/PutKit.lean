module

public import X86.Pilot.PutBd

/-!
# `Mem::put`: a `store` call from the frame

Both `store` calls run with RSP at the frame `F` and the result at `F + 16` or `F + 48`. `win_near`: the window misses
the `Mem`. `blk_win`: every block of the `Mem` at a cut is apart from the window. `storePre`: `store`'s precondition
there. `storeAfter`: its contract's facts in the loop's terms.
-/

namespace X86.Pilot.Put

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.PutModel X86.Pilot.ExecScalarsMemCall
  X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsCuts

@[expose] public section

variable [AllocModel]

theorem Eff.monoX {d d' : DataMem} {M : BitVec 64} {X X' : BitVec 64 → Prop} (h : Eff d d' M X)
    (hX : ∀ q, X q → X' q) : Eff d d' M X' :=
  ⟨h.same.mono fun q h => by
    rcases h with h | h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl (hX q h)))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr h))), h.new, h.live, h.kept⟩

/-- The window. -/
abbrev Wm (m : MachineData) : BitVec 64 := W (cStk - 8) m

variable {m : MachineData}

/-- **The window misses the `Mem`.** -/
theorem win_near (hpre : Pre m) {d : DataMem} {X : BitVec 64 → Prop} (he : Eff m.dmem d (MOf m) X) {q : BitVec 64}
    (hq : Win m q) : ¬Near d (MOf m) q := by
  have hs := win_some hpre hq
  have hc := hpre.call
  intro h
  rcases h with h | h | h
  · exact not_inRange_of_apart hc.hW hc.hNw hc.stk.wNw (inRange_eq h).1 (by rw [(inRange_eq h).2]; exact hq)
  · rcases he.inMem h with h | h
    · obtain ⟨b, hb, hin⟩ := h
      have h0 : b.2 ≠ 0 := by intro hz; unfold InRange at hin; omega
      obtain ⟨hk, he⟩ := inRange_eq hin
      exact not_inRange_of_apart (hc.win b hb h0) (hc.inv.own b hb h0).2 hc.stk.wNw hk (by rw [he]; exact hq)
    · rw [h] at hs; exact absurd hs (by decide)
  · obtain ⟨hk, he⟩ := inRange_eq h
    exact not_inRange_of_apart (apart_symm hc.stk.wG) base_nw hc.stk.wNw hk (by rw [he]; exact hq)

/-- A byte of the window, as numbers. -/
theorem win_of (hpre : Pre m) {q : BitVec 64} (h1 : (rspOf m).toNat - (stack + 4088) ≤ q.toNat)
    (h2 : q.toNat < (rspOf m).toNat + 8) : Win m q := by
  obtain ⟨g1, -, g3, g4⟩ := geo hpre
  unfold Win
  have hc : cStk = 4096 := rfl
  rw [X86.Sym.inRange_iff (by omega_only [g4, hc])]
  omega_only [g1, g3, g4, h1, h2, hc]

/-- The window is not the `Mem` at the entry. -/
theorem win_notMem (hpre : Pre m) {i : Nat} (hi : i < stack + cStk) :
    ¬InMem m.dmem (MOf m) (Wm m + BitVec.ofNat 64 i) := fun ⟨b, hb, hin⟩ => by
  have h0 : b.2 ≠ 0 := by intro hz; unfold InRange at hin; omega
  have hc := hpre.call
  exact not_inRange_of_apart (apart_symm (hc.win b hb h0)) hc.stk.wNw (hc.inv.own b hb h0).2 hi hin

/-- **Every block at a cut is apart from the window.** -/
theorem blk_win (hpre : Pre m) {d : DataMem} {X : BitVec 64 → Prop} (he : Eff m.dmem d (MOf m) X)
    (hi : MemInv d (MOf m)) {b : BitVec 64 × Nat} (hb : b ∈ memBlocks d (MOf m)) (h0 : b.2 ≠ 0) :
    Apart b.1 b.2 (Wm m) (stack + cStk) := by
  have hc := hpre.call
  refine frold_apart (he.new b hb) (hi.own b hb h0).2 (by omega) (by unfold cStk; omega) hc.stk.wMap hc.stk.wNw
    fun q hq hin => ?_
  obtain ⟨hk, he'⟩ := inRange_eq hin
  exact win_notMem hpre hk (by rw [he']; exact hq)

/-- The window mapped at a cut. -/
theorem win_map (hpre : Pre m) {d : DataMem} (hk : KeptOut m.dmem d (InMem m.dmem (MOf m))) :
    Mapped d (Wm m) (stack + cStk) := fun i hi => hk _ (win_notMem hpre hi) (hpre.call.stk.wMap i hi)

/-- **`store`'s precondition** for a call with RSP at the frame and the result at `F + o`. -/
theorem storePre (hpre : Pre m) {s : MachineData} (hsp : rspOf s = F m) {o : Nat} (ho : o = 16 ∨ o = 48)
    (hdi : reg s .rdi = F m + BitVec.ofNat 64 o) (hsi : reg s .rsi = MOf m) (hi : MemInv s.dmem (MOf m))
    (he : Eff m.dmem s.dmem (MOf m) (X0 m)) (hk : KeptOut m.dmem s.dmem (InMem m.dmem (MOf m)))
    (hdf : s.df = m.df) : Store.Pre s := by
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  have hc := hpre.call
  have hcs : cStk = 4096 := rfl
  have hwm := win_map hpre hk
  have wn := hc.stk.wNw
  have wg := hc.stk.wG
  have hW424 : (W 424 s).toNat = (rspOf m).toNat - (stack + 536) := by
    unfold W; rw [hsp, toNat_below (by omega_only [g2, g3]), g2]; omega_only [g3]
  have hO : (F m + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 112 + o := by
    rw [toNat_add_ofNat _ _ (by omega_only [g2, g3, g4, ho]), g2]
  have hM : Store.MOf s = MOf m := hsi
  have hOut : Store.outOf s = F m + BitVec.ofNat 64 o := hdi
  unfold NoWrap at wn
  unfold Apart at wg
  have bw := fun {b : BitVec 64 × Nat} (hb : b ∈ memBlocks s.dmem (MOf m)) (h0 : b.2 ≠ 0) =>
    blk_win hpre he hi hb h0
  have aW : ∀ {a : BitVec 64} {n : Nat}, Apart a n (Wm m) (stack + cStk) → Apart a n (W 424 s) (stack + 432) :=
    fun h => LogBelow.apart_in h (by rw [hW424, g1]; omega_only [g3]) (by rw [hW424, g1]; omega_only [g3, hcs])
  have aO : ∀ {a : BitVec 64} {n : Nat}, Apart a n (Wm m) (stack + cStk) → Apart a n (F m + BitVec.ofNat 64 o) 16 :=
    fun h => LogBelow.apart_in h (by rw [hO, g1]; omega_only [g3]) (by rw [hO, g1]; omega_only [g3, hcs, ho])
  have hMm : Mapped s.dmem (MOf m) 144 := fun i hi => hk _ (fun ⟨b, hb, hin⟩ => by
    have h0 : b.2 ≠ 0 := by intro hz; unfold InRange at hin; omega
    exact not_inRange_of_apart (apart_symm (hpre.hdr b hb h0)) hc.hNw (hc.inv.own b hb h0).2 hi hin) (hc.hMap i hi)
  have arrW : capAt s.dmem (MOf m) ≠ 0 → Apart (ptrAt s.dmem (MOf m)) (capAt s.dmem (MOf m) * 24) (Wm m)
      (stack + cStk) := fun hc0 => by
    have hb := bw (mem_arr (d0 := s.dmem) (M := MOf m)) (by
      show blkAt s.dmem (MOf m) 24 ≠ 0; rw [blk_eq hc0]; omega)
    change Apart (ptrAt s.dmem (MOf m)) (blkAt s.dmem (MOf m) 24) _ _ at hb
    rwa [blk_eq hc0] at hb
  have pgW : ∀ j < lenAt s.dmem (MOf m), Apart (pptr s.dmem (MOf m) j) 1572864 (Wm m) (stack + cStk) :=
    fun j hj => bw (mem_page hj) (show (1572864 : Nat) ≠ 0 by decide)
  have oM : Mapped s.dmem (F m + BitVec.ofNat 64 o) 16 := mapped_sub hwm hc.stk.wNw
    (by rw [hO, g1]; omega_only [g3]) (by rw [hO, g1]; omega_only [g3, hcs, ho])
  have oG : Apart (F m + BitVec.ofNat 64 o) 16 base size := apart_symm (LogBelow.apart_in (apart_symm hc.stk.wG)
    (by rw [hO, g1]; omega_only [g3]) (by rw [hO, g1]; omega_only [g3, hcs, ho]))
  refine ⟨⟨by rw [hsp, g2]; omega_only [g3], mapped_sub hwm hc.stk.wNw (by rw [hW424, g1]; omega_only [g3])
      (by rw [hW424, g1]; omega_only [g3, hcs]), by unfold NoWrap; rw [hW424]; omega_only [g3, g4, g1, hcs],
      apart_symm (LogBelow.apart_in (apart_symm hc.stk.wG) (by rw [hW424, g1]; omega_only [g3])
        (by rw [hW424, g1]; omega_only [g3, hcs])), by rw [hdf]; exact hc.stk.df⟩,
    by rw [hsp, g2]; have := hpre.al; omega_only [this, g3], by rw [hM]; exact hMm,
    by rw [hM]; exact hc.hNw, by rw [hM]; exact hc.hG, by rw [hM]; exact aW hc.hW, by rw [hM]; exact hi.pages,
    by rw [hM]; exact hi.used, fun hc0 => by rw [hM] at hc0 ⊢; exact aW (arrW hc0),
    fun j hj => by rw [hM] at hj ⊢; exact aW (pgW j hj), by rw [hOut]; exact oM,
    by rw [hOut]; unfold NoWrap; rw [hO]; omega_only [g3, g4, g1, hcs, ho], by rw [hOut]; exact oG,
    by rw [hOut]; unfold Apart; rw [hO, hW424]; omega_only [g3, ho],
    fun hc0 => by rw [hM] at hc0 ⊢; rw [hOut]; exact aO (arrW hc0),
    fun j hj => by rw [hM] at hj ⊢; rw [hOut]; exact aO (pgW j hj)⟩

end

end X86.Pilot.Put
