module

public import X86.Pilot.PoolInlineSpec
public import X86.Pilot.DispatchAlloc
public meta import X86.Code.F.Stable_parallel_dispatch_b14088d6
public meta import X86.Sym

/-!
# `dispatch`'s inline path when tasks allocate

`dispatchInlineA`: as `dispatchInline` over `DispatchAlloc.APre`/`APost`, with `IN_TASK` also off the allocator's
registry (`InlineEntryA`): the task's run over `0..n` (`AJoined.one`, its new bytes in the result), memory changed only
in `AX` (the outputs, the window, the registry, bytes that were not data memory), the registry's entries at the entry's
data memory kept.
-/

namespace X86.Pilot.PoolInline

open X86 X86.Sym X86.Cfg X86.End X86.AllocModel X86.Pilot.DispatchKit X86.Pilot.DispatchAlloc
  X86.Pilot.PoolInlineWalks X86.Code.F.Stable_parallel_dispatch_b14088d6

@[expose] public section

variable [AllocModel]

/-- **The inline path's entry, tasks allocating**: `InlineEntry`, `IN_TASK` off the registry. -/
structure InlineEntryA [Labels] (D : Nat) (F : Family) (m : MachineData) : Prop extends InlineEntry D F m where
  inTaskReg : ¬ InRange base size (inTaskAddr m)

/-- The registry's entries are kept by a change outside the registry. -/
theorem live_of_frame {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ i < size, ¬ X (base + BitVec.ofNat 64 i)) : live d' = live d :=
  live_congr fun i hi => hf _ (hX i hi)

variable [XHostV]

/-- **`dispatch`'s inline path, tasks allocating**, at its placement. -/
theorem specA [TrapHost] {k : Nat} (hp : Placed code k) (hx : ExtFs) {D : Nat} (hD : 144 ≤ D) (F : Family) :
    Spec (Host.addrOf k) (fun m => APre D F m ∧ InlineEntryA D F m) (APost D F) := by
  rintro m ⟨hpre, hie⟩
  obtain ⟨gwin, gb, gbs, gle, gtop⟩ := geoW hD hpre.stack
  have gwin' : (rspOf m - BitVec.ofNat 64 (D + F.S)).toNat = (rspOf m).toNat - (D + F.S) := gwin
  have hg := geo_of hD hpre.stack hpre.df
  have hW : (stackWin (D + F.S) m).toNat + (D + F.S + 8) ≤ 2 ^ 64 := by omega
  have hBn' : (B m).toNat + 152 ≤ 2 ^ 64 := hg.nw
  have hal := hpre.align
  have hbnw := base_nw
  unfold NoWrap at hbnw
  have hwr := hpre.winReg
  unfold Apart at hwr
  have hinB : ¬ InRange (B m) 152 (inTaskAddr m) := fun h => hie.inTaskWin (inSub hW hBn' (by omega) (by omega) h)
  have hnB : Apart numThreadsAddr 8 (B m) 152 := by
    have := hie.numWin
    unfold Apart at this ⊢
    omega
  have hin : (m.dmem.get? (inTaskAddr m)).isSome := by rw [hie.inTask]; rfl
  have hwinA : ∀ p, InRange (stackWin (D + F.S) m) (D + F.S + 8) p → ¬ (F.ro m p ∨ F.out m 0 (nOf m) p) :=
    hpre.apart
  have hB144 : ∀ p, InRange (B m) 144 p → Win D F m p := fun p h => inSub (by omega) (by omega) (by omega)
    (by omega) h
  have hB144' : ∀ p, InRange (B m) 144 p → InRange (stackWin (D + F.S) m) (D + F.S + 8) p := fun p h =>
    inSub hW (by omega) (by omega) (by omega) h
  -- a byte of the registry is none of the window's nor `IN_TASK`
  have hregW : ∀ i < size, ¬ InRange (stackWin (D + F.S) m) (D + F.S + 8) (base + BitVec.ofNat 64 i) :=
      fun i hi h => by
    rw [inR hW, toNat_add_ofNat _ _ (by omega)] at h
    omega
  have hregI : ∀ i < size, base + BitVec.ofNat 64 i ≠ inTaskAddr m := fun i hi h =>
    hie.inTaskReg (by rw [← h, inR (by omega), toNat_add_ofNat _ _ (by omega)]; omega)
  refine Eventually.bind (start hp hx hg hie.inTask hinB) fun st14 h14 => ?_
  refine Eventually.bind (mid hp hx hg hie.num hie.numNw hnB hie.numInTask hie.inline h14) fun st h => ?_
  have hlive14 : live st14.data.dmem = live m.dmem := live_of_frame h14.frame fun i hi h =>
    h.elim (fun h => hregW i hi (hB144' _ h)) (hregI i hi)
  rcases h with ⟨hn0, h197, hmem⟩ | ⟨hnpos, h26⟩
  · -- no task
    refine Eventually.mono (fin hp hx hg hinB hin h197.pc h197.rsp h197.cf h197.fs) fun st' ⟨h1, h2, h3, h4, h5⟩ =>
      ⟨h1, h2, AJoined.zero hn0, fun p hp => ?_, fun q _ => ?_, h3,
        h14.cf.kept.trans (by rw [h5, ← hmem]; exact store1_kept _ _ _), h4⟩
    · rw [h5]
      by_cases hpi : p = inTaskAddr m
      · subst hpi
        rw [clr_at, hie.inTask]
      · rw [clr, get?_store1, ite_eq_right_iff.mpr fun h => absurd h hpi, hmem]
        exact h14.frame p fun h => h.elim (fun h => hp (.inr (.inl (hB144 p h)))) hpi
    · rw [h5, clr, live_of_frame (store1_frame _ _ _) fun i hi h => hregI i hi h, hmem, hlive14]
  · -- the task over `0..n`
    let d := st.data
    let m1 := pushed k d
    have hm1rsp : rspOf m1 = B m := by rw [pushed_rsp, h26.rsp, BitVec.add_sub_cancel]
    have hfA : SameOutside m.dmem d.dmem fun p => InRange (B m) 144 p ∨ p = inTaskAddr m := by
      rw [h26.mem]
      exact h14.frame
    have hfB : SameOutside d.dmem m1.dmem (InRange (B m) 8) := by
      rw [show B m = rspOf d - 8#64 by rw [h26.rsp, BitVec.add_sub_cancel]]
      exact store8_frame _ _ _
    have hk1 : Kept m.dmem m1.dmem := h26.cf.kept.trans (store8_kept _ _ _)
    have hlive1 : live m1.dmem = live m.dmem := by
      rw [live_of_frame hfB fun i hi h => hregW i hi (hB144' _ (inSub (by omega) (by omega) (by omega) (by omega) h)),
        show d.dmem = st14.data.dmem from h26.mem, hlive14]
    have hmS : Mapped m.dmem (rspOf m - BitVec.ofNat 64 (D + F.S)) (D + F.S + 8) := hpre.stack.2.2
    have hTI : TaskInA F m 0 (nOf m) m1 := by
      refine ⟨⟨(pushed_reg k d (by intro h; cases h)).trans h26.rdi,
        (pushed_reg k d (by intro h; cases h)).trans h26.rsi,
        (pushed_reg k d (by intro h; cases h)).trans (h26.rdx.trans (BitVec.eq_of_toNat_eq (by simp [nOf]))),
        ⟨by rw [hm1rsp, gb]; omega, by rw [hm1rsp, gb]; omega, ?_⟩, by rw [hm1rsp, gb]; omega,
        h26.cf.df.trans hpre.df, fun p hp => ?_, fun p hp => hwinA p ?_⟩, ?_, fun q _ => by rw [hlive1]⟩
      · rw [hm1rsp]
        refine Mapped.kept (mapped_sub hmS (by unfold NoWrap; omega) ?_ ?_) hk1
        · rw [gbs]
          omega
        · rw [gbs]
          omega
      · have hnw : ¬ InRange (stackWin (D + F.S) m) (D + F.S + 8) p := fun h => hwinA p h hp
        refine (hfB p fun h => hnw (hB144' p (inSub (by omega) (by omega) (by omega) (by omega) h))).trans
          (hfA p fun h => h.elim (fun h => hnw (hB144' p h)) fun h => ?_)
        subst h
        exact hp.elim hie.inTaskRo hie.inTaskOut
      · rw [stackWin, hm1rsp] at hp
        exact inSub hW (by rw [gbs]; omega) (by rw [gbs, gwin]; omega) (by rw [gbs, gwin]; omega) hp
      · unfold Apart
        rw [stackWin, hm1rsp, gbs]
        omega
    refine callSeg hp hg h26 (Spec.fsKept hx (hpre.tasks 0 (nOf m) hnpos (Nat.le_refl _))) hTI
      fun st27 hpc27 hrsp27 ⟨hout, hfs27⟩ => ?_
    have hcf1 : CallFrame m (B m) (ws m) m1 := h26.cf.keep hfB (fun p hp i hi => word_notIn hBn' (ws_in p hp) hi
      (by have := ws_in p hp; simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp;
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega) (by omega)) rfl
      (store8_kept _ _ _)
    have hcf27 : CallFrame m (B m) (ws m) st27.data := hcf1.call hout.2.2.2 hout.2.1 fun p hp i hi h => by
      have hwi := ws_in p hp
      have hp1 : 96 ≤ p.1 := by
        simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl
      have ht := word_toNat hBn' hwi hi
      rcases h with h | h | h | h
      · exact hwinA _ (by rw [inR hW, ht]; rw [gwin, gb]; omega) (.inr h)
      · rw [stackWin, hm1rsp, inR (by rw [gbs]; omega), ht, gbs] at h
        omega
      · rw [inR (by omega), ht] at h
        omega
      · have hm := Mapped.kept hg.map hk1 (p.1 + i) (by omega)
        rw [show B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i = B m + BitVec.ofNat 64 (p.1 + i) by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]] at h
        rw [h] at hm
        cases hm
    have hlive27 : live (clr st27.data.dmem (inTaskAddr m)) = live st27.data.dmem :=
      live_of_frame (store1_frame _ _ _) fun i hi h => hregI i hi h
    refine Eventually.mono (from27 hp hx hg hinB hin hpc27 (by rw [hrsp27, hm1rsp]) hcf27
      (hfs27.trans (h26.fs))) fun st' ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, AJoined.one hnpos hTI hout (fun p hp => ?_)
        fun p hp => ?_, fun p hp => ?_, fun q hq => ?_, h3,
        hk1.trans (hout.2.2.2.2.1.trans (by rw [h5]; exact store1_kept _ _ _)), h4⟩
    · rw [h5, clr, get?_store1, ite_eq_right_iff.mpr fun (h : p = inTaskAddr m) =>
        absurd (h ▸ hp) hie.inTaskOut]
    · have hpi : p ≠ inTaskAddr m := fun h => by
        have := hk1 _ hin
        rw [← h, hp.1] at this
        cases this
      refine ⟨by rw [h5, clr, get?_store1, ite_eq_right_iff.mpr fun h => absurd h hpi], ?_, by rw [h5, hlive27]⟩
      cases hm : m.dmem.get? p with
      | none => rfl
      | some y =>
        have := hk1 p (by rw [hm]; rfl)
        rw [hp.1] at this
        cases this
    · rw [h5]
      by_cases hpi : p = inTaskAddr m
      · subst hpi
        rw [clr_at, hie.inTask]
      · have hnW : ¬ Win D F m p := fun h => hp (.inr (.inl h))
        have hmp : (m.dmem.get? p).isSome := by
          cases hm : m.dmem.get? p with
          | none => exact absurd hm fun h => hp (.inr (.inr (.inr h)))
          | some y => rfl
        rw [clr, get?_store1, ite_eq_right_iff.mpr fun h => absurd h hpi]
        refine (hout.2.1 p fun h => ?_).trans ((hfB p fun h => hnW
          (inSub (by omega) (by omega) (by omega) (by omega) h)).trans (hfA p fun h => h.elim
          (fun h => hnW (hB144 p h)) hpi))
        rcases h with h | h | h | h
        · exact hp (.inl h)
        · rw [stackWin, hm1rsp] at h
          exact hnW (inSub (by omega) (by rw [gbs]; omega) (by rw [gbs]; omega) (by rw [gbs]; omega) h)
        · exact hp (.inr (.inr (.inl h)))
        · have := hk1 p hmp
          rw [h] at this
          cases this
    · rw [h5, hlive27, hout.2.2.1 q (hk1 q hq), hlive1]

/-- **`dispatch`'s inline path in the program, tasks allocating**: from `APre D F` and `InlineEntryA D F`, with
`144 ≤ D`, `APost D F`. -/
theorem dispatchInlineA [TrapHost] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {D : Nat} (hD : 144 ≤ D)
    (F : Family) :
    Spec (Labels.label dispatchLabel) (fun m => APre D F m ∧ InlineEntryA D F m) (APost D F) :=
  Spec.at_entry (X86.Code.F.Stable_parallel_dispatch_b14088d6.placed h) X86.Code.F.Stable_parallel_dispatch_b14088d6.entry_at
    (specA (X86.Code.F.Stable_parallel_dispatch_b14088d6.placed h) hlibc.fsKept hD F)

end

end X86.Pilot.PoolInline
