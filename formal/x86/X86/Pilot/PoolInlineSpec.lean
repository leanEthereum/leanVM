module

public import X86.Pilot.PoolInline
public import X86.Code.Placed
public meta import X86.Code.F.Stable_parallel_dispatch_b14088d6
public meta import X86.Sym

/-!
# `dispatch`'s inline path: its contract

`dispatchInline`: at `dispatch`'s label, from an entry of `DispatchKit.Pre D F` with `144 ≤ D` (six pushes, 88 bytes,
the call's return slot) and `InlineEntry D F`, `dispatch` returns with `DispatchKit.Post D F`: no task, nothing joined;
else the task's one run over `0..n` (`Joined.one`), entered on `dispatch`'s stack with the entry's footprint, its
outputs in the result; memory changed only in the outputs and the window (`IN_TASK` set and cleared again), the
callee-saved registers and DF kept.
-/

namespace X86.Pilot.PoolInline

open X86 X86.Sym X86.Cfg X86.End X86.Pilot.DispatchKit X86.Pilot.PoolInlineWalks X86.Code.F.Stable_parallel_dispatch_b14088d6

@[expose] public section

/-- A push changes only its 8 bytes. -/
theorem store8_frame (d : DataMem) (a : BitVec 64) (v : Int) : SameOutside d (Mem.storeInt d a 8 v) (InRange a 8) :=
  fun q hq => by
    have h : ¬ (q - a).toNat < 8 := hq
    rw [get?_storeInt _ _ _ _ _ (by decide)]
    simp only [h, ↓reduceIte]

/-- A push keeps data memory. -/
theorem store8_kept (d : DataMem) (a : BitVec 64) (v : Int) : Kept d (Mem.storeInt d a 8 v) := fun q hq => by
  rw [get?_storeInt _ _ _ _ _ (by decide)]
  split
  · rename_i h
    rw [List.getElem?_eq_getElem (by rw [Int.toBytes_length]; exact h)]
    rfl
  · exact hq

/-- A range inside another, as numbers. -/
theorem inSub {W a p : BitVec 64} {N n : Nat} (hW : W.toNat + N ≤ 2 ^ 64) (ha : a.toNat + n ≤ 2 ^ 64)
    (h1 : W.toNat ≤ a.toNat) (h2 : a.toNat + n ≤ W.toNat + N) (hp : InRange a n p) : InRange W N p := by
  rw [inRange_iff ha] at hp
  rw [inRange_iff hW]
  omega

/-- A word of the frame misses the bytes below it. -/
theorem word_notIn {b x : BitVec 64} {o i N n : Nat} (hnw : b.toNat + N ≤ 2 ^ 64) (ho : o + 8 ≤ N) (hi : i < 8)
    (hx : x.toNat + n ≤ b.toNat + o) (hxn : x.toNat + n ≤ 2 ^ 64) :
    ¬ InRange x n (b + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  rw [inRange_iff hxn, toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
    toNat_add_ofNat _ _ (by omega)]
  omega

/-- A word of the frame, as a number. -/
theorem word_toNat {b : BitVec 64} {o i N : Nat} (hnw : b.toNat + N ≤ 2 ^ 64) (ho : o + 8 ≤ N) (hi : i < 8) :
    (b + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = b.toNat + o + i := by
  rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]

variable [XHostV]

theorem pushed_rsp (k : Nat) (d : MachineData) : rspOf (pushed k d) = rspOf d - 8#64 := by
  show (d.regs.set64 .rsp (rspOf d - 8#64)).get64 .rsp = _
  exact get64_set64_self _ _ _

theorem pushed_reg (k : Nat) (d : MachineData) {r : Reg64} (hr : Reg64.rsp ≠ r) : reg (pushed k d) r = reg d r :=
  get64_set64_ne _ _ hr

/-- **`dispatch`'s inline path**, at its placement. -/
theorem spec [TrapHost] {k : Nat} (hp : Placed code k) (hx : ExtFs) {D : Nat} (hD : 144 ≤ D) (F : Family) :
    Spec (Host.addrOf k) (fun m => Pre D F m ∧ InlineEntry D F m) (Post D F) := by
  rintro m ⟨hpre, hie⟩
  obtain ⟨gwin, gb, gbs, gle, gtop⟩ := geoW hD hpre.stack
  have gwin' : (rspOf m - BitVec.ofNat 64 (D + F.S)).toNat = (rspOf m).toNat - (D + F.S) := gwin
  have hg := geo_of hD hpre.stack hpre.df
  have hW : (stackWin (D + F.S) m).toNat + (D + F.S + 8) ≤ 2 ^ 64 := by have := gwin; have := gtop; omega
  have hBn' : (B m).toNat + 152 ≤ 2 ^ 64 := hg.nw
  have hal := hpre.align
  -- `IN_TASK` and `NUM_THREADS` apart from the frame
  have hinB : ¬ InRange (B m) 152 (inTaskAddr m) := fun h => hie.inTaskWin (inSub hW hBn' (by omega) (by omega) h)
  have hnB : Apart numThreadsAddr 8 (B m) 152 := by
    have := hie.numWin
    unfold Apart at this ⊢
    omega
  have hin : (m.dmem.get? (inTaskAddr m)).isSome := by rw [hie.inTask]; rfl
  -- bytes of the frame's ranges are in the window
  have hwinA : ∀ p, InRange (stackWin (D + F.S) m) (D + F.S + 8) p → ¬ (F.ro m p ∨ F.out m 0 (nOf m) p) :=
    hpre.apart
  have hB144 : ∀ p, InRange (B m) 144 p → Win D F m p := fun p h => inSub (by omega) (by omega) (by omega)
    (by omega) h
  have hB144' : ∀ p, InRange (B m) 144 p → InRange (stackWin (D + F.S) m) (D + F.S + 8) p := fun p h =>
    inSub hW (by omega) (by omega) (by omega) h
  refine Eventually.bind (start hp hx hg hie.inTask hinB) fun st14 h14 => ?_
  refine Eventually.bind (mid hp hx hg hie.num hie.numNw hnB hie.numInTask hie.inline h14) fun st h => ?_
  rcases h with ⟨hn0, h197, hmem⟩ | ⟨hnpos, h26⟩
  · -- no task
    refine Eventually.mono (fin hp hx hg hinB hin h197.pc h197.rsp h197.cf h197.fs) fun st' ⟨h1, h2, h3, h4, h5⟩ =>
      ⟨h1, h2, Joined.zero hn0, fun p hp => ?_, h3, h14.cf.kept.trans (by rw [h5, ← hmem]; exact store1_kept _ _ _),
        h4⟩
    rw [h5]
    by_cases hpi : p = inTaskAddr m
    · subst hpi
      rw [clr_at, hie.inTask]
    · rw [clr, get?_store1, ite_eq_right_iff.mpr fun h => absurd h hpi, hmem]
      exact h14.frame p fun h => h.elim (fun h => hp (.inr (hB144 p h))) hpi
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
    have hmS : Mapped m.dmem (rspOf m - BitVec.ofNat 64 (D + F.S)) (D + F.S + 8) := hpre.stack.2.2
    have hTI : TaskIn F m 0 (nOf m) m1 := by
      refine ⟨(pushed_reg k d (by intro h; cases h)).trans h26.rdi,
        (pushed_reg k d (by intro h; cases h)).trans h26.rsi,
        (pushed_reg k d (by intro h; cases h)).trans (h26.rdx.trans (BitVec.eq_of_toNat_eq (by simp [nOf]))),
        ⟨by rw [hm1rsp, gb]; omega, by rw [hm1rsp, gb]; omega, ?_⟩, by rw [hm1rsp, gb]; omega,
        h26.cf.df.trans hpre.df, fun p hp => ?_, fun p hp => hwinA p ?_⟩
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
    refine callSeg hp hg h26 (Spec.fsKept hx (hpre.tasks 0 (nOf m) hnpos (Nat.le_refl _))) hTI
      fun st27 hpc27 hrsp27 ⟨hout, hfs27⟩ => ?_
    have hcf1 : CallFrame m (B m) (ws m) m1 := h26.cf.keep hfB (fun p hp i hi => word_notIn hBn' (ws_in p hp) hi
      (by have := ws_in p hp; simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp;
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega) (by omega)) rfl
      (store8_kept _ _ _)
    have hcf27 : CallFrame m (B m) (ws m) st27.data := hcf1.call hout.2.2 hout.2.1 fun p hp i hi h => by
      have hwi := ws_in p hp
      have hp1 : 96 ≤ p.1 := by
        simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl
      have ht := word_toNat hBn' hwi hi
      rcases h with h | h
      · exact hwinA _ (by rw [inR hW, ht]; rw [gwin, gb]; omega) (.inr h)
      · rw [stackWin, hm1rsp, inR (by rw [gbs]; omega), ht, gbs] at h
        omega
    refine Eventually.mono (from27 hp hx hg hinB hin hpc27 (by rw [hrsp27, hm1rsp]) hcf27
      (hfs27.trans (h26.fs))) fun st' ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, Joined.one hnpos hTI hout fun p hp => ?_,
        fun p hp => ?_, h3, hk1.trans (hout.2.2.2.1.trans (by rw [h5]; exact store1_kept _ _ _)), h4⟩
    · rw [h5, clr, get?_store1, ite_eq_right_iff.mpr fun (h : p = inTaskAddr m) =>
      absurd (h ▸ hp) hie.inTaskOut]
    · rw [h5]
      by_cases hpi : p = inTaskAddr m
      · subst hpi
        rw [clr_at, hie.inTask]
      · have hnW : ¬ Win D F m p := fun h => hp (.inr h)
        rw [clr, get?_store1, ite_eq_right_iff.mpr fun h => absurd h hpi]
        refine (hout.2.1 p fun h => h.elim (fun h => hp (.inl h)) fun h => hnW ?_).trans ((hfB p fun h => hnW
          (inSub (by omega) (by omega) (by omega) (by omega) h)).trans (hfA p fun h => h.elim
          (fun h => hnW (hB144 p h)) hpi))
        rw [stackWin, hm1rsp] at h
        exact inSub (by omega) (by rw [gbs]; omega) (by rw [gbs]; omega) (by rw [gbs]; omega) h

/-- **`dispatch`'s inline path in the program**: from `Pre D F` and `InlineEntry D F`, with `144 ≤ D`, `Post D F`. -/
theorem dispatchInline [TrapHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {D : Nat}
    (hD : 144 ≤ D)
    (F : Family) : Spec (Labels.label dispatchLabel) (fun m => Pre D F m ∧ InlineEntry D F m) (Post D F) :=
  Spec.at_entry (X86.Code.F.Stable_parallel_dispatch_b14088d6.placed h) X86.Code.F.Stable_parallel_dispatch_b14088d6.entry_at
    (spec (X86.Code.F.Stable_parallel_dispatch_b14088d6.placed h) hlibc.fsKept hD F)

end

end X86.Pilot.PoolInline
