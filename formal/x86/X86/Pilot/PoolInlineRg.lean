module

public import X86.Pilot.PoolInlineA
public import X86.Pilot.DispatchAllocRg
public import X86.Pilot.DispatchInline
public meta import X86.Code.F.Stable_parallel_dispatch_b14088d6
public meta import X86.Sym

/-!
# `dispatch`'s inline path when tasks allocate and keep the registry's invariant

`dispatchInlineRg`: as `dispatchInlineA`, from `DispatchAllocRg.APreRg` (each range's task also keeps `Alloc.RegInv`),
`dispatch` keeps `RegInv`: the registry at the task's entry is the dispatcher's, at the return the task's. Hence
`ADispatchSpecRgI`, `DispatchAllocRg.ADispatchSpecRg` from the inline entry, holds of the program
(`adispatchSpecRgI_of`), and `adispatchRg_stepI` applies it at a call.
-/

namespace X86.Pilot.PoolInline

open X86 X86.Sym X86.Cfg X86.End X86.Alloc X86.AllocModel X86.Pilot.DispatchKit X86.Pilot.DispatchAlloc
  X86.Pilot.DispatchAllocRg X86.Pilot.PoolInlineWalks X86.Code.F.Stable_parallel_dispatch_b14088d6

@[expose] public section

variable [AllocModel] [XHostV]

/-- **`dispatch`'s inline path, tasks allocating and keeping the registry's invariant**, at its placement. -/
theorem specRg [TrapHost] {k : Nat} (hp : Placed code k) (hx : ExtFs) {D : Nat} (hD : 144 ≤ D) (F : Family) :
    Spec (Host.addrOf k) (fun m => APreRg D F m ∧ InlineEntryA D F m)
      (fun m m' => APost D F m m' ∧ (RegInv m.dmem → RegInv m'.dmem)) := by
  rintro m ⟨hrg, hie⟩
  have hpre := hrg.toAPre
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
      have hl' : ∀ q, live st'.data.dmem q = live m.dmem q := fun q => by
        rw [h5, clr, live_of_frame (store1_frame _ _ _) fun i hi h => hregI i hi h, hmem, hlive14]
      have hk' : Kept m.dmem st'.data.dmem := h14.cf.kept.trans (by rw [h5, ← hmem]; exact store1_kept _ _ _)
      ⟨h1, h2, ⟨AJoined.zero hn0, fun p hp => ?_, fun q _ => hl' q, h3, hk', h4⟩,
        fun hr => Reg0Alloc.regInv_same hr hl' hk'⟩
    rw [h5]
    by_cases hpi : p = inTaskAddr m
    · subst hpi
      rw [clr_at, hie.inTask]
    · rw [clr, get?_store1, ite_eq_right_iff.mpr fun h => absurd h hpi, hmem]
      exact h14.frame p fun h => h.elim (fun h => hp (.inr (.inl (hB144 p h)))) hpi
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
    refine callSeg hp hg h26 (Spec.fsKept hx (hrg.rg 0 (nOf m) hnpos (Nat.le_refl _))) hTI
      fun st27 hpc27 hrsp27 ⟨⟨hout, hrg27⟩, hfs27⟩ => ?_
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
      (hfs27.trans (h26.fs))) fun st' ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, ⟨AJoined.one hnpos hTI hout (fun p hp => ?_)
        fun p hp => ?_, fun p hp => ?_, fun q hq => ?_, h3,
        hk1.trans (hout.2.2.2.2.1.trans (by rw [h5]; exact store1_kept _ _ _)), h4⟩, fun hr => ?_⟩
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
    · have hr1 : RegInv m1.dmem := Reg0Alloc.regInv_same hr (fun q => by rw [hlive1]) hk1
      exact Reg0Alloc.regInv_same (hrg27 hr1) (fun q => by rw [h5, hlive27])
        (by rw [h5]; exact store1_kept _ _ _)

/-- **`dispatch`'s inline path in the program, tasks allocating and keeping `RegInv`.** -/
theorem dispatchInlineRg [TrapHost] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {D : Nat} (hD : 144 ≤ D)
    (F : Family) :
    Spec (Labels.label dispatchLabel) (fun m => APreRg D F m ∧ InlineEntryA D F m)
      (fun m m' => APost D F m m' ∧ (RegInv m.dmem → RegInv m'.dmem)) :=
  Spec.at_entry (X86.Code.F.Stable_parallel_dispatch_b14088d6.placed h)
    X86.Code.F.Stable_parallel_dispatch_b14088d6.entry_at
    (specRg (X86.Code.F.Stable_parallel_dispatch_b14088d6.placed h) hlibc.fsKept hD F)

end

end X86.Pilot.PoolInline

namespace X86.Pilot.DispatchAllocRg

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DispatchKit X86.Pilot.DispatchAlloc X86.Pilot.PoolInline
open X86.End (dispatchLabel)

@[expose] public section

variable [AllocModel] [XHostV]

/-- **`dispatch`'s contract on one thread for allocating families keeping `RegInv`.** -/
def ADispatchSpecRgI (D : Nat) : Prop :=
  ∀ F : Family, Spec (Labels.label dispatchLabel) (fun m ↦ APreRg D F m ∧ InlineEntryA D F m)
    (fun m m' ↦ APost D F m m' ∧ (RegInv m.dmem → RegInv m'.dmem))

/-- **`ADispatchSpecRgI` holds of the program** for `144 ≤ D`. -/
theorem adispatchSpecRgI_of [TrapHost] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {D : Nat} (hD : 144 ≤ D) :
    ADispatchSpecRgI D :=
  fun F ↦ dispatchInlineRg h hlibc hD F

/-- **A call of `dispatch` on one thread**, an allocating family keeping `RegInv`: `adispatchRg_step` from an inline
entry. -/
theorem adispatchRg_stepI {D k i : Nat} {env : Env} {st : MachineState} {R : MachineState → Prop} {m0 : MachineData}
    {B : BitVec 64} {ws : List (Nat × BitVec 64)} (hd : ADispatchSpecRgI D) (F : Family)
    (hcf : CallFrame m0 B ws st.data) (hpc : Stop.Ok env k st (.call dispatchLabel i)) (hP : APreRg D F st.data)
    (hI : InlineEntryA D F st.data)
    (hX : ∀ p ∈ ws, ∀ j < 8, ¬ (F.out st.data 0 (nOf st.data) (B + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) ∨
      Win D F st.data (B + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) ∨
      InRange base size (B + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j)))
    (hM : ∀ p ∈ ws, ∀ j < 8, (st.data.dmem.get? (B + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j)).isSome)
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = rspOf st.data + 8#64 →
      APost D F st.data st'.data → (RegInv st.data.dmem → RegInv st'.data.dmem) → CallFrame m0 B ws st'.data →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) →
      Eventually stepX R st') : Eventually stepX R st :=
  CallFrame.step (X := AX D F st.data) hcf hpc (hd F) ⟨hP, hI⟩ (fun _ hq ↦ ⟨hq.1.2.1, hq.1.2.2.2⟩)
    (fun p hp j hj hx ↦ by
      rcases hx with h | h | h | h
      · exact hX p hp j hj (.inl h)
      · exact hX p hp j hj (.inr (.inl h))
      · exact hX p hp j hj (.inr (.inr h))
      · have hm := hM p hp j hj
        rw [h] at hm
        exact absurd hm (by decide))
    fun st' hpc' hsp hq hcf' hcs ↦ cont st' hpc' hsp hq.1 hq.2 hcf' hcs

end

end X86.Pilot.DispatchAllocRg
