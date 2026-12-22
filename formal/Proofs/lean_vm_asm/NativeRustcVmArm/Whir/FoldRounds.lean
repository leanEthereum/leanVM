module

public import NativeRustcVmArm.Whir.FoldRounds.Finish
public import NativeRustcVm.Sumcheck.Model

/-! `fold_rounds`: resize the alpha buffer, run the plain sumcheck, and commit its final claim. -/

namespace NativeRustcVmArm.Whir.FoldRounds

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.FoldRounds
open NativeRustcVm (Region WordAt EWAt EWsAt InAny)
open NativeRustcVm.Whir NativeRustcVm.Transcript NativeRustcVm.Sumcheck NativeVm.Model

public section

private theorem sizeFn (c : EW) (n : Nat) (s : TState) {xs : Array EW} {v : EW} {s' : TState}
    (h : sumcheckFn c 3 (fun _ ↦ none) n s = some ((xs, v), s')) : xs.size = n := by
  induction n generalizing xs v s' with
  | zero =>
    rw [sumcheckFn_zero] at h
    cases h
    rfl
  | succ n ih =>
    rw [sumcheckFn_succ_apply] at h
    rcases hp : sumcheckFn c 3 (fun _ ↦ none) n s with _ | ⟨⟨ys, u⟩, t⟩ <;> rw [hp] at h
    · cases h
    rcases hm : (sumcheckRoundPoly 3 u none).run t with _ | ⟨msg, t'⟩
    · have h' := sumcheckFn_run_succ_none hp hm
      change sumcheckFn c 3 (fun _ ↦ none) (n + 1) s = none at h'
      rw [sumcheckFn_succ_apply, hp, h] at h'
      cases h'
    · have h' := sumcheckFn_run_succ_some hp hm
      change sumcheckFn c 3 (fun _ ↦ none) (n + 1) s = _ at h'
      rw [sumcheckFn_succ_apply, hp] at h'
      rw [h] at h'
      cases h'
      rw [Array.size_push, ih hp]

private theorem fold_run (n : Nat) (w : WhirStateW) (s : TState) :
    (foldRounds n w).run s = ((sumcheckPlain w.claim 3 n).run s).map fun ((xs, c), t) ↦
      (({ w with claim := c, alphas := w.alphas ++ xs }, xs), t) := by
  unfold foldRounds
  rw [StateT.run_bind]
  cases (sumcheckPlain w.claim 3 n).run s <;> rfl

variable {k : Nat} {m : MachineData} {a : Region} {s : TState} {w : WhirStateW}

private theorem stack_bound : 96 + sumcheckPlainStack ≤ foldRoundsStack := le_rfl
private theorem small_frame : 96 ≤ foldRoundsStack := by unfold foldRoundsStack; omega

variable [Host]
private theorem tail_bound (pre : FoldRoundsPre a s w m) :
    32 + 24 * w.alphas.size + 24 * m.regs.X1.toNat ≤ stateBytes := by
  have h : w.alphas.size + m.regs.X1.toNat ≤ 30 := pre.2.2.2.1
  show 32 + 24 * w.alphas.size + 24 * m.regs.X1.toNat ≤ 13640
  omega

private theorem keepFrame (pre : FoldRoundsPre a s w m) {st st' : MachineData}
    (hf : Frame m 96 foldRoundsStack slots (outputs m) st)
    (hs : SameOutside st.dmem st'.dmem fun p ↦
      InRange (frameBase m) 56 p ∨ InRange (wptr m) stateBytes p ∨ InRange (tptr m) tstateBytes p ∨
        InRange (stackBelow st sumcheckPlainStack) sumcheckPlainStack p) (hsv : Saved st st') :
    Frame m 96 foldRoundsStack slots (outputs m) st' := by
  have hS := pre.1.1
  have hfn : NoWrap (frameBase m) 96 := (frame_ok hS small_frame).2.1
  have hts := pre.2.1.footprint.1.2
  have ho := pre.2.2.2.2.1
  have hto := pre.1.2.2.2.1.1
  refine hf.change hs ?_ ?_ (fun r hr _ ↦ hsv.1 r hr) hsv.2.1 hsv.2.2
  · rintro p (hp | hp | hp | hp)
    · have hfull : InRange (frameBase m) 96 p := NativeRustcVm.InRange.mono hp
        (NativeRustcVm.NoWrap.mono hfn (by native_decide)) hfn le_rfl (Nat.add_le_add_left (by native_decide) _)
      exact .inr (inRange_frame hfull small_frame hS.2.1)
    · exact .inl ⟨⟨wptr m, stateBytes⟩, by simp [outputs], hp⟩
    · exact .inl ⟨⟨tptr m, tstateBytes⟩, by simp [outputs], hp⟩
    · exact .inr (inRange_stack_sub hp hf.sp stack_bound hS.2.1)
  · intro q hq i hi
    have hb : 56 ≤ q.1 ∧ q.1 + 8 ≤ 96 := (by decide : ∀ q ∈ slots, 56 ≤ q.1 ∧ q.1 + 8 ≤ 96) q hq
    have hpt : InRange (frameBase m) 96
        (m.regs.SP.toBitVec - 96#64 + BitVec.ofNat 64 q.1 + BitVec.ofNat 64 i) := by
      rw [addr_add]
      exact NativeRustcVm.inRange_add (by omega) (by omega)
    rintro (hp | hp | hp | hp)
    · exact not_inRange_slot hS small_frame (o := 0) (n := 56) (by native_decide) hb.2 hi
        (.inl hb.1) (by change InRange (frameBase m + 0#64) 56 _; rw [BitVec.add_zero]; exact hp)
    · exact NativeRustcVm.Apart.not_inRange (apart_frame ho.2.2.2.2.1 small_frame hS.2.1).symm hfn ho.2.1 hpt hp
    · exact NativeRustcVm.Apart.not_inRange (apart_frame hto small_frame hS.2.1).symm hfn hts hpt hp
    · unfold stackBelow at hp
      rw [hf.sp, addr_add] at hp
      exact not_inRange_below (by have := m.regs.SP.toNat_lt; have := hS.2.1; have := stack_bound; omega) hp

private theorem afterReturn {st ret : MachineData} (pre : FoldRoundsPre a s w m)
    (hs : SameOutside st.dmem ret.dmem fun p ↦
      InRange (wptr m) 24 p ∨ InRange (frameBase m) 96 p) {j : Nat} (hj : j < stateBytes)
    (h24 : 24 ≤ j) :
    ret.dmem.get? (off (wptr m) j) = st.dmem.get? (off (wptr m) j) := by
  have ho := pre.2.2.2.2.1
  have hf : NoWrap (frameBase m) 96 := (frame_ok pre.1.1 small_frame).2.1
  have hd : Apart (wptr m) stateBytes (frameBase m) 96 :=
    apart_frame ho.2.2.2.2.1 small_frame pre.1.1.2.1
  refine hs _ ?_
  rintro (hc | hc)
  · exact not_inRange_off (o := 0) (n := 24) ho.2.1 hj (by native_decide)
      (.inr (by omega)) (by simpa only [off_zero] using hc)
  · exact not_inRange_apart ho.2.1 hf hd hj hc

/-- `fold_rounds` implements one level's plain sumcheck and appends its challenges. -/
theorem foldRounds_spec (hp : Placed code k)
    (hsc : ∀ a s c, Spec (label NativeRustcVmArm.Vm.SumcheckOfSumcheckPlain.entryLabel)
      (SumcheckPlainPre a s c) (SumcheckPlainPost a s c)) :
    ∀ a s w, Spec (label entryLabel) (FoldRoundsPre a s w) (FoldRoundsPost a s w) := by
  intro a s w m pre
  refine (enter hp pre).bind fun u ⟨hm, hpc⟩ ↦ ?_
  have hf := callFrame pre hm
  obtain ⟨h0, h1, h2, h3, h4, h5, h19⟩ := callArgs pre hm
  refine call_then (env := entryEnv m) hpc (hsc a s w.claim) (callPre pre hm) fun st hpc' hq ↦ ?_
  let r := (sumcheckPlain w.claim 3 m.regs.X1.toNat).run s
  have hq' := hq
  unfold SumcheckPlainPost SumcheckFrame at hq'
  simp only [h0, h1, h2, h3, h4, h5, show (3 : UInt64).toNat = 3 from rfl] at hq'
  obtain ⟨⟨hopt, hxs, hts⟩, hs, hsv⟩ := hq'
  have hn := tail_bound pre
  have hw := pre.2.2.2.2.1
  have hS := pre.1.1
  have hfn : NoWrap (frameBase m) 96 := (frame_ok hS small_frame).2.1
  have hstk := stack_noWrap hS
  have hx : st.data.regs.X19.toBitVec = wptr m := by rw [show st.data.regs.X19 = u.data.regs.X19 from hsv.1 .X19 rfl, h19]
  have hf' := keepFrame pre hf (NativeRustcVm.SameOutside.mono hs fun p hp' ↦ by
    rcases hp' with hp' | hp' | hp' | hp' | hp'
    · exact .inl (NativeRustcVm.InRange.mono hp' (NativeRustcVm.NoWrap.mono hfn (by native_decide))
        (NativeRustcVm.NoWrap.mono hfn (by native_decide)) le_rfl (by omega))
    · exact .inr (.inl (NativeRustcVm.InRange.of_sub hp' hw.2.1 hn))
    · exact .inl (NativeRustcVm.InRange.of_sub hp' (NativeRustcVm.NoWrap.mono hfn (by native_decide)) (by native_decide))
    · exact .inr (.inr (.inl hp'))
    · exact .inr (.inr (.inr hp'))) hsv
  have e3 : k + b3Offset + b3.length = k + b4Offset := by rw [Nat.add_assoc, b3_next]
  rw [e3] at hpc'
  refine (finish hp pre hpc' hf' hx hopt).mono fun u' ⟨hr, hsaved, hv, hc, hkept, hlast⟩ ↦ ?_
  refine ⟨hr, ?_, ?_, ?_, hsaved⟩
  · simpa only [fold_run, Option.isSome_map] using hv
  · intro w' xs t' he
    rw [fold_run] at he
    change r.map _ = _ at he
    rcases hr' : r with _ | ⟨⟨ys, v⟩, t⟩ <;> rw [hr'] at he
    · cases he
    obtain ⟨hwxs, ht'⟩ := Prod.mk.inj (Option.some.inj he)
    obtain ⟨hw', -⟩ := Prod.mk.inj hwxs
    rw [← hw', ← ht']
    have hsuc : (sumcheckPlain w.claim 3 m.regs.X1.toNat).run s = some ((ys, v), t) := hr'
    have hys : ys.size = m.regs.X1.toNat := by
      rw [← sumcheckFn_none] at hsuc
      exact sizeFn _ _ _ hsuc
    have hpw := hw.2.1
    have hnf : Apart (wptr m) stateBytes (frameBase m) 96 :=
      apart_frame hw.2.2.2.2.1 small_frame hS.2.1
    have hlastState (j : Nat) (hj : j < stateBytes) (h24 : 24 ≤ j) :=
      afterReturn pre hlast (j := j) hj h24
    have hscState : ∀ j < stateBytes,
        ¬(32 + 24 * w.alphas.size ≤ j ∧ j < 32 + 24 * w.alphas.size + 24 * ys.size) →
        st.data.dmem.get? (off (wptr m) j) = u.data.dmem.get? (off (wptr m) j) := by
      intro j hj ho
      refine hs _ ?_
      rintro (hp' | hp' | hp' | hp' | hp')
      · exact not_inRange_apart hpw hfn hnf hj (NativeRustcVm.InRange.mono hp'
          (NativeRustcVm.NoWrap.mono hfn (by native_decide)) hfn le_rfl (by omega))
      · exact not_inRange_off hpw hj hn (by rw [hys] at ho; omega) hp'
      · exact not_inRange_apart hpw hfn hnf hj (NativeRustcVm.InRange.of_sub hp' hfn (by decide : 32 + 24 ≤ 96))
      · exact not_inRange_apart hpw pre.2.1.footprint.1.2 hw.2.2.1 hj hp'
      · exact not_inRange_apart hpw hstk hw.2.2.2.2.1 hj (inRange_stack_sub hp' hf.sp stack_bound hS.2.1)
    have hA : Agree m.dmem u'.data.dmem (wptr m) stateBytes fun j ↦ j < 32 ∨
        (32 + 24 * w.alphas.size ≤ j ∧ j < 32 + 24 * (w.alphas.size + ys.size)) := by
      intro j hj ho
      rw [hlastState j hj (by omega), hscState j hj (by omega)]
      apply hm.get?_mem0 (entryWf pre)
      intro hp'
      rcases callRegions pre hp' with hp' | hp'
      · exact not_inRange_apart hpw hfn hnf hj hp'
      · exact not_inRange_off hpw hj (by native_decide) (.inr (by omega)) hp'
    have hcount := callLength pre hm
    have hcount' : WordAt u'.data.dmem (off (wptr m) alphasOff) (w.alphas.size + ys.size).toUInt64 := by
      rw [hys]
      refine fun i hi ↦ ?_
      have hi' : i < 8 := by simpa only [NativeRustcVm.length_wordBytes] using hi
      rw [show off (wptr m) alphasOff + BitVec.ofNat 64 i = off (wptr m) (24 + i) from off_off _ 24 i,
        hlastState (24 + i) (by unfold stateBytes; omega) (by omega),
        hscState (24 + i) (by unfold stateBytes; omega) (by omega)]
      simpa only [alphasOff, off_off] using hcount i hi
    have hxs' : EWsAt u'.data.dmem (tailPtr m w) ys.toList :=
      bytesAt_of_agree (bs := ys.toList.flatMap NativeRustcVm.ewBytes)
        (n := 24 * ys.size) (fun i hi _ ↦ by
          rw [off_off]
          exact hlastState _ (by rw [← hys] at hn; omega) (by omega))
        (by rw [NativeRustcVm.length_ewsBytes]; simp) (hxs ys v t hr')
    refine ⟨pre.2.2.1.fold (by simpa only [hys] using pre.2.2.2.1) hA
      (hc v (by change r.map _ = _; rw [hr']; rfl)) hcount' hxs', ?_⟩
    have ht := hts (ys, v) t hsuc
    obtain ⟨htr, hpa, -⟩ := ht.footprint
    refine ht.frame hkept ?_ hlast
    intro p hp
    rcases hp with hp | hp
    · have hp' : InRange (wptr m) stateBytes p :=
        NativeRustcVm.InRange.mono hp (NativeRustcVm.NoWrap.mono hw.2.1 (by native_decide)) hw.2.1
          le_rfl (Nat.add_le_add_left (by decide : 24 ≤ stateBytes) _)
      exact ⟨NativeRustcVm.Apart.not_inRange hw.2.2.1 hw.2.1 htr.2 hp',
        NativeRustcVm.Apart.not_inRange hw.2.2.2.1 hw.2.1 hpa.2 hp'⟩
    · obtain ⟨hts, hps, -⟩ := pre.1.2.2.2.1
      exact ⟨NativeRustcVm.Apart.not_inRange (apart_frame hts small_frame hS.2.1).symm hfn htr.2 hp,
        NativeRustcVm.Apart.not_inRange (apart_frame hps small_frame hS.2.1).symm hfn hpa.2 hp⟩
  · intro p hp'
    refine (hlast p ?_).trans (hf'.same p hp')
    rintro (hp'' | hp'')
    · have hfull : InRange (wptr m) stateBytes p :=
        NativeRustcVm.InRange.mono hp'' (NativeRustcVm.NoWrap.mono hw.2.1 (by native_decide)) hw.2.1
          le_rfl (Nat.add_le_add_left (by decide : 24 ≤ stateBytes) _)
      exact hp' (.inl ⟨⟨wptr m, stateBytes⟩, by simp, hfull⟩)
    · exact hp' (.inr (inRange_frame hp'' small_frame hS.2.1))

end

end NativeRustcVmArm.Whir.FoldRounds
