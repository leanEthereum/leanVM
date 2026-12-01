module

public import X86.Auto.Outer
public import X86.Auto.Pool
public import X86.Auto.ETSInv

/-!
# `At2H.callOAt`: `At2H.callO` at a given leaf state

`At2H.callO` asks the callee's precondition and effect for every state its leaf may be at; a caller that knows more of
its leaf state (its FS base from `At2H.walkFs`, which `Amb` at the callee's entry needs) takes this form, the leaf's
state fixed. The proof is `callO`'s. `leafSame`: a leaf's bytes as the entry's outside the header, the window, the
registry and bytes that were not data memory (`dispEntry_of`'s frame, without the FS base).
-/

namespace X86.Auto

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m0 : MachineData} {fsz c : Nat} {J : List (BitVec 64 × Nat)} {A B : Cut2H}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} {S : SState}

/-- **`At2H.callO` at the leaf's state `st1`.** -/
theorem At2H.callOAt (hA : At2H k m0 fsz (allocO m0 fsz c ++ J) A P g st) (hJ : J1 m0 J) (hw : AllocWin m0 fsz c)
    {l : Label} {Pc : MachineData → Prop} {Qc : MachineData → MachineData → Prop} {σ0 : List (Nat × Sym)}
    (hspec : Spec (Labels.label l) Pc Qc) {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    {clim : List (Nat × Nat × Nat)} {i : Nat} {cs : List (SBool × Bool)}
    (hok : callOkO σ0 fsz res resM A B S clim = true) (hi : B.i = i) {K : Nat} (hK : K ≤ stack + c)
    {st1 : MachineState} (hl : Leaf.Holds (A.envAt k g st.data) k ⟨cs, S, .call l i⟩ st1)
    (hPc : Kept m0.dmem st1.data.dmem →
      SameOutside m0.dmem st1.data.dmem (LeafFoot A k g st.data (allocO m0 fsz c ++ J) S) →
      st1.data.df = m0.df → rspOf st1.data = rspOf m0 - BitVec.ofNat 64 fsz → K ≤ (rspOf st1.data).toNat →
      Mapped st1.data.dmem (rspOf st1.data - BitVec.ofNat 64 K) (K + 8) →
      NoWrap (rspOf st1.data - BitVec.ofNat 64 K) (K + 8) →
      Apart (rspOf st1.data - BitVec.ofNat 64 K) (K + 8) base size → Pc st1.data)
    (hB : ∀ st2 : MachineState,
      SameOutside m0.dmem st1.data.dmem (LeafFoot A k g st.data (allocO m0 fsz c ++ J) S) →
      Qc st1.data st2.data →
      SameOutside st1.data.dmem st2.data.dmem (fun a => InLim (A.envAt k g st.data) clim a ∨
        InRange (rspOf st1.data - BitVec.ofNat 64 K) K a ∨ InRange base size a ∨ st1.data.dmem.get? a = none ∨
        InOuter J a) ∧
      Saved st1.data st2.data ∧
      P' (gCH σ0 res resM A B (relinE σ0 A.toCut B.toCut S) (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (stepX) (fun st2 => ∃ J', J1 m0 J' ∧
      (∀ a, InOuter J a ∨ st1.data.dmem.get? a = none → InOuter J' a) ∧
      At2H k m0 fsz (allocO m0 fsz c ++ J') B P'
      (gCH σ0 res resM A B (relinE σ0 A.toCut B.toCut S) (A.envAt k g st.data) st2.data) st2) st1 := by
  simp only [callOkO, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hcall, hfc⟩, hhl⟩, hal⟩ := hok
  obtain ⟨hm, _, hpc⟩ := hl
  obtain ⟨hK0, hWm, hWn, hWg, hWo⟩ := At2H.winJ hA hw hm hfc hK
  have hk1 := hm.kept hA.wf
  have hfoot := At2H.leafFoot hA hm
  have hPc' := hPc (hA.kept.trans hk1) hfoot (hm.df.trans hA.df) (hA.rsp_call hm hfc) hK0 hWm hWn hWg
  have hA' := At2H.addFree hA hk1
  rw [List.append_assoc] at hA'
  refine Eventually.mono (At2H.call hA' (relinE_match σ0 A.toCut B.toCut hm) hpc hspec hPc' hi hcall
    fun st2 hq => ?_) fun st2 h => ⟨_, hJ.append (J1.free (hA.kept.trans hk1)), fun a ha => by
      rcases ha with ⟨o, ho, h'⟩ | h'
      · exact ⟨o, List.mem_append_left _ ho, h'⟩
      · obtain ⟨o, ho, h''⟩ := in_freeJ h'
        exact ⟨o, List.mem_append_right _ ho, h''⟩, h⟩
  obtain ⟨hf, hs, hP⟩ := hB st2 hfoot hq
  refine ⟨?_, aliases_var hal _ _ _, hP⟩
  rw [List.drop_eq_nil_of_le hhl]
  refine CallEffH.nil (hf.mono fun a h => ?_) hs
  rcases h with h | h | h | h | ⟨o, ho, h⟩
  · exact .inl h
  · obtain ⟨o, ho, h⟩ := hWo a h
    exact .inr ⟨o, List.mem_append_left _ ho, h⟩
  · exact .inr ⟨_, List.mem_append_left _ (reg_memO m0 fsz c), h⟩
  · obtain ⟨o, ho, h'⟩ := in_freeJ h
    exact .inr ⟨o, List.mem_append_right _ (List.mem_append_right _ ho), h'⟩
  · exact .inr ⟨o, List.mem_append_right _ (List.mem_append_left _ ho), h⟩

omit [AllocModel] in
/-- A cut's invariant weakened. -/
theorem At2H.mapP {O : List (BitVec 64 × Nat)} (hA : At2H k m0 fsz O A P g st) (h : P g st.data → P' g st.data) :
    At2H k m0 fsz O A P' g st :=
  ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, hA.df, hA.frame, hA.outer, hA.onw, hA.born, hA.hnw, hA.hmap, hA.hO,
    hA.hpair, hA.hin, hA.hout, h hA.p⟩

omit [XHostV] [AllocModel] in
theorem none_of_kept {d d' : DataMem} (hk : Kept d d') {q : BitVec 64} (h : d'.get? q = none) : d.get? q = none := by
  cases hq : d.get? q with
  | none => rfl
  | some x =>
    have := hk q (by rw [hq]; rfl)
    rw [h] at this
    exact absurd this (by decide)

/-- **A leaf's bytes as the entry's** outside the caller's header, the window, the registry and bytes that were not
data memory, for a cut whose regions are the frame and the header, no heap range, its writes inside its regions. -/
theorem leafSame (hA : At2H k m0 fsz (allocO m0 fsz c ++ J) A P g st) (hJ : J1 m0 J) (hw : AllocWin m0 fsz c)
    (hr0 : A.rs[0]? = some (17, fsz + 8)) (hr1 : A.rs[1]? = some (5, 24)) (hH : A.heap = [])
    (hlim : (A.dirty ++ limOf S).all (fun q => decide (q.1 < 2 ∧ q.2.2 ≤ sizeAt A.toCut q.1)) = true)
    {d : MachineData} (hf : SameOutside m0.dmem d.dmem (LeafFoot A k g st.data (allocO m0 fsz c ++ J) S)) :
    SameOutside m0.dmem d.dmem fun a => InRange (outOf m0) 24 a ∨
      InRange (winBase m0 fsz c) (stack + c + fsz + 8) a ∨ InRange base size a ∨ m0.dmem.get? a = none := by
  refine hf.mono fun a h => ?_
  have hsp := hw.sp
  have hnw := hw.nw
  unfold NoWrap at hnw
  rcases h with h | ⟨o, ho, h⟩ | ⟨o, ho, _⟩
  · rcases inLim_mc hA hw hr0 hr1 hlim h with h | h
    · exact .inr (.inl h)
    · exact .inl h
  · rcases List.mem_append.mp ho with ho | ho
    · simp only [allocO, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      · dsimp only at h
        refine .inr (.inl ((inRange_iff (by omega)).mpr ?_))
        have := (inRange_iff (by omega)).mp h
        omega
      · exact .inr (.inr (.inl h))
    · have h1 := hJ.2 o ho
      have h0 := hJ.1 o ho 0 (by rw [h1]; omega)
      rw [BitVec.add_zero] at h0
      rw [h1] at h
      have : a = o.1 := by unfold InRange at h; bv_omega
      subst this
      exact .inr (.inr (.inr h0))
  · simp [Cut2H.H, heapOf, hH] at ho

end

end

end X86.Auto
