module

public import X86.Auto.ViewGrpCall
public import X86.Sym.FsBase

/-!
# The J-free call with the call's FS base

`At2H.callOJF` is `At2H.callOJ` for a callee whose precondition needs the single-thread ambient state (`Amb`,
which depends on the FS base): the walk leaf's FS base is the cut's (`At2H.walkFs`), a hypothesis of the
precondition. `At2H.callGF` is `At2H.callG` over it (grind_sample's `grind_from` call). `At2H.withP`: an `At2H`
with another invariant the same ghosts satisfy.
-/

namespace X86.Auto

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m0 : MachineData} {fsz : Nat} {J : List (BitVec 64 × Nat)} {A B : Cut2H}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} {S : SState}
  {c : Nat}

/-- **`At2H.callOJ` with the leaf's FS base** (`hf`: the cut's) in the precondition. -/
theorem At2H.callOJF (hA : At2H k m0 fsz (allocO m0 fsz c ++ J) A P g st) (hJ : J1 m0 J) (hw : AllocWin m0 fsz c)
    {l : Label} {Pc : MachineData → Prop} {Qc : MachineData → MachineData → Prop} {σ0 : List (Nat × Sym)}
    (hspec : Spec (Labels.label l) Pc Qc) {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    {clim : List (Nat × Nat × Nat)} {i : Nat} {cs : List (SBool × Bool)}
    (hok : callOkO σ0 fsz res resM A B S clim = true) (hi : B.i = i) {K : Nat} (hK : K ≤ stack + c)
    (hPc : ∀ st1 : MachineState, Match (A.envAt k g st.data) S st1.data → Kept m0.dmem st1.data.dmem →
      SameOutside m0.dmem st1.data.dmem (LeafFoot A k g st.data (allocO m0 fsz c ++ J) S) →
      st1.data.df = m0.df → rspOf st1.data = rspOf m0 - BitVec.ofNat 64 fsz → K ≤ (rspOf st1.data).toNat →
      Mapped st1.data.dmem (rspOf st1.data - BitVec.ofNat 64 K) (K + 8) →
      NoWrap (rspOf st1.data - BitVec.ofNat 64 K) (K + 8) →
      Apart (rspOf st1.data - BitVec.ofNat 64 K) (K + 8) base size →
      st1.data.regs.fsBase = st.data.regs.fsBase → Pc st1.data)
    (hB : ∀ st1 st2 : MachineState, Match (A.envAt k g st.data) S st1.data →
      SameOutside m0.dmem st1.data.dmem (LeafFoot A k g st.data (allocO m0 fsz c ++ J) S) →
      Qc st1.data st2.data →
      SameOutside st1.data.dmem st2.data.dmem (fun a => InLim (A.envAt k g st.data) clim a ∨
        InRange (rspOf st1.data - BitVec.ofNat 64 K) K a ∨ InRange base size a ∨ st1.data.dmem.get? a = none ∨
        InOuter J a) ∧
      (∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r) ∧
      (∀ q, ¬InOuter J q → (st1.data.dmem.get? q).isSome → (st2.data.dmem.get? q).isSome) ∧
      st2.data.df = st1.data.df ∧
      P' (gCH σ0 res resM A B (relinE σ0 A.toCut B.toCut S) (A.envAt k g st.data) st2.data) st2.data) :
    ∀ st1, Leaf.Holds (A.envAt k g st.data) k ⟨cs, S, .call l i⟩ st1 → st1.data.regs.fsBase = st.data.regs.fsBase →
      Eventually (stepX) (fun st2 => ∃ J', J1 m0 J' ∧ At2H k m0 fsz (allocO m0 fsz c ++ J') B P'
        (gCH σ0 res resM A B (relinE σ0 A.toCut B.toCut S) (A.envAt k g st.data) st2.data) st2) st1 := by
  simp only [callOkO, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hcall, hfc⟩, hhl⟩, hal⟩ := hok
  intro st1 ⟨hm, _, hpc⟩ hf
  obtain ⟨hK0, hWm, hWn, hWg, hWo⟩ := At2H.winJ hA hw hm hfc hK
  have hk1 := hm.kept hA.wf
  have hfoot := At2H.leafFoot hA hm
  have hPc' := hPc st1 hm (hA.kept.trans hk1) hfoot (hm.df.trans hA.df) (hA.rsp_call hm hfc) hK0 hWm hWn hWg hf
  have hA' := At2H.addFree hA hk1
  rw [List.append_assoc] at hA'
  refine Eventually.mono (At2H.callJ hA' (Unm.append hJ.1 (unm_freeJ (hA.kept.trans hk1)))
    (relinE_match σ0 A.toCut B.toCut hm) hpc hspec hPc' hi hcall fun st2 hq => ?_)
    fun st2 h => ⟨_, hJ.append (J1.free (hA.kept.trans hk1)), h⟩
  obtain ⟨hf', hr, hkJ, hdf, hP⟩ := hB st1 st2 hm hfoot hq
  refine ⟨?_, aliases_var hal _ _ _, hP⟩
  rw [List.drop_eq_nil_of_le hhl]
  refine ⟨hf'.mono fun a h => ?_, hr, fun q hq => hkJ q fun h => hq (inOuter_append.mpr (.inl h)), hdf,
    fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h),
    List.Pairwise.nil⟩
  rcases h with h | h | h | h | ⟨o, ho, h⟩
  · exact .inl h
  · obtain ⟨o, ho, h⟩ := hWo a h
    exact .inr (.inl ⟨o, List.mem_append_left _ ho, h⟩)
  · exact .inr (.inl ⟨_, List.mem_append_left _ (reg_memO m0 fsz c), h⟩)
  · obtain ⟨o, ho, h'⟩ := in_freeJ h
    exact .inr (.inl ⟨o, List.mem_append_right _ (List.mem_append_right _ ho), h'⟩)
  · exact .inr (.inl ⟨o, List.mem_append_right _ (List.mem_append_left _ ho), h⟩)

omit [AllocModel] in
/-- **An `At2H` with another invariant** the same ghosts satisfy. -/
theorem At2H.withP {P₀ : (Nat → BitVec 64) → MachineData → Prop} (hA : At2H k m0 fsz J A P g st)
    (hP : P₀ g st.data) : At2H k m0 fsz J A P₀ g st :=
  ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, hA.df, hA.frame, hA.outer, hA.onw, hA.born, hA.hnw, hA.hmap, hA.hO,
    hA.hpair, hA.hin, hA.hout, hP⟩

end

end

end X86.Auto

namespace X86.Auto.V

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m0 mE : MachineData} {fsz c : Nat} {J : List (BitVec 64 × Nat)}
  {A B : Cut2H} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
  {S : SState} {own ro H C0 C : List Rng}

/-- **`At2H.callG` with the leaf's FS base** (`At2H.callOJF` underneath), for a callee whose precondition needs
`Amb`: the leaf's FS base (`At2H.walkFs`) is the cut's, a hypothesis of the precondition. -/
theorem At2H.callGF (hA : At2H k m0 fsz (allocO m0 fsz c ++ J) A P g st) (hm0 : m0 = eraseM mE (InC (H ++ C0)))
    (hJ : J1 m0 J) (hw : AllocWin m0 fsz c) {l : Label} {Pc : MachineData → Prop}
    {Qc : MachineData → MachineData → Prop} {σ0 : List (Nat × Sym)} (hspec : Spec (Labels.label l) Pc Qc)
    {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {clim : List (Nat × Nat × Nat)} {i : Nat}
    {cs : List (SBool × Bool)} (hok : callOkO σ0 fsz res resM A B S clim = true) (hi : B.i = i) {K : Nat}
    (hK : K ≤ stack + c) (hfoot : FootIn A k g st.data m0 fsz c S own) {Cf : DataMem → List Rng}
    (hG : ∀ st1 : MachineState, Match (A.envAt k g st.data) S st1.data →
      Sep st1.data.dmem (own ++ H ++ Cf st1.data.dmem) ro ∧ ∀ a, InC (Cf st1.data.dmem) a → InC C0 a ∨
        mE.dmem.get? a = none)
    (hPc : ∀ st1 : MachineState, Match (A.envAt k g st.data) S st1.data → Kept m0.dmem st1.data.dmem →
      SameOutside m0.dmem st1.data.dmem (LeafFoot A k g st.data (allocO m0 fsz c ++ J) S) →
      st1.data.df = m0.df → rspOf st1.data = rspOf m0 - BitVec.ofNat 64 fsz → K ≤ (rspOf st1.data).toNat →
      Mapped st1.data.dmem (rspOf st1.data - BitVec.ofNat 64 K) (K + 8) →
      NoWrap (rspOf st1.data - BitVec.ofNat 64 K) (K + 8) →
      Apart (rspOf st1.data - BitVec.ofNat 64 K) (K + 8) base size →
      st1.data.regs.fsBase = st.data.regs.fsBase → Pc st1.data)
    (hB : ∀ st1 st2 : MachineState, Match (A.envAt k g st.data) S st1.data → Qc st1.data st2.data →
      ∃ C2 F, Mov st1.data.dmem st2.data.dmem (Cf st1.data.dmem) C2 F ∧
        (∀ a, InC F a → InLim (A.envAt k g st.data) clim a ∨ InRange (rspOf st1.data - BitVec.ofNat 64 K) K a ∨
          InC H a) ∧
        (∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r) ∧ st2.data.df = st1.data.df ∧
        P' (gCH σ0 res resM A B (relinE σ0 A.toCut B.toCut S) (A.envAt k g st.data) st2.data) st2.data) :
    ∀ st1, Leaf.Holds (A.envAt k g st.data) k ⟨cs, S, .call l i⟩ st1 → st1.data.regs.fsBase = st.data.regs.fsBase →
      Eventually (stepX) (fun st2 => ∃ J', J1 m0 J' ∧ At2H k m0 fsz (allocO m0 fsz c ++ J') B P'
        (gCH σ0 res resM A B (relinE σ0 A.toCut B.toCut S) (A.envAt k g st.data) st2.data) st2) st1 :=
  X86.Auto.At2H.callOJF hA hJ hw hspec hok hi hK hPc fun st1 st2 hm _ hq => by
    obtain ⟨hS, hnew⟩ := hG st1 hm
    obtain ⟨C2, F, hM, hF, hr, hdf, hP⟩ := hB st1 st2 hm hq
    have hJa : ∀ a, InC (H ++ Cf st1.data.dmem) a → st1.data.dmem.get? a = none ∨ InOuter J a := fun a ha => by
      cases hs : st1.data.dmem.get? a with
      | none => exact .inl rfl
      | some _ => exact .inr (At2H.inJG hA hm0 hm hfoot hS hnew ha (by rw [hs]; rfl))
    refine ⟨fun a ha => hM.same a fun h => ha ?_, hr, fun q hq hs => hM.kept q (fun h => ?_) hs, hdf, hP⟩
    · rcases h with h | h | h | h
      · rcases hJa a (inC_append.mpr (.inr h)) with h | h
        · exact .inr (.inr (.inr (.inl h)))
        · exact .inr (.inr (.inr (.inr h)))
      · rcases hF a h with h | h | h
        · exact .inl h
        · exact .inr (.inl h)
        · rcases hJa a (inC_append.mpr (.inl h)) with h | h
          · exact .inr (.inr (.inr (.inl h)))
          · exact .inr (.inr (.inr (.inr h)))
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl h)))
    · rcases hJa q (inC_append.mpr (.inr h)) with h | h
      · rw [h] at hs
        cases hs
      · exact hq h

end

end

end X86.Auto.V
