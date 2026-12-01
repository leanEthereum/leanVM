module

public import X86.Auto.LinkCall
public import X86.Auto.ViewCall

/-!
# Allocating calls from an aligned frame

A frame with aligned vector moves at its offsets (`Skel.align = 4`, `fsz ≡ 8 mod 16`) holds the callees' return slot:
the call's RSP is `o` bytes above the frame's base (`o = 16`, the return slot at offset 8), so the callee's window
reaches `o` bytes into the frame. `At2H.callOJ` and `At2H.mallocH` ask the call at the frame's base (`frameCall`);
`At2H.callOJL` is `callOJ` at `frameCallAt fsz o`: the window below the frame in the allocator's (`K ≤ stack + c + o`),
its part in the frame among the call's dirty ranges (`(0, 0, o) ∈ clim`); `At2H.mallocHL` is `mallocH` so.
-/

namespace X86.Auto

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V

@[expose] public section

/-- The frame's base is region 0's and the call's RSP `o` bytes above it. -/
def frameCallAt (A : Cut) (S : SState) (fsz o : Nat) : Bool :=
  A.rs[0]? == some (17, fsz + 8) && S.reg .rsp == some (.ptr 0 (o : Nat))

/-- `callOkO` at an aligned frame: the call's RSP `o` bytes above the frame's base, the frame's first `o` bytes among
the call's dirty ranges. -/
def callOkOL (σ0 : List (Nat × Sym)) (fsz o : Nat) (res : List (Reg64 × Nat)) (resM : List (Nat × Nat × Nat))
    (A B : Cut2H) (S : SState) (clim : List (Nat × Nat × Nat)) : Bool :=
  callOk2H σ0 res resM A B (relinE σ0 A.toCut B.toCut S) (limOf S) clim && frameCallAt A.toCut S fsz o &&
    decide (B.heap.length ≤ A.heap.length) && aliasVarOk B && clim.contains (0, 0, o) && decide (o ≤ fsz + 8)

section
variable [XHostV] [AllocModel] {k : Nat} {m0 : MachineData} {fsz c : Nat} {J : List (BitVec 64 × Nat)}
  {A B : Cut2H} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
  {S : SState} {O : List (BitVec 64 × Nat)}

omit [XHostV] in
/-- **The callees' window over an erased entry**: the window's bytes not erased. -/
theorem AllocWin.erase {X : BitVec 64 → Prop} (hw : AllocWin m0 fsz c)
    (hX : ∀ a, InRange (winBase m0 fsz c) (stack + c) a → ¬X a) : AllocWin (eraseM m0 X) fsz c :=
  ⟨hw.sp, fun i hi => by
    have hn := hw.nw
    have hn' : NoWrap (winBase m0 fsz c) (stack + c) := by unfold NoWrap at hn ⊢; omega
    rw [show winBase (eraseM m0 X) fsz c = winBase m0 fsz c from rfl,
      eraseM_out (hX _ (X86.Pilot.DispatchKit.inRange_self hn' hi))]
    exact hw.map i hi, hw.nw, hw.g, hw.df⟩

omit [AllocModel] in
/-- The call's RSP, `o` bytes above the frame's base. -/
theorem At2H.rsp_callAt (hA : At2H k m0 fsz O A P g st) (hm : Match (A.envAt k g st.data) S st1.data) {o : Nat}
    (h : frameCallAt A.toCut S fsz o = true) :
    rspOf st1.data = rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 o := by
  simp only [frameCallAt, Bool.and_eq_true, beq_iff_eq] at h
  rw [← hA.fixed.base_eq]
  exact At2H.argP hm h.1 .rsp o h.2

/-- **A callee's stack from an aligned frame**: `K` bytes below the call's RSP and its return address mapped, not
wrapping, apart from the registry; each byte of the `K` in the allocator's window or the frame's first `o`. -/
theorem At2H.winJL (hA : At2H k m0 fsz (allocO m0 fsz c ++ J) A P g st) (hw : AllocWin m0 fsz c)
    (hm : Match (A.envAt k g st.data) S st1.data) {o : Nat} (h : frameCallAt A.toCut S fsz o = true)
    (ho : o ≤ fsz) {K : Nat} (hK : K ≤ stack + c + o) :
    K ≤ (rspOf st1.data).toNat ∧ Mapped st1.data.dmem (rspOf st1.data - BitVec.ofNat 64 K) (K + 8) ∧
      NoWrap (rspOf st1.data - BitVec.ofNat 64 K) (K + 8) ∧
      Apart (rspOf st1.data - BitVec.ofNat 64 K) (K + 8) base size ∧
      (∀ a, InRange (rspOf st1.data - BitVec.ofNat 64 K) K a →
        InOuter (allocO m0 fsz c) a ∨ InRange (rspOf m0 - BitVec.ofNat 64 fsz) o a) := by
  have hr := At2H.rsp_callAt hA hm h
  obtain ⟨hW, hF⟩ := hw.nat
  have hsp := hw.sp
  have hnw := hw.nw
  have hg := hw.g
  unfold NoWrap at hnw
  unfold Apart at hg
  have hr' : (rspOf st1.data).toNat = (rspOf m0).toNat - fsz + o := by
    rw [hr, toNat_add_ofNat _ _ (by omega), hF]
  have hx : (rspOf st1.data - BitVec.ofNat 64 K).toNat = (rspOf m0).toNat - fsz + o - K := by
    rw [toNat_below (by omega), hr']
  have hk1 := hm.kept hA.wf
  simp only [frameCallAt, Bool.and_eq_true, beq_iff_eq] at h
  have hb : (A.regions g)[0]? = some (g 17, fsz + 8) := by rw [Cut.regions_get, h.1]; rfl
  have h17 : (g 17).toNat = (rspOf m0).toNat - fsz := by rw [hA.fixed.base_eq, hF]
  refine ⟨by omega, fun i hi => ?_, by unfold NoWrap; omega, by unfold Apart; omega, fun a ha => ?_⟩
  · by_cases hiK : i + o < K
    · rw [addr_eq (b := winBase m0 fsz c) (j := stack + c + o - K + i) (by omega) (by omega)]
      exact (hw.map.of_kept (hA.kept.trans hk1)) _ (by omega)
    · rw [addr_eq (b := g 17) (j := i + o - K) (by omega) (by omega)]
      exact hk1 _ (hA.wf.mapped 0 _ _ hb (i + o - K) (by omega))
  · have hnw' : (rspOf st1.data - BitVec.ofNat 64 K).toNat + K ≤ 2 ^ 64 := by omega
    rw [inRange_iff hnw'] at ha
    by_cases hlo : a.toNat < (rspOf m0).toNat - fsz
    · refine .inl ⟨(winBase m0 fsz c, stack + c), List.mem_cons_self, ?_⟩
      show InRange (winBase m0 fsz c) (stack + c) a
      rw [inRange_iff (by omega)]
      omega
    · refine .inr ?_
      rw [inRange_iff (by rw [hF]; omega), hF]
      omega

/-- **`At2H.callOJ` from an aligned frame** (`callOkOL`): the callee's window `K ≤ stack + c + o` bytes below the
call's RSP, `o` bytes above the frame's base. -/
theorem At2H.callOJL (hA : At2H k m0 fsz (allocO m0 fsz c ++ J) A P g st) (hJ : J1 m0 J) (hw : AllocWin m0 fsz c)
    {l : Label} {Pc : MachineData → Prop} {Qc : MachineData → MachineData → Prop} {σ0 : List (Nat × Sym)}
    (hspec : Spec (Labels.label l) Pc Qc) {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    {clim : List (Nat × Nat × Nat)} {i : Nat} {cs : List (SBool × Bool)} {o : Nat}
    (hok : callOkOL σ0 fsz o res resM A B S clim = true) (hi : B.i = i) (ho : o ≤ fsz) {K : Nat}
    (hK : K ≤ stack + c + o)
    (hPc : ∀ st1 : MachineState, Match (A.envAt k g st.data) S st1.data → Kept m0.dmem st1.data.dmem →
      SameOutside m0.dmem st1.data.dmem (LeafFoot A k g st.data (allocO m0 fsz c ++ J) S) →
      st1.data.df = m0.df → rspOf st1.data = rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 o →
      K ≤ (rspOf st1.data).toNat → Mapped st1.data.dmem (rspOf st1.data - BitVec.ofNat 64 K) (K + 8) →
      NoWrap (rspOf st1.data - BitVec.ofNat 64 K) (K + 8) →
      Apart (rspOf st1.data - BitVec.ofNat 64 K) (K + 8) base size → Pc st1.data)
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
    ∀ st1, Leaf.Holds (A.envAt k g st.data) k ⟨cs, S, .call l i⟩ st1 →
      Eventually (stepX) (fun st2 => ∃ J', J1 m0 J' ∧ At2H k m0 fsz (allocO m0 fsz c ++ J') B P'
        (gCH σ0 res resM A B (relinE σ0 A.toCut B.toCut S) (A.envAt k g st.data) st2.data) st2) st1 := by
  simp only [callOkOL, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hok
  obtain ⟨⟨⟨⟨⟨hcall, hfc⟩, hhl⟩, hal⟩, hcl⟩, ho8⟩ := hok
  intro st1 ⟨hm, _, hpc⟩
  obtain ⟨hK0, hWm, hWn, hWg, hWo⟩ := At2H.winJL hA hw hm hfc ho hK
  have hr0 : A.rs[0]? = some (17, fsz + 8) := by
    simp only [frameCallAt, Bool.and_eq_true, beq_iff_eq] at hfc
    exact hfc.1
  have hk1 := hm.kept hA.wf
  have hfoot := At2H.leafFoot hA hm
  have hPc' := hPc st1 hm (hA.kept.trans hk1) hfoot (hm.df.trans hA.df) (At2H.rsp_callAt hA hm hfc) hK0 hWm hWn hWg
  have hA' := At2H.addFree hA hk1
  rw [List.append_assoc] at hA'
  refine Eventually.mono (At2H.callJ hA' (Unm.append hJ.1 (unm_freeJ (hA.kept.trans hk1)))
    (relinE_match σ0 A.toCut B.toCut hm) hpc hspec hPc' hi hcall fun st2 hq => ?_)
    fun st2 h => ⟨_, hJ.append (J1.free (hA.kept.trans hk1)), h⟩
  obtain ⟨hf, hr, hkJ, hdf, hP⟩ := hB st1 st2 hm hfoot hq
  refine ⟨?_, aliases_var hal _ _ _, hP⟩
  rw [List.drop_eq_nil_of_le hhl]
  refine ⟨hf.mono fun a h => ?_, hr, fun q hq => hkJ q fun h => hq (inOuter_append.mpr (.inl h)), hdf,
    fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h),
    List.Pairwise.nil⟩
  rcases h with h | h | h | h | ⟨o', ho', h⟩
  · exact .inl h
  · rcases hWo a h with ⟨o', ho', h⟩ | h
    · exact .inr (.inl ⟨o', List.mem_append_left _ ho', h⟩)
    · refine .inl (At2H.inLimR hA hr0 hcl (by omega) ?_)
      rw [← hA.fixed.base_eq] at h
      show InRange (g 17 + BitVec.ofNat 64 0) (o - 0) a
      rw [BitVec.add_zero, Nat.sub_zero]
      exact h
  · exact .inr (.inl ⟨_, List.mem_append_left _ (reg_memO m0 fsz c), h⟩)
  · obtain ⟨o', ho', h'⟩ := in_freeJ h
    exact .inr (.inl ⟨o', List.mem_append_right _ (List.mem_append_right _ ho'), h'⟩)
  · exact .inr (.inl ⟨o', List.mem_append_right _ (List.mem_append_left _ ho'), h⟩)

/-- **`At2H.mallocH` from an aligned frame**: `malloc`'s window `o` bytes into the frame, among the call's dirty
ranges `clim` (`(0, 0, o) ∈ clim`). -/
theorem At2H.mallocHL (hA : At2H k m0 fsz (allocO m0 fsz c ++ J) A P g st) (hw : AllocWin m0 fsz c) (hc : 0 < c)
    (hJ : ∀ o ∈ J, o.2 = 1 ∧ (st.data.dmem.get? o.1).isSome)
    (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "malloc" i))
    (hmal : Spec (Labels.label "malloc") MallocPre (Success MallocPost)) (hi : B.i = i) {σ0 : List (Nat × Sym)}
    {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {lim clim : List (Nat × Nat × Nat)} {o : Nat}
    (hok : callOk2H σ0 res resM A B S lim clim = true) (hfc : frameCallAt A.toCut S fsz o = true)
    (hcl : (0, 0, o) ∈ clim) (ho : o ≤ fsz)
    (hB : ∀ st2 : MachineState, Success MallocPost st1.data st2.data →
      heapOf (B.heap.drop A.heap.length) (B.envAt k (gCH σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data) =
        [(reg st2.data .rax, (reg st1.data .rdi).toNat)] ∧
      (∀ q ∈ B.aliases, q.1.eval (B.envAt k (gCH σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gCH σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
          BitVec.ofInt 64 q.2.2) ∧
      P' (gCH σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (stepX)
      (fun st2 => At2H k m0 fsz (allocO m0 fsz c ++ J) B P'
        (gCH σ0 res resM A B S (A.envAt k g st.data) st2.data) st2) st1 := by
  obtain ⟨hK0, hWm, hWn, hWg, hWo⟩ := At2H.winJL hA hw hm hfc ho (K := stack) (by omega)
  have hr0 : A.rs[0]? = some (17, fsz + 8) := by
    simp only [frameCallAt, Bool.and_eq_true, beq_iff_eq] at hfc
    exact hfc.1
  have hdf : st1.data.df = false := (hm.df.trans hA.df).trans hw.df
  have hk1 := hm.kept hA.wf
  refine At2H.call hA hm hpc hmal ⟨hK0, hWm, hWn, hWg, hdf⟩ hi hok fun st2 hq => ?_
  obtain ⟨hX, hal, hP⟩ := hB st2 hq
  obtain ⟨⟨-, hok2, hsv⟩, h0⟩ := hq
  obtain ⟨hF, -, -, hfr⟩ := hok2 h0
  obtain ⟨hnw, hnone, hmap, hreg⟩ := hF
  refine ⟨?_, hal, hP⟩
  rw [hX]
  refine CallEffH.one (hfr.mono fun a ha => ?_) hsv hnone hmap hnw fun hn o' ho' => ?_
  · rcases ha with ha | ha | ha
    · exact .inr (.inr ha)
    · exact .inr (.inl ⟨_, List.mem_append_left _ (reg_memO m0 fsz c), ha⟩)
    · rcases hWo a ha with ⟨o', ho', h⟩ | h
      · exact .inr (.inl ⟨o', List.mem_append_left _ ho', h⟩)
      · refine .inl (At2H.inLimR hA hr0 hcl (by omega) ?_)
        rw [← hA.fixed.base_eq] at h
        show InRange (g 17 + BitVec.ofNat 64 0) (o - 0) a
        rw [BitVec.add_zero, Nat.sub_zero]
        exact h
  · rcases List.mem_append.mp ho' with ho' | ho'
    · simp only [allocO, List.mem_cons, List.not_mem_nil, or_false] at ho'
      rcases ho' with rfl | rfl
      · have hs := sep_fresh (hw.map.of_kept (hA.kept.trans hk1)) hnone
        show Apart _ _ (winBase m0 fsz c) (stack + c)
        unfold SepH at hs
        rcases hs with hs | hs | hs
        · omega
        · omega
        · unfold Apart at hs ⊢
          omega
      · exact hreg
    · obtain ⟨h1, h2⟩ := hJ o' ho'
      have hs := sep_fresh (y := o'.1) (m := 1) (fun i hi => by
        rw [show i = 0 by omega, BitVec.add_zero]
        exact hk1 _ h2) hnone
      rw [h1]
      unfold SepH at hs
      rcases hs with hs | hs | hs
      · omega
      · omega
      · unfold Apart at hs ⊢
        omega

end

end

end X86.Auto
