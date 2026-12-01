module

public import X86.Auto.ViewInv
public import X86.Auto.ETabRules

/-!
# Views at a step: leaves, calls, arguments

`At2H.leafV`: a leaf's writes (`limOf S` decided) as a change of the views. `At2H.callV`: `At2H.callOAt` with the
callee's effect as an `Eff` over its window and the cells it writes (each in the call's dirty ranges), its
precondition asked at the leaf's state only. `At2H.argV`/`argA`: a leaf's register as a named value (plus a literal),
decided modulo affine forms.
-/

namespace X86.Auto.V

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot

@[expose] public section

section
variable [XHostV] {k fsz : Nat} {m0 : MachineData} {O : List (BitVec 64 × Nat)} {A B : Cut2H}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} {S : SState}
  {d : MachineData}

/-- **A register at a leaf**: a named value. -/
theorem At2H.argV (hm : Match (A.envAt k g st.data) S d) (r : Reg64) (j : Nat)
    (h : (S.reg r).any (fun u => linEq u (.var j)) = true) : reg d r = g j := by
  cases hs : S.reg r with
  | none => rw [hs] at h; cases h
  | some u =>
    rw [hs] at h
    exact (hm.regs r u hs).trans (linEq_eval (env := A.envAt k g st.data) h)

/-- **A register at a leaf**: a named value plus a literal. -/
theorem At2H.argA (hm : Match (A.envAt k g st.data) S d) (r : Reg64) (j c : Nat)
    (h : (S.reg r).any (fun u => linEq u (.bin .add .W64 (.var j) (.lit c))) = true) :
    reg d r = g j + BitVec.ofNat 64 c := by
  cases hs : S.reg r with
  | none => rw [hs] at h; cases h
  | some u =>
    rw [hs] at h
    exact (hm.regs r u hs).trans ((linEq_eval (env := A.envAt k g st.data) h).trans (by
      rw [ev_bin, ev_var, ev_lit, vars_envAt, ap_add]))

/-- **A register at a leaf**: a pointer into region `r` (base ghost `j`). -/
theorem At2H.argP (hm : Match (A.envAt k g st.data) S d) {r j sz : Nat} (hr : A.rs[r]? = some (j, sz))
    (q : Reg64) (o : Nat) (h : S.reg q = some (.ptr r (o : Nat))) : reg d q = g j + BitVec.ofNat 64 o := by
  have hb : (A.envAt k g st.data).regions[r]? = some (g j, sz) := by
    show (A.regions g)[r]? = _
    rw [Cut.regions_get, hr]
    rfl
  exact (hm.regs q _ h).trans (eval_ptr hb o)

/-- A byte of a region's bytes `[lo, hi)` is in a dirty range that lists them. -/
theorem At2H.inLimR (hA : At2H k m0 fsz O A P g st) {r j sz : Nat} (hr : A.rs[r]? = some (j, sz))
    {clim : List (Nat × Nat × Nat)} {lo hi : Nat} (hq : (r, lo, hi) ∈ clim) (hhi : hi ≤ sz) {a : BitVec 64}
    (ha : In (g j + BitVec.ofNat 64 lo, hi - lo) a) : InLim (A.envAt k g st.data) clim a := by
  have hb : (A.envAt k g st.data).regions[r]? = some (g j, sz) := by
    show (A.regions g)[r]? = _
    rw [Cut.regions_get, hr]
    rfl
  have hn := hA.wf.noWrap r (g j) sz hb
  unfold NoWrap at hn
  have hlo : lo < hi := by
    rcases Nat.lt_or_ge lo hi with h | h
    · exact h
    · unfold In InRange at ha; dsimp only at ha; omega
  rw [In, inRange_iff (by dsimp only; rw [toNat_add_ofNat _ _ (by omega)]; omega)] at ha
  dsimp only at ha
  rw [toNat_add_ofNat _ _ (by omega)] at ha
  exact ⟨(r, lo, hi), hq, _, _, hb, by dsimp only; omega, by dsimp only; omega⟩

variable [AllocModel] {d0 : DataMem} {own ro Bs : List Rng}

/-- **A leaf's writes** (all in the frame, `limOf S = L` decided) as a change of the views inside owned cells `I`. -/
theorem At2H.leafV (hA : At2H k m0 fsz O A P g st) (hr : A.rs[0]? = some (17, fsz + 8))
    (hm : Match (A.envAt k g st.data) S d) {L : List (Nat × Nat × Nat)} (h0 : limOf S = L)
    (hl : L.all (fun q => q.1 == 0 && decide (q.2.2 ≤ fsz + 8)) = true) (hV : Views d0 st.data.dmem own ro Bs)
    {I : List Nat} (hF : All2 (WIn (own ++ Bs)) I (L.map fun q => (fb m0 fsz + BitVec.ofNat 64 q.2.1, q.2.2 - q.2.1))) :
    Views d0 d.dmem own ro Bs ∧ ∀ i c, (own ++ Bs)[i]? = some c → i ∉ I → SameOn st.data.dmem d.dmem c :=
  let h := At2H.leafEff0 hA hr hm h0 hl
  hV.leaf h.1 h.2 hF

variable {c : Nat} {J : List (BitVec 64 × Nat)}

/-- **A call by its views**: `At2H.callOAt` with the callee's precondition at the leaf's state, its effect an `Eff`
over its window (`K` bytes below the call's RSP) and cells `G` in the call's dirty ranges, `Saved`. -/
theorem At2H.callV (hA : At2H k m0 fsz (allocO m0 fsz c ++ J) A P g st) (hJ : J1 m0 J) (hw : AllocWin m0 fsz c)
    {l : Label} {Pc : MachineData → Prop} {Qc : MachineData → MachineData → Prop} {σ0 : List (Nat × Sym)}
    (hspec : Spec (Labels.label l) Pc Qc) {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    {clim : List (Nat × Nat × Nat)} {i : Nat} {cs : List (SBool × Bool)}
    (hok : callOkO σ0 fsz res resM A B S clim = true) (hi : B.i = i) {K : Nat} (hK : K ≤ stack + c)
    {st1 : MachineState} (hl : Leaf.Holds (A.envAt k g st.data) k ⟨cs, S, .call l i⟩ st1)
    (hPc : st1.data.df = m0.df → Pc st1.data) {G : List Rng}
    (hE : ∀ d2, Qc st1.data d2 →
      Eff st1.data.dmem d2.dmem ((rspOf st1.data - BitVec.ofNat 64 K, K) :: G) ∧ Saved st1.data d2)
    (hG : ∀ c ∈ G, ∀ a, In c a → InLim (A.envAt k g st.data) clim a)
    (hB : ∀ st2 : MachineState, Qc st1.data st2.data →
      P' (gCH σ0 res resM A B (relinE σ0 A.toCut B.toCut S) (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (stepX) (fun st2 => ∃ J' g', J1 m0 J' ∧ At2H k m0 fsz (allocO m0 fsz c ++ J') B P' g' st2) st1 :=
  (At2H.callOAt hA hJ hw hspec hok hi hK hl (fun _ _ hdf _ _ _ _ _ => hPc hdf) fun st2 _ hq => by
    obtain ⟨he, hsv⟩ := hE st2.data hq
    refine ⟨he.same.mono fun a h => ?_, hsv, hB st2 hq⟩
    rcases h with ⟨c, hc, h⟩ | h | h
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact .inr (.inl h)
      · exact .inl (hG c hc a h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))).mono fun _ ⟨J', hJ', _, hB'⟩ => ⟨J', _, hJ', hB'⟩

end

end

end X86.Auto.V
