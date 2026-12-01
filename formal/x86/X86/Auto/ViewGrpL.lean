module

public import X86.Auto.ViewGrpCallF
public import X86.Auto.ViewGrpB
public import X86.Auto.SiteAlloc
public import X86.Auto.AlignJ
public import X86.Auto.ViewGrpCall

/-!
# Groups through leaves, allocations and pushes; the J-free call from an aligned frame

- `Grp.Loc`: a group whose cells and decoding depend only on the bytes of its fixed and moving cells and their
  registry entries (`Grp.hints_loc`). Over such groups a leaf writing owned cells keeps the views (`GV.leaf`, its
  move `GV.leafM`) and `malloc`'s block joins the owned cells (`GV.fresh`, from `Fx`).
- **Push-join** (`Sep.siteE`): owned cells `E` (a block the function allocated and wrote) move into the groups at a
  call (`Hints::push` of an entry whose block is `E`): the callee's move is over `C ++ E`; the function's move since the
  entry extends by `Mov.join` (each byte of `E` was a group's at the entry or not data memory, `Mov.freshOld`).
- `At2H.callGLE`: `At2H.callG` from an aligned frame (`callOkOL`, the callee's RSP `o` above the frame's base) whose
  callee moves owned cells `E` into the groups.
-/

namespace X86.Auto.V

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot
open X86.Pilot.ADCallees (Strm hPush)

@[expose] public section

/-- **A local group**: across a change keeping its fixed and moving cells' bytes and those cells' registry entries,
its cells stay and its decoding holds. -/
def Grp.Loc [AllocModel] (G : Grp) : Prop :=
  ∀ d d' : DataMem, (G.cells d).Pairwise Ap → G.dec d → (∀ c ∈ G.hdr ++ G.cells d, SameOn d d' c) →
    (∀ q, live d q ≠ none → live d' q = live d q) → G.dec d' ∧ G.cells d' = G.cells d

section
variable [AllocModel] {d d' d0 : DataMem} {own ro F : List Rng} {Gs : List Grp} {I : List Nat}

theorem Grp.hints_loc (v : BitVec 64) (hs : List Strm) : (Grp.hints v hs).Loc := fun _ _ hpw hat hs' hl =>
  hintsAt_keep hat hpw (hs' _ (by simp [Grp.hints])) fun c hc =>
    ⟨hs' c (List.mem_append_right _ hc), hl c.1 (by
      rw [(STHLv.blks_live hat c (mem_hintsCells.mp hc).1 (mem_hintsCells.mp hc).2).2.2.2]
      exact Option.some_ne_none _)⟩

omit [AllocModel] in
theorem Grp.cells_sub {G : Grp} (hG : G ∈ Gs) (d : DataMem) : ∀ c ∈ G.cells d, c ∈ Grp.at Gs d :=
  fun _ hc => List.mem_flatMap.mpr ⟨G, hG, hc⟩

omit [AllocModel] in
theorem Grp.hdr_sub {G : Grp} (hG : G ∈ Gs) : ∀ c ∈ G.hdr, c ∈ Grp.hdrs Gs :=
  fun _ hc => List.mem_flatMap.mpr ⟨G, hG, hc⟩

omit [AllocModel] in
theorem Grp.at_sub {G : Grp} (hG : G ∈ Gs) (d : DataMem) : (G.cells d).Sublist (Grp.at Gs d) := by
  induction Gs with
  | nil => cases hG
  | cons G' Gs ih =>
    rw [Grp.at_cons]
    rcases List.mem_cons.mp hG with rfl | h
    · exact List.sublist_append_left _ _
    · exact (ih h).trans (List.sublist_append_right _ _)

omit [AllocModel] in
theorem Grp.at_congr (h : ∀ G ∈ Gs, G.cells d' = G.cells d) : Grp.at Gs d' = Grp.at Gs d := by
  induction Gs with
  | nil => rfl
  | cons G Gs ih =>
    rw [Grp.at_cons, Grp.at_cons, h G (List.mem_cons_self ..), ih fun G' hG' => h G' (List.mem_cons_of_mem _ hG')]

omit [AllocModel] in
/-- Every cell after the owned ones unchanged, when the changed cells are matched into the owned ones. -/
theorem sameOn_tail {L T : List Rng} (hk : ∀ i c, (L ++ T)[i]? = some c → i ∉ I → SameOn d d' c)
    (hlt : ∀ i ∈ I, i < L.length) : ∀ c ∈ T, SameOn d d' c := fun c hc => by
  obtain ⟨j, hj, e⟩ := List.getElem_of_mem hc
  refine hk (L.length + j) c ?_ fun hI => ?_
  · rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_eq_getElem hj, e]
  · have := hlt _ hI
    omega

/-- **A change inside owned cells** over local groups, their cells' registry entries kept: the views, the groups'
cells the same, every other owned cell and every read-only cell unchanged. -/
theorem GV.leaf (hV : GV d own ro Gs) (hloc : ∀ G ∈ Gs, G.Loc) (he : Eff d d' F) (hF : All2 (WIn own) I F)
    (hlv : ∀ q, live d q ≠ none → live d' q = live d q) :
    GV d' own ro Gs ∧ Grp.at Gs d' = Grp.at Gs d ∧ (∀ i c, own[i]? = some c → i ∉ I → SameOn d d' c) ∧
      ∀ c ∈ ro, SameOn d d' c := by
  obtain ⟨hS, hk, hr⟩ := hV.sep.frame he (All2.wInApp (All2.wInApp hF))
  have hlt := All2.idx_lt hF
  rw [List.append_assoc] at hk
  have htail := sameOn_tail hk hlt
  have hpw := (List.pairwise_append.mp hV.sep.pw).2.1
  have key : ∀ G ∈ Gs, G.dec d' ∧ G.cells d' = G.cells d := fun G hG =>
    hloc G hG d d' (hpw.sublist (Grp.at_sub hG d)) (hV.dec G hG) (fun c hc => htail c (by
      rcases List.mem_append.mp hc with h | h
      · exact List.mem_append_left _ (Grp.hdr_sub hG c h)
      · exact List.mem_append_right _ (Grp.cells_sub hG d c h))) hlv
  have hat := Grp.at_congr fun G hG => (key G hG).2
  refine ⟨⟨by rw [hat]; exact hS, fun G hG => (key G hG).1⟩, hat, fun i c hc hi => hk i c ?_ hi, hr⟩
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hc).1]
  exact hc

/-- **A leaf's writes inside owned cells** over local groups: the views and the leaf as a move of the groups. -/
theorem GV.leafM (hV : GV d own ro Gs) (hloc : ∀ G ∈ Gs, G.Loc) (hF : All2 (WIn own) I F)
    (hso : SameOutside d d' fun a => ∃ c ∈ F, In c a) (hk : Kept d d') :
    GV d' own ro Gs ∧ Mov d d' (Grp.at Gs d) (Grp.at Gs d') F ∧ (∀ i c, own[i]? = some c → i ∉ I → SameOn d d' c) ∧
      ∀ c ∈ ro, SameOn d d' c := by
  have hfoot := hV.sep.foot (All2.wInApp (All2.wInApp hF))
  have hl := MallocKit.live_eq hso fun i hi ⟨c, hc, h⟩ =>
    not_in_apart (hfoot c hc).1 base_nw (hfoot c hc).2 h (DispatchKit.inRange_self base_nw hi)
  obtain ⟨hV', hat, ho, hr⟩ := hV.leaf hloc ⟨hso.mono fun _ h => .inl h, hk⟩ hF fun q _ => hl q
  exact ⟨hV', by rw [hat]; exact Mov.ofEff ⟨hso.mono fun _ h => .inl h, hk⟩ hl _, ho, hr⟩

/-- **An allocation over local groups**: the block joins the owned cells last. -/
theorem GV.fresh {p : BitVec 64} {n : Nat} (hV : GV d own ro Gs) (hloc : ∀ G ∈ Gs, G.Loc) (hx : Fx d d' p n F)
    (hF : All2 (WIn own) I F) :
    GV d' (own ++ [(p, n)]) ro Gs ∧ Grp.at Gs d' = Grp.at Gs d ∧
      (∀ i c, own[i]? = some c → i ∉ I → SameOn d d' c) ∧ ∀ c ∈ ro, SameOn d d' c := by
  obtain ⟨hV', hat, ho, hr⟩ := hV.leaf hloc hx.eff hF fun q hq => hx.adds.keep q fun e => hq (by
    rw [e]; exact hx.adds.was)
  have hS : Sep d' (own ++ Grp.hdrs Gs ++ Grp.at Gs d') ro := hV'.sep
  have hS0 : Sep d (own ++ (Grp.hdrs Gs ++ Grp.at Gs d)) ro := by rw [← List.append_assoc]; exact hV.sep
  have hS1 : Sep d' (own ++ (Grp.hdrs Gs ++ Grp.at Gs d)) ro := by rw [← List.append_assoc, ← hat]; exact hS
  have h2 := Sep.fresh hS0 hS1 hx.fresh
  refine ⟨⟨?_, hV'.dec⟩, hat, ho, hr⟩
  rw [hat]
  refine Sep.perm ?_ h2
  simp only [List.append_assoc]
  refine List.Perm.append_left own ?_
  have := List.perm_append_comm (l₁ := Grp.hdrs Gs ++ Grp.at Gs d) (l₂ := [(p, n)])
  simpa only [List.append_assoc] using this

/-! ## The hints' group -/

theorem Grp.hints_locs (v : BitVec 64) (hs : List Strm) : ∀ G ∈ [Grp.hints v hs], G.Loc := fun G hG => by
  rw [List.mem_singleton.mp hG]
  exact Grp.hints_loc v hs

/-- `GV.leafM` over the hints' group. -/
theorem GV.leafMH {v : BitVec 64} {hs : List Strm} (hV : GV d own ro [Grp.hints v hs]) (hF : All2 (WIn own) I F)
    (hso : SameOutside d d' fun a => ∃ c ∈ F, In c a) (hk : Kept d d') :
    GV d' own ro [Grp.hints v hs] ∧ Mov d d' (hintsCells d v hs) (hintsCells d' v hs) F ∧
      (∀ i c, own[i]? = some c → i ∉ I → SameOn d d' c) ∧ ∀ c ∈ ro, SameOn d d' c := by
  have h := hV.leafM (Grp.hints_locs v hs) hF hso hk
  rw [Grp.at_one, Grp.at_one] at h
  exact h

/-- `GV.fresh` over the hints' group. -/
theorem GV.freshMH {v : BitVec 64} {hs : List Strm} {p : BitVec 64} {n : Nat} (hV : GV d own ro [Grp.hints v hs])
    (hx : Fx d d' p n F) (hF : All2 (WIn own) I F) :
    GV d' (own ++ [(p, n)]) ro [Grp.hints v hs] ∧ hintsCells d' v hs = hintsCells d v hs ∧
      (∀ i c, own[i]? = some c → i ∉ I → SameOn d d' c) ∧ ∀ c ∈ ro, SameOn d d' c := by
  have h := hV.fresh (Grp.hints_locs v hs) hx hF
  rw [Grp.at_one, Grp.at_one] at h
  exact h

/-- A byte not data memory now was not data memory at the start or was a group's. -/
theorem Mov.freshOld {d0 d : DataMem} {C0 C F : List Rng} (h : Mov d0 d C0 C F) {a : BitVec 64}
    (ha : d.get? a = none) : InC C0 a ∨ d0.get? a = none := by
  by_cases hc : InC C0 a
  · exact .inl hc
  · right
    cases h0 : d0.get? a with
    | none => rfl
    | some _ =>
      have := h.kept a hc (by rw [h0]; rfl)
      rw [ha] at this
      cases this

/-- **A push as a move** of the hints' cells and the entry's block (`B`) joining them. -/
theorem HintsMov.movB {d d' : DataMem} {v : BitVec 64} {hs hs' : List Strm} {B : Rng} {F : List Rng}
    (h : HintsMov d d' v hs B F hs') :
    Mov d d' (hintsCells d v hs ++ [B]) (hintsCells d' v hs') ((v, 24) :: F) := by
  refine ⟨fun a ha => h.same a fun h' => ha ?_, fun a ha => ?_,
    fun a hc hs => h.kept a (fun h' => hc (inC_append.mpr (.inl (inHints_iff.mp h')))) hs,
    fun a hs hc => h.live a hs fun h' => hc (inC_append.mpr (.inl (inHints_iff.mp h')))⟩
  · rcases h' with h' | h' | h' | ⟨c, hc, h'⟩ | h' | h'
    · exact .inr (.inl ⟨_, List.mem_cons_self .., h'⟩)
    · exact .inl (inC_append.mpr (.inl (inHints_iff.mp h')))
    · exact .inl (inC_append.mpr (.inr ⟨B, List.mem_singleton_self _, h'⟩))
    · exact .inr (.inl ⟨c, List.mem_cons_of_mem _ hc, h'⟩)
    · exact .inr (.inr (.inl h'))
    · exact .inr (.inr (.inr h'))
  · obtain ⟨r, hr, hin⟩ := ha
    obtain ⟨i, hi, rfl⟩ := in_off_eq hin
    rcases h.new r hr i hi with h' | h' | h'
    · exact .inl (inC_append.mpr (.inl (inHints_iff.mp h')))
    · exact .inl (inC_append.mpr (.inr ⟨B, List.mem_singleton_self _, h'⟩))
    · exact .inr h'

/-- Written cells that are group cells or not data memory at the start need not be listed. -/
theorem Mov.mono' {d d' : DataMem} {C C' F G : List Rng} (h : Mov d d' C C' F)
    (hF : ∀ a, InC F a → InC G a ∨ InC C a ∨ d.get? a = none) : Mov d d' C C' G :=
  ⟨h.same.mono fun a h' => by
    rcases h' with h' | h' | h' | h'
    · exact .inl h'
    · rcases hF a h' with h | h | h
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr (.inr h))
    · exact .inr (.inr (.inl h'))
    · exact .inr (.inr (.inr h')), h.new, h.kept, h.live⟩

/-- **Push-join**: across a callee moving the groups `C` and owned cells `E` (a block the function allocated: each of
its bytes a group's at the entry `d0` or not data memory there), the views over the new cells and the function's move
since the entry. -/
theorem Sep.siteE {C0 C C' E Fw : List Rng} (hS : Sep d (own ++ E ++ C) ro) (h0 : Mov d0 d C0 C Fw)
    (hE : ∀ a, InC E a → InC C0 a ∨ d0.get? a = none) (hm : Mov d d' (C ++ E) C' F) (hC : CellsOk d' C')
    (hF : All2 (WIn own) I F) (hFw : ∀ a, InC F a → InC Fw a) :
    Sep d' (own ++ C') ro ∧ Mov d0 d' C0 C' Fw ∧ (∀ i c, own[i]? = some c → i ∉ I → SameOn d d' c) ∧
      ∀ c ∈ ro, SameOn d d' c := by
  have hS' : Sep d (own ++ (C ++ E)) ro :=
    Sep.perm (by rw [List.append_assoc]; exact List.Perm.append_left own List.perm_append_comm) hS
  exact hS'.site (h0.join hE) hm hC hF hFw

end

section
variable [XHostV] [AllocModel] {k : Nat} {m0 mE : MachineData} {fsz c : Nat} {J : List (BitVec 64 × Nat)}
  {A B : Cut2H} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
  {S : SState} {own ro H C0 C E : List Rng}

theorem At2H.callGLE (hA : At2H k m0 fsz (allocO m0 fsz c ++ J) A P g st) (hm0 : m0 = eraseM mE (InC (H ++ C0)))
    (hJ : J1 m0 J) (hw : AllocWin m0 fsz c) {l : Label} {Pc : MachineData → Prop}
    {Qc : MachineData → MachineData → Prop} {σ0 : List (Nat × Sym)} (hspec : Spec (Labels.label l) Pc Qc)
    {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {clim : List (Nat × Nat × Nat)} {i : Nat}
    {cs : List (SBool × Bool)} {o : Nat} (hok : callOkOL σ0 fsz o res resM A B S clim = true) (hi : B.i = i)
    (ho : o ≤ fsz) {K : Nat} (hK : K ≤ stack + c + o) (hfoot : FootIn A k g st.data m0 fsz c S (own ++ E))
    {Cf : DataMem → List Rng}
    (hG : ∀ st1 : MachineState, Match (A.envAt k g st.data) S st1.data →
      Sep st1.data.dmem (own ++ E ++ H ++ Cf st1.data.dmem) ro ∧ ∀ a, InC (Cf st1.data.dmem) a → InC C0 a ∨
        mE.dmem.get? a = none)
    (hEc : ∀ a, InC E a → InLim (A.envAt k g st.data) clim a)
    (hPc : ∀ st1 : MachineState, Match (A.envAt k g st.data) S st1.data → Kept m0.dmem st1.data.dmem →
      SameOutside m0.dmem st1.data.dmem (LeafFoot A k g st.data (allocO m0 fsz c ++ J) S) →
      st1.data.df = m0.df → rspOf st1.data = rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 o →
      K ≤ (rspOf st1.data).toNat → Mapped st1.data.dmem (rspOf st1.data - BitVec.ofNat 64 K) (K + 8) →
      NoWrap (rspOf st1.data - BitVec.ofNat 64 K) (K + 8) →
      Apart (rspOf st1.data - BitVec.ofNat 64 K) (K + 8) base size → Pc st1.data)
    (hB : ∀ st1 st2 : MachineState, Match (A.envAt k g st.data) S st1.data → Qc st1.data st2.data →
      ∃ C2 F, Mov st1.data.dmem st2.data.dmem (Cf st1.data.dmem ++ E) C2 F ∧
        (∀ a, InC F a → InLim (A.envAt k g st.data) clim a ∨ InRange (rspOf st1.data - BitVec.ofNat 64 K) K a ∨
          InC H a) ∧
        (∀ q, InC E q → (st2.data.dmem.get? q).isSome) ∧
        (∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r) ∧
        st2.data.df = st1.data.df ∧
        P' (gCH σ0 res resM A B (relinE σ0 A.toCut B.toCut S) (A.envAt k g st.data) st2.data) st2.data) :
    ∀ st1, Leaf.Holds (A.envAt k g st.data) k ⟨cs, S, .call l i⟩ st1 →
      Eventually (stepX) (fun st2 => ∃ J', J1 m0 J' ∧ At2H k m0 fsz (allocO m0 fsz c ++ J') B P'
        (gCH σ0 res resM A B (relinE σ0 A.toCut B.toCut S) (A.envAt k g st.data) st2.data) st2) st1 :=
  At2H.callOJL hA hJ hw hspec hok hi ho hK hPc fun st1 st2 hm _ hq => by
    obtain ⟨hS, hnew⟩ := hG st1 hm
    obtain ⟨C2, F, hM, hF, hEk, hr, hdf, hP⟩ := hB st1 st2 hm hq
    have hJa : ∀ a, InC (H ++ Cf st1.data.dmem) a → st1.data.dmem.get? a = none ∨ InOuter J a := fun a ha => by
      cases hs : st1.data.dmem.get? a with
      | none => exact .inl rfl
      | some _ => exact .inr (At2H.inJG hA hm0 hm hfoot hS hnew ha (by rw [hs]; rfl))
    refine ⟨fun a ha => hM.same a fun h => ha ?_, hr, fun q hq hs => ?_, hdf, hP⟩
    · rcases h with h | h | h | h
      · rcases inC_append.mp h with h | h
        · rcases hJa a (inC_append.mpr (.inr h)) with h | h
          · exact .inr (.inr (.inr (.inl h)))
          · exact .inr (.inr (.inr (.inr h)))
        · exact .inl (hEc a h)
      · rcases hF a h with h | h | h
        · exact .inl h
        · exact .inr (.inl h)
        · rcases hJa a (inC_append.mpr (.inl h)) with h | h
          · exact .inr (.inr (.inr (.inl h)))
          · exact .inr (.inr (.inr (.inr h)))
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl h)))
    · by_cases hqE : InC E q
      · exact hEk q hqE
      refine hM.kept q (fun h => ?_) hs
      rcases inC_append.mp h with h | h
      · rcases hJa q (inC_append.mpr (.inr h)) with h | h
        · rw [h] at hs
          cases hs
        · exact hq h
      · exact hqE h

end

end

end X86.Auto.V
