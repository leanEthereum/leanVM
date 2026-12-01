module

public import X86.Auto.GrindFromDefs
public import X86.Auto.GrindFromWalks
public import X86.Auto.CalleesV
public import X86.Auto.CalleeKits
public import X86.Auto.EvArith
public import X86.Auto.ViewLoop
public import X86.Pilot.GFrSearch
public meta import X86.Auto.GrindFromWalks
public meta import X86.Sym

/-!
# `grind_from`: the invariants' parts, the views kit, the entry

Every cut states the function's writes as `PostV`'s cells from the start (`Wr`: the frame below the return slot and
`self`), so the tables are kept by `Sep.keepOut` (`tabs`); until the nonce's `absorb`, `self` as at the entry (`SK`).
A leaf or a callee writing frame cells keeps both (`frStep`). The setup's cuts: the frame copy's lanes `self`'s (`I1`),
the copy with `(0, 0)` absorbed (`I2`), the template its lanes (`I3`). `step0`: the entry, `memcpy` of the lanes.
-/

namespace X86.Auto.GrindFrom

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Auto.V X86.Code.F.Grind_from_9406dc17
  X86.Pilot.ProverTr X86.Pilot.GrindN X86.Pilot.GFr
open X86.Pilot.KeccakF (rcL rcBytes tbl lanesAt)
open X86.Pilot.AddScalar (selfOf)

@[expose] public section

theorem trunc32V (x : BitVec 64) : UnOp.apply .trunc .W32 x = BitVec.ofNat 64 (x.toNat % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp [UnOp.apply, ext, low, BitVec.toNat_setWidth]

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

/-- Only the frame below the return slot and `self` written: `PostV`'s cells. -/
def Wr (m : MachineData) (d : DataMem) : Prop :=
  SameOutside m.dmem d fun a => ∃ c ∈ [(S m, 3488), (selfOf m, 232)], In c a
/-- `self` as at the entry. -/
def SK (m : MachineData) (d : DataMem) : Prop := SameOn m.dmem d (selfOf m, 232)
/-- The frame copy at 3008: `self`'s lanes at 3032. -/
def Cp (m : MachineData) (d : DataMem) : Prop :=
  ∀ j < 25, word d (S m + BitVec.ofNat 64 (3032 + 8 * j)) = word m.dmem (selfOf m + BitVec.ofNat 64 (24 + 8 * j))
/-- The template at 3240: the lanes with `(0, 0)` absorbed. -/
def Tpl (m : MachineData) (d : DataMem) : Prop := lanesAt d (S m + BitVec.ofNat 64 3240) = stT (tA (tIn m))

def I1 (m : MachineData) (_ : Nat → BitVec 64) (d : MachineData) : Prop := Wr m d.dmem ∧ SK m d.dmem ∧ Cp m d.dmem
def I2 (m : MachineData) (_ : Nat → BitVec 64) (d : MachineData) : Prop :=
  Wr m d.dmem ∧ SK m d.dmem ∧ TAt d.dmem (S m + BitVec.ofNat 64 3008) (tA (tIn m))
/-- What the search keeps: writes only in the frame and `self`, `self` as at the entry, the copy and the template. -/
def Kp (m : MachineData) (d : DataMem) : Prop :=
  Wr m d ∧ SK m d ∧ TAt d (S m + BitVec.ofNat 64 3008) (tA (tIn m)) ∧ Tpl m d
def I3 (m : MachineData) (_ : Nat → BitVec 64) (d : MachineData) : Prop := Kp m d.dmem

/-! ## The views kit -/

theorem nwS (hpre : PreV m) : NoWrap (S m) 3496 := hpre.sep.nw (S m, 3496) (by simp [own])
theorem nwSelf (hpre : PreV m) : NoWrap (selfOf m) 232 := hpre.sep.nw (selfOf m, 232) (by simp [own])

/-- A frame piece. -/
theorem fr_wi (hpre : PreV m) {o l : Nat} (h : o + l ≤ 3488) (hl : 0 < l) :
    Wi (S m + BitVec.ofNat 64 o, l) (S m, 3488) := by
  have := nwS hpre
  unfold NoWrap at this
  exact wi_off (by unfold NoWrap; omega) h hl

/-- **Writes inside the frame** keep `Wr` and `self`. -/
theorem frStep (hpre : PreV m) {d d' : DataMem} {F : List Rng} (hw : Wr m d) (hs : SK m d)
    (h : SameOutside d d' fun a => ∃ c ∈ F, In c a) (hF : ∀ c ∈ F, Wi c (S m, 3488)) : Wr m d' ∧ SK m d' := by
  have hn := nwS hpre
  unfold NoWrap at hn
  have hS0 : Wi (S m, 3488) (S m, 3496) := ⟨Nat.le_refl _, by dsimp only; omega⟩
  refine ⟨fun a ha => (h a fun ⟨c, hc, h'⟩ => ha ⟨_, List.mem_cons_self, in_wi (hF c hc)
    (by unfold NoWrap; dsimp only; omega) h'⟩).trans (hw a ha), fun a ha => (h a fun ⟨c, hc, h'⟩ => ?_).trans (hs a ha)⟩
  have hc' := in_wi (hF c hc) (by unfold NoWrap; dsimp only; omega) h'
  exact not_in_ap (hpre.sep.ap_own (i := 0) (j := 1) rfl rfl (by decide)) hn (nwSelf hpre) (in_wi hS0 hn hc') ha

/-- A leaf's frame writes. -/
theorem frLeaf (hpre : PreV m) {d d' : DataMem} (hw : Wr m d) (hs : SK m d)
    (h : SameOutside d d' fun a => ∃ c ∈ [(fb m 3488, 3488)], In c a) : Wr m d' ∧ SK m d' :=
  frStep hpre hw hs h fun c hc => by rw [List.mem_singleton.mp hc]; exact wi_refl _

/-- A read-only cell (a table), kept. -/
theorem keep (hpre : PreV m) {d : DataMem} (hw : Wr m d) {j : Nat} {c : Rng} (hc : (own m ++ ro)[j]? = some c)
    (hj : 2 ≤ j) : SameOn m.dmem d c :=
  hpre.sep.keepOut (I := [0, 1]) (F := [(S m, 3488), (selfOf m, 232)])
    (.cons ⟨_, rfl, ⟨Nat.le_refl _, by dsimp only; omega⟩⟩ (.cons ⟨_, rfl, wi_refl _⟩ .nil)) hw j c hc
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)

/-- The tables, kept. -/
theorem tabs (hpre : PreV m) {d : DataMem} (hw : Wr m d) : FirstNonce.Tabs d :=
  hpre.tabs.keep (keep hpre hw (j := 2) rfl (by decide)) (keep hpre hw (j := 3) rfl (by decide))
    (keep hpre hw (j := 4) rfl (by decide))

/-- The views at a later memory: the cells kept data memory. -/
theorem sepAt (hpre : PreV m) {d : DataMem} (hk : Kept m.dmem d) : Sep d (own m) ro := hpre.sep.kept hk

/-- Writes inside frame pieces `(o, l)` (`frOk`, decided) keep `Wr` and `self`. -/
def frOk (L : List (Nat × Nat)) : Bool := L.all fun p => decide (p.1 + p.2 ≤ 3488) && decide (0 < p.2)

theorem frStepO (hpre : PreV m) {d d' : DataMem} {L : List (Nat × Nat)} (hL : frOk L = true) (hw : Wr m d)
    (hs : SK m d) (h : SameOutside d d' fun a => ∃ p ∈ L, In (S m + BitVec.ofNat 64 p.1, p.2) a) :
    Wr m d' ∧ SK m d' := by
  refine frStep hpre hw hs (F := L.map fun p => (S m + BitVec.ofNat 64 p.1, p.2))
    (h.mono fun a ⟨p, hp, h'⟩ => ⟨(S m + BitVec.ofNat 64 p.1, p.2), List.mem_map.mpr ⟨p, hp, rfl⟩, h'⟩)
    fun c hc => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
  have := List.all_eq_true.mp hL p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact fr_wi hpre this.1 this.2

/-- A frame piece does not wrap. -/
theorem nwFr (hpre : PreV m) {o l : Nat} (h : o + l ≤ 3488) : NoWrap (S m + BitVec.ofNat 64 o) l := by
  have := nwS hpre
  unfold NoWrap at this ⊢
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

/-- A frame piece apart from frame pieces `L` (decided) a change inside `L` misses. -/
theorem keepFr (hpre : PreV m) {d d' : DataMem} {L : List (Nat × Nat)}
    (h : SameOutside d d' fun a => ∃ p ∈ L, In (S m + BitVec.ofNat 64 p.1, p.2) a) {o l : Nat}
    (hd : L.all (fun p => decide (p.1 + p.2 ≤ 3488) && (decide (p.1 + p.2 ≤ o) || decide (o + l ≤ p.1))) = true)
    (hl : o + l ≤ 3488) : SameOn d d' (S m + BitVec.ofNat 64 o, l) := fun a ha => h a fun ⟨p, hp, h'⟩ => by
  have hp' := List.all_eq_true.mp hd p hp
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hp'
  have n1 := nwFr hpre hl
  have n2 := nwFr hpre hp'.1
  unfold In at ha h'
  dsimp only at ha h'
  rw [inRange_iff n1] at ha
  rw [inRange_iff n2] at h'
  unfold NoWrap at n1 n2
  have hn := nwS hpre
  unfold NoWrap at hn
  rw [toNat_add_ofNat _ _ (by omega)] at ha h'
  omega

/-- The copy and the template (frame bytes 3008 to 3440), kept. -/
theorem keepCT (hpre : PreV m) {d d' : DataMem} {t : T} (hT : TAt d (S m + BitVec.ofNat 64 3008) t) (hp : Tpl m d)
    (hs : SameOn d d' (S m + BitVec.ofNat 64 3008, 432)) : TAt d' (S m + BitVec.ofNat 64 3008) t ∧ Tpl m d' := by
  have hn := nwFr hpre (o := 3008) (l := 432) (by decide)
  have hw : ∀ o, o + 8 ≤ 432 → X86.word d' (S m + BitVec.ofNat 64 3008 + BitVec.ofNat 64 o) =
      X86.word d (S m + BitVec.ofNat 64 3008 + BitVec.ofNat 64 o) := fun o ho => SameOn.word hs hn ho
  refine ⟨⟨fun j hj => (hw _ (by omega)).trans (hT.1 j hj), (hw 224 (by decide)).trans hT.2⟩, ?_⟩
  unfold Tpl at hp ⊢
  rw [← hp, show (3240 : Nat) = 3008 + 232 from rfl, add_ofNat_add]
  exact FirstNonce.lanes_keep (SameOn.sub hs (wi_off hn (by decide) (by decide)) hn)

/-- A frame piece, data memory. -/
theorem mapFr (hpre : PreV m) {d : DataMem} (hk : Kept m.dmem d) {o l : Nat} (h : o + l ≤ 3496) (hl : 0 < l) :
    Mapped d (S m + BitVec.ofNat 64 o) l :=
  ((sepAt hpre hk).wIn (j := 0) ⟨_, rfl, wi_off (nwS hpre) h hl⟩).1

/-- A piece of `self`, data memory. -/
theorem mapSelf (hpre : PreV m) {d : DataMem} (hk : Kept m.dmem d) {o l : Nat} (h : o + l ≤ 232) (hl : 0 < l) :
    Mapped d (selfOf m + BitVec.ofNat 64 o) l :=
  ((sepAt hpre hk).wIn (j := 1) ⟨_, rfl, wi_off (nwSelf hpre) h hl⟩).1

omit [AllocModel] in
/-- The frame's base ghost. -/
theorem gS {O : List (BitVec 64 × Nat)} {A : Cut2H} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m 3488 O A P g st) : S m = g 17 :=
  (At2H.frameBase hA).symm

/-- `bits`' byte (frame 2948) the cut's template knows and the leaf misses. -/
theorem knownBits (hpre : PreV m) {A : Cut2H} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState} {S' : SState} (hA : At2H k m 3488 [] A P g st) (hr : A.rs[0]? = some (17, 3496))
    (hm : Match (A.envAt k g st.data) S' st'.data) (hw : (⟨0, 2948, 4, b32⟩ : Write) ∈ A.words)
    (hav : avoid A.toCut 0 2948 2952 (limOf S') = true) :
    (wordN st'.data.dmem (S m + BitVec.ofNat 64 2948) 1).toNat = bitsOf m := by
  have hk := At2H.leafKeep hA hm hr (lo := 2948) (hi := 2952) (by decide) hav
  have hkn := At2H.knownN hA hw hr (n := 1) (by decide)
  have hw' : wordN st'.data.dmem (g 17 + BitVec.ofNat 64 2948) 1 =
      wordN st.data.dmem (g 17 + BitVec.ofNat 64 2948) 1 := wordN_congr fun i hi => hk _ (in_off _ (by omega))
  rw [gS hA, hw', hkn]
  simp only [b32, ev_un, ev_var, vars_envAt, trunc32V, Fixed.rsi hA.fixed, BitVec.toNat_ofNat, Nat.reducePow,
    Nat.reduceMul]
  have := hpre.bits
  unfold bitsOf at this ⊢
  dsimp only [reg] at this ⊢
  omega

/-- A word of `self` a template loads, read from the cut's memory. -/
theorem ldSelf (hpre : PreV m) {A : Cut2H} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2H k m 3488 [] A P g st) (hr : A.rs[1]? = some (5, 232)) {o : Nat} (ho : o + 8 ≤ 232) :
    (Sym.load 1 o 8).eval (A.envAt k g st.data) = X86.word st.data.dmem (selfOf m + BitVec.ofNat 64 o) := by
  have hg : g 5 = selfOf m := Fixed.rdi hA.fixed
  have hmp := mapSelf hpre hA.kept (o := 0) (l := 232) (by decide) (by decide)
  rw [BitVec.add_zero] at hmp
  rw [← hg] at hmp ⊢
  exact ev_load (by rw [Cut.regions_get, hr]; rfl) hmp ho

/-- A frame word a template loads, read from the cut's memory. -/
theorem ldFr (hpre : PreV m) {A : Cut2H} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2H k m 3488 [] A P g st) (hr : A.rs[0]? = some (17, 3496)) {o : Nat}
    (ho : o + 8 ≤ 3496) :
    (Sym.load 0 o 8).eval (A.envAt k g st.data) = X86.word st.data.dmem (S m + BitVec.ofNat 64 o) := by
  have hg : g 17 = S m := At2H.frameBase hA
  have hmp := mapFr hpre hA.kept (o := 0) (l := 3496) (by decide) (by decide)
  rw [BitVec.add_zero] at hmp
  rw [← hg] at hmp ⊢
  exact ev_load (by rw [Cut.regions_get, hr]; rfl) hmp ho

/-- A word of `self`, kept. -/
theorem SK.word {d : DataMem} (hpre : PreV m) (hs : SK m d) {o : Nat} (ho : o + 8 ≤ 232) :
    X86.word d (selfOf m + BitVec.ofNat 64 o) = X86.word m.dmem (selfOf m + BitVec.ofNat 64 o) :=
  SameOn.word hs (nwSelf hpre) ho

omit [XHostV] [AllocModel] in
/-- The lanes of a state at `x`, at `x + 24`. -/
theorem tAt_lanes {d : DataMem} {x : BitVec 64} {t : T} (h : TAt d x t) :
    lanesAt d (x + BitVec.ofNat 64 24) = stT t := by
  unfold lanesAt stT
  refine congrArg Vector.ofFn (funext fun j => congrArg UInt64.ofBitVec ?_)
  rw [← add_ofNat_add]
  exact h.1 j.val j.isLt

/-- **`first_nonce`'s precondition** at a call from the frame (its window at 96, the template the copy's lanes). -/
theorem fnPre (hpre : PreV m) {d : MachineData} (hk : Kept m.dmem d.dmem) (hw : Wr m d.dmem)
    (ht : FirstNonce.tplOf d = S m + BitVec.ofNat 64 3032) (hsp : rspOf d = S m + BitVec.ofNat 64 2928)
    (ha : FirstNonce.atOf d < 25) (hdf : d.df = false) : FirstNonce.Pre d := by
  have hn := nwS hpre
  unfold NoWrap at hn
  have hT : FirstNonce.TOf d = S m + BitVec.ofNat 64 96 := by
    unfold FirstNonce.TOf; rw [hsp, sub_off _ (by decide)]
  refine FirstNonce.preV (((sepAt hpre hk).pieces (ns := [3496, 232, 192, 32, 32]) (no := 2) rfl rfl
    (P := [(0, 96, 2840)]) (Q := [(0, 3032, 200), (2, 0, 192), (3, 0, 32), (4, 0, 32)]) (by decide +kernel)).congr
    ?_ ?_) (tabs hpre hw) ha ?_ hdf
  · simp [pc, own, hT, S]
  · simp [pc, own, ro, FirstNonce.roV, ht, S]
  · rw [hsp, toNat_add_ofNat _ _ (by omega)]
    omega

/-- The copy and the template read only frame bytes 3008 to 3440. -/
theorem ctLoc (hpre : PreV m) : FrLocal (S m) [(3008, 432)] fun d =>
    TAt d (S m + BitVec.ofNat 64 3008) (tA (tIn m)) ∧ Tpl m d := fun _ _ h hc =>
  keepCT hpre hc.1 hc.2 fun a ha => h a ⟨_, List.mem_singleton_self _, ha⟩

/-- **A leaf writing only the frame and missing the copy and the template** keeps `Kp` (decided). -/
theorem kpLeaf (hpre : PreV m) {A : Cut2H} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState} {S' : SState} (hA : At2H k m 3488 [] A P g st) (hr : A.rs[0]? = some (17, 3496))
    (hm : Match (A.envAt k g st.data) S' st'.data) (hw : wrOkR 3488 [] S' = true)
    (hav : [(3008, 432)].all (fun p => decide (p.1 + p.2 ≤ 3488 + 8) && avoid A.toCut 0 p.1 (p.1 + p.2) (limOf S'))
      = true) (h : Kp m st.data.dmem) : Kp m st'.data.dmem := by
  have hfr := frLeaf hpre h.1 h.2.1 (At2H.leafFr hA hr hm hw)
  exact ⟨hfr.1, hfr.2, FrLocal.leaf hA hm hr (ctLoc hpre) hav h.2.2⟩

/-- `kpLeaf` with the leaf last and the decisions by default (`auto_toL`'s `keep`). -/
theorem kpLeafK (hpre : PreV m) {A : Cut2H} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState} {S' : SState} (h : Kp m st.data.dmem) (hA : At2H k m 3488 [] A P g st)
    (hm : Match (A.envAt k g st.data) S' st'.data) (hr : A.rs[0]? = some (17, 3496) := by rfl)
    (hw : wrOkR 3488 [] S' = true := by decide +kernel)
    (hav : [(3008, 432)].all (fun p => decide (p.1 + p.2 ≤ 3488 + 8) && avoid A.toCut 0 p.1 (p.1 + p.2) (limOf S'))
      = true := by decide +kernel) : Kp m st'.data.dmem := kpLeaf hpre hA hr hm hw hav h

/-- **An effect inside frame pieces `L`** apart from the copy and the template (decided) keeps `Kp`. -/
theorem kpEff (hpre : PreV m) {d d' : DataMem} {L : List (Nat × Nat)} (hL : frOk L = true)
    (hd : frApart 3496 [(3008, 432)] L = true) (hF : SameOutside d d' (FrP (S m) L)) (h : Kp m d) : Kp m d' := by
  have h2 := frStepO hpre hL h.1 h.2.1 hF
  exact ⟨h2.1, h2.2, FrLocal.eff (ctLoc hpre) (nwS hpre) hd hF h.2.2⟩

/-! ## The entry -/

theorem entryA (hpre : PreV m) : At2H k m 3488 [] cE (fun _ _ => True) (entryG m 3488 []) ⟨m, Host.addrOf k⟩ :=
  At2H.entryH (rest := regs) (H := []) (hs := []) (by rw [List.append_nil]; exact hpre.sep) (by simp [regs]) rfl
    (by simp) (by simp)

end

end

end X86.Auto.GrindFrom
