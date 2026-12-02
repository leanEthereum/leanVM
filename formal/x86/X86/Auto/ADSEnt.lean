module

public import X86.Auto.ADSOE
public import X86.Auto.ADSInvBase
public import X86.Auto.StackArgs
public import X86.Auto.ViewLoad
public import X86.Auto.ViewAt
public import X86.Auto.ViewMatch
public meta import X86.Auto.ViewMatch
public import X86.Auto.Outer

/-!
`aggregate_deferred_claims`, step `E`: the entry's cells as views.
-/

namespace X86.Auto.ADS

deriving instance DecidableEq for X86.Cfg.Cut, X86.Cfg.Cut2, X86.Cfg.Cut2H

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Pilot.ADDefs X86.Auto.V
  X86.Pilot.ADCallees X86.Pilot.SampleVecModel X86.Pilot.PushKit

@[expose] public section

section
variable [XHostV]

/-- The entry's ghosts with the stack arguments' address at `a` and the values `ex` at ghosts from `18` on. -/
def entryAGv (a : Nat) (m0 : MachineData) (fsz o : Nat) (ex : List (Nat × BitVec 64)) (j : Nat) : BitVec 64 :=
  match ex.find? (·.1 == j) with
  | some p => p.2
  | none => entryAG a m0 fsz o j

theorem entryAGv_low {a : Nat} {ex : List (Nat × BitVec 64)} {m0 : MachineData} {fsz o j : Nat}
    (hex : ∀ p ∈ ex, 18 ≤ p.1 ∧ p.1 ≠ a) (ha : 18 ≤ a) (hj : j < 18) :
    entryAGv a m0 fsz o ex j = fixedG m0 fsz j := by
  unfold entryAGv
  have : ex.find? (·.1 == j) = none := by
    rw [List.find?_eq_none]
    intro p hp
    have := (hex p hp).1
    simp only [beq_iff_eq]
    omega
  rw [this]
  exact entryAG_low ha hj

theorem entryAGv_a {a : Nat} {ex : List (Nat × BitVec 64)} {m0 : MachineData} {fsz o : Nat}
    (hex : ∀ p ∈ ex, 18 ≤ p.1 ∧ p.1 ≠ a) :
    entryAGv a m0 fsz o ex a = rspOf m0 + BitVec.ofNat 64 o := by
  unfold entryAGv
  have : ex.find? (·.1 == a) = none := by
    rw [List.find?_eq_none]
    intro p hp
    have := (hex p hp).2
    simp only [beq_iff_eq]
    omega
  rw [this]
  unfold entryAG
  simp

/-- **`At2.entry2` for the stack arguments' ghost** (no label regions), the entry template with aliases `al`. -/
theorem At2.entry2GV {a k : Nat} {ex : List (Nat × BitVec 64)} {m0 : MachineData} {fsz o : Nat} {rest : List (Nat
  × Nat)} {ret : Nat}
    {al : List (Sym × Nat × Int)} {O : List (BitVec 64 × Nat)} {P : (Nat → BitVec 64) → MachineData → Prop}
    (ha : 18 ≤ a) (hex : ∀ p ∈ ex, 18 ≤ p.1 ∧ p.1 ≠ a)
    (hwf : (({ Cut2.entry fsz rest [] [] ret with aliases := al } : Cut2).envAt k (entryAGv a m0 fsz o ex) m0).WF)
    (hal : ∀ p ∈ al, p.1.eval (({ Cut2.entry fsz rest [] [] ret with aliases := al } : Cut2).env (entryAGv a m0
      fsz o ex)
      m0
      (Host.addrOf (k + ret)).toBitVec) = (({ Cut2.entry fsz rest [] [] ret with aliases := al } : Cut2).env
      (entryAGv a m0 fsz o ex) m0 (Host.addrOf (k + ret)).toBitVec).base p.2.1 + BitVec.ofInt 64 p.2.2)
    (hout : ∀ (r : Nat) (b : BitVec 64) (n : Nat),
      (({ Cut2.entry fsz rest [] [] ret with aliases := al } : Cut2).regions (entryAGv a m0 fsz o ex))[r]? = some
        (b, n) →
      ∀ o ∈ O, Apart b n o.1 o.2) (honw : ∀ o ∈ O, NoWrap o.1 o.2) (hP : P (entryAGv a m0 fsz o ex) m0) :
    At2 k m0 fsz O { Cut2.entry fsz rest [] [] ret with aliases := al } P (entryAGv a m0 fsz o ex)
      ⟨m0, Host.addrOf k⟩ := by
  let c : Cut2 := { Cut2.entry fsz rest [] [] ret with aliases := al }
  let g := entryAGv a m0 fsz o ex
  have hlow : ∀ j < 18, g j = fixedG m0 fsz j := fun j hj => entryAGv_low hex ha hj
  have hb : g 17 + BitVec.ofNat 64 fsz = rspOf m0 := by
    rw [hlow 17 (by decide)]
    exact BitVec.sub_add_cancel _ _
  have hmap : Mapped m0.dmem (rspOf m0) 8 := fun i hi => by
    have := hwf.mapped 0 _ _ rfl (fsz + i) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc, hb] at this
  have hfix : Fixed m0 fsz g := ⟨fun r => (hlow r.idx (by cases r <;> decide)).trans (fixedG_reg m0 fsz r),
    hlow 16 (by decide), hb⟩
  refine ⟨rfl, hfix, hwf, Cut2.match_of (fun p hp => ?_) (fun w hw i hi => ?_) (fun p hp => (by cases hp)) hal,
    Kept.refl _, rfl, SameOutside.refl _ _, hout, honw, fun r hr => (by cases hr), hP⟩
  · obtain ⟨r, -, rfl⟩ := List.mem_map.mp hp
    by_cases hr : r = .rsp
    · subst hr
      show rspOf m0 = (Sym.ptr 0 (fsz : Int)).eval _
      rw [eval_ptr (sz := fsz + 8) rfl fsz, hb]
    · simp only [show (r == Reg64.rsp) = false by cases r <;> first | rfl | exact absurd rfl hr, Bool.false_eq_true,
        ite_false]
      split
      · rename_i j hj
        obtain ⟨n, hn⟩ := findVar_spec hj
        show m0.regs.get64 r = ((c.regions g)[j + 1]?.map (·.1)).getD 0 + BitVec.ofInt 64 0
        rw [Cut.regions_get]
        simp only [c, Cut2.entry, Cut.entry, List.getElem?_cons_succ, hn, Option.map_some, Option.getD_some]
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, hlow r.idx (by cases r <;> decide)]
        exact (fixedG_reg m0 fsz r).symm
      · show m0.regs.get64 r = g r.idx
        rw [hlow r.idx (by cases r <;> decide)]
        exact (fixedG_reg m0 fsz r).symm
  · simp only [Cut2.entry, List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw
    simp only at hi ⊢
    show m0.dmem.get? (g 17 + BitVec.ofNat 64 (fsz + i)) = some (byteOf (g 16) i)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, hb, hfix.ret]
    exact get?_of_word hmap hi

/-- The entry's regions with the stack arguments' region among `rest`: the frame (`fsz + 8` bytes), then `rest`'s. -/
def entryCellsGV (a : Nat) (ex : List (Nat × BitVec 64)) (m0 : MachineData) (fsz o : Nat) (rest : List (Nat ×
  Nat)) : List Rng :=
  ((17, fsz + 8) :: rest).map fun p => (entryAGv a m0 fsz o ex p.1, p.2)

theorem entry_regionsGV {a : Nat} {ex : List (Nat × BitVec 64)} {rest : List (Nat × Nat)} {ret : Nat} {al : List
  (Sym × Nat × Int)}
    {k fsz o : Nat}
    {m0 : MachineData} :
    (({ Cut2.entry fsz rest [] [] ret with aliases := al } : Cut2).envAt k (entryAGv a m0 fsz o ex) m0).regions =
      entryCellsGV a ex m0 fsz o rest := by
  simp only [Cut.envAt, Cut.env, Env.ofMachine, Cut.regions, Cut2.entry, Cut.entry, List.mapIdx_nil,
    List.append_nil, entryCellsGV]

/-- **The entry from views with stack arguments**: the frame and the caller's regions (the arguments' region `r` of
`rest`, ghost `18`, among them) separated cells at the entry, apart from the outer ranges `O`; the template's aliases
are `stkAliases fsz r n`. -/
theorem At2H.entryVGV {a k fsz o r n sz : Nat} {ex : List (Nat × BitVec 64)} {m0 : MachineData} [AllocModel] {O :
  List (BitVec 64 × Nat)}
    {rest : List (Nat × Nat)} {ret : Nat} {ro : List Rng}
    (ha : 18 ≤ a) (hex : ∀ p ∈ ex, 18 ≤ p.1 ∧ p.1 ≠ a) 
    (hr : rest[r - 1]? = some (a, sz)) (hr0 : 0 < r) (ho : o = 8)
    (hS : Sep m0.dmem (entryCellsGV a ex m0 fsz o rest) ro) (hpos : ∀ c ∈ rest, 0 < c.2)
    (hO : ∀ c ∈ entryCellsGV a ex m0 fsz o rest, ∀ x ∈ O, Apart c.1 c.2 x.1 x.2)
    (honw : ∀ x ∈ O, NoWrap x.1 x.2) :
    At2H k m0 fsz O { toCut2 := { Cut2.entry fsz rest [] [] ret with aliases := stkAliases fsz r n } }
      (fun _ _ => True) (entryAGv a m0 fsz o ex) ⟨m0, Host.addrOf k⟩ := by
  have hp : ∀ c ∈ entryCellsGV a ex m0 fsz o rest, 0 < c.2 := fun c hc => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
    rcases List.mem_cons.mp hp with rfl | hp
    · dsimp only; omega
    · exact hpos p hp
  have hwf : (({ Cut2.entry fsz rest [] [] ret with aliases := stkAliases fsz r n } : Cut2).envAt k
      (entryAGv a m0 fsz o ex) m0).WF := by
    refine Env.wf_of ?_ ?_
    · rw [entry_regionsGV]
      exact allOf_of_forall fun c hc => ⟨hS.map c (List.mem_append_left _ hc), hS.nw c (List.mem_append_left _ hc)⟩
    · rw [entry_regionsGV]
      exact hS.pw.imp_of_mem fun ha hb h => h.apart (hp _ ha) (hp _ hb)
  have hal : ∀ p ∈ stkAliases fsz r n, p.1.eval
      (({ Cut2.entry fsz rest [] [] ret with aliases := stkAliases fsz r n } :
      Cut2).env (entryAGv a m0 fsz o ex) m0 (Host.addrOf (k + ret)).toBitVec) =
      (({ Cut2.entry fsz rest [] [] ret with aliases := stkAliases fsz r n } : Cut2).env (entryAGv a m0 fsz o ex) m0
      (Host.addrOf (k + ret)).toBitVec).base p.2.1 + BitVec.ofInt 64 p.2.2 := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    have hr' : ((({ Cut2.entry fsz rest [] [] ret with aliases := stkAliases fsz r n } : Cut2).env (entryAGv a m0
      fsz o ex)
        m0 (Host.addrOf (k + ret)).toBitVec).regions)[r]? = some (entryAGv a m0 fsz o ex a, sz) := by
      have := entry_regionsGV (a := a) (ex := ex) (rest := rest) (ret := ret) (al := stkAliases fsz r n) (k := k)
        (fsz := fsz)
        (o := o) (m0 := m0)
      change (Cut.envAt _ k (entryAGv a m0 fsz o ex) m0).regions[r]? = _
      rw [this]
      unfold entryCellsGV
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      rw [List.getElem?_map, List.getElem?_cons_succ]
      simp only [Nat.add_sub_cancel] at hr
      rw [hr]
      rfl
    have h0 : ((({ Cut2.entry fsz rest [] [] ret with aliases := stkAliases fsz r n } : Cut2).env (entryAGv a m0
      fsz o ex)
        m0 (Host.addrOf (k + ret)).toBitVec).regions)[0]? = some (entryAGv a m0 fsz o ex 17, fsz + 8) := by
      have := entry_regionsGV (a := a) (ex := ex) (rest := rest) (ret := ret) (al := stkAliases fsz r n) (k := k)
        (fsz := fsz)
        (o := o) (m0 := m0)
      change (Cut.envAt _ k (entryAGv a m0 fsz o ex) m0).regions[0]? = _
      rw [this]
      rfl
    show (Sym.ptr 0 ((fsz + 8 + 8 * i : Nat) : Int)).eval _ = Env.base _ r + _
    rw [eval_ptr h0, Env.base_eq hr', BitVec.ofInt_natCast]
    have e17 : entryAGv a m0 fsz o ex 17 = rspOf m0 - BitVec.ofNat 64 fsz := by
      rw [entryAGv_low hex ha (by omega)]
      unfold fixedG
      simp
    have e18 : entryAGv a m0 fsz o ex a = rspOf m0 + BitVec.ofNat 64 o := by
      exact entryAGv_a hex
    rw [e17, e18, ho]
    simp only [BitVec.ofNat_add]
    bv_omega
  refine At2H.ofAt2 (At2.entry2GV (O := O ++ []) ha hex hwf hal ?_ ?_ trivial) rfl (fun _ hx => nomatch hx)
    (fun _ hx => nomatch hx) List.Pairwise.nil
  · intro r' b n' hb x hx
    have hb' : (entryCellsGV a ex m0 fsz o rest)[r']? = some (b, n') := by
      rw [← entry_regionsGV (ex := ex) (k := k) (ret := ret) (al := stkAliases fsz r n)]; exact hb
    exact hO _ (List.mem_of_getElem? hb') x ((List.mem_append.mp hx).resolve_right fun h => absurd h List.not_mem_nil)
  · exact fun x hx => honw x ((List.mem_append.mp hx).resolve_right fun h => absurd h List.not_mem_nil)



end

section
variable [XHostV] [AllocModel] {K Kc : Nat} {m : MachineData}


/-- Cells `i < j` of the written ranges, apart. -/
theorem wr_ap (hpre : Pre K Kc m) {i j : Nat} (hi : i < 6) (hj : j < 6) (hij : i < j) :
    Ap ((wrL K m).getD i (0, 0)) ((wrL K m).getD j (0, 0)) := by
  have hl : (wrL K m).length = 6 := rfl
  have := List.pairwise_iff_getElem.mp hpre.wSep i j (by omega) (by omega) hij
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < (wrL K m).length),
    List.getElem?_eq_getElem (by omega : j < (wrL K m).length), Option.getD_some]
  by_cases h1 : (wrL K m)[i].2 = 0
  · exact .inl h1
  by_cases h2 : (wrL K m)[j].2 = 0
  · exact .inr (.inl h2)
  exact .inr (.inr (this h1 h2))

/-- **The entry's cells**: the stack cell, the result's slot, the stack arguments; `sums`' header read-only. -/
theorem mSep (hpre : Pre K Kc m) :
    X86.Auto.V.Sep m.dmem [(W K m, stack + K + 8), (outOf m, 64), (rspOf m + 8#64, 16)] [(sv m, 24)] := by
  have a01 := wr_ap hpre (i := 0) (j := 1) (by omega) (by omega) (by omega)
  have a02 := wr_ap hpre (i := 0) (j := 2) (by omega) (by omega) (by omega)
  have a03 := wr_ap hpre (i := 0) (j := 3) (by omega) (by omega) (by omega)
  have a12 := wr_ap hpre (i := 1) (j := 2) (by omega) (by omega) (by omega)
  have a13 := wr_ap hpre (i := 1) (j := 3) (by omega) (by omega) (by omega)
  have a23 := wr_ap hpre (i := 2) (j := 3) (by omega) (by omega) (by omega)
  have a05 := wr_ap hpre (i := 0) (j := 5) (by omega) (by omega) (by omega)
  have a15 := wr_ap hpre (i := 1) (j := 5) (by omega) (by omega) (by omega)
  have a25 := wr_ap hpre (i := 2) (j := 5) (by omega) (by omega) (by omega)
  have a35 := wr_ap hpre (i := 3) (j := 5) (by omega) (by omega) (by omega)
  simp only [wrL, List.getD_cons_zero, List.getD_cons_succ] at a01 a02 a03 a12 a13 a23 a05 a15 a25 a35
  have hs := hpre.szPos
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with (rfl | rfl | rfl) | rfl
    · exact hpre.stk.wMap
    · exact hpre.oMap
    · exact hpre.aMap
    · exact hpre.sMap
  · intro c hc
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with (rfl | rfl | rfl) | rfl
    · exact hpre.stk.wNw
    · exact hpre.oNw
    · exact hpre.aNw
    · exact hpre.sNw
  · intro c hc
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with (rfl | rfl | rfl) | rfl
    · exact a15.apart (by show 0 < stack + K + 8; omega) hs
    · exact a05.apart (by show 0 < 64; omega) hs
    · exact a25.apart (by show 0 < 16; omega) hs
    · exact a35.apart (by show 0 < 24; omega) hs
  · refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ List.Pairwise.nil))
    · intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact ap_symm a01
      · exact a12
    · intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      subst hy
      exact a02
    · intro y hy; cases hy
  · intro x hx y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    subst hy
    rcases hx with rfl | rfl | rfl
    · exact a13
    · exact a03
    · exact a23


/-- The named values at the entry: the claims' count and `sums`' header. -/
def exG (m : MachineData) : List (Nat × BitVec 64) := [(19, word m.dmem (rspOf m + 8#64)), (20, sv m)]

omit [XHostV] [AllocModel] in
theorem exG_ok (m : MachineData) : ∀ p ∈ exG m, 18 ≤ p.1 ∧ p.1 ≠ 18 := by
  intro p hp
  simp only [exG, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> omega

omit [AllocModel] in
/-- The entry's cells. -/
theorem entryCells_eq (m : MachineData) :
    entryCellsGV 18 (exG m) m 800 8 [(5, 64), (18, 16)] =
      [(rspOf m - BitVec.ofNat 64 800, 808), (outOf m, 64), (rspOf m + 8#64, 16)] := by
  simp [entryCellsGV, entryAGv, exG, entryAG, entryG, fixedG, allRegs, Reg64.idx, reg, outOf]

/-- The cells with the callees' window cut out of the stack cell. -/
theorem bSep (hpre : Pre K Kc m) :
    X86.Auto.V.Sep m.dmem [(winBase m 800 Kc, stack + Kc), (rspOf m - BitVec.ofNat 64 800, 808), (outOf m, 64),
      (rspOf m + 8#64, 16)] [(sv m, 24)] := by
  have h0 := hpre.kLo
  have hsp := hpre.stk.sp
  have h1 : X86.Auto.V.Sep m.dmem ([] ++ (W K m, stack + K + 8) :: [(outOf m, 64), (rspOf m + 8#64, 16)])
      [(sv m, 24)] := mSep hpre
  have h2 := h1.cut (o := K - Kc - 800) (by omega)
  have h3 := h2.cut (pre := [(W K m, K - Kc - 800)]) (x := W K m + BitVec.ofNat 64 (K - Kc - 800))
    (n := stack + K + 8 - (K - Kc - 800)) (o := stack + Kc) (by omega)
  have e1 : W K m + BitVec.ofNat 64 (K - Kc - 800) = winBase m 800 Kc := by
    apply BitVec.eq_of_toNat_eq
    unfold W winBase
    have := (rspOf m).isLt
    rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat]
    omega
  have e2 : winBase m 800 Kc + BitVec.ofNat 64 (stack + Kc) = rspOf m - BitVec.ofNat 64 800 := by
    apply BitVec.eq_of_toNat_eq
    unfold winBase
    have := (rspOf m).isLt
    rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat]
    omega
  have e3 : stack + K + 8 - (K - Kc - 800) - (stack + Kc) = 808 := by omega
  rw [e1, e2, e3] at h3
  exact h3.sub2 (own' := [(winBase m 800 Kc, stack + Kc), (rspOf m - BitVec.ofNat 64 800, 808), (outOf m, 64),
      (rspOf m + 8#64, 16)]) (ro' := [(sv m, 24)]) [1, 2, 3, 4] [5] (by match_cells)
    (.cons ⟨(sv m, 24), rfl, wi_refl _⟩ .nil) (by decide) (by decide)


/-- A range apart from the stack cell is apart from the callees' window inside it. -/
theorem apWin (hpre : Pre K Kc m) {x : BitVec 64} {n : Nat} (h : Apart x n (W K m) (stack + K + 8)) :
    Apart x n (winBase m 800 Kc) (stack + Kc) := by
  have h0 := hpre.kLo
  have hsp := hpre.stk.sp
  have hW : (W K m).toNat = (rspOf m).toNat - (stack + K) := toNat_below hsp
  have hB : (winBase m 800 Kc).toNat = (rspOf m).toNat - (stack + Kc + 800) :=
    toNat_below (by omega)
  unfold Apart at h ⊢
  omega

/-- The frame is just above the window. -/
theorem frame_win (hpre : Pre K Kc m) :
    Apart (rspOf m - BitVec.ofNat 64 800) 808 (winBase m 800 Kc) (stack + Kc) := by
  have h0 := hpre.kLo
  have hsp := hpre.stk.sp
  have hB : (winBase m 800 Kc).toNat = (rspOf m).toNat - (stack + Kc + 800) :=
    toNat_below (by omega)
  have hF : (rspOf m - BitVec.ofNat 64 800).toNat = (rspOf m).toNat - 800 := toNat_below (by omega)
  unfold Apart
  omega

/-- **The entry as views**: the frame, the result's slot and the stack arguments separated cells. -/
theorem entryA {k : Nat} (hpre : Pre K Kc m) :
    At2H k m 800 (allocO m 800 Kc) cE (fun _ _ => True) (entryAGv 18 m 800 8 (exG m)) ⟨m, Host.addrOf k⟩ := by
  have hb := bSep hpre
  have hS : X86.Auto.V.Sep m.dmem (entryCellsGV 18 (exG m) m 800 8 [(5, 64), (18, 16)]) [(sv m, 24)] := by
    rw [entryCells_eq]
    exact hb.sub2 [1, 2, 3] [4] (by match_cells) (.cons ⟨(sv m, 24), rfl, wi_refl _⟩ .nil) (by decide) (by decide)
  have hr : ∀ c ∈ entryCellsGV 18 (exG m) m 800 8 [(5, 64), (18, 16)], Apart c.1 c.2 base size := fun c hc =>
    hS.reg c (List.mem_append_left _ hc)
  unfold cE
  refine At2H.entryVGV (r := 2) (n := 2) (sz := 16) (by decide) (exG_ok m) (by decide) (by decide) rfl hS
    (by simp [regs]) ?_ ?_
  · intro c hc o ho
    simp only [allocO, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · have hc' : c ∈ entryCellsGV 18 (exG m) m 800 8 [(5, 64), (18, 16)] := hc
      rw [entryCells_eq] at hc'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
      rcases hc' with rfl | rfl | rfl
      · exact frame_win hpre
      · exact apWin hpre ((wr_ap hpre (i := 0) (j := 1) (by omega) (by omega) (by omega)).apart
          (by show 0 < 64; omega) (by show 0 < stack + K + 8; omega))
      · exact apWin hpre ((wr_ap hpre (i := 1) (j := 2) (by omega) (by omega) (by omega)).apart
          (by show 0 < stack + K + 8; omega) (by show 0 < 16; omega)).symm
    · exact hr c hc
  · intro x hx
    simp only [allocO, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hb.nw _ (by simp)
    · exact base_nw


/-- **The entry with `sums`' header as the heap range** (cut `k1`). -/
theorem entryK {k : Nat} (hpre : Pre K Kc m) :
    At2H k m 800 (allocO m 800 Kc) k1 (fun _ _ => True) (entryAGv 18 m 800 8 (exG m)) ⟨m, Host.addrOf k⟩ := by
  have hb := bSep hpre
  have hA := entryA (k := k) hpre
  have hSe : X86.Auto.V.Sep m.dmem (entryCellsGV 18 (exG m) m 800 8 [(5, 64), (18, 16)]) [(sv m, 24)] := by
    rw [entryCells_eq]
    exact hb.sub2 [1, 2, 3] [4] (by match_cells) (.cons ⟨(sv m, 24), rfl, wi_refl _⟩ .nil) (by decide) (by decide)
  have hv20 : entryAGv 18 m 800 8 (exG m) 20 = sv m := by
    simp [entryAGv, exG]
  have hreg : (cE.envAt k (entryAGv 18 m 800 8 (exG m)) m).regions =
      entryCellsGV 18 (exG m) m 800 8 [(5, 64), (18, 16)] := by
    unfold cE
    exact entry_regionsGV
  have hnw := hb.nw (sv m, 24) (by simp)
  have hh : cE.heap = [] := by unfold cE; rfl
  have hhr : cE.hregs = [] := by unfold cE; rfl
  have h13 := (wr_ap hpre (i := 1) (j := 3) (by omega) (by omega) (by omega)).apart
    (by show 0 < stack + K + 8; omega) (by show 0 < 24; omega)
  have key : k1 = { cE with heap := cE.heap ++ [X86.Auto.ADS.hS], hregs := [] } := by decide +kernel
  rw [key]
  have := At2H.addHeap hA (A := cE) hhr (e := X86.Auto.ADS.hS) (x := sv m) (l := 24) ?_ hnw (hb.map (sv m, 24) (by
    simp))
    ?_ ?_ ?_ (P' := fun _ _ => True) trivial
  · exact this
  · show ((Sym.var 20).eval _, ((Sym.lit 24).eval _).toNat) = _
    rw [ev_var, vars_envAt, hv20]
    rfl
  · intro _ o ho
    simp only [allocO, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · exact apWin hpre h13.symm
    · exact (hb.reg (sv m, 24) (by simp))
  · intro y hy
    simp [Cut2H.H, heapOf, hh] at hy
  · intro r b n hb'
    have hb'' : (cE.envAt k (entryAGv 18 m 800 8 (exG m)) m).regions[r]? = some (b, n) := hb'
    rw [hreg] at hb''
    have hmem := List.mem_of_getElem? hb''
    exact hSe.ro _ hmem (sv m, 24) (by simp)


/-- `sums`' block does not wrap. -/
theorem sblk_nw (hpre : Pre K Kc m) : NoWrap (sBlk m).1 (sBlk m).2 := by
  have hc := hpre.sVec.capOk
  by_cases h0 : capAt m.dmem (sv m) = 0
  · have : (sBlk m).2 = 0 := by
      show blkAt m.dmem (sv m) 16 = 0
      unfold blkAt
      simp [h0]
    unfold NoWrap
    rw [this]
    have := (sBlk m).1.isLt
    omega
  · obtain ⟨-, -, -, hn, -⟩ := hpre.sVec.own h0
    have : (sBlk m).2 = capAt m.dmem (sv m) * 16 := by
      show blkAt m.dmem (sv m) 16 = _
      unfold blkAt
      simp [h0]
    rw [this]
    exact hn


omit [XHostV] [AllocModel] in
/-- Cut `k1` is the entry plus the header. -/
theorem k1_eq : k1 = { cE with heap := cE.heap ++ [X86.Auto.ADS.hS], hregs := [] } := by decide +kernel

omit [AllocModel] in
/-- Cut `k1`'s regions at the entry. -/
theorem regions_k1 {k : Nat} :
    (k1.envAt k (entryAGv 18 m 800 8 (exG m)) m).regions =
      entryCellsGV 18 (exG m) m 800 8 [(5, 64), (18, 16)] := by
  rw [k1_eq]
  show (cE.envAt k (entryAGv 18 m 800 8 (exG m)) m).regions = _
  unfold cE
  exact entry_regionsGV

/-- The frame lies in the stack cell. -/
theorem frame_wi (hpre : Pre K Kc m) :
    Wi (rspOf m - BitVec.ofNat 64 800, 808) (W K m, stack + K + 8) := by
  have h0 := hpre.kLo
  have hsp := hpre.stk.sp
  have hW : (W K m).toNat = (rspOf m).toNat - (stack + K) := toNat_below hsp
  have hF : (rspOf m - BitVec.ofNat 64 800).toNat = (rspOf m).toNat - 800 := toNat_below (by omega)
  show (W K m).toNat ≤ (rspOf m - BitVec.ofNat 64 800).toNat ∧
    (rspOf m - BitVec.ofNat 64 800).toNat + 808 ≤ (W K m).toNat + (stack + K + 8)
  omega

/-- **The entry over `sums`' block erased**, its bytes the outer ranges `J`. -/
theorem entryE {k : Nat} (hpre : Pre K Kc m) :
    ∃ J, J1 (E0 m) J ∧ At2H k (E0 m) 800 (OA Kc m ++ J) k1 (fun _ _ => True) (entryAGv 18 m 800 8 (exG m))
      ⟨m, Host.addrOf k⟩ := by
  have hA := entryK (k := k) hpre
  have hnx := sblk_nw hpre
  have hsb : ∀ i < 4, Ap ((wrL K m).getD i (0, 0)) (sBlk m) := fun i hi =>
    wr_ap hpre (j := 4) (by omega) (by omega) hi
  have hWnw := hpre.stk.wNw
  have hsp := hpre.stk.sp
  have h0 := hpre.kLo
  have hW : (W K m).toNat = (rspOf m).toNat - (stack + K) := toNat_below hsp
  have hv20 : entryAGv 18 m 800 8 (exG m) 20 = sv m := by simp [entryAGv, exG]
  refine ⟨xJ m (XB m), J1.xJ, At2H.erase (X := XB m) hA ?_ ?_ ?_⟩
  · intro r b n hb a ha hx
    have hb' : (k1.envAt k (entryAGv 18 m 800 8 (exG m)) m).regions[r]? = some (b, n) := hb
    rw [regions_k1, entryCells_eq] at hb'
    have hmem := List.mem_of_getElem? hb'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
    · exact not_in_ap (hsb 1 (by omega)) hWnw hnx (in_wi (frame_wi hpre) hWnw ha) hx
    · exact not_in_ap (hsb 0 (by omega)) hpre.oNw hnx ha hx
    · exact not_in_ap (hsb 2 (by omega)) hpre.aNw hnx ha hx
  · intro i hi hx
    have hi' : In (W K m, stack + K + 8) (rspOf m + BitVec.ofNat 64 i) := by
      show InRange _ _ _
      rw [inRange_iff hWnw, toNat_add_ofNat _ _ (by have := hpre.aLt; omega)]
      omega
    exact not_in_ap (hsb 1 (by omega)) hWnw hnx hi' hx
  · intro x hx a ha hxa
    have hh : k1.heap = [X86.Auto.ADS.hS] := by
      rw [k1_eq]
      show cE.heap ++ _ = _
      unfold cE
      rfl
    have hx' : x ∈ heapOf k1.heap (k1.envAt k (entryAGv 18 m 800 8 (exG m)) m) := hx
    rw [hh] at hx'
    simp only [heapOf, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx'
    have hx2 : x = (sv m, 24) := by
      rw [hx']
      show ((Sym.var 20).eval _, ((Sym.lit 24).eval _).toNat) = _
      rw [ev_var, vars_envAt, hv20]
      rfl
    subst hx2
    exact not_in_ap (hsb 3 (by omega)) hpre.sNw hnx ha hxa

end

end

end X86.Auto.ADS
