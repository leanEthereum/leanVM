module

public import X86.Auto.ETabMC
public meta import X86.Auto.ETabWalks
public meta import X86.Sym

/-!
# `multilinear::eq_table`: dropping `high` and `low`

Each block is first taken from the outer ranges into a heap range of its cut (`At2H.outToHeap`: its pointer and size
read from its header in the frame, `eH`/`eL`), then freed by `At2H.callFree` with libc's `free`. What a free keeps
(`freeKeep`): every byte outside the block, the registry, the window below the frame and the return slot.
-/

namespace X86.Auto.ETab

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit
  X86.Code.F.Multilinear_eq_table_522dbc3e
open X86.Pilot.EqTableSerial (El mulEl eqT TblAt rP nOf rV lenOf szOf)
open X86.Pilot.EqTab (eqTab Z K Tbl)

@[expose] public section

section
variable [XHostV] [AllocModel] {k D : Nat} {m : MachineData}

/-- **What a free keeps**: from the cut `d` (its leaf writing the return slot alone) to after `free`, every byte
outside the block, the registry and the window below the frame (with the return slot). -/
theorem freeKeep (hpre : Pre D m) {d d1 d2 : MachineData} (heq : SameOutside d.dmem d1.dmem (InRange (Fb m) 8))
    (hrs : rspOf d1 = Fb m) {x : BitVec 64} {l : Nat}
    (hfr : SameOutside d1.dmem d2.dmem fun q =>
      InRange x l q ∨ InRange base size q ∨ InRange (Alloc.win d1) stack q)
    {a : BitVec 64} (h1 : ¬ InRange x l a) (h2 : ¬ InRange base size a)
    (h3 : ¬ ((K D m).toNat ≤ a.toNat ∧ a.toNat < (rspOf m).toNat - 88)) : d2.dmem.get? a = d.dmem.get? a := by
  have h := hpre.old
  have hz := h.sp
  have hw := h.wNw
  unfold NoWrap at hw
  have hzs : stack + D + 176 ≤ Z D (nOf m) := by unfold Z; omega
  have hK : (K D m).toNat = (rspOf m).toNat - Z D (nOf m) := toNat_below hz
  have hFb : (Fb m).toNat = (rspOf m).toNat - 96 := toNat_below (by omega)
  have hW : (Alloc.win d1).toNat = (rspOf m).toNat - 96 - stack := by
    unfold Alloc.win; rw [hrs, toNat_below (by omega), hFb]
  refine (hfr a fun hx => ?_).trans (heq a fun hx => h3 ?_)
  · rcases hx with hx | hx | hx
    · exact h1 hx
    · exact h2 hx
    · have := (inRange_iff (by omega)).mp hx
      exact h3 (by omega)
  · have := (inRange_iff (by omega)).mp hx
    omega

/-- The frame and the return address, data memory at the entry. -/
theorem frMap (hpre : Pre D m) : Mapped m.dmem (Fb m) 104 := fun i hi => by
  have h := hpre.old
  have hz := h.sp
  have hw := h.wNw
  unfold NoWrap at hw
  have hzs : stack + D + 176 ≤ Z D (nOf m) := by unfold Z; omega
  have hK : (K D m).toNat = (rspOf m).toNat - Z D (nOf m) := toNat_below hz
  have hFb : (Fb m).toNat = (rspOf m).toNat - 96 := toNat_below (by omega)
  exact winByte hpre (by rw [toNat_add_ofNat _ _ (by omega)]; omega) (by rw [toNat_add_ofNat _ _ (by omega)]; omega)

open Classical in
/-- **A block of the outer ranges as the cut's heap range** (`At2H.outToHeap`): fresh at the entry, its pointer and
size what `e` evaluates to. -/
theorem toHeap (hpre : Pre D m) {J : List (BitVec 64 × Nat)} (hJ : J1 m J) {A : Cut2H}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m 96 (Ow D m ++ J) A P g st) (hh : A.heap = []) (hr : A.hregs = [])
    (hrs : A.rs = [(17, 104), (5, 24)]) {e : Sym × Sym} {x : BitVec 64} {l : Nat}
    (he : (e.1.eval (A.envAt k g st.data), (e.2.eval (A.envAt k g st.data)).toNat) = (x, l))
    (hx : Alloc.Fresh m.dmem st.data.dmem x l) (hl : 0 < l) :
    At2H k m 96 (Ow D m ++ J.filter fun (o : BitVec 64 × Nat) => decide (Apart x l o.1 o.2))
      { A with heap := A.heap ++ [e], hregs := [] }
      P g st := by
  refine At2H.outToHeap hA hr hJ.2 he hx.1 hx.2.2.1 (fun _ o ho => ?_) (fun y hy => ?_) (fun r b n hb => ?_) hA.p
  · simp only [allocO, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · exact (apartNone (win hpre).map hx.2.1 (by unfold cw; omega) hl).symm
    · exact hx.2.2.2
  · simp [Cut2H.H, heapOf, hh] at hy
  · rw [Cut.regions_get, hrs] at hb
    rcases r with _ | _ | r
    · simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [Fixed.frame hA.fixed]
      exact sep_fresh (frMap hpre) hx.2.1
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [Fixed.rdi hA.fixed]
      exact sep_fresh hpre.old.oMap hx.2.1
    · simp at hb

omit [XHostV] [AllocModel] in
/-- `J1` of a sublist. -/
theorem J1.filter {J : List (BitVec 64 × Nat)} (hJ : J1 m J) (p : BitVec 64 × Nat → Bool) : J1 m (J.filter p) :=
  ⟨fun o ho => hJ.1 o (List.mem_filter.mp ho).1, fun o ho => hJ.2 o (List.mem_filter.mp ho).1⟩

omit [XHostV] in
open Classical in
/-- `JAll` after a free of `[x, x + l)`: every other byte as at the cut. -/
theorem jallFree {J : List (BitVec 64 × Nat)} (hJ : J1 m J) {d d2 : DataMem} (hJa : JAll m J d) {x : BitVec 64}
    {l : Nat} (hnw : NoWrap x l) (hg : ∀ i < l, d2.get? (x + BitVec.ofNat 64 i) = none)
    (hk : ∀ a, m.dmem.get? a = none → ¬ InRange x l a → ¬ InRange base size a → d2.get? a = d.get? a) :
    JAll m (J.filter fun (o : BitVec 64 × Nat) => decide (Apart x l o.1 o.2)) d2 := fun a h0 hs hb => by
  by_cases hx : InRange x l a
  · have h' := (inRange_iff hnw).mp hx
    obtain ⟨i, hi, rfl⟩ := addr_of_range h'.1 h'.2
    rw [hg i hi] at hs
    cases hs
  · obtain ⟨o, ho, ha⟩ := hJa a h0 (by rw [← hk a h0 hx hb]; exact hs) hb
    refine ⟨o, List.mem_filter.mpr ⟨ho, decide_eq_true ?_⟩, ha⟩
    have h1 := hJ.2 o ho
    rw [h1] at ha
    have : a = o.1 := by unfold InRange at ha; bv_omega
    subst this
    unfold NoWrap at hnw
    unfold Apart
    rw [h1]
    rcases Nat.lt_or_ge o.1.toNat x.toNat with h2 | h2
    · exact .inr (by omega)
    · rcases Nat.lt_or_ge o.1.toNat (x.toNat + l) with h3 | h3
      · exact absurd ((inRange_iff hnw).mpr ⟨h2, h3⟩) hx
      · exact .inl h3

open Classical in
/-- **`high` dropped**: `free(high.ptr)`, back at `cS`. -/
theorem frHStep (hp : Placed code k) (hlibc : Alloc.Libc) (hpre : Pre D m) {J : List (BitVec 64 × Nat)}
    {g : Nat → BitVec 64} {st : MachineState} (hJ : J1 m J) (hJa : JAll m J st.data.dmem)
    (hA : At2H k m 96 (Ow D m ++ J) cC (InvC m) g st) :
    Eventually (stepX) (fun st2 => ∃ J' g', J1 m J' ∧ JAll m J' st2.data.dmem ∧
      At2H k m 96 (Ow D m ++ J') cS (InvS m) g' st2) st := by
  obtain ⟨⟨h18, h19, h16⟩, q, hh, o, hL, hH, hO, hqh, hoq, hoh, hR⟩ := id hA.p
  have h := hpre.old
  have hz := h.sp
  have hwn := h.wNw
  unfold NoWrap at hwn
  have hzs : 112 + stack + D + 176 ≤ Z D (nOf m) := by unfold Z; omega
  have hK : (K D m).toNat = (rspOf m).toNat - Z D (nOf m) := toNat_below hz
  have hFb : (Fb m).toNat = (rspOf m).toNat - 96 := toNat_below (by omega)
  have hhp : 0 < hn m := Nat.two_pow_pos _
  have hn58 := h.n58
  have hhl : hn m < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hb0 : (cC.envAt k g st.data).regions[0]? = some (g 17, 104) := by
    show (cC.regions g)[0]? = _
    rw [Cut.regions_get]
    rfl
  have hg17 : g 17 = Fb m := Fixed.frame hA.fixed
  have hfm : Mapped st.data.dmem (g 17) 104 := hA.wf.mapped 0 _ _ hb0
  have hw40 : word st.data.dmem (g 17 + BitVec.ofNat 64 40) = hh := by
    rw [hg17]
    have := hH.hd.2.1
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at this
  have hw32 : word st.data.dmem (g 17 + BitVec.ofNat 64 32) = BitVec.ofNat 64 (hn m) := by
    rw [hg17]; exact hH.hd.1
  have he : (eH.1.eval (cC.envAt k g st.data), (eH.2.eval (cC.envAt k g st.data)).toNat) = (hh, 16 * hn m) := by
    unfold eH
    rw [ev_load hb0 hfm (by omega), hw40, ev_bin, ev_load hb0 hfm (by omega), hw32, ev_lit, ap_mul]
    congr 1
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have : 16 * hn m ≤ 2 ^ 62 := by unfold hn; exact EqTableSerial.pow_lt (by omega)
    rw [Nat.mod_eq_of_lt hhl, Nat.mod_eq_of_lt (by decide : 16 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    omega
  have hA' := toHeap hpre hJ hA (by decide +kernel) (by decide +kernel) (by decide +kernel) he hH.b.fr (by omega)
  refine At2H.walk hp hA' wC (by walk_ret) ⟨fun st' hl => leafNo (fun hc => ?_) st' hl, fun st1 hl => ?_, trivial⟩
  · have h1 : _ = _ := hc.1
    simp only [sev_cmp, ev_load hb0 hfm (by omega : 32 + 8 ≤ 104), ev_lit, cmp_eq, hw32, beq_iff_eq] at h1
    have := congrArg BitVec.toNat h1
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hhl] at this
    omega
  · have hm := hl.1
    obtain ⟨hK0, hWm, hWn, hWg, hWo⟩ := At2H.winJ hA' (win hpre) hm fcH (K := stack) (by unfold cw; omega)
    have hdi : reg st1.data .rdi = hh :=
      (hm.regs .rdi (.load 0 40 8) (by decide +kernel)).trans (by rw [ev_load hb0 hfm (by omega), hw40])
    have heq := leafKeep hA' (by decide +kernel) hm (by decide +kernel)
    have hrs : rspOf st1.data = Fb m := (hm.regs .rsp (.ptr 0 (0 : Nat)) (by decide +kernel)).trans
      (by rw [ev_frA hA' (by decide +kernel) 0]; exact BitVec.add_zero _)
    have hb := base_nw (self := ‹AllocModel›)
    unfold NoWrap at hb
    have hwg := h.wG
    unfold Apart at hwg
    have hl1 : live st1.data.dmem = live st.data.dmem := live_congr fun i hi => heq _ fun hx' => by
      have := (inRange_iff (by omega)).mp hx'
      rw [toNat_add_ofNat _ _ (by omega)] at this
      omega
    have hwm : Mapped m.dmem (K D m) (Z D (nOf m) - 88) := mapped_sub h.wMap h.wNw (Nat.le_refl _) (by omega)
    have hn16 : 0 < 16 * hn m := by omega
    -- `high`'s bytes at the call, the free's precondition
    have hfresh : ∀ a, m.dmem.get? a = none → ¬ InRange (Fb m) 8 a := fun a h0 h' => by
      have := (inRange_iff (by omega)).mp h'
      have := winByte hpre (a := a) (by omega) (by omega)
      rw [h0] at this
      cases this
    have hm1 : Mapped st1.data.dmem hh (16 * hn m) := fun i hi => by
      rw [heq _ (hfresh _ (hH.b.fr.2.1 i hi))]
      exact hH.b.fr.2.2.1 i hi
    have hW1 : (Alloc.win st1.data).toNat = (rspOf m).toNat - 96 - stack := by
      unfold Alloc.win; rw [hrs, toNat_below (by omega), hFb]
    have hwin1 : Mapped m.dmem (Alloc.win st1.data) (stack + 8) := fun i hi =>
      winByte hpre (by rw [toNat_add_ofNat _ _ (by omega), hW1]; omega)
        (by rw [toNat_add_ofNat _ _ (by omega), hW1]; omega)
    have hH0 : ({ cC with heap := cC.heap ++ [eH], hregs := [] } : Cut2H).H k g st.data = [(hh, 16 * hn m)] := by
      show heapOf (cC.heap ++ [eH]) (cC.envAt k g st.data) = _
      rw [show cC.heap = [] by decide +kernel]
      simp only [heapOf, List.nil_append, List.map_cons, List.map_nil]
      rw [he]
    refine (At2H.callFree hA' hm hl.2.2 hlibc.free (P' := fun g' d => InvS m g' d ∧
        JAll m (J.filter fun (o : BitVec 64 × Nat) => decide (Apart hh (16 * hn m) o.1 o.2)) d.dmem)
      ⟨⟨hK0, hWm, hWn, hWg, (hm.df.trans hA'.df).trans h.df⟩, .inr ⟨16 * hn m, by
        rw [hdi]; exact ⟨by rw [hl1]; exact hH.b.lv, hm1, hH.b.fr.1, hH.b.fr.2.2.2,
          (apartNone hwin1 hH.b.fr.2.1 (by omega) hn16).symm⟩⟩⟩ rfl frH2 (by rw [hH0]; rfl)
      fun st2 hq => ?_).mono fun st2 h' => ⟨_, _, J1.filter hJ _, h'.p.2, At2H.mapP h' fun hp' => hp'.1⟩
    obtain ⟨-, hq2⟩ := hq
    rw [hdi] at hq2
    obtain ⟨hnone, hlive, hkeep, hfr, hsv⟩ := hq2 _ (by rw [hl1]; exact hH.b.lv) hH.b.ne
    -- what the free keeps
    have hkR : ∀ (y : BitVec 64) (len : Nat), NoWrap y len → Apart y len hh (16 * hn m) →
        Apart y len base size →
        Apart y len (K D m) (Z D (nOf m) - 88) → ∀ i < len,
          st2.data.dmem.get? (y + BitVec.ofNat 64 i) = st.data.dmem.get? (y + BitVec.ofNat 64 i) :=
      fun y len hyn h1 h2 h3 i hi => by
        have hin := DispatchKit.inRange_self hyn hi
        refine freeKeep hpre heq hrs hfr (fun h' => not_in_apart hyn hH.b.fr.1 h1 hin h')
          (fun h' => not_in_apart hyn base_nw h2 hin h') fun ⟨h4, h5⟩ => ?_
        have := (inRange_iff hyn).mp hin
        unfold Apart at h3
        omega
    have hkW : ∀ (y : BitVec 64) (len : Nat), NoWrap y len → Apart y len hh (16 * hn m) →
        Apart y len base size →
        Apart y len (K D m) (Z D (nOf m) - 88) → ∀ o, o + 8 ≤ len →
          word st2.data.dmem (y + BitVec.ofNat 64 o) = word st.data.dmem (y + BitVec.ofNat 64 o) :=
      fun y len hyn h1 h2 h3 o ho => word_congr fun i hi => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hkR y len hyn h1 h2 h3 (o + i) (by omega)
    have hkB : ∀ (x : BitVec 64) (N : Nat), Alloc.Fresh m.dmem st.data.dmem x N → 0 < N →
        Apart x N hh (16 * hn m) →
        (∀ o, o + 8 ≤ N →
          word st2.data.dmem (x + BitVec.ofNat 64 o) = word st.data.dmem (x + BitVec.ofNat 64 o)) ∧
        Mapped st2.data.dmem x N := fun x N hx hN h1 => by
      have h3 := (apartNone hwm hx.2.1 (by omega) hN).symm
      refine ⟨hkW x N hx.1 h1 hx.2.2.2 h3, fun i hi => ?_⟩
      rw [hkR x N hx.1 h1 hx.2.2.2 h3 i hi]
      exact hx.2.2.1 i hi
    have hTb : ∀ (x : BitVec 64) (N : Nat) (f : Nat → El), Alloc.Fresh m.dmem st.data.dmem x (16 * N) → 0 < N →
        Apart x (16 * N) hh (16 * hn m) → TblAt st.data.dmem x f N → TblAt st2.data.dmem x f N :=
      fun x N f hx hN h1 ht j hj => by
        have e : x + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 8 = x + BitVec.ofNat 64 (16 * j + 8) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        have hk := (hkB x _ hx (by omega) h1).1
        rw [e, hk _ (by omega), hk _ (by omega), ← e]
        exact ht j hj
    have hqF := hkB q _ hL.b.fr (by omega) hqh
    have hoF := hkB o _ hO.b.fr (by unfold szOf lenOf; have := Nat.two_pow_pos (nOf m); omega) hoh
    have hfrA : Apart (Fb m + BitVec.ofNat 64 8) 24 hh (16 * hn m) := apartNone (fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact frMap hpre _ (by omega)) hH.b.fr.2.1 (by omega) hn16
    have hfrW := hkW (Fb m + BitVec.ofNat 64 8) 24 (by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega) hfrA
      (by unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega)
      (by unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega)
    have hoW := hkW (EqTableSerial.outOf m) 24 h.oNw (apartNone h.oMap hH.b.fr.2.1 (by omega) hn16) h.oG
      (apart_in h.oW (Nat.le_refl _) (by omega))
    refine ⟨⟨hfr.mono fun a ha => ?_, hsv.1, hsv.2.1, hsv.2.2, hnone, hH.b.fr.2.1⟩,
      aliases_var (by decide +kernel) _ _ _, ⟨⟨?_, ?_, h16⟩, q, o,
        ⟨⟨hL.b.ne, hL.b.al, ⟨hL.b.fr.1, hL.b.fr.2.1, hqF.2, hL.b.fr.2.2.2⟩,
          by rw [hkeep q (fun he' => by rw [he'] at hqh; unfold Apart at hqh; omega), hl1]; exact hL.b.lv,
          hL.b.was⟩, ?_, hTb q 1024 _ hL.b.fr (by omega) hqh hL.t⟩,
        ⟨⟨hO.b.ne, hO.b.al, ⟨hO.b.fr.1, hO.b.fr.2.1, hoF.2, hO.b.fr.2.2.2⟩,
          by rw [hkeep o (fun he' => by
            rw [he'] at hoh; unfold Apart at hoh; unfold szOf lenOf at hoh; have := Nat.two_pow_pos (nOf m); omega),
            hl1]; exact hO.b.lv, hO.b.was⟩, ?_, ?_⟩,
        hoq, fun p hp => ?_⟩,
      jallFree hJ hJa hH.b.fr.1 hnone fun a h0 hx' hb' => freeKeep hpre heq hrs hfr hx' hb' fun ⟨h4, h5⟩ => by
        have := winByte hpre (a := a) h4 (by omega)
        rw [h0] at this
        cases this⟩
    · rcases ha with ha | ha | ha
      · exact .inr (.inr ha)
      · exact .inr (.inl ⟨(base, size), List.mem_append_left _ (by simp [allocO]), ha⟩)
      · obtain ⟨o', ho', h'⟩ := hWo a ha
        exact .inr (.inl ⟨o', List.mem_append_left _ ho', h'⟩)
    · auto_ghosts
      exact h18
    · auto_ghosts
      exact h19
    · obtain ⟨e1, e2, e3⟩ := hL.hd
      refine ⟨?_, by rw [hfrW 8 (by omega)]; exact e2, by rw [hfrW 16 (by omega)]; exact e3⟩
      have := hfrW 0 (by omega)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
      rw [this]
      exact e1
    · obtain ⟨e1, e2, e3⟩ := hO.hd
      refine ⟨?_, by rw [hoW 8 (by omega)]; exact e2, by rw [hoW 16 (by omega)]; exact e3⟩
      have := hoW 0 (by omega)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
      rw [this]
      exact e1
    · exact hTb o (lenOf m) _ hO.b.fr (Nat.two_pow_pos _) hoh hO.t
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hp
      by_cases hph : p = hh
      · rw [hph, hH.b.was]
        exact hlive
      · rw [hkeep p hph, hl1, hR p (by simp [hp.1, hph, hp.2])]


open Classical in
/-- **`low` dropped**: `free(low.ptr)`, back at `cF`. -/
theorem frLStep (hp : Placed code k) (hlibc : Alloc.Libc) (hpre : Pre D m) {J : List (BitVec 64 × Nat)}
    {g : Nat → BitVec 64} {st : MachineState} (hJ : J1 m J) (hJa : JAll m J st.data.dmem)
    (hA : At2H k m 96 (Ow D m ++ J) cS (InvS m) g st) :
    Eventually (stepX) (fun st2 => ∃ J' g', J1 m J' ∧ JAll m J' st2.data.dmem ∧
      At2H k m 96 (Ow D m ++ J') cF (InvF m) g' st2) st := by
  obtain ⟨⟨h18, h19, h16⟩, q, o, hL, hO, hoq, hR⟩ := id hA.p
  have h := hpre.old
  have hz := h.sp
  have hwn := h.wNw
  unfold NoWrap at hwn
  have hzs : 112 + stack + D + 176 ≤ Z D (nOf m) := by unfold Z; omega
  have hK : (K D m).toNat = (rspOf m).toNat - Z D (nOf m) := toNat_below hz
  have hFb : (Fb m).toNat = (rspOf m).toNat - 96 := toNat_below (by omega)
  have hhp : 0 < hn m := Nat.two_pow_pos _
  have hn58 := h.n58
  have hhl : hn m < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hb0 : (cS.envAt k g st.data).regions[0]? = some (g 17, 104) := by
    show (cS.regions g)[0]? = _
    rw [Cut.regions_get]
    rfl
  have hg17 : g 17 = Fb m := Fixed.frame hA.fixed
  have hfm : Mapped st.data.dmem (g 17) 104 := hA.wf.mapped 0 _ _ hb0
  have hw16 : word st.data.dmem (g 17 + BitVec.ofNat 64 16) = q := by
    rw [hg17]
    have := hL.hd.2.1
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at this
  have hw8 : word st.data.dmem (g 17 + BitVec.ofNat 64 8) = BitVec.ofNat 64 1024 := by
    rw [hg17]; exact hL.hd.1
  have he : (eL.1.eval (cS.envAt k g st.data), (eL.2.eval (cS.envAt k g st.data)).toNat) = (q, 16384) := by
    unfold eL
    rw [ev_load hb0 hfm (by omega), hw16, ev_lit]
    rfl
  have hA' := toHeap hpre hJ hA (by decide +kernel) (by decide +kernel) (by decide +kernel) he hL.b.fr (by omega)
  refine At2H.walk hp hA' wS (by walk_ret) ⟨fun st' hl => leafNo (fun hc => ?_) st' hl, fun st1 hl => ?_, trivial⟩
  · have h1 : _ = _ := hc.1
    simp only [sev_cmp, ev_load hb0 hfm (by omega : 8 + 8 ≤ 104), ev_lit, cmp_eq, hw8, beq_iff_eq] at h1
    have := congrArg BitVec.toNat h1
    simp at this
  · have hm := hl.1
    obtain ⟨hK0, hWm, hWn, hWg, hWo⟩ := At2H.winJ hA' (win hpre) hm fcL (K := stack) (by unfold cw; omega)
    have hdi : reg st1.data .rdi = q :=
      (hm.regs .rdi (.load 0 16 8) (by decide +kernel)).trans (by rw [ev_load hb0 hfm (by omega), hw16])
    have heq := leafKeep hA' (by decide +kernel) hm (by decide +kernel)
    have hrs : rspOf st1.data = Fb m := (hm.regs .rsp (.ptr 0 (0 : Nat)) (by decide +kernel)).trans
      (by rw [ev_frA hA' (by decide +kernel) 0]; exact BitVec.add_zero _)
    have hb := base_nw (self := ‹AllocModel›)
    unfold NoWrap at hb
    have hwg := h.wG
    unfold Apart at hwg
    have hl1 : live st1.data.dmem = live st.data.dmem := live_congr fun i hi => heq _ fun hx' => by
      have := (inRange_iff (by omega)).mp hx'
      rw [toNat_add_ofNat _ _ (by omega)] at this
      omega
    have hwm : Mapped m.dmem (K D m) (Z D (nOf m) - 88) := mapped_sub h.wMap h.wNw (Nat.le_refl _) (by omega)
    have hn16 : 0 < 16384 := by omega
    -- `high`'s bytes at the call, the free's precondition
    have hfresh : ∀ a, m.dmem.get? a = none → ¬ InRange (Fb m) 8 a := fun a h0 h' => by
      have := (inRange_iff (by omega)).mp h'
      have := winByte hpre (a := a) (by omega) (by omega)
      rw [h0] at this
      cases this
    have hm1 : Mapped st1.data.dmem q 16384 := fun i hi => by
      rw [heq _ (hfresh _ (hL.b.fr.2.1 i hi))]
      exact hL.b.fr.2.2.1 i hi
    have hW1 : (Alloc.win st1.data).toNat = (rspOf m).toNat - 96 - stack := by
      unfold Alloc.win; rw [hrs, toNat_below (by omega), hFb]
    have hwin1 : Mapped m.dmem (Alloc.win st1.data) (stack + 8) := fun i hi =>
      winByte hpre (by rw [toNat_add_ofNat _ _ (by omega), hW1]; omega)
        (by rw [toNat_add_ofNat _ _ (by omega), hW1]; omega)
    have hH0 : ({ cS with heap := cS.heap ++ [eL], hregs := [] } : Cut2H).H k g st.data = [(q, 16384)] := by
      show heapOf (cS.heap ++ [eL]) (cS.envAt k g st.data) = _
      rw [show cS.heap = [] by decide +kernel]
      simp only [heapOf, List.nil_append, List.map_cons, List.map_nil]
      rw [he]
    refine (At2H.callFree hA' hm hl.2.2 hlibc.free (P' := fun g' d => InvF m g' d ∧
        JAll m (J.filter fun (o : BitVec 64 × Nat) => decide (Apart q 16384 o.1 o.2)) d.dmem)
      ⟨⟨hK0, hWm, hWn, hWg, (hm.df.trans hA'.df).trans h.df⟩, .inr ⟨16384, by
        rw [hdi]; exact ⟨by rw [hl1]; exact hL.b.lv, hm1, hL.b.fr.1, hL.b.fr.2.2.2,
          (apartNone hwin1 hL.b.fr.2.1 (by omega) hn16).symm⟩⟩⟩ rfl frL2 (by rw [hH0]; rfl)
      fun st2 hq => ?_).mono fun st2 h' => ⟨_, _, J1.filter hJ _, h'.p.2, At2H.mapP h' fun hp' => hp'.1⟩
    obtain ⟨-, hq2⟩ := hq
    rw [hdi] at hq2
    obtain ⟨hnone, hlive, hkeep, hfr, hsv⟩ := hq2 _ (by rw [hl1]; exact hL.b.lv) hL.b.ne
    -- what the free keeps
    have hkR : ∀ (y : BitVec 64) (len : Nat), NoWrap y len → Apart y len q 16384 → Apart y len base size →
        Apart y len (K D m) (Z D (nOf m) - 88) → ∀ i < len,
          st2.data.dmem.get? (y + BitVec.ofNat 64 i) = st.data.dmem.get? (y + BitVec.ofNat 64 i) :=
      fun y len hyn h1 h2 h3 i hi => by
        have hin := DispatchKit.inRange_self hyn hi
        refine freeKeep hpre heq hrs hfr (fun h' => not_in_apart hyn hL.b.fr.1 h1 hin h')
          (fun h' => not_in_apart hyn base_nw h2 hin h') fun ⟨h4, h5⟩ => ?_
        have := (inRange_iff hyn).mp hin
        unfold Apart at h3
        omega
    have hkW : ∀ (y : BitVec 64) (len : Nat), NoWrap y len → Apart y len q 16384 → Apart y len base size →
        Apart y len (K D m) (Z D (nOf m) - 88) → ∀ o, o + 8 ≤ len →
          word st2.data.dmem (y + BitVec.ofNat 64 o) = word st.data.dmem (y + BitVec.ofNat 64 o) :=
      fun y len hyn h1 h2 h3 o ho => word_congr fun i hi => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hkR y len hyn h1 h2 h3 (o + i) (by omega)
    have hkB : ∀ (x : BitVec 64) (N : Nat), Alloc.Fresh m.dmem st.data.dmem x N → 0 < N → Apart x N q 16384 →
        (∀ o, o + 8 ≤ N →
          word st2.data.dmem (x + BitVec.ofNat 64 o) = word st.data.dmem (x + BitVec.ofNat 64 o)) ∧
        Mapped st2.data.dmem x N := fun x N hx hN h1 => by
      have h3 := (apartNone hwm hx.2.1 (by omega) hN).symm
      refine ⟨hkW x N hx.1 h1 hx.2.2.2 h3, fun i hi => ?_⟩
      rw [hkR x N hx.1 h1 hx.2.2.2 h3 i hi]
      exact hx.2.2.1 i hi
    have hTb : ∀ (x : BitVec 64) (N : Nat) (f : Nat → El), Alloc.Fresh m.dmem st.data.dmem x (16 * N) → 0 < N →
        Apart x (16 * N) q 16384 → TblAt st.data.dmem x f N → TblAt st2.data.dmem x f N :=
      fun x N f hx hN h1 ht j hj => by
        have e : x + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 8 = x + BitVec.ofNat 64 (16 * j + 8) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        have hk := (hkB x _ hx (by omega) h1).1
        rw [e, hk _ (by omega), hk _ (by omega), ← e]
        exact ht j hj
    have hoF := hkB o _ hO.b.fr (by unfold szOf lenOf; have := Nat.two_pow_pos (nOf m); omega) hoq
    have hoW := hkW (EqTableSerial.outOf m) 24 h.oNw (apartNone h.oMap hL.b.fr.2.1 (by omega) hn16) h.oG
      (apart_in h.oW (Nat.le_refl _) (by omega))
    refine ⟨⟨hfr.mono fun a ha => ?_, hsv.1, hsv.2.1, hsv.2.2, hnone, hL.b.fr.2.1⟩,
      aliases_var (by decide +kernel) _ _ _, ⟨⟨?_, ?_, h16⟩, o,
        ⟨⟨hO.b.ne, hO.b.al, ⟨hO.b.fr.1, hO.b.fr.2.1, hoF.2, hO.b.fr.2.2.2⟩,
          by rw [hkeep o (fun he' => by
            rw [he'] at hoq; unfold Apart at hoq; unfold szOf lenOf at hoq; have := Nat.two_pow_pos (nOf m); omega),
            hl1]; exact hO.b.lv, hO.b.was⟩, ?_, ?_⟩, fun p hp => ?_⟩,
      jallFree hJ hJa hL.b.fr.1 hnone fun a h0 hx' hb' => freeKeep hpre heq hrs hfr hx' hb' fun ⟨h4, h5⟩ => by
        have := winByte hpre (a := a) h4 (by omega)
        rw [h0] at this
        cases this⟩
    · rcases ha with ha | ha | ha
      · exact .inr (.inr ha)
      · exact .inr (.inl ⟨(base, size), List.mem_append_left _ (by simp [allocO]), ha⟩)
      · obtain ⟨o', ho', h'⟩ := hWo a ha
        exact .inr (.inl ⟨o', List.mem_append_left _ ho', h'⟩)
    · auto_ghosts
      exact h18
    · auto_ghosts
      exact h19
    · obtain ⟨e1, e2, e3⟩ := hO.hd
      refine ⟨?_, by rw [hoW 8 (by omega)]; exact e2, by rw [hoW 16 (by omega)]; exact e3⟩
      have := hoW 0 (by omega)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
      rw [this]
      exact e1
    · exact hTb o (lenOf m) _ hO.b.fr (Nat.two_pow_pos _) hoq hO.t
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      by_cases hpq : p = q
      · rw [hpq, hL.b.was]
        exact hlive
      · rw [hkeep p hpq, hl1, hR p (by simp [hpq, hp])]
end

end

end X86.Auto.ETab
