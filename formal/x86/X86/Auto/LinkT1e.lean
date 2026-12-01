module

public import X86.Auto.LinkT1d
public import X86.Auto.ViewFn
public meta import X86.Auto.LinkTWalks

/-!
# `Mem::link` by autoproof, turn 1: turn 1, the last edge
Turn 0's steps again at turn 1's cuts (the same proofs, the named values' numbers 20 higher).
-/

namespace X86.Auto.Link

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ExecPages X86.Pilot.PushKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsCuts
open X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsLink X86.Pilot.PBits X86.Pilot.ExecScalarsRead
open X86.Pilot.ExecScalarsCongr X86.Code.F.Link_365d34c1 X86.Auto.LinkT

@[expose] public section

variable [AllocModel] [XHost] {k : Nat} {m : MachineData}

attribute [local irreducible] mOf

omit [AllocModel] [XHost] in
theorem yEq1 : cY1 = { cL1 with heap := cL1.heap ++ [(lsS 1, .lit 8)], hregs := [] } := rfl

omit [AllocModel] [XHost] in
theorem mEq1 : cM1 = { cN1 with heap := [(edS 1, .lit 8), (ciS 1, .lit 8)], hregs := [] } := rfl

omit [AllocModel] in
theorem hL1 {g : Nat → BitVec 64} {d : MachineData} :
    cL1.H k g d = [((edS 1).eval (cL1.envAt k g d), 8), ((ciS 1).eval (cL1.envAt k g d), 8)] := rfl

/-- A leaf at the join after the last edge's slot: the slot given back to the outer ranges. -/
theorem leafN1 {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState} (hJ : J1 (E0 m) J)
    (hC : At2H k (E0 m) 96 (OA m ++ J) cZ1 (IZ 1 m) g st)
    (hE : ∀ i < 8, (E0 m).dmem.get? (g 51 + BitVec.ofNat 64 i) = none) {cs : List (SBool × Bool)} {S S0 : SState}
    (hok : nextOkH [] cZ1 cN1 S0 = true) (hS : S = S0)
    (hx : ∀ st' : MachineState, (lsS 1).eval (cN1.envAt k (edgeG [] cZ1 cN1 S (cZ1.envAt k g st.data)) st'.data) =
      g 51)
    (hP : ∀ st' : MachineState, Match (cZ1.envAt k g st.data) S st'.data → CondsOk (cZ1.envAt k g st.data) cs →
      IM 1 m (edgeG [] cZ1 cN1 S (cZ1.envAt k g st.data)) st'.data) :
    ∀ st', Leaf.Holds (cZ1.envAt k g st.data) k ⟨cs, S, .at cN1.i⟩ st' →
      Eventually (stepX) (fun st => ∃ J, J1 (E0 m) J ∧ ∃ g, At2H k (E0 m) 96 (OA m ++ J) cM1 (IM 1 m) g st)
        st' := by
  subst hS
  refine leafToH hC hok fun st' hm hc => ⟨fun q hq => ?_, hP st' hm hc, fun hB => ?_⟩
  · rw [show cN1.hregs = [] from rfl] at hq
    cases hq
  have hD := At2H.heapToOut hB rfl (T := [(edS 1, .lit 8), (ciS 1, .lit 8)]) (e := (lsS 1, .lit 8))
    (x := g 51) (l := 8) rfl (by rw [hx st']; rfl) (by decide +kernel)
  rw [← mEq1, List.append_assoc] at hD
  refine ⟨_, hJ.append (J1.bytes fun i hi => ?_), _, hD⟩
  exact hE i hi

/-- **The last edge's slot**: a heap range, carved. -/
theorem carveL1 (hpre : Pre m) {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {st : MachineState} (hJ : J1 (E0 m) J) (hA : At2H k (E0 m) 96 (OA m ++ J) cL1 (IL 1 m) g st) :
    ∃ J, J1 (E0 m) J ∧ ∃ g, At2H k (E0 m) 96 (OA m ++ J) cZ1 (IZ 1 m) g st := by
  have hM := hpre.1.memAt
  obtain ⟨⟨he, h23, h27, h32, h34⟩, hne, h30⟩ := id hA.p
  replace h23 : (g 43).toNat = iOf m 1 := h23
  replace h27 : (g 47).toNat = (mC m 1).ned := h27
  replace h32 : g 52 = ptrAt st.data.dmem (at' (MOf m) 80) := h32
  replace h34 : g 54 = ptrAt st.data.dmem (at' (MOf m) 56) := h34
  replace h30 : (g 50).toNat = ((mD m 1).chains (iOf m 1)).2 := h30
  have hok := okT hpre (t := 1) (by decide)
  have hed32 := ok_ned hok
  have hned := mC_ned m 1
  have hile := iOf_le hok
  have hn32 := ok_nch hok
  have hiC : iOf m 1 < (mC m 1).nch := by
    have h := ok_iC hok
    rw [← lkI_A] at h
    exact h
  have hlastlt : ((mD m 1).chains (iOf m 1)).2 = noEdge ∨ ((mD m 1).chains (iOf m 1)).2 < (mC m 1).ned := by
    have h := ok_last hok (y := yOf m 1)
    rw [← lkI_A (mOf m 1) (xOf m 1)] at h
    exact h
  have hlt : ((mD m 1).chains (iOf m 1)).2 < (mC m 1).ned := by
    rcases hlastlt with h | h
    · exact absurd h hne
    · exact h
  have hlenC : lenAt st.data.dmem (at' (MOf m) 56) = (mC m 1).nch := by
    show _ = (mD m 1).nch
    rw [← he.dec]
    rfl
  have hlenE : lenAt st.data.dmem (at' (MOf m) 80) = (mC m 1).ned + 1 := by
    show _ = (mD m 1).ned
    rw [← he.dec]
    rfl
  have hic : iOf m 1 < capAt st.data.dmem (at' (MOf m) 56) := by
    have := he.inv.chains.le
    omega
  have hjc : (mC m 1).ned < capAt st.data.dmem (at' (MOf m) 80) := by
    have := he.inv.edges.le
    omega
  have hlc : ((mD m 1).chains (iOf m 1)).2 < capAt st.data.dmem (at' (MOf m) 80) := by omega
  obtain ⟨hbe, hwe⟩ := slotIn2 he.inv (o := 80) (i := ((mD m 1).chains (iOf m 1)).2) (kb := 3)
    (.inr ⟨rfl, rfl⟩) hlc
  have hg27 : g 47 = BitVec.ofNat 64 (mC m 1).ned :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega)
  have hg30 : g 50 = BitVec.ofNat 64 ((mD m 1).chains (iOf m 1)).2 :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega)
  have hxe : (edS 1).eval (cL1.envAt k g st.data) =
      ptrAt st.data.dmem (at' (MOf m) 80) + BitVec.ofNat 64 (8 * (mC m 1).ned) := by
    simp only [edS, Sym.eval, BinOp.apply, vars_envAt, low_W64, ext_W64]
    rw [show g (gv 1 32) = ptrAt st.data.dmem (at' (MOf m) 80) from h32,
      show g (gv 1 27) = BitVec.ofNat 64 (mC m 1).ned from hg27]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits]
    omega
  have hxc : (ciS 1).eval (cL1.envAt k g st.data) =
      ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m 1) := by
    simp only [ciS, Sym.eval, BinOp.apply, UnOp.apply, vars_envAt, low_W64, ext_W64]
    rw [show g (gv 1 34) = ptrAt st.data.dmem (at' (MOf m) 56) from h34]
    congr 1
    apply BitVec.eq_of_toNat_eq
    have ht := trunc_toNat (g (gv 1 23))
    have h23' : (g (gv 1 23)).toNat = iOf m 1 := h23
    simp only [UnOp.apply] at ht
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits]
    omega
  have hxl : ptrAt st.data.dmem (at' (MOf m) 80) + BitVec.ofNat 64 (8 * ((mD m 1).chains (iOf m 1)).2) =
      g 52 + g 50 * 8 := by
    rw [hg30, show g 52 = ptrAt st.data.dmem (at' (MOf m) 80) from h32]
    congr 1
    bv_omega
  obtain ⟨cn, cm, cO, cF, cH, cE⟩ := slotOK hpre he (List.mem_of_getElem? hbe) hwe (by decide)
  obtain ⟨hbc, hwc⟩ := slotIn2 he.inv (o := 56) (i := iOf m 1) (kb := 2) (.inl ⟨rfl, rfl⟩) hic
  have hbE := slotIn2 he.inv (o := 80) (i := (mC m 1).ned) (kb := 3) (.inr ⟨rfl, rfl⟩) hjc
  obtain ⟨-, -, -, vNe, -, -⟩ := he.inv.edges.own (show capAt st.data.dmem (at' (MOf m) 80) ≠ 0 by omega)
  have hO := At2H.outToHeap hA rfl hJ.2 (e := (lsS 1, .lit 8))
    (x := ptrAt st.data.dmem (at' (MOf m) 80) + BitVec.ofNat 64 (8 * ((mD m 1).chains (iOf m 1)).2)) (l := 8)
    (by rw [hxl]; rfl) cn cm (fun _ o ho => cO o ho)
    (fun y hy => by
      rw [hL1, List.mem_cons, List.mem_singleton] at hy
      rcases hy with rfl | rfl
      · rw [hxe]
        exact .inr (.inr (slotAp2 vNe hjc hlc (by omega)))
      · rw [hxc]
        exact sepH_symm (slotAp he.inv hic hlc))
    (fun r b n hb => by
      have hb' : [(g 17, 104), (g 5, 144)][r]? = some (b, n) := hb
      rcases r with _ | _ | r <;> simp at hb' <;> obtain ⟨rfl, rfl⟩ := hb'
      · rw [hA.fixed.base_eq]; exact .inr (.inr (apart_symm cF))
      · rw [show g 5 = MOf m from hA.fixed.regs .rdi]; exact .inr (.inr (apart_symm cH))) hA.p
  rw [← yEq1] at hO
  have hC := At2H.carveH hO 51 8 2 (lsS 1) (B := cZ1) (P' := IZ 1 m) lsOk1
    (y := (ptrAt st.data.dmem (at' (MOf m) 80) + BitVec.ofNat 64 (8 * ((mD m 1).chains (iOf m 1)).2), 8))
    (by rw [hxl]; rfl) (by
      auto_ghosts
      rw [hxl]
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩) (by
      refine ⟨?_, ?_⟩
      · auto_ghosts
        exact hA.p
      · auto_ghosts
        exact hxl.symm)
  exact ⟨_, hJ.filter _, _, hC⟩

/-- **The last edge's next**: written, the slot given back. -/
theorem stepL1 (hp : Placed code k) (hpre : Pre m) {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {st : MachineState} (hJ : J1 (E0 m) J) (hC : At2H k (E0 m) 96 (OA m ++ J) cZ1 (IZ 1 m) g st) :
    Eventually (stepX) (fun st => ∃ J, J1 (E0 m) J ∧ ∃ g, At2H k (E0 m) 96 (OA m ++ J) cM1 (IM 1 m) g st) st := by
  have hM := hpre.1.memAt
  obtain ⟨⟨⟨he, h23, h27, h32, h34⟩, hne, h30⟩, h31⟩ := id hC.p
  replace h23 : (g 43).toNat = iOf m 1 := h23
  replace h27 : (g 47).toNat = (mC m 1).ned := h27
  replace h30 : (g 50).toNat = ((mD m 1).chains (iOf m 1)).2 := h30
  replace h32 : g 52 = ptrAt st.data.dmem (at' (MOf m) 80) := h32
  replace h34 : g 54 = ptrAt st.data.dmem (at' (MOf m) 56) := h34
  replace h31 : g 51 = ptrAt st.data.dmem (at' (MOf m) 80) + BitVec.ofNat 64 (8 * ((mD m 1).chains (iOf m 1)).2) :=
    h31
  have hok := okT hpre (t := 1) (by decide)
  have hed32 := ok_ned hok
  have hned := mC_ned m 1
  have hlastlt : ((mD m 1).chains (iOf m 1)).2 = noEdge ∨ ((mD m 1).chains (iOf m 1)).2 < (mC m 1).ned := by
    have h := ok_last hok (y := yOf m 1)
    rw [← lkI_A (mOf m 1) (xOf m 1)] at h
    exact h
  have hlt : ((mD m 1).chains (iOf m 1)).2 < (mC m 1).ned := by
    rcases hlastlt with h | h
    · exact absurd h hne
    · exact h
  have hlenE : lenAt st.data.dmem (at' (MOf m) 80) = (mC m 1).ned + 1 := by
    show _ = (mD m 1).ned
    rw [← he.dec]
    rfl
  have hlenE' : lenAt st.data.dmem (at' (reg m Reg64.rdi) 80) = (mC m 1).ned + 1 := hlenE
  have hjc : (mC m 1).ned < capAt st.data.dmem (at' (MOf m) 80) := by
    have := he.inv.edges.le
    omega
  have hlc : ((mD m 1).chains (iOf m 1)).2 < capAt st.data.dmem (at' (MOf m) 80) := by omega
  obtain ⟨hbe, hwe⟩ := slotIn2 he.inv (o := 80) (i := ((mD m 1).chains (iOf m 1)).2) (kb := 3)
    (.inr ⟨rfl, rfl⟩) hlc
  obtain ⟨cn, cm, cO, cF, cH, cE⟩ := slotOK hpre he (List.mem_of_getElem? hbe) hwe (by decide)
  have hMn : (MOf m).toNat + 144 ≤ 2 ^ 64 := hM.hNw
  have hg30 : g 50 = BitVec.ofNat 64 ((mD m 1).chains (iOf m 1)).2 :=
    BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_ofNat]
      omega)
  have hb2 : (cZ1.regions g)[2]? =
      some (ptrAt st.data.dmem (at' (MOf m) 80) + BitVec.ofNat 64 (8 * ((mD m 1).chains (iOf m 1)).2), 8) := by
    rw [Cut.regions_get]
    show some (_, 8) = _
    rw [h31]
  have hb2e : (cZ1.envAt k g st.data).regions[2]? =
      some (ptrAt st.data.dmem (at' (MOf m) 80) + BitVec.ofNat 64 (8 * ((mD m 1).chains (iOf m 1)).2), 8) := hb2
  have hE : ∀ i < 8, (E0 m).dmem.get? (g 51 + BitVec.ofNat 64 i) = none := fun i hi => by
    rw [h31]
    exact cE i hi
  have hx : ∀ st' : MachineState, (lsS 1).eval (cN1.envAt k (edgeG [] cZ1 cN1 wZ1.S0 (cZ1.envAt k g st.data))
      st'.data) = g 51 := fun st' => by
    simp only [lsS, Sym.eval, BinOp.apply, vars_envAt, low_W64, ext_W64]
    auto_ghosts
    rw [h31, show g 52 = ptrAt st.data.dmem (at' (MOf m) 80) from h32, hg30]
    congr 1
    exact ofNat_mul8 _
  have hld0 : (Sym.load 2 0 4).eval (cZ1.envAt k g st.data) =
      wordN st.data.dmem (ptrAt st.data.dmem (at' (MOf m) 80) +
        BitVec.ofNat 64 (8 * ((mD m 1).chains (iOf m 1)).2) + BitVec.ofNat 64 0) 4 := ev_loadN hb2 cm (by decide)
  have hltE : ((mD m 1).chains (iOf m 1)).2 < lenAt st.data.dmem (at' (reg m Reg64.rdi) 80) := by omega
  have hdecE' : ∀ L : Nat, L < lenAt st.data.dmem (at' (reg m Reg64.rdi) 80) →
      ((mD m 1).edges L).1 = u32 st.data.dmem (at' (ptrAt st.data.dmem (at' (MOf m) 80)) (8 * L)) :=
    fun L hL => by
    rw [← he.dec]
    show (pairAt _ _ _ _).1 = _
    unfold pairAt
    simp only [hL, ↓reduceIte]
  have hdecE := hdecE' _ hltE
  have hbm := List.mem_of_getElem? hbe
  have hb0 : (ptrAt st.data.dmem (at' (MOf m) 80), capAt st.data.dmem (at' (MOf m) 80) * 8).2 ≠ 0 := by
    have := hwe
    unfold Within at this
    dsimp only
    omega
  refine hC.walk hp wZ1 (by walk_ret) ?_
  auto_leaves ret (fail "no return")
    cut (refine leafN1 hJ hC hE znOk1 rfl hx fun st' hm hcd => ?_
         have hsame := hm.sameOutside_within hC.wf (writesWithin_limOf _)
         have hnwS : NoWrap (ptrAt st.data.dmem (at' (MOf m) 80) +
             BitVec.ofNat 64 (8 * ((mD m 1).chains (iOf m 1)).2)) 8 := cn
         have hf' : SameOutside st.data.dmem st'.data.dmem fun q => Link.Win m q ∨
             InRange (ptrAt st.data.dmem (at' (MOf m) 80) +
               BitVec.ofNat 64 (8 * ((mD m 1).chains (iOf m 1)).2)) 8 q :=
           fun q hq => hsame q fun h => hq (by
             rw [show limOf wZ1.S0 = [(2, 4, 8)] by decide +kernel] at h
             obtain ⟨q', hq', b', sz', hb', e1, e2⟩ := h
             rw [List.mem_singleton] at hq'
             subst hq'
             dsimp only at hb' e1 e2
             rw [hb2e, Option.some.injEq, Prod.mk.injEq] at hb'
             obtain ⟨rfl, rfl⟩ := hb'
             exact .inr ((X86.Sym.inRange_iff hnwS).mpr ⟨by omega, by omega⟩))
         have hY : ∀ q, (Link.Win m q ∨ InRange (ptrAt st.data.dmem (at' (MOf m) 80) +
             BitVec.ofNat 64 (8 * ((mD m 1).chains (iOf m 1)).2)) 8 q) →
             Link.Win m q ∨ (∃ b' ∈ memBlocks st.data.dmem (MOf m), InRange b'.1 b'.2 q) ∨
               InRange (at' (MOf m) 0) 0 q := fun q h => by
           rcases h with h | h
           · exact .inl h
           · exact .inr (.inl ⟨_, hbm, inRange_within hnwS (he.inv.own _ hbm hb0).2 hwe h⟩)
         have hf : SameOutside st.data.dmem st'.data.dmem fun q => Link.Win m q ∨
             InRange (ptrAt st.data.dmem (at' (MOf m) 80) +
               BitVec.ofNat 64 (8 * ((mD m 1).chains (iOf m 1)).2)) 8 q ∨ InRange (at' (MOf m) (80 + 16)) 8 q :=
           hf'.mono fun q h => h.elim Or.inl fun h => Or.inr (Or.inl h)
         have hk := hm.kept hC.wf
         have hln : lenAt st'.data.dmem (at' (MOf m) 80) = lenAt st.data.dmem (at' (MOf m) 80) := by
           rw [len_w, len_w]
           exact congrArg BitVec.toNat (Ef.hdrKept hM he hf' hY (w := 96) (a := 0) (n := 0) (by decide)
             (by decide) (Or.inr (by decide)))
         have hn : lenAt st'.data.dmem (at' (MOf m) 80) =
             max (lenAt st.data.dmem (at' (MOf m) 80)) (((mD m 1).chains (iOf m 1)).2 + 1) := by
           rw [hln]
           omega
         have hv := Ef.vec hM he (o := 80) (i := ((mD m 1).chains (iOf m 1)).2) (.inr rfl) (by omega) hlc hf hk hn
         have hu0 : u32 st'.data.dmem (at' (ptrAt st.data.dmem (at' (MOf m) 80)) (8 * ((mD m 1).chains (iOf m 1)).2)) =
             u32 st.data.dmem (at' (ptrAt st.data.dmem (at' (MOf m) 80)) (8 * ((mD m 1).chains (iOf m 1)).2)) := by
           unfold u32
           have h := wordN_leaf hm hC.wf hb2e (o := 0) (n := 4) (by decide) (by decide)
           rw [show loadSym wZ1.S0.mem 2 0 4 = .load 2 0 4 by decide +kernel] at h
           rw [show at' (ptrAt st.data.dmem (at' (MOf m) 80)) (8 * ((mD m 1).chains (iOf m 1)).2) =
             ptrAt st.data.dmem (at' (MOf m) 80) + BitVec.ofNat 64 (8 * ((mD m 1).chains (iOf m 1)).2) +
               BitVec.ofNat 64 0 from by
             rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl, h, hld0]
         have hu1 : u32 st'.data.dmem (at' (ptrAt st.data.dmem (at' (MOf m) 80))
             (8 * ((mD m 1).chains (iOf m 1)).2 + 4)) = (mC m 1).ned := by
           unfold u32
           have h := wordN_leaf hm hC.wf hb2e (o := 4) (n := 4) (by decide) (by decide)
           rw [show loadSym wZ1.S0.mem 2 4 4 = .un .trunc .W32 (.var 47) by decide +kernel] at h
           rw [show at' (ptrAt st.data.dmem (at' (MOf m) 80)) (8 * ((mD m 1).chains (iOf m 1)).2 + 4) =
             ptrAt st.data.dmem (at' (MOf m) 80) + BitVec.ofNat 64 (8 * ((mD m 1).chains (iOf m 1)).2) +
               BitVec.ofNat 64 4 from by unfold at'; rw [BitVec.add_assoc, ← BitVec.ofNat_add], h]
           simp only [ev_un, ev_var, vars_envAt, trunc_toNat]
           auto_ghosts
           omega
         have hk88 : word st'.data.dmem (at' (MOf m) 88) = word st.data.dmem (at' (MOf m) 88) :=
           Ef.hdrKept hM he hf' hY (w := 88) (a := 0) (n := 0) (by decide) (by decide) (Or.inr (by decide))
         have hk64 : word st'.data.dmem (at' (MOf m) 64) = word st.data.dmem (at' (MOf m) 64) :=
           Ef.hdrKept hM he hf' hY (w := 64) (a := 0) (n := 0) (by decide) (by decide) (Or.inr (by decide))
         have hE' : mE m 1 = setV 80 (mD m 1) (upd (vecOf 80 (mD m 1)) ((mD m 1).chains (iOf m 1)).2
             (u32 st.data.dmem (at' (ptrAt st.data.dmem (at' (MOf m) 80)) (8 * ((mD m 1).chains (iOf m 1)).2)),
              (mC m 1).ned)) ((mD m 1).ned) := by
           unfold mE eOf lkE setV vecOf
           simp only [hne, ↓reduceIte, hdecE]
           rfl
         rw [hu0, hu1, hln] at hv
         refine ⟨?_, ?_, ?_, ?_, ?_⟩
         · rw [hE']
           have h : lenAt st.data.dmem (at' (MOf m) 80) = (mD m 1).ned := by
             show _ = (mD m 1).ned
             rw [← he.dec]
             rfl
           rw [h] at hv
           exact hv
         · show (edgeG [] cZ1 cN1 wZ1.S0 _ 43).toNat = _
           auto_ghosts
           exact h23
         · show (edgeG [] cZ1 cN1 wZ1.S0 _ 47).toNat = _
           auto_ghosts
           exact h27
         · show edgeG [] cZ1 cN1 wZ1.S0 _ 52 = _
           auto_ghosts
           rw [show ptrAt st'.data.dmem (at' (MOf m) 80) = ptrAt st.data.dmem (at' (MOf m) 80) by
             rw [ptr_w, ptr_w]; exact hk88]
           exact h32
         · show edgeG [] cZ1 cN1 wZ1.S0 _ 54 = _
           auto_ghosts
           rw [show ptrAt st'.data.dmem (at' (MOf m) 56) = ptrAt st.data.dmem (at' (MOf m) 56) by
             rw [ptr_w, ptr_w]; exact hk64]
           exact h34)
    call (fail "no call")


end

end X86.Auto.Link
