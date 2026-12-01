module

public import X86.Auto.LinkT1e
public import X86.Auto.ViewFn
public meta import X86.Auto.LinkTWalks

/-!
# `Mem::link` by autoproof, turn 1: turn 1, the tail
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
theorem daEq1 : cDa1 = { cB1 with heap := [(edS 1, .lit 8)], hregs := [] } := rfl

omit [AllocModel] [XHost] in
theorem dbEq1 : cDb1 = { cDa1 with heap := [], hregs := [] } := rfl

/-- A leaf at the join after the chain's tail: both slots given back to the outer ranges. -/
theorem leafK1 {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState} (hJ : J1 (E0 m) J)
    (hC : At2H k (E0 m) 96 (OA m ++ J) cK1 (IK 1 m) g st) {X1 X2 : BitVec 64}
    (hE1 : ∀ i < 8, (E0 m).dmem.get? (X1 + BitVec.ofNat 64 i) = none)
    (hE2 : ∀ i < 8, (E0 m).dmem.get? (X2 + BitVec.ofNat 64 i) = none) {cs : List (SBool × Bool)} {S S0 : SState}
    (hok : nextOkH [] cK1 cB1 S0 = true) (hS : S = S0)
    (hx1 : ∀ st' : MachineState, (ciS 1).eval (cB1.envAt k (edgeG [] cK1 cB1 S (cK1.envAt k g st.data)) st'.data) =
      X1)
    (hx2 : ∀ st' : MachineState, (edS 1).eval (cB1.envAt k (edgeG [] cK1 cB1 S (cK1.envAt k g st.data)) st'.data) =
      X2)
    (hP : ∀ st' : MachineState, Match (cK1.envAt k g st.data) S st'.data → CondsOk (cK1.envAt k g st.data) cs →
      IDb 1 m (edgeG [] cK1 cB1 S (cK1.envAt k g st.data)) st'.data) :
    ∀ st', Leaf.Holds (cK1.envAt k g st.data) k ⟨cs, S, .at cB1.i⟩ st' →
      Eventually (stepX) (fun st => ∃ J, J1 (E0 m) J ∧ ∃ g, At2H k (E0 m) 96 (OA m ++ J) cDb1 (IDb 1 m) g st)
        st' := by
  subst hS
  refine leafToH hC hok fun st' hm hc => ⟨fun q hq => ?_, hP st' hm hc, fun hB => ?_⟩
  · rw [show cB1.hregs = [] from rfl] at hq
    cases hq
  have hD1 := At2H.heapToOut hB rfl (T := [(edS 1, .lit 8)]) (e := (ciS 1, .lit 8))
    (x := X1) (l := 8) rfl (by rw [hx1 st']; rfl) (by decide +kernel)
  rw [← daEq1] at hD1
  have hD2 := At2H.heapToOut hD1 rfl (T := []) (e := (edS 1, .lit 8))
    (x := X2) (l := 8) rfl (by
      show ((edS 1).eval (cB1.envAt k (edgeG [] cK1 cB1 S (cK1.envAt k g st.data)) st'.data), _) = _
      rw [hx2 st']
      rfl) (by decide +kernel)
  rw [← dbEq1] at hD2
  simp only [List.append_assoc] at hD2
  refine ⟨_, hJ.append ((J1.bytes fun i hi => ?_).append (J1.bytes fun i hi => ?_)), _, hD2⟩
  · exact hE1 i hi
  · exact hE2 i hi

/-- **The chain's tail**: the chain's slot carved again, its tail written, both slots given back. -/
theorem stepM1 (hp : Placed code k) (hpre : Pre m) {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {st : MachineState} (hJ : J1 (E0 m) J) (hA : At2H k (E0 m) 96 (OA m ++ J) cM1 (IM 1 m) g st) :
    Eventually (stepX) (fun st => ∃ J, J1 (E0 m) J ∧ ∃ g,
      At2H k (E0 m) 96 (OA m ++ J) cDb1 (IDb 1 m) g st) st := by
  have hM := hpre.1.memAt
  obtain ⟨he, h23, h27, h32, h34⟩ := id hA.p
  replace h23 : (g 43).toNat = iOf m 1 := h23
  replace h27 : (g 47).toNat = (mC m 1).ned := h27
  replace h32 : g 52 = ptrAt st.data.dmem (at' (MOf m) 80) := h32
  replace h34 : g 54 = ptrAt st.data.dmem (at' (MOf m) 56) := h34
  have hok := okT hpre (t := 1) (by decide)
  have hed32 := ok_ned hok
  have hned := mC_ned m 1
  have hile := iOf_le hok
  have hn32 := ok_nch hok
  have hiC : iOf m 1 < (mC m 1).nch := by
    have h := ok_iC hok
    rw [← lkI_A] at h
    exact h
  have hlenC : lenAt st.data.dmem (at' (MOf m) 56) = (mC m 1).nch := by
    have h : lenAt st.data.dmem (at' (MOf m) 56) = (mE m 1).nch := by
      show _ = (mE m 1).nch
      rw [← he.dec]
      rfl
    rw [h, mE_nch]
  have hlenE : lenAt st.data.dmem (at' (MOf m) 80) = (mC m 1).ned + 1 := by
    have h : lenAt st.data.dmem (at' (MOf m) 80) = (mE m 1).ned := by
      show _ = (mE m 1).ned
      rw [← he.dec]
      rfl
    rw [h, mE_ned]
  have hic : iOf m 1 < capAt st.data.dmem (at' (MOf m) 56) := by
    have := he.inv.chains.le
    omega
  have hjc : (mC m 1).ned < capAt st.data.dmem (at' (MOf m) 80) := by
    have := he.inv.edges.le
    omega
  obtain ⟨hbc, hwc⟩ := slotIn2 he.inv (o := 56) (i := iOf m 1) (kb := 2) (.inl ⟨rfl, rfl⟩) hic
  obtain ⟨hbe, hwe⟩ := slotIn2 he.inv (o := 80) (i := (mC m 1).ned) (kb := 3) (.inr ⟨rfl, rfl⟩) hjc
  obtain ⟨cn1, cm1, cO1, cF1, cH1', cE1⟩ := slotOK hpre he (List.mem_of_getElem? hbc) hwc (by decide)
  obtain ⟨cn2, cm2, cO2, cF2, cH2, cE2⟩ := slotOK hpre he (List.mem_of_getElem? hbe) hwe (by decide)
  have hxc : ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m 1) =
      g 54 + UnOp.apply .trunc .W32 (g 43) * 8 := (ciV h34 h23 (by omega)).symm
  have hC := At2H.carveH hA 55 8 1 (ciS 1) (B := cK1) (P' := IK 1 m) tlOk1
    (y := (ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m 1), 8)) (by rw [hxc]; rfl) (by
      auto_ghosts
      rw [hxc]
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩) (by
      refine ⟨?_, ?_⟩
      · auto_ghosts
        exact hA.p
      · auto_ghosts
        exact hxc.symm)
  obtain ⟨⟨he1, h231, h271, h321, h341⟩, h351⟩ := id hC.p
  replace h351 : carveG cM1 cK1 55 (ciS 1) (cM1.envAt k g st.data) 55 =
      ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m 1) := h351
  have hMn : (MOf m).toNat + 144 ≤ 2 ^ 64 := hM.hNw
  have hb2 : (cK1.regions (carveG cM1 cK1 55 (ciS 1) (cM1.envAt k g st.data)))[2]? =
      some (ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m 1), 8) := by
    rw [Cut.regions_get]
    show some (_, 8) = _
    rw [h351]
  have hb2e : (cK1.envAt k (carveG cM1 cK1 55 (ciS 1) (cM1.envAt k g st.data)) st.data).regions[2]? =
      some (ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m 1), 8) := hb2
  have hx1 : ∀ st' : MachineState, (ciS 1).eval (cB1.envAt k (edgeG [] cK1 cB1 wK1.S0
      (cK1.envAt k (carveG cM1 cK1 55 (ciS 1) (cM1.envAt k g st.data)) st.data)) st'.data) =
      ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m 1) := fun st' => by
    simp only [ciS, Sym.eval, BinOp.apply, vars_envAt, low_W64, ext_W64]
    auto_ghosts
    exact ciV h34 h23 (by omega)
  have hx2 : ∀ st' : MachineState, (edS 1).eval (cB1.envAt k (edgeG [] cK1 cB1 wK1.S0
      (cK1.envAt k (carveG cM1 cK1 55 (ciS 1) (cM1.envAt k g st.data)) st.data)) st'.data) =
      ptrAt st.data.dmem (at' (MOf m) 80) + BitVec.ofNat 64 (8 * (mC m 1).ned) := fun st' => by
    simp only [edS, Sym.eval, BinOp.apply, vars_envAt, low_W64, ext_W64]
    auto_ghosts
    exact edV h32 h27 (by omega)
  have hld0 : (Sym.load 2 0 4).eval (cK1.envAt k (carveG cM1 cK1 55 (ciS 1) (cM1.envAt k g st.data)) st.data) =
      wordN st.data.dmem (ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m 1) +
        BitVec.ofNat 64 0) 4 := ev_loadN hb2 cm1 (by decide)
  have hlenC' : lenAt st.data.dmem (at' (reg m Reg64.rdi) 56) = (mC m 1).nch := hlenC
  have hltC : iOf m 1 < lenAt st.data.dmem (at' (reg m Reg64.rdi) 56) := by omega
  have hdecC' : ∀ L : Nat, L < lenAt st.data.dmem (at' (reg m Reg64.rdi) 56) →
      ((mE m 1).chains L).1 = u32 st.data.dmem (at' (ptrAt st.data.dmem (at' (MOf m) 56)) (8 * L)) :=
    fun L hL => by
    rw [← he.dec]
    show (pairAt _ _ _ _).1 = _
    unfold pairAt
    simp only [hL, ↓reduceIte]
  have hdecC := hdecC' _ hltC
  have hbm := List.mem_of_getElem? hbc
  have hb0 : (ptrAt st.data.dmem (at' (MOf m) 56), capAt st.data.dmem (at' (MOf m) 56) * 8).2 ≠ 0 := by
    have := hwc
    unfold Within at this
    dsimp only
    omega
  refine hC.walk hp wK1 (by walk_ret) ?_
  auto_leaves ret (fail "no return")
    cut (refine leafK1 hJ hC cE1 cE2 kbOk1 rfl hx1 hx2 fun st' hm hcd => ?_
         have hsame := hm.sameOutside_within hC.wf (writesWithin_limOf _)
         have hnwS : NoWrap (ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m 1)) 8 := cn1
         have hf' : SameOutside st.data.dmem st'.data.dmem fun q => Link.Win m q ∨
             InRange (ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m 1)) 8 q :=
           fun q hq => hsame q fun h => hq (by
             rw [show limOf wK1.S0 = [(2, 4, 8)] by decide +kernel] at h
             obtain ⟨q', hq', b', sz', hb', e1, e2⟩ := h
             rw [List.mem_singleton] at hq'
             subst hq'
             dsimp only at hb' e1 e2
             rw [hb2e, Option.some.injEq, Prod.mk.injEq] at hb'
             obtain ⟨rfl, rfl⟩ := hb'
             exact .inr ((X86.Sym.inRange_iff hnwS).mpr ⟨by omega, by omega⟩))
         have hY : ∀ q, (Link.Win m q ∨
             InRange (ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m 1)) 8 q) →
             Link.Win m q ∨ (∃ b' ∈ memBlocks st.data.dmem (MOf m), InRange b'.1 b'.2 q) ∨
               InRange (at' (MOf m) 0) 0 q := fun q h => by
           rcases h with h | h
           · exact .inl h
           · exact .inr (.inl ⟨_, hbm, inRange_within hnwS (he.inv.own _ hbm hb0).2 hwc h⟩)
         have hf : SameOutside st.data.dmem st'.data.dmem fun q => Link.Win m q ∨
             InRange (ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m 1)) 8 q ∨
             InRange (at' (MOf m) (56 + 16)) 8 q :=
           hf'.mono fun q h => h.elim Or.inl fun h => Or.inr (Or.inl h)
         have hk := hm.kept hC.wf
         have hln : lenAt st'.data.dmem (at' (MOf m) 56) = lenAt st.data.dmem (at' (MOf m) 56) := by
           rw [len_w, len_w]
           exact congrArg BitVec.toNat (Ef.hdrKept hM he hf' hY (w := 72) (a := 0) (n := 0) (by decide)
             (by decide) (Or.inr (by decide)))
         have hn : lenAt st'.data.dmem (at' (MOf m) 56) =
             max (lenAt st.data.dmem (at' (MOf m) 56)) (iOf m 1 + 1) := by
           rw [hln]
           omega
         have hv := Ef.vec hM he (o := 56) (i := iOf m 1) (.inl rfl) (by omega) hic hf hk hn
         have hu0 : u32 st'.data.dmem (at' (ptrAt st.data.dmem (at' (MOf m) 56)) (8 * iOf m 1)) =
             u32 st.data.dmem (at' (ptrAt st.data.dmem (at' (MOf m) 56)) (8 * iOf m 1)) := by
           unfold u32
           have h := wordN_leaf hm hC.wf hb2e (o := 0) (n := 4) (by decide) (by decide)
           rw [show loadSym wK1.S0.mem 2 0 4 = .load 2 0 4 by decide +kernel] at h
           rw [show at' (ptrAt st.data.dmem (at' (MOf m) 56)) (8 * iOf m 1) =
             ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m 1) + BitVec.ofNat 64 0 from by
             rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl, h, hld0]
         have hu1 : u32 st'.data.dmem (at' (ptrAt st.data.dmem (at' (MOf m) 56)) (8 * iOf m 1 + 4)) =
             (mC m 1).ned := by
           unfold u32
           have h := wordN_leaf hm hC.wf hb2e (o := 4) (n := 4) (by decide) (by decide)
           rw [show loadSym wK1.S0.mem 2 4 4 = .un .trunc .W32 (.var 47) by decide +kernel] at h
           rw [show at' (ptrAt st.data.dmem (at' (MOf m) 56)) (8 * iOf m 1 + 4) =
             ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m 1) + BitVec.ofNat 64 4 from by
             unfold at'; rw [BitVec.add_assoc, ← BitVec.ofNat_add], h]
           simp only [ev_un, ev_var, vars_envAt, trunc_toNat]
           auto_ghosts
           omega
         have hE' : mF m 1 = setV 56 (mE m 1) (upd (vecOf 56 (mE m 1)) (iOf m 1)
             (u32 st.data.dmem (at' (ptrAt st.data.dmem (at' (MOf m) 56)) (8 * iOf m 1)), (mC m 1).ned))
             ((mE m 1).nch) := by
           unfold mF eOf lkF setV vecOf
           simp only [hdecC, ↓reduceIte]
         rw [hu0, hu1, hln] at hv
         show Ef m (MOf m) st'.data (mF m 1)
         rw [hE']
         have h : lenAt st.data.dmem (at' (MOf m) 56) = (mE m 1).nch := by
           show _ = (mE m 1).nch
           rw [← he.dec]
           rfl
         rw [h] at hv
         exact hv)
    call (fail "no call")


end

end X86.Auto.Link
