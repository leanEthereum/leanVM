module

public import X86.Auto.LinkS0n
public meta import X86.Auto.LinkTWalks

/-!
# `Mem::link` by autoproof, turn 0: the chain's tail, the step
-/

namespace X86.Auto.Link

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ExecPages X86.Pilot.PushKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsCuts
open X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsLink X86.Pilot.PBits X86.Pilot.ExecScalarsRead
open X86.Pilot.ExecScalarsCongr X86.Code.F.Link_365d34c1 X86.Auto.LinkT

@[expose] public section

theorem ciV {a b P : BitVec 64} {i : Nat} (ha : a = P) (hb : b.toNat = i) (hi : i < 2 ^ 32) :
    a + ext Width.W32 (low Width.W32 b) * 8 = P + BitVec.ofNat 64 (8 * i) := by
  subst ha
  have hX : ext Width.W32 (low Width.W32 b) = BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    have ht := trunc_toNat b
    simp only [UnOp.apply] at ht
    rw [ht, BitVec.toNat_ofNat]
    omega
  rw [hX]
  congr 1
  exact ofNat_mul8 i

theorem edV {a b P : BitVec 64} {n : Nat} (ha : a = P) (hb : b.toNat = n) (hn : n < 2 ^ 32) :
    a + b * 8 = P + BitVec.ofNat 64 (8 * n) := by
  subst ha
  have hb' : b = BitVec.ofNat 64 n := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega)
  rw [hb']
  congr 1
  exact ofNat_mul8 n

variable [AllocModel] [XHost] {k : Nat} {m : MachineData}

/-- **The chain's tail**: the chain's slot carved again, its tail written, both slots given back. -/
theorem stepM0 (hp : Placed code k) (hpre : Pre m) {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {st : MachineState} (hJ : J1 (E0 m) J) (hA : At2H k (E0 m) 96 (OA m ++ J) cM0 (IM 0 m) g st) :
    Eventually (stepX) (fun st => ∃ J, J1 (E0 m) J ∧ ∃ g,
      At2H k (E0 m) 96 (OA m ++ J) cDb0 (IDb 0 m) g st) st := by
  have hM := hpre.1.memAt
  obtain ⟨he, h23, h27, h32, h34⟩ := id hA.p
  replace h23 : (g 23).toNat = iOf m 0 := h23
  replace h27 : (g 27).toNat = (mC m 0).ned := h27
  replace h32 : g 32 = ptrAt st.data.dmem (at' (MOf m) 80) := h32
  replace h34 : g 34 = ptrAt st.data.dmem (at' (MOf m) 56) := h34
  have hok := okT hpre (t := 0) (by decide)
  have hed32 := ok_ned hok
  have hned := mC_ned m 0
  have hile := iOf_le hok
  have hn32 := ok_nch hok
  have hiC : iOf m 0 < (mC m 0).nch := by
    have h := ok_iC hok
    rw [← lkI_A] at h
    exact h
  have hlenC : lenAt st.data.dmem (at' (MOf m) 56) = (mC m 0).nch := by
    have h : lenAt st.data.dmem (at' (MOf m) 56) = (mE m 0).nch := by
      show _ = (mE m 0).nch
      rw [← he.dec]
      rfl
    rw [h, mE_nch]
  have hlenE : lenAt st.data.dmem (at' (MOf m) 80) = (mC m 0).ned + 1 := by
    have h : lenAt st.data.dmem (at' (MOf m) 80) = (mE m 0).ned := by
      show _ = (mE m 0).ned
      rw [← he.dec]
      rfl
    rw [h, mE_ned]
  have hic : iOf m 0 < capAt st.data.dmem (at' (MOf m) 56) := by
    have := he.inv.chains.le
    omega
  have hjc : (mC m 0).ned < capAt st.data.dmem (at' (MOf m) 80) := by
    have := he.inv.edges.le
    omega
  obtain ⟨hbc, hwc⟩ := slotIn2 he.inv (o := 56) (i := iOf m 0) (kb := 2) (.inl ⟨rfl, rfl⟩) hic
  obtain ⟨hbe, hwe⟩ := slotIn2 he.inv (o := 80) (i := (mC m 0).ned) (kb := 3) (.inr ⟨rfl, rfl⟩) hjc
  obtain ⟨cn1, cm1, cO1, cF1, cH1', cE1⟩ := slotOK hpre he (List.mem_of_getElem? hbc) hwc (by decide)
  obtain ⟨cn2, cm2, cO2, cF2, cH2, cE2⟩ := slotOK hpre he (List.mem_of_getElem? hbe) hwe (by decide)
  have hxc : ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m 0) =
      g 34 + UnOp.apply .trunc .W32 (g 23) * 8 := (ciV h34 h23 (by omega)).symm
  have hC := At2H.carveH hA 35 8 1 (ciS 0) (B := cK0) (P' := IK 0 m) tlOk0
    (y := (ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m 0), 8)) (by rw [hxc]; rfl) (by
      auto_ghosts
      rw [hxc]
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩) (by
      refine ⟨?_, ?_⟩
      · auto_ghosts
        exact hA.p
      · auto_ghosts
        exact hxc.symm)
  obtain ⟨⟨he1, h231, h271, h321, h341⟩, h351⟩ := id hC.p
  replace h351 : carveG cM0 cK0 35 (ciS 0) (cM0.envAt k g st.data) 35 =
      ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m 0) := h351
  have hMn : (MOf m).toNat + 144 ≤ 2 ^ 64 := hM.hNw
  have hb2 : (cK0.regions (carveG cM0 cK0 35 (ciS 0) (cM0.envAt k g st.data)))[2]? =
      some (ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m 0), 8) := by
    rw [Cut.regions_get]
    show some (_, 8) = _
    rw [h351]
  have hb2e : (cK0.envAt k (carveG cM0 cK0 35 (ciS 0) (cM0.envAt k g st.data)) st.data).regions[2]? =
      some (ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m 0), 8) := hb2
  have hx1 : ∀ st' : MachineState, (ciS 0).eval (cB0.envAt k (edgeG [] cK0 cB0 wK0.S0
      (cK0.envAt k (carveG cM0 cK0 35 (ciS 0) (cM0.envAt k g st.data)) st.data)) st'.data) =
      ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m 0) := fun st' => by
    simp only [ciS, Sym.eval, BinOp.apply, vars_envAt, low_W64, ext_W64]
    auto_ghosts
    exact ciV h34 h23 (by omega)
  have hx2 : ∀ st' : MachineState, (edS 0).eval (cB0.envAt k (edgeG [] cK0 cB0 wK0.S0
      (cK0.envAt k (carveG cM0 cK0 35 (ciS 0) (cM0.envAt k g st.data)) st.data)) st'.data) =
      ptrAt st.data.dmem (at' (MOf m) 80) + BitVec.ofNat 64 (8 * (mC m 0).ned) := fun st' => by
    simp only [edS, Sym.eval, BinOp.apply, vars_envAt, low_W64, ext_W64]
    auto_ghosts
    exact edV h32 h27 (by omega)
  have hld0 : (Sym.load 2 0 4).eval (cK0.envAt k (carveG cM0 cK0 35 (ciS 0) (cM0.envAt k g st.data)) st.data) =
      wordN st.data.dmem (ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m 0) +
        BitVec.ofNat 64 0) 4 := ev_loadN hb2 cm1 (by decide)
  have hlenC' : lenAt st.data.dmem (at' (reg m Reg64.rdi) 56) = (mC m 0).nch := hlenC
  have hltC : iOf m 0 < lenAt st.data.dmem (at' (reg m Reg64.rdi) 56) := by omega
  have hdecC' : ∀ L : Nat, L < lenAt st.data.dmem (at' (reg m Reg64.rdi) 56) →
      ((mE m 0).chains L).1 = u32 st.data.dmem (at' (ptrAt st.data.dmem (at' (MOf m) 56)) (8 * L)) :=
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
  refine hC.walk hp wK0 (by walk_ret) ?_
  auto_leaves ret (fail "no return")
    cut (refine leafK0 hJ hC cE1 cE2 kbOk0 rfl hx1 hx2 fun st' hm hcd => ?_
         have hsame := hm.sameOutside_within hC.wf (writesWithin_limOf _)
         have hnwS : NoWrap (ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m 0)) 8 := cn1
         have hf' : SameOutside st.data.dmem st'.data.dmem fun q => Link.Win m q ∨
             InRange (ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m 0)) 8 q :=
           fun q hq => hsame q fun h => hq (by
             rw [show limOf wK0.S0 = [(2, 4, 8)] by decide +kernel] at h
             obtain ⟨q', hq', b', sz', hb', e1, e2⟩ := h
             rw [List.mem_singleton] at hq'
             subst hq'
             dsimp only at hb' e1 e2
             rw [hb2e, Option.some.injEq, Prod.mk.injEq] at hb'
             obtain ⟨rfl, rfl⟩ := hb'
             exact .inr ((X86.Sym.inRange_iff hnwS).mpr ⟨by omega, by omega⟩))
         have hY : ∀ q, (Link.Win m q ∨
             InRange (ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m 0)) 8 q) →
             Link.Win m q ∨ (∃ b' ∈ memBlocks st.data.dmem (MOf m), InRange b'.1 b'.2 q) ∨
               InRange (at' (MOf m) 0) 0 q := fun q h => by
           rcases h with h | h
           · exact .inl h
           · exact .inr (.inl ⟨_, hbm, inRange_within hnwS (he.inv.own _ hbm hb0).2 hwc h⟩)
         have hf : SameOutside st.data.dmem st'.data.dmem fun q => Link.Win m q ∨
             InRange (ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m 0)) 8 q ∨
             InRange (at' (MOf m) (56 + 16)) 8 q :=
           hf'.mono fun q h => h.elim Or.inl fun h => Or.inr (Or.inl h)
         have hk := hm.kept hC.wf
         have hln : lenAt st'.data.dmem (at' (MOf m) 56) = lenAt st.data.dmem (at' (MOf m) 56) := by
           rw [len_w, len_w]
           exact congrArg BitVec.toNat (Ef.hdrKept hM he hf' hY (w := 72) (a := 0) (n := 0) (by decide)
             (by decide) (Or.inr (by decide)))
         have hn : lenAt st'.data.dmem (at' (MOf m) 56) =
             max (lenAt st.data.dmem (at' (MOf m) 56)) (iOf m 0 + 1) := by
           rw [hln]
           omega
         have hv := Ef.vec hM he (o := 56) (i := iOf m 0) (.inl rfl) (by omega) hic hf hk hn
         have hu0 : u32 st'.data.dmem (at' (ptrAt st.data.dmem (at' (MOf m) 56)) (8 * iOf m 0)) =
             u32 st.data.dmem (at' (ptrAt st.data.dmem (at' (MOf m) 56)) (8 * iOf m 0)) := by
           unfold u32
           have h := wordN_leaf hm hC.wf hb2e (o := 0) (n := 4) (by decide) (by decide)
           rw [show loadSym wK0.S0.mem 2 0 4 = .load 2 0 4 by decide +kernel] at h
           rw [show at' (ptrAt st.data.dmem (at' (MOf m) 56)) (8 * iOf m 0) =
             ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m 0) + BitVec.ofNat 64 0 from by
             rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl, h, hld0]
         have hu1 : u32 st'.data.dmem (at' (ptrAt st.data.dmem (at' (MOf m) 56)) (8 * iOf m 0 + 4)) =
             (mC m 0).ned := by
           unfold u32
           have h := wordN_leaf hm hC.wf hb2e (o := 4) (n := 4) (by decide) (by decide)
           rw [show loadSym wK0.S0.mem 2 4 4 = .un .trunc .W32 (.var 27) by decide +kernel] at h
           rw [show at' (ptrAt st.data.dmem (at' (MOf m) 56)) (8 * iOf m 0 + 4) =
             ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m 0) + BitVec.ofNat 64 4 from by
             unfold at'; rw [BitVec.add_assoc, ← BitVec.ofNat_add], h]
           simp only [ev_un, ev_var, vars_envAt, trunc_toNat]
           auto_ghosts
           omega
         have hE' : mF m 0 = setV 56 (mE m 0) (upd (vecOf 56 (mE m 0)) (iOf m 0)
             (u32 st.data.dmem (at' (ptrAt st.data.dmem (at' (MOf m) 56)) (8 * iOf m 0)), (mC m 0).ned))
             ((mE m 0).nch) := by
           unfold mF eOf lkF setV vecOf
           simp only [hdecC, ↓reduceIte]
         rw [hu0, hu1, hln] at hv
         show Ef m (MOf m) st'.data (mF m 0)
         rw [hE']
         have h : lenAt st.data.dmem (at' (MOf m) 56) = (mE m 0).nch := by
           show _ = (mE m 0).nch
           rw [← he.dec]
           rfl
         rw [h] at hv
         exact hv)
    call (fail "no call")

end

end X86.Auto.Link
