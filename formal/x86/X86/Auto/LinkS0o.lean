module

public import X86.Auto.LinkS0n
public meta import X86.Auto.LinkTWalks

/-!
# `Mem::link` by autoproof: the chain's tail, the step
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

variable [AllocModel] [XHostV] {k : Nat} {m : MachineData}

attribute [local irreducible] mOf

per_turn [0, 1] shift 20 in
/-- **The chain's tail**: the chain's slot carved again, its tail written, both slots given back. -/
theorem stepMₜ (hp : Placed code k) (hpre : Pre m) {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {st : MachineState} (hJ : J1 (E0 m) J) (hA : At2H k (E0 m) 96 (OA m ++ J) cMₜ (IM tₜ m) g st) :
    Eventually (stepX) (fun st => ∃ J, J1 (E0 m) J ∧ ∃ g,
      At2H k (E0 m) 96 (OA m ++ J) cDbₜ (IDb tₜ m) g st) st := by
  have hM := hpre.1.memAt
  obtain ⟨he, h23, h27, h32, h34⟩ := id hA.p
  replace h23 : (g gₜ(23)).toNat = iOf m tₜ := h23
  replace h27 : (g gₜ(27)).toNat = (mC m tₜ).ned := h27
  replace h32 : g gₜ(32) = ptrAt st.data.dmem (at' (MOf m) 80) := h32
  replace h34 : g gₜ(34) = ptrAt st.data.dmem (at' (MOf m) 56) := h34
  have hok := okT hpre (t := tₜ) (by decide)
  have hed32 := ok_ned hok
  have hned := mC_ned m tₜ
  have hile := iOf_le hok
  have hn32 := ok_nch hok
  have hiC : iOf m tₜ < (mC m tₜ).nch := by
    have h := ok_iC hok
    rw [← lkI_A] at h
    exact h
  have hlenC : lenAt st.data.dmem (at' (MOf m) 56) = (mC m tₜ).nch := by
    have h : lenAt st.data.dmem (at' (MOf m) 56) = (mE m tₜ).nch := by
      show _ = (mE m tₜ).nch
      rw [← he.dec]
      rfl
    rw [h, mE_nch]
  have hlenE : lenAt st.data.dmem (at' (MOf m) 80) = (mC m tₜ).ned + 1 := by
    have h : lenAt st.data.dmem (at' (MOf m) 80) = (mE m tₜ).ned := by
      show _ = (mE m tₜ).ned
      rw [← he.dec]
      rfl
    rw [h, mE_ned]
  have hic : iOf m tₜ < capAt st.data.dmem (at' (MOf m) 56) := by
    have := he.inv.chains.le
    omega
  have hjc : (mC m tₜ).ned < capAt st.data.dmem (at' (MOf m) 80) := by
    have := he.inv.edges.le
    omega
  obtain ⟨hbc, hwc⟩ := slotIn2 he.inv (o := 56) (i := iOf m tₜ) (kb := 2) (.inl ⟨rfl, rfl⟩) hic
  obtain ⟨hbe, hwe⟩ := slotIn2 he.inv (o := 80) (i := (mC m tₜ).ned) (kb := 3) (.inr ⟨rfl, rfl⟩) hjc
  obtain ⟨cn1, cm1, cO1, cF1, cH1', cE1⟩ := slotOK hpre he (List.mem_of_getElem? hbc) hwc (by decide)
  obtain ⟨cn2, cm2, cO2, cF2, cH2, cE2⟩ := slotOK hpre he (List.mem_of_getElem? hbe) hwe (by decide)
  have hxc : ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m tₜ) =
      g gₜ(34) + UnOp.apply .trunc .W32 (g gₜ(23)) * 8 := (ciV h34 h23 (by omega)).symm
  have hC := At2H.carveH hA gₜ(35) 8 1 (ciS tₜ) (B := cKₜ) (P' := IK tₜ m) tlOkₜ
    (y := (ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m tₜ), 8)) (by rw [hxc]; rfl) (by
      auto_ghosts
      rw [hxc]
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩) (by
      refine ⟨?_, ?_⟩
      · auto_ghosts
        exact hA.p
      · auto_ghosts
        exact hxc.symm)
  obtain ⟨⟨he1, h231, h271, h321, h341⟩, h351⟩ := id hC.p
  replace h351 : carveG cMₜ cKₜ gₜ(35) (ciS tₜ) (cMₜ.envAt k g st.data) gₜ(35) =
      ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m tₜ) := h351
  have hMn : (MOf m).toNat + 144 ≤ 2 ^ 64 := hM.hNw
  have hb2 : (cKₜ.regions (carveG cMₜ cKₜ gₜ(35) (ciS tₜ) (cMₜ.envAt k g st.data)))[2]? =
      some (ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m tₜ), 8) := by
    rw [Cut.regions_get]
    show some (_, 8) = _
    rw [h351]
  have hb2e : (cKₜ.envAt k (carveG cMₜ cKₜ gₜ(35) (ciS tₜ) (cMₜ.envAt k g st.data)) st.data).regions[2]? =
      some (ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m tₜ), 8) := hb2
  have hx1 : ∀ st' : MachineState, (ciS tₜ).eval (cBₜ.envAt k (edgeG [] cKₜ cBₜ wKₜ.S0
      (cKₜ.envAt k (carveG cMₜ cKₜ gₜ(35) (ciS tₜ) (cMₜ.envAt k g st.data)) st.data)) st'.data) =
      ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m tₜ) := fun st' => by
    simp only [ciS, Sym.eval, BinOp.apply, vars_envAt, low_W64, ext_W64]
    auto_ghosts
    exact ciV h34 h23 (by omega)
  have hx2 : ∀ st' : MachineState, (edS tₜ).eval (cBₜ.envAt k (edgeG [] cKₜ cBₜ wKₜ.S0
      (cKₜ.envAt k (carveG cMₜ cKₜ gₜ(35) (ciS tₜ) (cMₜ.envAt k g st.data)) st.data)) st'.data) =
      ptrAt st.data.dmem (at' (MOf m) 80) + BitVec.ofNat 64 (8 * (mC m tₜ).ned) := fun st' => by
    simp only [edS, Sym.eval, BinOp.apply, vars_envAt, low_W64, ext_W64]
    auto_ghosts
    exact edV h32 h27 (by omega)
  have hld0 : (Sym.load 2 0 4).eval (cKₜ.envAt k (carveG cMₜ cKₜ gₜ(35) (ciS tₜ) (cMₜ.envAt k g st.data)) st.data) =
      wordN st.data.dmem (ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m tₜ) +
        BitVec.ofNat 64 0) 4 := ev_loadN hb2 cm1 (by decide)
  have hlenC' : lenAt st.data.dmem (at' (reg m Reg64.rdi) 56) = (mC m tₜ).nch := hlenC
  have hltC : iOf m tₜ < lenAt st.data.dmem (at' (reg m Reg64.rdi) 56) := by omega
  have hdecC' : ∀ L : Nat, L < lenAt st.data.dmem (at' (reg m Reg64.rdi) 56) →
      ((mE m tₜ).chains L).1 = u32 st.data.dmem (at' (ptrAt st.data.dmem (at' (MOf m) 56)) (8 * L)) :=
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
  refine hC.walk hp wKₜ (by walk_ret) ?_
  auto_leaves ret (fail "no return")
    cut (refine leafKₜ hJ hC cE1 cE2 kbOkₜ rfl hx1 hx2 fun st' hm hcd => ?_
         have hsame := hm.sameOutside_within hC.wf (writesWithin_limOf _)
         have hnwS : NoWrap (ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m tₜ)) 8 := cn1
         have hf' : SameOutside st.data.dmem st'.data.dmem fun q => Link.Win m q ∨
             InRange (ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m tₜ)) 8 q :=
           fun q hq => hsame q fun h => hq (by
             rw [show limOf wKₜ.S0 = [(2, 4, 8)] by decide +kernel] at h
             obtain ⟨q', hq', b', sz', hb', e1, e2⟩ := h
             rw [List.mem_singleton] at hq'
             subst hq'
             dsimp only at hb' e1 e2
             rw [hb2e, Option.some.injEq, Prod.mk.injEq] at hb'
             obtain ⟨rfl, rfl⟩ := hb'
             exact .inr ((X86.Sym.inRange_iff hnwS).mpr ⟨by omega, by omega⟩))
         have hY : ∀ q, (Link.Win m q ∨
             InRange (ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m tₜ)) 8 q) →
             Link.Win m q ∨ (∃ b' ∈ memBlocks st.data.dmem (MOf m), InRange b'.1 b'.2 q) ∨
               InRange (at' (MOf m) 0) 0 q := fun q h => by
           rcases h with h | h
           · exact .inl h
           · exact .inr (.inl ⟨_, hbm, inRange_within hnwS (he.inv.own _ hbm hb0).2 hwc h⟩)
         have hf : SameOutside st.data.dmem st'.data.dmem fun q => Link.Win m q ∨
             InRange (ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m tₜ)) 8 q ∨
             InRange (at' (MOf m) (56 + 16)) 8 q :=
           hf'.mono fun q h => h.elim Or.inl fun h => Or.inr (Or.inl h)
         have hk := hm.kept hC.wf
         have hln : lenAt st'.data.dmem (at' (MOf m) 56) = lenAt st.data.dmem (at' (MOf m) 56) := by
           rw [len_w, len_w]
           exact congrArg BitVec.toNat (Ef.hdrKept hM he hf' hY (w := 72) (a := 0) (n := 0) (by decide)
             (by decide) (Or.inr (by decide)))
         have hn : lenAt st'.data.dmem (at' (MOf m) 56) =
             max (lenAt st.data.dmem (at' (MOf m) 56)) (iOf m tₜ + 1) := by
           rw [hln]
           omega
         have hv := Ef.vec hM he (o := 56) (i := iOf m tₜ) (.inl rfl) (by omega) hic hf hk hn
         obtain ⟨hu0, hu1⟩ := slotU32 hm hC.wf hb2e
           (v0 := u32 st.data.dmem (at' (ptrAt st.data.dmem (at' (MOf m) 56)) (8 * iOf m tₜ)))
           (v1 := (mC m tₜ).ned) (by
             rw [show loadSym wKₜ.S0.mem 2 0 4 = .load 2 0 4 by decide +kernel, hld0,
               show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
             rfl) (by
             rw [show loadSym wKₜ.S0.mem 2 4 4 = .un .trunc .W32 (.var gₜ(27)) by decide +kernel]
             simp only [ev_un, ev_var, vars_envAt, trunc_toNat]
             auto_ghosts
             omega)
         have hE' : mF m tₜ = setV 56 (mE m tₜ) (upd (vecOf 56 (mE m tₜ)) (iOf m tₜ)
             (u32 st.data.dmem (at' (ptrAt st.data.dmem (at' (MOf m) 56)) (8 * iOf m tₜ)), (mC m tₜ).ned))
             ((mE m tₜ).nch) := by
           unfold mF eOf lkF setV vecOf
           simp only [hdecC, ↓reduceIte]
         rw [hu0, hu1, hln] at hv
         show Ef m (MOf m) st'.data (mF m tₜ)
         rw [hE']
         have h : lenAt st.data.dmem (at' (MOf m) 56) = (mE m tₜ).nch := by
           show _ = (mE m tₜ).nch
           rw [← he.dec]
           rfl
         rw [h] at hv
         exact hv)
    call (fail "no call")

end

end X86.Auto.Link
