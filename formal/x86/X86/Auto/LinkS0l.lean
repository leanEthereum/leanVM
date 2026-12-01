module

public import X86.Auto.LinkS0k
public meta import X86.Auto.LinkTWalks

/-!
# `Mem::link` by autoproof: the last edge's next written
-/

namespace X86.Auto.Link

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ExecPages X86.Pilot.PushKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsCuts
open X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsLink X86.Pilot.PBits X86.Pilot.ExecScalarsRead
open X86.Pilot.ExecScalarsCongr X86.Code.F.Link_365d34c1 X86.Auto.LinkT

@[expose] public section

variable [AllocModel] [XHostV] {k : Nat} {m : MachineData}

omit [AllocModel] [XHostV] in
theorem ofNat_mul8 (n : Nat) : BitVec.ofNat 64 n * 8 = BitVec.ofNat 64 (8 * n) := by bv_omega

attribute [local irreducible] mOf

per_turn [0, 1] shift 20 in
/-- **The last edge's next**: written, the slot given back. -/
theorem stepLₜ (hp : Placed code k) (hpre : Pre m) {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {st : MachineState} (hJ : J1 (E0 m) J) (hC : At2H k (E0 m) 96 (OA m ++ J) cZₜ (IZ tₜ m) g st) :
    Eventually (stepX) (fun st => ∃ J, J1 (E0 m) J ∧ ∃ g, At2H k (E0 m) 96 (OA m ++ J) cMₜ (IM tₜ m) g st) st := by
  have hM := hpre.1.memAt
  obtain ⟨⟨⟨he, h23, h27, h32, h34⟩, hne, h30⟩, h31⟩ := id hC.p
  replace h23 : (g gₜ(23)).toNat = iOf m tₜ := h23
  replace h27 : (g gₜ(27)).toNat = (mC m tₜ).ned := h27
  replace h30 : (g gₜ(30)).toNat = ((mD m tₜ).chains (iOf m tₜ)).2 := h30
  replace h32 : g gₜ(32) = ptrAt st.data.dmem (at' (MOf m) 80) := h32
  replace h34 : g gₜ(34) = ptrAt st.data.dmem (at' (MOf m) 56) := h34
  replace h31 : g gₜ(31) =
      ptrAt st.data.dmem (at' (MOf m) 80) + BitVec.ofNat 64 (8 * ((mD m tₜ).chains (iOf m tₜ)).2) := h31
  have hok := okT hpre (t := tₜ) (by decide)
  have hed32 := ok_ned hok
  have hned := mC_ned m tₜ
  have hlastlt : ((mD m tₜ).chains (iOf m tₜ)).2 = noEdge ∨ ((mD m tₜ).chains (iOf m tₜ)).2 < (mC m tₜ).ned := by
    have h := ok_last hok (y := yOf m tₜ)
    rw [← lkI_A (mOf m tₜ) (xOf m tₜ)] at h
    exact h
  have hlt : ((mD m tₜ).chains (iOf m tₜ)).2 < (mC m tₜ).ned := by
    rcases hlastlt with h | h
    · exact absurd h hne
    · exact h
  have hlenE : lenAt st.data.dmem (at' (MOf m) 80) = (mC m tₜ).ned + 1 := by
    show _ = (mD m tₜ).ned
    rw [← he.dec]
    rfl
  have hlenE' : lenAt st.data.dmem (at' (reg m Reg64.rdi) 80) = (mC m tₜ).ned + 1 := hlenE
  have hjc : (mC m tₜ).ned < capAt st.data.dmem (at' (MOf m) 80) := by
    have := he.inv.edges.le
    omega
  have hlc : ((mD m tₜ).chains (iOf m tₜ)).2 < capAt st.data.dmem (at' (MOf m) 80) := by omega
  obtain ⟨hbe, hwe⟩ := slotIn2 he.inv (o := 80) (i := ((mD m tₜ).chains (iOf m tₜ)).2) (kb := 3)
    (.inr ⟨rfl, rfl⟩) hlc
  obtain ⟨cn, cm, cO, cF, cH, cE⟩ := slotOK hpre he (List.mem_of_getElem? hbe) hwe (by decide)
  have hMn : (MOf m).toNat + 144 ≤ 2 ^ 64 := hM.hNw
  have hg30 : g gₜ(30) = BitVec.ofNat 64 ((mD m tₜ).chains (iOf m tₜ)).2 :=
    BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_ofNat]
      omega)
  have hb2 : (cZₜ.regions g)[2]? =
      some (ptrAt st.data.dmem (at' (MOf m) 80) + BitVec.ofNat 64 (8 * ((mD m tₜ).chains (iOf m tₜ)).2), 8) := by
    rw [Cut.regions_get]
    show some (_, 8) = _
    rw [h31]
  have hb2e : (cZₜ.envAt k g st.data).regions[2]? =
      some (ptrAt st.data.dmem (at' (MOf m) 80) + BitVec.ofNat 64 (8 * ((mD m tₜ).chains (iOf m tₜ)).2), 8) := hb2
  have hE : ∀ i < 8, (E0 m).dmem.get? (g gₜ(31) + BitVec.ofNat 64 i) = none := fun i hi => by
    rw [h31]
    exact cE i hi
  have hx : ∀ st' : MachineState, (lsS tₜ).eval (cNₜ.envAt k (edgeG [] cZₜ cNₜ wZₜ.S0 (cZₜ.envAt k g st.data))
      st'.data) = g gₜ(31) := fun st' => by
    simp only [lsS, Sym.eval, BinOp.apply, vars_envAt, low_W64, ext_W64]
    auto_ghosts
    rw [h31, show g gₜ(32) = ptrAt st.data.dmem (at' (MOf m) 80) from h32, hg30]
    congr 1
    exact ofNat_mul8 _
  have hld0 : (Sym.load 2 0 4).eval (cZₜ.envAt k g st.data) =
      wordN st.data.dmem (ptrAt st.data.dmem (at' (MOf m) 80) +
        BitVec.ofNat 64 (8 * ((mD m tₜ).chains (iOf m tₜ)).2) + BitVec.ofNat 64 0) 4 := ev_loadN hb2 cm (by decide)
  have hltE : ((mD m tₜ).chains (iOf m tₜ)).2 < lenAt st.data.dmem (at' (reg m Reg64.rdi) 80) := by omega
  have hdecE' : ∀ L : Nat, L < lenAt st.data.dmem (at' (reg m Reg64.rdi) 80) →
      ((mD m tₜ).edges L).1 = u32 st.data.dmem (at' (ptrAt st.data.dmem (at' (MOf m) 80)) (8 * L)) :=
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
  refine hC.walk hp wZₜ (by walk_ret) ?_
  auto_leaves ret (fail "no return")
    cut (refine leafNₜ hJ hC hE znOkₜ rfl hx fun st' hm hcd => ?_
         have hsame := hm.sameOutside_within hC.wf (writesWithin_limOf _)
         have hnwS : NoWrap (ptrAt st.data.dmem (at' (MOf m) 80) +
             BitVec.ofNat 64 (8 * ((mD m tₜ).chains (iOf m tₜ)).2)) 8 := cn
         have hf' : SameOutside st.data.dmem st'.data.dmem fun q => Link.Win m q ∨
             InRange (ptrAt st.data.dmem (at' (MOf m) 80) +
               BitVec.ofNat 64 (8 * ((mD m tₜ).chains (iOf m tₜ)).2)) 8 q :=
           fun q hq => hsame q fun h => hq (by
             rw [show limOf wZₜ.S0 = [(2, 4, 8)] by decide +kernel] at h
             obtain ⟨q', hq', b', sz', hb', e1, e2⟩ := h
             rw [List.mem_singleton] at hq'
             subst hq'
             dsimp only at hb' e1 e2
             rw [hb2e, Option.some.injEq, Prod.mk.injEq] at hb'
             obtain ⟨rfl, rfl⟩ := hb'
             exact .inr ((X86.Sym.inRange_iff hnwS).mpr ⟨by omega, by omega⟩))
         have hY : ∀ q, (Link.Win m q ∨ InRange (ptrAt st.data.dmem (at' (MOf m) 80) +
             BitVec.ofNat 64 (8 * ((mD m tₜ).chains (iOf m tₜ)).2)) 8 q) →
             Link.Win m q ∨ (∃ b' ∈ memBlocks st.data.dmem (MOf m), InRange b'.1 b'.2 q) ∨
               InRange (at' (MOf m) 0) 0 q := fun q h => by
           rcases h with h | h
           · exact .inl h
           · exact .inr (.inl ⟨_, hbm, inRange_within hnwS (he.inv.own _ hbm hb0).2 hwe h⟩)
         have hf : SameOutside st.data.dmem st'.data.dmem fun q => Link.Win m q ∨
             InRange (ptrAt st.data.dmem (at' (MOf m) 80) +
               BitVec.ofNat 64 (8 * ((mD m tₜ).chains (iOf m tₜ)).2)) 8 q ∨ InRange (at' (MOf m) (80 + 16)) 8 q :=
           hf'.mono fun q h => h.elim Or.inl fun h => Or.inr (Or.inl h)
         have hk := hm.kept hC.wf
         have hln : lenAt st'.data.dmem (at' (MOf m) 80) = lenAt st.data.dmem (at' (MOf m) 80) := by
           rw [len_w, len_w]
           exact congrArg BitVec.toNat (Ef.hdrKept hM he hf' hY (w := 96) (a := 0) (n := 0) (by decide)
             (by decide) (Or.inr (by decide)))
         have hn : lenAt st'.data.dmem (at' (MOf m) 80) =
             max (lenAt st.data.dmem (at' (MOf m) 80)) (((mD m tₜ).chains (iOf m tₜ)).2 + 1) := by
           rw [hln]
           omega
         have hv := Ef.vec hM he (o := 80) (i := ((mD m tₜ).chains (iOf m tₜ)).2) (.inr rfl) (by omega) hlc hf hk hn
         obtain ⟨hu0, hu1⟩ := slotU32 hm hC.wf hb2e
           (v0 := u32 st.data.dmem (at' (ptrAt st.data.dmem (at' (MOf m) 80)) (8 * ((mD m tₜ).chains (iOf m tₜ)).2)))
           (v1 := (mC m tₜ).ned) (by
             rw [show loadSym wZₜ.S0.mem 2 0 4 = .load 2 0 4 by decide +kernel, hld0,
               show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
             rfl) (by
             rw [show loadSym wZₜ.S0.mem 2 4 4 = .un .trunc .W32 (.var gₜ(27)) by decide +kernel]
             simp only [ev_un, ev_var, vars_envAt, trunc_toNat]
             auto_ghosts
             omega)
         have hk88 : word st'.data.dmem (at' (MOf m) 88) = word st.data.dmem (at' (MOf m) 88) :=
           Ef.hdrKept hM he hf' hY (w := 88) (a := 0) (n := 0) (by decide) (by decide) (Or.inr (by decide))
         have hk64 : word st'.data.dmem (at' (MOf m) 64) = word st.data.dmem (at' (MOf m) 64) :=
           Ef.hdrKept hM he hf' hY (w := 64) (a := 0) (n := 0) (by decide) (by decide) (Or.inr (by decide))
         have hE' : mE m tₜ = setV 80 (mD m tₜ) (upd (vecOf 80 (mD m tₜ)) ((mD m tₜ).chains (iOf m tₜ)).2
             (u32 st.data.dmem (at' (ptrAt st.data.dmem (at' (MOf m) 80)) (8 * ((mD m tₜ).chains (iOf m tₜ)).2)),
              (mC m tₜ).ned)) ((mD m tₜ).ned) := by
           unfold mE eOf lkE setV vecOf
           simp only [hne, ↓reduceIte, hdecE]
           rfl
         rw [hu0, hu1, hln] at hv
         refine ⟨?_, ?_, ?_, ?_, ?_⟩
         · rw [hE']
           have h : lenAt st.data.dmem (at' (MOf m) 80) = (mD m tₜ).ned := by
             show _ = (mD m tₜ).ned
             rw [← he.dec]
             rfl
           rw [h] at hv
           exact hv
         · show (edgeG [] cZₜ cNₜ wZₜ.S0 _ gₜ(23)).toNat = _
           auto_ghosts
           exact h23
         · show (edgeG [] cZₜ cNₜ wZₜ.S0 _ gₜ(27)).toNat = _
           auto_ghosts
           exact h27
         · show edgeG [] cZₜ cNₜ wZₜ.S0 _ gₜ(32) = _
           auto_ghosts
           rw [show ptrAt st'.data.dmem (at' (MOf m) 80) = ptrAt st.data.dmem (at' (MOf m) 80) by
             rw [ptr_w, ptr_w]; exact hk88]
           exact h32
         · show edgeG [] cZₜ cNₜ wZₜ.S0 _ gₜ(34) = _
           auto_ghosts
           rw [show ptrAt st'.data.dmem (at' (MOf m) 56) = ptrAt st.data.dmem (at' (MOf m) 56) by
             rw [ptr_w, ptr_w]; exact hk64]
           exact h34)
    call (fail "no call")

end

end X86.Auto.Link
