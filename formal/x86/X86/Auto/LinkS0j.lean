module

public import X86.Auto.LinkS0i
public meta import X86.Auto.LinkTWalks

/-!
# `Mem::link` by autoproof, turn 0: the chain's last edge
-/

namespace X86.Auto.Link

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ExecPages X86.Pilot.PushKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsCuts
open X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsLink X86.Pilot.PBits X86.Pilot.ExecScalarsRead
open X86.Pilot.ExecScalarsCongr X86.Code.F.Link_365d34c1 X86.Auto.LinkT

@[expose] public section

variable [AllocModel]

/-- The chain's slot carved (29). -/
def IX (t : Nat) (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  II t m g d ∧ g (gv t 29) = ptrAt d.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m t)

/-- The chain's head or the last edge's next written (`mE`): the blocks as they are. -/
def IM (t : Nat) (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Ef m (MOf m) d (mE m t) ∧ (g (gv t 23)).toNat = iOf m t ∧ (g (gv t 27)).toNat = (mC m t).ned ∧
    g (gv t 32) = ptrAt d.dmem (at' (MOf m) 80) ∧ g (gv t 34) = ptrAt d.dmem (at' (MOf m) 56)

/-- The chain has a last edge (30), the chain's tail still to write. -/
def IL (t : Nat) (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  II t m g d ∧ ((mD m t).chains (iOf m t)).2 ≠ noEdge ∧ (g (gv t 30)).toNat = ((mD m t).chains (iOf m t)).2

omit [AllocModel] in
theorem wEq0 : cW0 = { cI0 with heap := cI0.heap ++ [(ciS 0, .lit 8)], hregs := [] } := rfl

omit [AllocModel] in
theorem ne_noEdge {w : BitVec 64} (h : w ≠ 4294967295#64) : w.toNat ≠ noEdge := fun he =>
  h (BitVec.eq_of_toNat_eq (by simpa [noEdge] using he))

omit [AllocModel] in
theorem eq_noEdge {w : BitVec 64} (h : w = 4294967295#64) : w.toNat = noEdge := by
  rw [h]
  rfl

variable [XHost] {k : Nat} {m : MachineData}

omit [AllocModel] in
theorem hI0 {g : Nat → BitVec 64} {d : MachineData} :
    cI0.H k g d = [((edS 0).eval (cI0.envAt k g d), 8)] := rfl

/-- **The chain's last edge**: the chain's slot a heap range and carved, its last edge read. -/
theorem stepI0 (hp : Placed code k) (hpre : Pre m) {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {st : MachineState} (hJ : J1 (E0 m) J) (hA : At2H k (E0 m) 96 (OA m ++ J) cI0 (II 0 m) g st) :
    Eventually (stepX) (fun st => (∃ J, J1 (E0 m) J ∧ ∃ g, At2H k (E0 m) 96 (OA m ++ J) cM0 (IM 0 m) g st) ∨
      (∃ J, J1 (E0 m) J ∧ ∃ g, At2H k (E0 m) 96 (OA m ++ J) cL0 (IL 0 m) g st)) st := by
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
    show _ = (mD m 0).nch
    rw [← he.dec]
    rfl
  have hlenE : lenAt st.data.dmem (at' (MOf m) 80) = (mC m 0).ned + 1 := by
    show _ = (mD m 0).ned
    rw [← he.dec]
    rfl
  have hic : iOf m 0 < capAt st.data.dmem (at' (MOf m) 56) := by
    have := he.inv.chains.le
    omega
  have hjc : (mC m 0).ned < capAt st.data.dmem (at' (MOf m) 80) := by
    have := he.inv.edges.le
    omega
  obtain ⟨hbc, hwc⟩ := slotIn2 he.inv (o := 56) (i := iOf m 0) (kb := 2) (.inl ⟨rfl, rfl⟩) hic
  have hg27 : g 27 = BitVec.ofNat 64 (mC m 0).ned :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega)
  have hxe : (edS 0).eval (cI0.envAt k g st.data) =
      ptrAt st.data.dmem (at' (MOf m) 80) + BitVec.ofNat 64 (8 * (mC m 0).ned) := by
    simp only [edS, Sym.eval, BinOp.apply, vars_envAt, low_W64, ext_W64]
    rw [show g (gv 0 32) = ptrAt st.data.dmem (at' (MOf m) 80) from h32,
      show g (gv 0 27) = BitVec.ofNat 64 (mC m 0).ned from hg27]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits]
    omega
  have hxc : ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m 0) =
      g 34 + UnOp.apply .trunc .W32 (g 23) * 8 := by
    rw [h34]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 from rfl, trunc_toNat]
    omega
  obtain ⟨cn, cm, cO, cF, cH, cE⟩ := slotOK hpre he (List.mem_of_getElem? hbc) hwc (by decide)
  have hO := At2H.outToHeap hA rfl hJ.2 (e := (ciS 0, .lit 8))
    (x := ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m 0)) (l := 8)
    (by rw [hxc]; rfl) cn cm (fun _ o ho => cO o ho)
    (fun y hy => by
      rw [hI0, List.mem_singleton] at hy
      subst hy
      rw [hxe]
      exact slotAp he.inv hic hjc)
    (fun r b n hb => by
      have hb' : [(g 17, 104), (g 5, 144)][r]? = some (b, n) := hb
      rcases r with _ | _ | r <;> simp at hb' <;> obtain ⟨rfl, rfl⟩ := hb'
      · rw [hA.fixed.base_eq]; exact .inr (.inr (apart_symm cF))
      · rw [show g 5 = MOf m from hA.fixed.regs .rdi]; exact .inr (.inr (apart_symm cH))) hA.p
  rw [← wEq0] at hO
  have hC := At2H.carveH hO 29 8 1 (ciS 0) (B := cX0) (P' := IX 0 m) ciOk0
    (y := (ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m 0), 8)) (by rw [hxc]; rfl) (by
      auto_ghosts
      rw [hxc]
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩) (by
      refine ⟨?_, ?_⟩
      · auto_ghosts
        exact hA.p
      · auto_ghosts
        exact hxc.symm)
  obtain ⟨⟨he1, h231, h271, h321, h341⟩, h291⟩ := id hC.p
  replace h231 : (carveG cW0 cX0 29 (ciS 0) (cW0.envAt k g st.data) 23).toNat = iOf m 0 := h231
  replace h271 : (carveG cW0 cX0 29 (ciS 0) (cW0.envAt k g st.data) 27).toNat = (mC m 0).ned := h271
  replace h291 : carveG cW0 cX0 29 (ciS 0) (cW0.envAt k g st.data) 29 =
      ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m 0) := h291
  have hb1 : (cX0.regions (carveG cW0 cX0 29 (ciS 0) (cW0.envAt k g st.data)))[1]? = some (MOf m, 144) := by
    rw [Cut.regions_get]
    show some (_, 144) = _
    rw [show carveG cW0 cX0 29 (ciS 0) (cW0.envAt k g st.data) 5 = MOf m from hC.fixed.regs .rdi]
  have hb2 : (cX0.regions (carveG cW0 cX0 29 (ciS 0) (cW0.envAt k g st.data)))[2]? =
      some (ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m 0), 8) := by
    rw [Cut.regions_get]
    show some (_, 8) = _
    rw [h291]
  have hb1e : (cX0.envAt k (carveG cW0 cX0 29 (ciS 0) (cW0.envAt k g st.data)) st.data).regions[1]? =
      some (MOf m, 144) := hb1
  have hb2e : (cX0.envAt k (carveG cW0 cX0 29 (ciS 0) (cW0.envAt k g st.data)) st.data).regions[2]? =
      some (ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m 0), 8) := hb2
  have hld : (Sym.load 2 4 4).eval (cX0.envAt k (carveG cW0 cX0 29 (ciS 0) (cW0.envAt k g st.data)) st.data) =
      wordN st.data.dmem (ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m 0) +
        BitVec.ofNat 64 4) 4 := ev_loadN hb2 cm (by decide)
  have hlast : ((mD m 0).chains (iOf m 0)).2 = (wordN st.data.dmem (ptrAt st.data.dmem (at' (MOf m) 56) +
      BitVec.ofNat 64 (8 * iOf m 0) + BitVec.ofNat 64 4) 4).toNat := by
    rw [← he.dec]
    show (pairAt st.data.dmem _ _ _).2 = _
    unfold pairAt
    have hlt : iOf m 0 < lenAt st.data.dmem (at' (MOf m) 56) := by omega
    simp only [hlt, ↓reduceIte]
    unfold u32
    rw [show at' (ptrAt st.data.dmem (at' (MOf m) 56)) (8 * iOf m 0 + 4) = ptrAt st.data.dmem (at' (MOf m) 56) +
      BitVec.ofNat 64 (8 * iOf m 0) + BitVec.ofNat 64 4 from by unfold at'; rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
  have hlastlt : ((mD m 0).chains (iOf m 0)).2 = noEdge ∨ ((mD m 0).chains (iOf m 0)).2 < (mC m 0).ned := by
    have h := ok_last hok (y := yOf m 0)
    rw [← lkI_A (mOf m 0) (xOf m 0)] at h
    exact h
  have hwc2 : wordN st.data.dmem (ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m 0) +
      BitVec.ofNat 64 4) 4 = BitVec.ofNat 64 ((wordN st.data.dmem (ptrAt st.data.dmem (at' (MOf m) 56) +
      BitVec.ofNat 64 (8 * iOf m 0) + BitVec.ofNat 64 4) 4).toNat) := by
    simp
  refine hC.walk hp wX0 (by walk_ret) ?_
  auto_leaves ret (fail "no return")
    cut (first
      | refine leafToH hC (σ0 := []) (B := cM0) (P' := IM 0 m) xmOk0 fun st' hm hcd =>
          ⟨fun q hq => ?_, ?_, fun hB => Or.inl ⟨_, hJ.filter _, _, hB⟩⟩
        · rw [show cM0.hregs = [] from rfl] at hq; cases hq
        · have hc1 := hcd.1
          simp only [SBool.eval, cmp_eq, ev_lit, hld, beq_iff_eq] at hc1
          have hnoe : ((mD m 0).chains (iOf m 0)).2 = noEdge := by rw [hlast]; exact eq_noEdge hc1
          have hsame := hm.sameOutside_within hC.wf (writesWithin_limOf _)
          have hnwS : NoWrap (ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m 0)) 8 := cn
          have hb0 : (ptrAt st.data.dmem (at' (MOf m) 56), capAt st.data.dmem (at' (MOf m) 56) * 8).2 ≠ 0 := by
            have := hwc
            unfold Within at this
            dsimp only
            omega
          have hbm := List.mem_of_getElem? hbc
          have hf' : SameOutside st.data.dmem st'.data.dmem fun q => Link.Win m q ∨
              InRange (ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m 0)) 8 q :=
            fun q hq => hsame q fun h => hq (by
              rw [show limOf wX0.S0 = [(2, 0, 4)] by decide +kernel] at h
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
              InRange (at' (MOf m) 72) 8 q := hf'.mono fun q h => h.elim Or.inl fun h => Or.inr (Or.inl h)
          have hk := hm.kept hC.wf
          have hln : lenAt st'.data.dmem (at' (MOf m) 56) = lenAt st.data.dmem (at' (MOf m) 56) := by
            rw [len_w, len_w]
            exact congrArg BitVec.toNat (Ef.hdrKept hM he hf' hY (w := 72) (a := 0) (n := 0) (by decide)
              (by decide) (Or.inr (by decide)))
          have hlenC' : lenAt st.data.dmem (at' (reg m Reg64.rdi) 56) = (mC m 0).nch := hlenC
          have hn : lenAt st'.data.dmem (at' (MOf m) 56) = max (lenAt st.data.dmem (at' (MOf m) 56)) (iOf m 0 + 1) := by
            rw [hln]; omega
          have hv := Ef.vec hM he (o := 56) (i := iOf m 0) (.inl rfl) (by omega) hic hf hk hn
          have hu0 : u32 st'.data.dmem (at' (ptrAt st.data.dmem (at' (MOf m) 56)) (8 * iOf m 0)) =
              (mC m 0).ned := by
            unfold u32
            have h := wordN_leaf hm hC.wf hb2e (o := 0) (n := 4) (by decide) (by decide)
            rw [show loadSym wX0.S0.mem 2 0 4 = .un .trunc .W32 (.var 27) by decide +kernel] at h
            rw [show at' (ptrAt st.data.dmem (at' (MOf m) 56)) (8 * iOf m 0) =
              ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m 0) + BitVec.ofNat 64 0 from by
              rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl, h]
            simp only [ev_un, ev_var, vars_envAt, trunc_toNat]
            auto_ghosts
            omega
          have hu1 : u32 st'.data.dmem (at' (ptrAt st.data.dmem (at' (MOf m) 56)) (8 * iOf m 0 + 4)) = noEdge := by
            unfold u32
            have h := wordN_leaf hm hC.wf hb2e (o := 4) (n := 4) (by decide) (by decide)
            rw [show loadSym wX0.S0.mem 2 4 4 = .load 2 4 4 by decide +kernel] at h
            rw [show at' (ptrAt st.data.dmem (at' (MOf m) 56)) (8 * iOf m 0 + 4) =
              ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m 0) + BitVec.ofNat 64 4 from by
              unfold at'; rw [BitVec.add_assoc, ← BitVec.ofNat_add], h, hld, ← hlast]
            exact hnoe
          have hk88 : word st'.data.dmem (at' (MOf m) 88) = word st.data.dmem (at' (MOf m) 88) :=
            Ef.hdrKept hM he hf' hY (w := 88) (a := 0) (n := 0) (by decide) (by decide) (Or.inr (by decide))
          have hk64 : word st'.data.dmem (at' (MOf m) 64) = word st.data.dmem (at' (MOf m) 64) :=
            Ef.hdrKept hM he hf' hY (w := 64) (a := 0) (n := 0) (by decide) (by decide) (Or.inr (by decide))
          have hE : mE m 0 = setV 56 (mD m 0) (upd (vecOf 56 (mD m 0)) (iOf m 0) ((mC m 0).ned, noEdge))
              ((mD m 0).nch) := by
            unfold mE eOf lkE setV vecOf
            simp only [hnoe, ↓reduceIte]
          rw [hu0, hu1, hln] at hv
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · rw [hE]
            have h : lenAt st.data.dmem (at' (MOf m) 56) = (mD m 0).nch := hlenC
            rw [h] at hv
            exact hv
          · show (edgeG [] cX0 cM0 wX0.S0 _ 23).toNat = _
            auto_ghosts
            exact h23
          · show (edgeG [] cX0 cM0 wX0.S0 _ 27).toNat = _
            auto_ghosts
            exact h27
          · show edgeG [] cX0 cM0 wX0.S0 _ 32 = _
            auto_ghosts
            rw [show ptrAt st'.data.dmem (at' (MOf m) 80) = ptrAt st.data.dmem (at' (MOf m) 80) by
              rw [ptr_w, ptr_w]; exact hk88]
            exact h32
          · show edgeG [] cX0 cM0 wX0.S0 _ 34 = _
            auto_ghosts
            rw [show ptrAt st'.data.dmem (at' (MOf m) 56) = ptrAt st.data.dmem (at' (MOf m) 56) by
              rw [ptr_w, ptr_w]; exact hk64]
            exact h34
      | refine leafToH hC (σ0 := []) (B := cL0) (P' := IL 0 m) xlOk0 fun st' hm hcd =>
          ⟨fun q hq => ?_, ?_, fun hB => Or.inr ⟨_, hJ.filter _, _, hB⟩⟩
        · rw [show cL0.hregs = [] from rfl] at hq; cases hq
        · have hc1 := hcd.2.1
          simp only [SBool.eval, cmp_eq, ev_lit, hld, beq_eq_false_iff_ne] at hc1
          have hne : ((mD m 0).chains (iOf m 0)).2 ≠ noEdge := by
            rw [hlast]
            intro h
            apply hc1
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_ofNat]
            simp only [noEdge] at h
            omega
          have hd := dmem_of hm hC.wf (by decide +kernel)
          refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, hne, ?_⟩
          · show MemEff m.dmem st'.data.dmem _ _ _
            rw [hd]
            exact he
          · show (edgeG [] cX0 cL0 wX0.S1 _ 23).toNat = _
            auto_ghosts
            exact h23
          · show (edgeG [] cX0 cL0 wX0.S1 _ 27).toNat = _
            auto_ghosts
            exact h27
          · show edgeG [] cX0 cL0 wX0.S1 _ 32 = _
            auto_ghosts
            rw [show st'.data.dmem = st.data.dmem from hd]
            exact h32
          · show edgeG [] cX0 cL0 wX0.S1 _ 34 = _
            auto_ghosts
            rw [show st'.data.dmem = st.data.dmem from hd]
            exact h34
          · show (edgeG [] cX0 cL0 wX0.S1 _ 30).toNat = _
            auto_ghosts
            rw [hld, hlast])
    call (fail "no call")
    trap (auto_no [hld]
          rw [hld] at hc
          obtain ⟨h1, h2⟩ := hc
          have h3 := ne_noEdge h2
          have h27' : (g 27).toNat = (mC m 0).ned := h27
          rw [← hlast] at h1 h3
          omega)

end

end X86.Auto.Link
