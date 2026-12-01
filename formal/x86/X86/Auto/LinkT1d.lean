module

public import X86.Auto.LinkT1c
public import X86.Auto.ViewFn
public meta import X86.Auto.LinkTWalks

/-!
# `Mem::link` by autoproof, turn 1: turn 1, the edge and the chain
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
theorem uEq1 : cU1 = { cE1 with heap := cE1.heap ++ [(edS 1, .lit 8)], hregs := [] } := rfl

/-- **The new edge**: from the edges' block loaded to the chains' block loaded, the slot a heap range. -/
theorem stepE1 (hp : Placed code k) (hpre : Pre m) {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {st : MachineState} (hJ : J1 (E0 m) J) (hA : At2H k (E0 m) 96 (OA m ++ J) cE1 (IE 1 m) g st) :
    Eventually (stepX) (fun st => ∃ J, J1 (E0 m) J ∧ ∃ g, At2H k (E0 m) 96 (OA m ++ J) cI1 (II 1 m) g st) st := by
  have hM := hpre.1.memAt
  obtain ⟨⟨he, h23, h27, hroom⟩, h32⟩ := id hA.p
  replace h27 : (g 47).toNat = (mC m 1).ned := h27
  have hed32 := ok_ned (okT hpre (t := 1) (by decide))
  have hned := mC_ned m 1
  have hlen : lenAt st.data.dmem (at' (MOf m) 80) = (mC m 1).ned := by rw [← he.dec]; rfl
  have hic : (mC m 1).ned < capAt st.data.dmem (at' (MOf m) 80) := by rw [← hlen]; exact hroom
  obtain ⟨b, hb, hw⟩ := slotIn he.inv (o := 80) (.inr rfl) hic
  have hg27 : g 47 = BitVec.ofNat 64 (mC m 1).ned :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega)
  have hxe : ptrAt st.data.dmem (at' (MOf m) 80) + BitVec.ofNat 64 (8 * (mC m 1).ned) = g 52 + g 47 * 8 := by
    rw [hg27, show g 52 = ptrAt st.data.dmem (at' (MOf m) 80) from h32]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 from rfl]
    omega
  obtain ⟨cn, cm, cO, cF, cH, cE⟩ := slotOK hpre he hb hw (by decide)
  have hO := At2H.outToHeap hA rfl hJ.2 (e := (edS 1, .lit 8))
    (x := ptrAt st.data.dmem (at' (MOf m) 80) + BitVec.ofNat 64 (8 * (mC m 1).ned)) (l := 8)
    (by rw [hxe]; rfl) cn cm (fun _ o ho => cO o ho) (fun y hy => by cases hy)
    (fun r b n hb => by
      have hb' : [(g 17, 104), (g 5, 144)][r]? = some (b, n) := hb
      rcases r with _ | _ | r <;> simp at hb' <;> obtain ⟨rfl, rfl⟩ := hb'
      · rw [hA.fixed.base_eq]; exact .inr (.inr (apart_symm cF))
      · rw [show g 5 = MOf m from hA.fixed.regs .rdi]; exact .inr (.inr (apart_symm cH))) hA.p
  rw [← uEq1] at hO
  have hC := At2H.carveH hO 48 8 0 (edS 1) (B := cV1) (P' := IV 1 m) edOk1
    (y := (ptrAt st.data.dmem (at' (MOf m) 80) + BitVec.ofNat 64 (8 * (mC m 1).ned), 8)) (by rw [hxe]; rfl) (by
      auto_ghosts
      rw [hxe]
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩) (by
      refine ⟨?_, ?_⟩
      · auto_ghosts
        exact hA.p
      · auto_ghosts
        exact hxe.symm)
  obtain ⟨⟨⟨he1, h231, h271, hroom1⟩, h321⟩, h281⟩ := id hC.p
  replace h231 : (carveG cU1 cV1 48 (edS 1) (cU1.envAt k g st.data) 43).toNat = iOf m 1 := h231
  replace h271 : (carveG cU1 cV1 48 (edS 1) (cU1.envAt k g st.data) 47).toNat = (mC m 1).ned := h271
  replace h281 : carveG cU1 cV1 48 (edS 1) (cU1.envAt k g st.data) 48 =
      ptrAt st.data.dmem (at' (MOf m) 80) + BitVec.ofNat 64 (8 * (mC m 1).ned) := h281
  have hMn : (MOf m).toNat + 144 ≤ 2 ^ 64 := hM.hNw
  have e96 : (at' (MOf m) 96).toNat = (MOf m).toNat + 96 := by
    unfold at'
    exact X86.Sym.toNat_add_ofNat _ _ (by omega)
  have hb1 : (cV1.regions (carveG cU1 cV1 48 (edS 1) (cU1.envAt k g st.data)))[1]? = some (MOf m, 144) := by
    rw [Cut.regions_get]
    show some (_, 144) = _
    rw [show carveG cU1 cV1 48 (edS 1) (cU1.envAt k g st.data) 5 = MOf m from hC.fixed.regs .rdi]
  have hb2 : (cV1.regions (carveG cU1 cV1 48 (edS 1) (cU1.envAt k g st.data)))[2]? =
      some (ptrAt st.data.dmem (at' (MOf m) 80) + BitVec.ofNat 64 (8 * (mC m 1).ned), 8) := by
    rw [Cut.regions_get]
    show some (_, 8) = _
    rw [h281]
  have hb1e : (cV1.envAt k (carveG cU1 cV1 48 (edS 1) (cU1.envAt k g st.data)) st.data).regions[1]? =
      some (MOf m, 144) := hb1
  have hb2e : (cV1.envAt k (carveG cU1 cV1 48 (edS 1) (cU1.envAt k g st.data)) st.data).regions[2]? =
      some (ptrAt st.data.dmem (at' (MOf m) 80) + BitVec.ofNat 64 (8 * (mC m 1).ned), 8) := hb2
  refine hC.walk hp wV1 (by walk_ret) ?_
  auto_leaves ret (fail "no return")
    cut (refine leafToH hC viOk1 fun st' hm hcd => ⟨fun q hq => ?_, ?_, fun hB => ⟨_, hJ.filter _, _, hB⟩⟩
         · rw [show cI1.hregs = [] from rfl] at hq; cases hq
         · have hsame := hm.sameOutside_within hC.wf (writesWithin_limOf _)
           have hnwS : NoWrap (ptrAt st.data.dmem (at' (MOf m) 80) + BitVec.ofNat 64 (8 * (mC m 1).ned)) 8 := cn
           have hb0 : b.2 ≠ 0 := by unfold Within at hw; omega
           have hY : ∀ q, (Link.Win m q ∨
               InRange (ptrAt st.data.dmem (at' (MOf m) 80) + BitVec.ofNat 64 (8 * (mC m 1).ned)) 8 q ∨
               InRange (at' (MOf m) 96) 8 q) → Link.Win m q ∨ (∃ b' ∈ memBlocks st.data.dmem (MOf m),
               InRange b'.1 b'.2 q) ∨ InRange (at' (MOf m) 96) 8 q := fun q h => by
             rcases h with h | h | h
             · exact .inl h
             · exact .inr (.inl ⟨b, hb, inRange_within hnwS (he.inv.own b hb hb0).2 hw h⟩)
             · exact .inr (.inr h)
           have hf : SameOutside st.data.dmem st'.data.dmem fun q => Link.Win m q ∨
               InRange (ptrAt st.data.dmem (at' (MOf m) 80) + BitVec.ofNat 64 (8 * (mC m 1).ned)) 8 q ∨
               InRange (at' (MOf m) 96) 8 q := fun q hq => hsame q fun h => hq (by
             rw [show limOf wV1.S1 = [(1, 96, 104), (2, 4, 8), (2, 0, 4)] by decide +kernel] at h
             obtain ⟨q', hq', b', sz', hb', e1, e2⟩ := h
             simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
             rcases hq' with rfl | rfl | rfl
             · dsimp only at hb'
               rw [hb1e, Option.some.injEq, Prod.mk.injEq] at hb'
               obtain ⟨rfl, rfl⟩ := hb'
               dsimp only at e1 e2
               exact .inr (.inr ((X86.Sym.inRange_iff (by omega)).mpr ⟨by omega, by omega⟩))
             · dsimp only at hb'
               rw [hb2e, Option.some.injEq, Prod.mk.injEq] at hb'
               obtain ⟨rfl, rfl⟩ := hb'
               dsimp only at e1 e2
               exact .inr (.inl ((X86.Sym.inRange_iff hnwS).mpr ⟨by omega, by omega⟩))
             · dsimp only at hb'
               rw [hb2e, Option.some.injEq, Prod.mk.injEq] at hb'
               obtain ⟨rfl, rfl⟩ := hb'
               dsimp only at e1 e2
               exact .inr (.inl ((X86.Sym.inRange_iff hnwS).mpr ⟨by omega, by omega⟩)))
           have hk := hm.kept hC.wf
           have hw96 := wordN_leaf hm hC.wf hb1 (o := 96) (n := 8) (by decide) (by decide)
           rw [show loadSym wV1.S1.mem 1 96 8 = .bin .add .W64 (.var 47) (.lit 1) by decide +kernel] at hw96
           have hln : lenAt st'.data.dmem (at' (MOf m) 80) = (mC m 1).ned + 1 := by
             rw [len_w]
             show (word st'.data.dmem (at' (MOf m) 96)).toNat = _
             rw [show word st'.data.dmem (at' (MOf m) 96) = wordN st'.data.dmem (MOf m + BitVec.ofNat 64 96) 8
               from rfl, hw96]
             simp only [ev_bin, ev_var, ev_lit, vars_envAt, BinOp.apply, low_W64, ext_W64]
             auto_ghosts
             have e1 : (1#64).toNat = 1 := rfl
             simp only [BitVec.toNat_add]
             omega
           have hv := Ef.vec hM he (o := 80) (i := (mC m 1).ned) (.inr rfl) (Nat.le_of_eq hlen.symm) hic hf hk
             (by show lenAt st'.data.dmem (at' (MOf m) 80) = max (lenAt st.data.dmem (at' (MOf m) 80)) _
                 rw [hln, hlen]; omega)
           have hu0 : u32 st'.data.dmem (at' (ptrAt st.data.dmem (at' (MOf m) 80)) (8 * (mC m 1).ned)) =
               yOf m 1 := by
             unfold u32
             have h := wordN_leaf hm hC.wf hb2 (o := 0) (n := 4) (by decide) (by decide)
             rw [show loadSym wV1.S1.mem 2 0 4 = .un .trunc .W32 (.var 4) by decide +kernel] at h
             rw [show at' (ptrAt st.data.dmem (at' (MOf m) 80)) (8 * (mC m 1).ned) =
               ptrAt st.data.dmem (at' (MOf m) 80) + BitVec.ofNat 64 (8 * (mC m 1).ned) + BitVec.ofNat 64 0 from by
               rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl, h]
             simp only [ev_un, ev_var, vars_envAt, trunc_toNat]
             auto_ghosts
             rw [show g 4 = reg m .rsi from hA.fixed.regs .rsi]
             simp [yOf, aOf]
           have hu1 : u32 st'.data.dmem (at' (ptrAt st.data.dmem (at' (MOf m) 80)) (8 * (mC m 1).ned + 4)) =
               noEdge := by
             unfold u32
             have h := wordN_leaf hm hC.wf hb2 (o := 4) (n := 4) (by decide) (by decide)
             rw [show loadSym wV1.S1.mem 2 4 4 = .lit 4294967295 by decide +kernel] at h
             rw [show at' (ptrAt st.data.dmem (at' (MOf m) 80)) (8 * (mC m 1).ned + 4) =
               ptrAt st.data.dmem (at' (MOf m) 80) + BitVec.ofNat 64 (8 * (mC m 1).ned) + BitVec.ofNat 64 4 from by
               unfold at'; rw [BitVec.add_assoc, ← BitVec.ofNat_add], h]
             simp only [ev_lit, BitVec.toNat_ofNat, noEdge]
           rw [hu0, hu1, hln] at hv
           have hk88 : word st'.data.dmem (at' (MOf m) 88) = word st.data.dmem (at' (MOf m) 88) :=
             Ef.hdrKept hM he hf hY (w := 88) (a := 96) (n := 8) (by decide) (by decide) (by decide)
           have hk64 : word st'.data.dmem (at' (MOf m) 64) = word st.data.dmem (at' (MOf m) 64) :=
             Ef.hdrKept hM he hf hY (w := 64) (a := 96) (n := 8) (by decide) (by decide) (by decide)
           have hl64 := hdrW hpre hC rfl he (o := 64) (by decide)
           have hmd : mD m 1 = setV 80 (mC m 1) (upd (vecOf 80 (mC m 1)) (mC m 1).ned (yOf m 1, noEdge))
               ((mC m 1).ned + 1) := by
             unfold mD lkD setV vecOf
             rfl
           refine ⟨?_, ?_, ?_, ?_, ?_⟩
           · rw [hmd]
             exact hv
           · show (edgeG [] cV1 cI1 wV1.S1 _ 43).toNat = _
             auto_ghosts
             exact h23
           · show (edgeG [] cV1 cI1 wV1.S1 _ 47).toNat = _
             auto_ghosts
             exact h27
           · show edgeG [] cV1 cI1 wV1.S1 _ 52 = _
             auto_ghosts
             rw [show ptrAt st'.data.dmem (at' (MOf m) 80) = ptrAt st.data.dmem (at' (MOf m) 80) by
               rw [ptr_w, ptr_w]; exact hk88]
             exact h32
           · show edgeG [] cV1 cI1 wV1.S1 _ 54 = _
             auto_ghosts
             rw [hl64, ptr_w, show (at' (MOf m) (56 + 8)) = at' (MOf m) 64 from rfl, hk64])
    call (fail "no call")
    trap (have hl72 := hdrW hpre hC rfl he1 (o := 72) (by decide)
          have hnch : (word st.data.dmem (at' (MOf m) 72)).toNat = (mC m 1).nch := by
            rw [← he1.dec]
            exact len_w.symm
          have hiC : iOf m 1 < (mC m 1).nch := by
            have h := ok_iC (okT hpre (t := 1) (by decide))
            rw [← lkI_A] at h
            exact h
          have hok := okT hpre (t := 1) (by decide)
          have hile := iOf_le hok
          have hn32 := ok_nch hok
          auto_no [hl72]
          have h23' : (carveG cU1 cV1 48 (edS 1) (cU1.envAt k g st.data) 43).toNat = iOf m 1 := h23
          rw [hl72, trunc_toNat] at hc
          rcases hc with hc | hc
          · omega
          · rw [beq_iff_eq] at hc
            have := congrArg BitVec.toNat hc
            rw [trunc_toNat] at this
            omega)

omit [AllocModel] [XHost] in
theorem wEq1 : cW1 = { cI1 with heap := cI1.heap ++ [(ciS 1, .lit 8)], hregs := [] } := rfl

omit [AllocModel] in
theorem hI1 {g : Nat → BitVec 64} {d : MachineData} :
    cI1.H k g d = [((edS 1).eval (cI1.envAt k g d), 8)] := rfl

/-- **The chain's last edge**: the chain's slot a heap range and carved, its last edge read. -/
theorem stepI1 (hp : Placed code k) (hpre : Pre m) {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {st : MachineState} (hJ : J1 (E0 m) J) (hA : At2H k (E0 m) 96 (OA m ++ J) cI1 (II 1 m) g st) :
    Eventually (stepX) (fun st => (∃ J, J1 (E0 m) J ∧ ∃ g, At2H k (E0 m) 96 (OA m ++ J) cM1 (IM 1 m) g st) ∨
      (∃ J, J1 (E0 m) J ∧ ∃ g, At2H k (E0 m) 96 (OA m ++ J) cL1 (IL 1 m) g st)) st := by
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
  obtain ⟨hbc, hwc⟩ := slotIn2 he.inv (o := 56) (i := iOf m 1) (kb := 2) (.inl ⟨rfl, rfl⟩) hic
  have hg27 : g 47 = BitVec.ofNat 64 (mC m 1).ned :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega)
  have hxe : (edS 1).eval (cI1.envAt k g st.data) =
      ptrAt st.data.dmem (at' (MOf m) 80) + BitVec.ofNat 64 (8 * (mC m 1).ned) := by
    simp only [edS, Sym.eval, BinOp.apply, vars_envAt, low_W64, ext_W64]
    rw [show g (gv 1 32) = ptrAt st.data.dmem (at' (MOf m) 80) from h32,
      show g (gv 1 27) = BitVec.ofNat 64 (mC m 1).ned from hg27]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits]
    omega
  have hxc : ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m 1) =
      g 54 + UnOp.apply .trunc .W32 (g 43) * 8 := by
    rw [h34]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 from rfl, trunc_toNat]
    omega
  obtain ⟨cn, cm, cO, cF, cH, cE⟩ := slotOK hpre he (List.mem_of_getElem? hbc) hwc (by decide)
  have hO := At2H.outToHeap hA rfl hJ.2 (e := (ciS 1, .lit 8))
    (x := ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m 1)) (l := 8)
    (by rw [hxc]; rfl) cn cm (fun _ o ho => cO o ho)
    (fun y hy => by
      rw [hI1, List.mem_singleton] at hy
      subst hy
      rw [hxe]
      exact slotAp he.inv hic hjc)
    (fun r b n hb => by
      have hb' : [(g 17, 104), (g 5, 144)][r]? = some (b, n) := hb
      rcases r with _ | _ | r <;> simp at hb' <;> obtain ⟨rfl, rfl⟩ := hb'
      · rw [hA.fixed.base_eq]; exact .inr (.inr (apart_symm cF))
      · rw [show g 5 = MOf m from hA.fixed.regs .rdi]; exact .inr (.inr (apart_symm cH))) hA.p
  rw [← wEq1] at hO
  have hC := At2H.carveH hO 49 8 1 (ciS 1) (B := cX1) (P' := IX 1 m) ciOk1
    (y := (ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m 1), 8)) (by rw [hxc]; rfl) (by
      auto_ghosts
      rw [hxc]
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩) (by
      refine ⟨?_, ?_⟩
      · auto_ghosts
        exact hA.p
      · auto_ghosts
        exact hxc.symm)
  obtain ⟨⟨he1, h231, h271, h321, h341⟩, h291⟩ := id hC.p
  replace h231 : (carveG cW1 cX1 49 (ciS 1) (cW1.envAt k g st.data) 43).toNat = iOf m 1 := h231
  replace h271 : (carveG cW1 cX1 49 (ciS 1) (cW1.envAt k g st.data) 47).toNat = (mC m 1).ned := h271
  replace h291 : carveG cW1 cX1 49 (ciS 1) (cW1.envAt k g st.data) 49 =
      ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m 1) := h291
  have hb1 : (cX1.regions (carveG cW1 cX1 49 (ciS 1) (cW1.envAt k g st.data)))[1]? = some (MOf m, 144) := by
    rw [Cut.regions_get]
    show some (_, 144) = _
    rw [show carveG cW1 cX1 49 (ciS 1) (cW1.envAt k g st.data) 5 = MOf m from hC.fixed.regs .rdi]
  have hb2 : (cX1.regions (carveG cW1 cX1 49 (ciS 1) (cW1.envAt k g st.data)))[2]? =
      some (ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m 1), 8) := by
    rw [Cut.regions_get]
    show some (_, 8) = _
    rw [h291]
  have hb1e : (cX1.envAt k (carveG cW1 cX1 49 (ciS 1) (cW1.envAt k g st.data)) st.data).regions[1]? =
      some (MOf m, 144) := hb1
  have hb2e : (cX1.envAt k (carveG cW1 cX1 49 (ciS 1) (cW1.envAt k g st.data)) st.data).regions[2]? =
      some (ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m 1), 8) := hb2
  have hld : (Sym.load 2 4 4).eval (cX1.envAt k (carveG cW1 cX1 49 (ciS 1) (cW1.envAt k g st.data)) st.data) =
      wordN st.data.dmem (ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m 1) +
        BitVec.ofNat 64 4) 4 := ev_loadN hb2 cm (by decide)
  have hlast : ((mD m 1).chains (iOf m 1)).2 = (wordN st.data.dmem (ptrAt st.data.dmem (at' (MOf m) 56) +
      BitVec.ofNat 64 (8 * iOf m 1) + BitVec.ofNat 64 4) 4).toNat := by
    rw [← he.dec]
    show (pairAt st.data.dmem _ _ _).2 = _
    unfold pairAt
    have hlt : iOf m 1 < lenAt st.data.dmem (at' (MOf m) 56) := by omega
    simp only [hlt, ↓reduceIte]
    unfold u32
    rw [show at' (ptrAt st.data.dmem (at' (MOf m) 56)) (8 * iOf m 1 + 4) = ptrAt st.data.dmem (at' (MOf m) 56) +
      BitVec.ofNat 64 (8 * iOf m 1) + BitVec.ofNat 64 4 from by unfold at'; rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
  have hlastlt : ((mD m 1).chains (iOf m 1)).2 = noEdge ∨ ((mD m 1).chains (iOf m 1)).2 < (mC m 1).ned := by
    have h := ok_last hok (y := yOf m 1)
    rw [← lkI_A (mOf m 1) (xOf m 1)] at h
    exact h
  have hwc2 : wordN st.data.dmem (ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m 1) +
      BitVec.ofNat 64 4) 4 = BitVec.ofNat 64 ((wordN st.data.dmem (ptrAt st.data.dmem (at' (MOf m) 56) +
      BitVec.ofNat 64 (8 * iOf m 1) + BitVec.ofNat 64 4) 4).toNat) := by
    simp
  refine hC.walk hp wX1 (by walk_ret) ?_
  auto_leaves ret (fail "no return")
    cut (first
      | refine leafToH hC (σ0 := []) (B := cM1) (P' := IM 1 m) xmOk1 fun st' hm hcd =>
          ⟨fun q hq => ?_, ?_, fun hB => Or.inl ⟨_, hJ.filter _, _, hB⟩⟩
        · rw [show cM1.hregs = [] from rfl] at hq; cases hq
        · have hc1 := hcd.1
          simp only [SBool.eval, cmp_eq, ev_lit, hld, beq_iff_eq] at hc1
          have hnoe : ((mD m 1).chains (iOf m 1)).2 = noEdge := by rw [hlast]; exact eq_noEdge hc1
          have hsame := hm.sameOutside_within hC.wf (writesWithin_limOf _)
          have hnwS : NoWrap (ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m 1)) 8 := cn
          have hb0 : (ptrAt st.data.dmem (at' (MOf m) 56), capAt st.data.dmem (at' (MOf m) 56) * 8).2 ≠ 0 := by
            have := hwc
            unfold Within at this
            dsimp only
            omega
          have hbm := List.mem_of_getElem? hbc
          have hf' : SameOutside st.data.dmem st'.data.dmem fun q => Link.Win m q ∨
              InRange (ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m 1)) 8 q :=
            fun q hq => hsame q fun h => hq (by
              rw [show limOf wX1.S0 = [(2, 0, 4)] by decide +kernel] at h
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
              InRange (at' (MOf m) 72) 8 q := hf'.mono fun q h => h.elim Or.inl fun h => Or.inr (Or.inl h)
          have hk := hm.kept hC.wf
          have hln : lenAt st'.data.dmem (at' (MOf m) 56) = lenAt st.data.dmem (at' (MOf m) 56) := by
            rw [len_w, len_w]
            exact congrArg BitVec.toNat (Ef.hdrKept hM he hf' hY (w := 72) (a := 0) (n := 0) (by decide)
              (by decide) (Or.inr (by decide)))
          have hlenC' : lenAt st.data.dmem (at' (reg m Reg64.rdi) 56) = (mC m 1).nch := hlenC
          have hn : lenAt st'.data.dmem (at' (MOf m) 56) = max (lenAt st.data.dmem (at' (MOf m) 56)) (iOf m 1 + 1) := by
            rw [hln]; omega
          have hv := Ef.vec hM he (o := 56) (i := iOf m 1) (.inl rfl) (by omega) hic hf hk hn
          have hu0 : u32 st'.data.dmem (at' (ptrAt st.data.dmem (at' (MOf m) 56)) (8 * iOf m 1)) =
              (mC m 1).ned := by
            unfold u32
            have h := wordN_leaf hm hC.wf hb2e (o := 0) (n := 4) (by decide) (by decide)
            rw [show loadSym wX1.S0.mem 2 0 4 = .un .trunc .W32 (.var 47) by decide +kernel] at h
            rw [show at' (ptrAt st.data.dmem (at' (MOf m) 56)) (8 * iOf m 1) =
              ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m 1) + BitVec.ofNat 64 0 from by
              rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl, h]
            simp only [ev_un, ev_var, vars_envAt, trunc_toNat]
            auto_ghosts
            omega
          have hu1 : u32 st'.data.dmem (at' (ptrAt st.data.dmem (at' (MOf m) 56)) (8 * iOf m 1 + 4)) = noEdge := by
            unfold u32
            have h := wordN_leaf hm hC.wf hb2e (o := 4) (n := 4) (by decide) (by decide)
            rw [show loadSym wX1.S0.mem 2 4 4 = .load 2 4 4 by decide +kernel] at h
            rw [show at' (ptrAt st.data.dmem (at' (MOf m) 56)) (8 * iOf m 1 + 4) =
              ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m 1) + BitVec.ofNat 64 4 from by
              unfold at'; rw [BitVec.add_assoc, ← BitVec.ofNat_add], h, hld, ← hlast]
            exact hnoe
          have hk88 : word st'.data.dmem (at' (MOf m) 88) = word st.data.dmem (at' (MOf m) 88) :=
            Ef.hdrKept hM he hf' hY (w := 88) (a := 0) (n := 0) (by decide) (by decide) (Or.inr (by decide))
          have hk64 : word st'.data.dmem (at' (MOf m) 64) = word st.data.dmem (at' (MOf m) 64) :=
            Ef.hdrKept hM he hf' hY (w := 64) (a := 0) (n := 0) (by decide) (by decide) (Or.inr (by decide))
          have hE : mE m 1 = setV 56 (mD m 1) (upd (vecOf 56 (mD m 1)) (iOf m 1) ((mC m 1).ned, noEdge))
              ((mD m 1).nch) := by
            unfold mE eOf lkE setV vecOf
            simp only [hnoe, ↓reduceIte]
          rw [hu0, hu1, hln] at hv
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · rw [hE]
            have h : lenAt st.data.dmem (at' (MOf m) 56) = (mD m 1).nch := hlenC
            rw [h] at hv
            exact hv
          · show (edgeG [] cX1 cM1 wX1.S0 _ 43).toNat = _
            auto_ghosts
            exact h23
          · show (edgeG [] cX1 cM1 wX1.S0 _ 47).toNat = _
            auto_ghosts
            exact h27
          · show edgeG [] cX1 cM1 wX1.S0 _ 52 = _
            auto_ghosts
            rw [show ptrAt st'.data.dmem (at' (MOf m) 80) = ptrAt st.data.dmem (at' (MOf m) 80) by
              rw [ptr_w, ptr_w]; exact hk88]
            exact h32
          · show edgeG [] cX1 cM1 wX1.S0 _ 54 = _
            auto_ghosts
            rw [show ptrAt st'.data.dmem (at' (MOf m) 56) = ptrAt st.data.dmem (at' (MOf m) 56) by
              rw [ptr_w, ptr_w]; exact hk64]
            exact h34
      | refine leafToH hC (σ0 := []) (B := cL1) (P' := IL 1 m) xlOk1 fun st' hm hcd =>
          ⟨fun q hq => ?_, ?_, fun hB => Or.inr ⟨_, hJ.filter _, _, hB⟩⟩
        · rw [show cL1.hregs = [] from rfl] at hq; cases hq
        · have hc1 := hcd.2.1
          simp only [SBool.eval, cmp_eq, ev_lit, hld, beq_eq_false_iff_ne] at hc1
          have hne : ((mD m 1).chains (iOf m 1)).2 ≠ noEdge := by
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
          · show (edgeG [] cX1 cL1 wX1.S1 _ 43).toNat = _
            auto_ghosts
            exact h23
          · show (edgeG [] cX1 cL1 wX1.S1 _ 47).toNat = _
            auto_ghosts
            exact h27
          · show edgeG [] cX1 cL1 wX1.S1 _ 52 = _
            auto_ghosts
            rw [show st'.data.dmem = st.data.dmem from hd]
            exact h32
          · show edgeG [] cX1 cL1 wX1.S1 _ 54 = _
            auto_ghosts
            rw [show st'.data.dmem = st.data.dmem from hd]
            exact h34
          · show (edgeG [] cX1 cL1 wX1.S1 _ 50).toNat = _
            auto_ghosts
            rw [hld, hlast])
    call (fail "no call")
    trap (auto_no [hld]
          rw [hld] at hc
          obtain ⟨h1, h2⟩ := hc
          have h3 := ne_noEdge h2
          have h27' : (g 47).toNat = (mC m 1).ned := h27
          rw [← hlast] at h1 h3
          omega)


end

end X86.Auto.Link
