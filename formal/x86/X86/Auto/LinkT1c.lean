module

public import X86.Auto.LinkT1b
public import X86.Auto.ViewFn
public meta import X86.Auto.LinkTWalks

/-!
# `Mem::link` by autoproof, turn 1: turn 1, the new chain and the edges room
Turn 0's steps again at turn 1's cuts (the same proofs, the named values' numbers 20 higher).
-/

namespace X86.Auto.Link

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ExecPages X86.Pilot.PushKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsCuts
open X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsLink X86.Pilot.PBits X86.Pilot.ExecScalarsRead
open X86.Pilot.ExecScalarsCongr X86.Code.F.Link_365d34c1 X86.Auto.LinkT

@[expose] public section

variable [AllocModel] [XHost] {k : Nat} {m : MachineData}

omit [AllocModel] [XHost] in
theorem pEq1 : cP1 = { cS1 with heap := cS1.heap ++ [(chS 1, .lit 8)], hregs := [] } := rfl

omit [AllocModel] [XHost] in
theorem fEq1 : cT1 = { cF1 with heap := [], hregs := [] } := rfl

/-- A leaf at the join after the chain's slot: the slot given back to the outer ranges. -/
theorem leafF1 {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState} (hJ : J1 (E0 m) J)
    (hC : At2H k (E0 m) 96 (OA m ++ J) cQ1 (IQ 1 m) g st)
    (hE : ∀ i < 8, (E0 m).dmem.get? (g 46 + BitVec.ofNat 64 i) = none) {cs : List (SBool × Bool)} {S S0 : SState}
    (hok : nextOkH [] cQ1 cF1 S0 = true) (hS : S = S0)
    (hx : ∀ st' : MachineState,
      (chS 1).eval (cF1.envAt k (edgeG [] cQ1 cF1 S (cQ1.envAt k g st.data)) st'.data) = g 46)
    (hP : ∀ st' : MachineState, Match (cQ1.envAt k g st.data) S st'.data → CondsOk (cQ1.envAt k g st.data) cs →
      IF 1 m (edgeG [] cQ1 cF1 S (cQ1.envAt k g st.data)) st'.data) :
    ∀ st', Leaf.Holds (cQ1.envAt k g st.data) k ⟨cs, S, .at cF1.i⟩ st' →
      Eventually (stepX) (fun st => ∃ J, J1 (E0 m) J ∧ ∃ g, At2H k (E0 m) 96 (OA m ++ J) cT1 (IF 1 m) g st)
        st' := by
  subst hS
  refine leafToH hC hok fun st' hm hc => ⟨fun q hq => ?_, hP st' hm hc, fun hB => ?_⟩
  · rw [show cF1.hregs = [] from rfl] at hq
    cases hq
  have hD := At2H.heapToOut hB rfl (T := []) (e := (chS 1, .lit 8))
    (x := g 46) (l := 8) rfl (by rw [hx st']; rfl) (by decide +kernel)
  rw [← fEq1, List.append_assoc] at hD
  refine ⟨_, hJ.append (J1.bytes fun i hi => ?_), _, hD⟩
  exact hE i hi

/-- **The chain's new slot**: from the chains' block loaded to the join, the slot given back. -/
theorem stepS1 (hp : Placed code k) (hpre : Pre m) {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {st : MachineState} (hJ : J1 (E0 m) J) (hA : At2H k (E0 m) 96 (OA m ++ J) cS1 (IS 1 m) g st) :
    Eventually (stepX) (fun st => ∃ J, J1 (E0 m) J ∧ ∃ g, At2H k (E0 m) 96 (OA m ++ J) cT1 (IF 1 m) g st) st := by
  have hM := hpre.1.memAt
  obtain ⟨⟨he, h23, hi, h25, hroom⟩, h33⟩ := id hA.p
  replace h25 : (g 45).toNat = (mOf m 1).nch := h25
  have hn32 := ok_nch (okT hpre (t := 1) (by decide))
  have hlen : lenAt st.data.dmem (at' (MOf m) 56) = (mOf m 1).nch := by rw [← mB_nch, ← he.dec]; rfl
  have hic : (mOf m 1).nch < capAt st.data.dmem (at' (MOf m) 56) := by rw [← hlen]; exact hroom
  obtain ⟨b, hb, hw⟩ := slotIn he.inv (o := 56) (.inl rfl) hic
  have hg25 : g 45 = BitVec.ofNat 64 (mOf m 1).nch :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega)
  have hxe : ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * (mOf m 1).nch) = g 53 + g 45 * 8 := by
    rw [hg25, show g 53 = ptrAt st.data.dmem (at' (MOf m) 56) from h33]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 from rfl]
    omega
  obtain ⟨cn, cm, cO, cF, cH, cE⟩ := slotOK hpre he hb hw (by decide)
  have hO := At2H.outToHeap hA rfl hJ.2 (e := (chS 1, .lit 8))
    (x := ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * (mOf m 1).nch)) (l := 8)
    (by rw [hxe]; rfl) cn cm (fun _ o ho => cO o ho) (fun y hy => by cases hy)
    (fun r b n hb => by
      have hb' : [(g 17, 104), (g 5, 144)][r]? = some (b, n) := hb
      rcases r with _ | _ | r <;> simp at hb' <;> obtain ⟨rfl, rfl⟩ := hb'
      · rw [hA.fixed.base_eq]; exact .inr (.inr (apart_symm cF))
      · rw [show g 5 = MOf m from hA.fixed.regs .rdi]; exact .inr (.inr (apart_symm cH))) hA.p
  rw [← pEq1] at hO
  have hC := At2H.carveH hO 46 8 0 (chS 1) (B := cQ1) (P' := IQ 1 m) chOk1
    (y := (ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * (mOf m 1).nch), 8)) (by rw [hxe]; rfl) (by
      auto_ghosts
      rw [hxe]
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩) (by
      refine ⟨?_, ?_⟩
      · auto_ghosts
        exact hA.p
      · auto_ghosts
        exact hxe.symm)
  obtain ⟨⟨⟨he1, h231, hi1, h251, hroom1⟩, h331⟩, h261⟩ := id hC.p
  replace h251 : (carveG cP1 cQ1 46 (chS 1) (cP1.envAt k g st.data) 45).toNat = (mOf m 1).nch := h251
  replace h261 : carveG cP1 cQ1 46 (chS 1) (cP1.envAt k g st.data) 46 =
      ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * (mOf m 1).nch) := h261
  have hMn : (MOf m).toNat + 144 ≤ 2 ^ 64 := hM.hNw
  have e72 : (at' (MOf m) 72).toNat = (MOf m).toNat + 72 := by
    unfold at'
    exact X86.Sym.toNat_add_ofNat _ _ (by omega)
  have hb1 : (cQ1.regions (carveG cP1 cQ1 46 (chS 1) (cP1.envAt k g st.data)))[1]? = some (MOf m, 144) := by
    rw [Cut.regions_get]
    show some (_, 144) = _
    rw [show carveG cP1 cQ1 46 (chS 1) (cP1.envAt k g st.data) 5 = MOf m from hC.fixed.regs .rdi]
  have hb2 : (cQ1.regions (carveG cP1 cQ1 46 (chS 1) (cP1.envAt k g st.data)))[2]? =
      some (ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * (mOf m 1).nch), 8) := by
    rw [Cut.regions_get]
    show some (_, 8) = _
    rw [h261]
  have hE : ∀ i < 8, (E0 m).dmem.get? (carveG cP1 cQ1 46 (chS 1) (cP1.envAt k g st.data) 46 + BitVec.ofNat 64 i) =
      none := fun i hi => by rw [h261]; exact cE i hi
  have hx : ∀ st' : MachineState, (chS 1).eval (cF1.envAt k (edgeG [] cQ1 cF1 wQ1.S0
      (cQ1.envAt k (carveG cP1 cQ1 46 (chS 1) (cP1.envAt k g st.data)) st.data)) st'.data) =
      carveG cP1 cQ1 46 (chS 1) (cP1.envAt k g st.data) 46 := fun st' => by
    simp only [chS, Sym.eval, BinOp.apply, vars_envAt, low_W64, ext_W64]
    auto_ghosts
  refine hC.walk hp wQ1 (by walk_ret) ⟨?_, trivial⟩
  · refine leafF1 (hJ.filter _) hC hE qfOk1 rfl hx fun st' hm hcd => ?_
    have hsame := hm.sameOutside_within hC.wf (writesWithin_limOf _)
    have hnwS : NoWrap (ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * (mOf m 1).nch)) 8 := cn
    have hf : SameOutside st.data.dmem st'.data.dmem fun q => Link.Win m q \/
        InRange (ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * (mOf m 1).nch)) 8 q \/
        InRange (at' (MOf m) 72) 8 q := fun q hq => hsame q fun h => hq (by
      rw [show limOf wQ1.S0 = [(1, 72, 80), (2, 0, 8)] by decide +kernel] at h
      rcases inLim_two hb1 hb2 h with h | h
      · refine .inr (.inr ((X86.Sym.inRange_iff (by omega)).mpr ?_))
        omega
      · refine .inr (.inl ((X86.Sym.inRange_iff hnwS).mpr ?_))
        omega)
    have hw72 := wordN_leaf hm hC.wf hb1 (o := 72) (n := 8) (by decide) (by decide)
    rw [show loadSym wQ1.S0.mem 1 72 8 = .bin .add .W64 (.var 45) (.lit 1) by decide +kernel] at hw72
    have hln : lenAt st'.data.dmem (at' (MOf m) 56) = (mOf m 1).nch + 1 := by
      rw [len_w]
      show (word st'.data.dmem (at' (MOf m) 72)).toNat = _
      rw [show word st'.data.dmem (at' (MOf m) 72) = wordN st'.data.dmem (MOf m + BitVec.ofNat 64 72) 8 from rfl, hw72]
      simp only [ev_bin, ev_var, ev_lit, vars_envAt, BinOp.apply, low_W64, ext_W64]
      auto_ghosts
      have e1 : (1#64).toNat = 1 := rfl
      simp only [BitVec.toNat_add]
      omega
    have hk := hm.kept hC.wf
    have hv := Ef.vec hM he (o := 56) (i := (mOf m 1).nch) (.inl rfl) (Nat.le_of_eq hlen.symm) hic hf hk
      (by show lenAt st'.data.dmem (at' (MOf m) 56) = max (lenAt st.data.dmem (at' (MOf m) 56)) _
          rw [hln, hlen]; omega)
    have hu0 : u32 st'.data.dmem (at' (ptrAt st.data.dmem (at' (MOf m) 56)) (8 * (mOf m 1).nch)) = noEdge := by
      unfold u32
      have h := wordN_leaf hm hC.wf hb2 (o := 0) (n := 4) (by decide) (by decide)
      rw [show loadSym wQ1.S0.mem 2 0 4 = .lit 4294967295 by decide +kernel] at h
      rw [show at' (ptrAt st.data.dmem (at' (MOf m) 56)) (8 * (mOf m 1).nch) =
        ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * (mOf m 1).nch) + BitVec.ofNat 64 0 from by
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl, h]
      simp only [ev_lit, BitVec.toNat_ofNat, noEdge]
    have hu1 : u32 st'.data.dmem (at' (ptrAt st.data.dmem (at' (MOf m) 56)) (8 * (mOf m 1).nch + 4)) = noEdge := by
      unfold u32
      have h := wordN_leaf hm hC.wf hb2 (o := 4) (n := 4) (by decide) (by decide)
      rw [show loadSym wQ1.S0.mem 2 4 4 = .lit 4294967295 by decide +kernel] at h
      rw [show at' (ptrAt st.data.dmem (at' (MOf m) 56)) (8 * (mOf m 1).nch + 4) =
        ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * (mOf m 1).nch) + BitVec.ofNat 64 4 from by
        unfold at'; rw [BitVec.add_assoc, ← BitVec.ofNat_add], h]
      simp only [ev_lit, BitVec.toNat_ofNat, noEdge]
    rw [hu0, hu1, hln] at hv
    refine ⟨?_, ?_⟩
    · have hmc : mC m 1 = setV 56 (mB m 1) (upd (vecOf 56 (mB m 1)) (mOf m 1).nch (noEdge, noEdge))
          ((mOf m 1).nch + 1) := by
        unfold mC lkC setV vecOf
        rw [hi, ← mB_nch]
        simp only [↓reduceIte]
      rw [hmc]
      exact hv
    · show (edgeG [] cQ1 cF1 wQ1.S0 _ 43).toNat = _
      auto_ghosts
      exact h231

/-- **The edges' room**: to the edges' block loaded, or `grow_one` on the edges first. -/
theorem stepT1 (hp : Placed code k) (hpre : Pre m) (hgr : GrowPSpec) {J : List (BitVec 64 × Nat)}
    {g : Nat → BitVec 64} {st : MachineState} (hJ : J1 (E0 m) J)
    (hA : At2H k (E0 m) 96 (OA m ++ J) cT1 (IF 1 m) g st) :
    Eventually (stepX) (fun st => (∃ J, J1 (E0 m) J ∧ ∃ g, At2H k (E0 m) 96 (OA m ++ J) cE1 (IE 1 m) g st) ∨
      (∃ J, J1 (E0 m) J ∧ ∃ g, At2H k (E0 m) 96 (OA m ++ J) cRe1 (IRe 1 m) g st)) st := by
  have hM := hpre.1.memAt
  have hok := okT hpre (t := 1) (by decide)
  obtain ⟨he, h23⟩ := id hA.p
  replace h23 : (g 43).toNat = iOf m 1 := h23
  have hned := mC_ned m 1
  have hlen : (word st.data.dmem (at' (MOf m) 96)).toNat = (mC m 1).ned := by
    rw [← he.dec]
    exact len_w.symm
  have hl96 := hdrW hpre hA rfl he (o := 96) (by decide)
  have hl80 := hdrW hpre hA rfl he (o := 80) (by decide)
  have hl88 := hdrW hpre hA rfl he (o := 88) (by decide)
  have hvle : (word st.data.dmem (at' (MOf m) 96)).toNat ≤ (word st.data.dmem (at' (MOf m) 80)).toNat := by
    have := he.inv.edges.le
    rw [len_w] at this
    exact this
  have hcap : capAt st.data.dmem (at' (MOf m) 80) = (word st.data.dmem (at' (MOf m) 80)).toNat := rfl
  have hed32 := ok_ned hok
  refine hA.walk hp wT1 (by walk_ret) ⟨?_, ?_, trivial⟩
  · refine leafToH hA (σ0 := []) (B := cE1) (P' := IE 1 m) teOk1 fun st' hm hc =>
       ⟨fun q hq => ?_, ?_, fun hB => Or.inl ⟨_, hJ, _, hB⟩⟩
    · rw [show cE1.hregs = [] from rfl] at hq; cases hq
    · have hc1 := hc.1
      simp only [SBool.eval, cmp_eq, hl96, hl80, Bool.not_eq_true', beq_eq_false_iff_ne] at hc1
      have hd := dmem_of hm hA.wf (by decide +kernel)
      have hne : (word st.data.dmem (at' (MOf m) 96)).toNat ≠ (word st.data.dmem (at' (MOf m) 80)).toNat :=
        fun h => hc1 (BitVec.eq_of_toNat_eq h)
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · show MemEff m.dmem st'.data.dmem _ _ _
        rw [hd]
        exact he
      · show (edgeG [] cT1 cE1 wT1.S0 _ 43).toNat = _
        auto_ghosts
        exact h23
      · show (edgeG [] cT1 cE1 wT1.S0 _ 47).toNat = _
        auto_ghosts
        rw [hl96]
        exact hlen
      · show lenAt st'.data.dmem _ < capAt st'.data.dmem _
        rw [show st'.data.dmem = st.data.dmem from hd, len_w, hcap]
        show (word st.data.dmem (at' (MOf m) 96)).toNat < _
        omega
      · show edgeG [] cT1 cE1 wT1.S0 _ 52 = _
        auto_ghosts
        rw [hl88, show st'.data.dmem = st.data.dmem from hd, ptr_w]
  · refine fun st1 hl => (At2H.callOJ hA hJ (allocWin hpre) hgr (σ0 := [(47, .load 1 96 8)])
      (res := []) (resM := []) (clim := [(0, 0, 8), (1, 0, 144)]) trOk1 rfl (K := stack + cW)
      (Nat.le_refl _) ?_ ?_ st1 hl).mono fun st2 ⟨J', hJ', h⟩ => Or.inr ⟨J', hJ', _, h⟩
    all_goals obtain ⟨_, hc, _⟩ := hl
    all_goals have hc1 := hc.1
    all_goals simp only [SBool.eval, cmp_eq, hl96, hl80, Bool.not_eq_false', beq_iff_eq] at hc1
    all_goals have heq := congrArg BitVec.toNat hc1
    all_goals rw [hlen] at heq
    · intro st1' hm _ _ hdf hr _ _ _ _
      have he1 : Ef m (MOf m) st1'.data (mC m 1) := Ef.walk hM he
        (hm.sameOutside_within hA.wf (writesWithin_limOf _)) (fun q h => inLimWin hpre hA rfl
          (by decide +kernel) h) (hm.kept hA.wf)
      have hdi := regM hA rfl hm (r := .rdi) (o := 80) (by decide +kernel)
      have hcp := hdrKeep hpre hA rfl hm (by decide +kernel) (o := 80) (by decide)
      have hln : lenAt st1'.data.dmem (at' (MOf m) 80) = (mC m 1).ned := by rw [← he1.dec]; rfl
      refine ⟨MOf m, 80, .inr rfl, hdi, Ef.callAt hM he1 hdf hr, ?_, ?_⟩
      · rw [hln]
        show _ = (word st1'.data.dmem (at' (MOf m) 80)).toNat
        rw [hcp]
        omega
      · show (word st1'.data.dmem (at' (MOf m) 80)).toNat < _
        rw [hcp]
        omega
    · intro st1' st2 hm hfoot hq
      have hr := At2H.rsp_call hA hm (by decide +kernel : frameCall cT1.toCut wT1.S1 96 = true)
      have he1 : Ef m (MOf m) st1'.data (mC m 1) := Ef.walk hM he
        (hm.sameOutside_within hA.wf (writesWithin_limOf _)) (fun q h => inLimWin hpre hA rfl
          (by decide +kernel) h) (hm.kept hA.wf)
      have hdi := regM hA rfl hm (r := .rdi) (o := 80) (by decide +kernel)
      obtain ⟨he2, hroom, hregs⟩ := hq (MOf m) 80 (.inr rfl) hdi (Ef.callAt hM he1 (hm.df.trans hA.df) hr)
      rw [he1.dec] at he2
      obtain ⟨c1, c2, c3, c4⟩ := callFrame hpre hA rfl rfl rfl (by decide +kernel) hfoot he1 hr he2 hregs
      refine ⟨c1, c2, c3, c4, Ef.call hM he1 hr he2, ?_, ?_, hroom⟩
      · show (gCH _ [] [] cT1 cRe1 _ _ st2.data 43).toNat = _
        auto_ghosts
        exact h23
      · show (gCH _ [] [] cT1 cRe1 _ _ st2.data 47).toNat = _
        auto_ghosts
        rw [hl96]
        exact hlen

/-- **Back from `grow_one` on the edges**: the edges' block loaded. -/
theorem stepRe1 (hp : Placed code k) (hpre : Pre m) {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {st : MachineState} (hJ : J1 (E0 m) J) (hA : At2H k (E0 m) 96 (OA m ++ J) cRe1 (IRe 1 m) g st) :
    Eventually (stepX) (fun st => ∃ J, J1 (E0 m) J ∧ ∃ g, At2H k (E0 m) 96 (OA m ++ J) cE1 (IE 1 m) g st) st := by
  obtain ⟨he, h23, h27, hroom⟩ := id hA.p
  replace h23 : (g 43).toNat = iOf m 1 := h23
  replace h27 : (g 47).toNat = (mC m 1).ned := h27
  have hl88 := hdrW hpre hA rfl he (o := 88) (by decide)
  refine hA.walk hp wRe1 (by walk_ret) ⟨?_, trivial⟩
  · refine leafToH hA (σ0 := []) (B := cE1) (P' := IE 1 m) reOk1 fun st' hm hc =>
      ⟨fun q hq => ?_, ?_, fun hB => ⟨_, hJ, _, hB⟩⟩
    · rw [show cE1.hregs = [] from rfl] at hq; cases hq
    · have hd := dmem_of hm hA.wf (by decide +kernel)
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · show MemEff m.dmem st'.data.dmem _ _ _
        rw [hd]
        exact he
      · show (edgeG [] cRe1 cE1 wRe1.S0 _ 43).toNat = _
        auto_ghosts
        exact h23
      · show (edgeG [] cRe1 cE1 wRe1.S0 _ 47).toNat = _
        auto_ghosts
        exact h27
      · show lenAt st'.data.dmem _ < capAt st'.data.dmem _
        rw [show st'.data.dmem = st.data.dmem from hd]
        exact hroom
      · show edgeG [] cRe1 cE1 wRe1.S0 _ 52 = _
        auto_ghosts
        rw [hl88, show st'.data.dmem = st.data.dmem from hd, ptr_w]

end

end X86.Auto.Link
