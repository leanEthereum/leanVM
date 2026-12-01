module

public import X86.Auto.FRecPf6
public import X86.Auto.ViewGrpCall
public import X86.Auto.ViewGrpB
public meta import X86.Auto.FRecCuts
public meta import X86.Sym

/-!
# `fors_recover`: the call to `path_fold`, by `At2H.callG`

The movement model (`ViewGrp*.lean`): the hints a group (the header its fixed cell, the blocks moving), the erased
entry `e0G`, the leaf's footprint in owned cells `footPf` (one decision), the callee's `HintsMov` as a `Mov`,
`Sep.site` for the views and the move since the entry (`pfMovG`); `IP` the invariant after the call.
-/

namespace X86.Auto.FRec

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot
open X86.Pilot.ADCallees (Strm)
open X86.Pilot.MallocKit (W)
open X86.Auto.Pfx (Dg dgAt dgB)
open X86.Auto.PfF (hintsF foldF)
open X86.Auto.FRecC (cE cH cS cC cL cP cK vC vL vP vK)
open X86.Code.F.Fors_fors_recover_532f93ae

@[expose] public section

section
variable [AllocModel]

/-- The owned cells but the hints' header. -/
def ownG (m : MachineData) : List Rng :=
  [(W FRF m, stack + FRF + 8), (outF m, 16), (pkF m, 16), (lvF m, 192), (opF m, 4224)]

end

section
variable [XHostV] [AllocModel] {k : Nat} {hs : List Strm} {m : MachineData}

omit [AllocModel] in
theorem heapL {g : Nat → BitVec 64} {d : MachineData} : cL.H k g d = [(g 2, 192), (g 8, 4224), (g 4, 16)] := by
  show [((Sym.var 2).eval _, ((Sym.lit 192).eval _).toNat), ((Sym.var 8).eval _, ((Sym.lit 4224).eval _).toNat),
    ((Sym.var 4).eval _, ((Sym.lit 16).eval _).toNat)] = _
  simp only [ev_var, ev_lit, vars_envAt]
  rfl

/-- The frame's bytes (with the return slot) are in the stack cell. -/
theorem fr_in_stack (hp : PreV hs m) {a : BitVec 64} (h1 : (rspOf m - BitVec.ofNat 64 560).toNat ≤ a.toNat)
    (h2 : a.toNat < (rspOf m - BitVec.ofNat 64 560).toNat + 568) : In (W FRF m, stack + FRF + 8) a := by
  have h' : stack + 1872 ≤ (rspOf m).toNat := hp.sp
  have hn := hp.hv.sep.nw (W FRF m, stack + FRF + 8) (by simp [own])
  have e1 : (W FRF m).toNat = (rspOf m).toNat - (stack + 1872) := toNat_below h'
  have e2 := toNat_below (x := rspOf m) (c := 560) (by omega_only [h'])
  show InRange (W FRF m) (stack + FRF + 8) a
  rw [inRange_iff hn]
  show (W FRF m).toNat ≤ a.toNat ∧ a.toNat < (W FRF m).toNat + (stack + 1872 + 8)
  omega_only [e1, e2, h1, h2, h']

/-- **After `path_fold`**: the hints hold the tree's pushes, the root in the frame's slot (ghosts 30, 31). -/
def IP (hs : List Strm) (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (g 18).toNat < 24 ∧ HintsV d.dmem (own m) (ro m) (hF m) (hintsC hs m ((g 18).toNat + 1)) ∧
    HintsMov m.dmem d.dmem (hF m) hs (base, 0) (Fw m) (hintsC hs m ((g 18).toNat + 1)) ∧
    (∀ j < (g 18).toNat, dgAt d.dmem (rootA m + BitVec.ofNat 64 (16 * j)) = rootF m j) ∧
    d.regs.get64 .r14 = BitVec.ofNat 64 (1024 * (g 18).toNat) ∧ Kp m d.dmem ∧
    (g 30, g 31) = rootF m (g 18).toNat

theorem rsp_sub_add (hp : PreV hs m) {x o y : Nat} (h : o + y = x) (hx : x ≤ stack + 1872) :
    rspOf m - BitVec.ofNat 64 x + BitVec.ofNat 64 o = rspOf m - BitVec.ofNat 64 y := by
  have h' : stack + 1872 ≤ (rspOf m).toNat := hp.sp
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_ofNat _ _ (by have := (rspOf m).isLt; rw [toNat_below (by omega_only [h', hx])]; omega_only [h', h, hx,
    this]),
    toNat_below (by omega_only [h', hx]), toNat_below (by omega_only [h', h, hx])]
  omega_only [h', h, hx]

omit [XHostV] [AllocModel] in
/-- The erased entry: the header and the hints' cells. -/
theorem e0G : E0 hs m = eraseM m (InC ([(hF m, 24)] ++ hintsCells m.dmem (hF m) hs)) := by
  unfold E0
  congr 1
  funext a
  apply propext
  rw [inC_append, ← inHints_iff]
  unfold XH InC
  simp

variable {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st st1 st2 : MachineState}

/-- The views at the call leaf over the hints' group, and its cells since the entry. -/
theorem leafG (hpre : PreV hs m) (hA : At2H k (E0 hs m) 560 (allocO m 560 cW ++ J) cL (IL hs m) g st)
    (hm : Match (cL.envAt k g st.data) vL.S0 st1.data) :
    Sep st1.data.dmem (ownG m ++ [(hF m, 24)] ++ hintsCells st1.data.dmem (hF m) (hintsC hs m (g 18).toNat))
      (ro m) ∧ ∀ a, InC (hintsCells st1.data.dmem (hF m) (hintsC hs m (g 18).toNat)) a →
        InC (hintsCells m.dmem (hF m) hs) a ∨ m.dmem.get? a = none := by
  have hI := (pfIL1 hpre hA hm).1
  have hS := (HintsV.gv (pre := [(W FRF m, stack + FRF + 8)]) hI.2.1).sep
  rw [Grp.hdrs_one, Grp.at_one] at hS
  exact ⟨hS, fun a h => (HintsMov.mov hI.2.2.1).new a h⟩

/-- **The leaf's footprint in owned cells**: the frame and the output regions, the heap ranges, the window. -/
theorem footPf (hpre : PreV hs m) (hA : At2H k (E0 hs m) 560 (allocO m 560 cW ++ J) cL (IL hs m) g st) :
    FootIn cL k g st.data (E0 hs m) 560 cW vL.S0 (ownG m) := by
  have hn := hpre.hv.sep.nw (W FRF m, stack + FRF + 8) (by simp [own])
  refine At2H.footIn hA (Cl := [(0, 17, 568), (1, 5, 16)]) (by decide +kernel) (fun q hq a h => ?_) ?_ fun a h => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · have hnw := hA.wf.noWrap 0 (g 17) 568 (by show (cL.regions g)[0]? = _; rw [Cut.regions_get]; rfl)
      rw [inRange_iff hnw, Fixed.frame (m0 := E0 hs m) hA.fixed] at h
      exact ⟨_, List.mem_cons_self .., fr_in_stack hpre h.1 h.2⟩
    · rw [show g 5 = outF m from Fixed.rdi (m0 := E0 hs m) hA.fixed] at h
      exact ⟨(outF m, 16), List.mem_cons_of_mem _ (List.mem_cons_self ..), h⟩
  · rw [heapL, Fixed.rcx (m0 := E0 hs m) hA.fixed, Fixed.r8 (m0 := E0 hs m) hA.fixed,
      Fixed.rsi (m0 := E0 hs m) hA.fixed]
    intro o ho a h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl
    · exact ⟨(lvF m, 192), List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_self ..))), h⟩
    · exact ⟨(opF m, 4224), List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))), h⟩
    · exact ⟨(pkF m, 16), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), h⟩
  · change InRange (winBase m 560 cW) (stack + cW) a at h
    rw [winBase_eq] at h
    have hw : Wi (W FRF m, stack + cW) (W FRF m, stack + FRF + 8) :=
      ⟨Nat.le_refl _, by show (W FRF m).toNat + (stack + 1312) ≤ (W FRF m).toNat + (stack + 1872 + 8); omega_only []⟩
    exact ⟨_, List.mem_cons_self .., in_wi hw hn h⟩

/-- **Across `path_fold`**: its move of the hints' group, the views and the move since the entry, the kept cells,
the roots array. -/
theorem pfMovG (hpre : PreV hs m) (hA : At2H k (E0 hs m) 560 (allocO m 560 cW ++ J) cL (IL hs m) g st)
    (hm : Match (cL.envAt k g st.data) vL.S0 st1.data)
    (hq : PfF.PostV (hintsC hs m (g 18).toNat) st1.data st2.data) :
    Mov st1.data.dmem st2.data.dmem (hintsCells st1.data.dmem (hF m) (hintsC hs m (g 18).toNat))
        (hintsCells st2.data.dmem (hF m) (hintsC hs m ((g 18).toNat + 1)))
        ((hF m, 24) :: [(W PfF.FR st1.data, stack + PfF.FR), (PfF.curOf st1.data, 16), (PfF.outOf st1.data, 16)]) ∧
      HintsV st2.data.dmem (own m) (ro m) (hF m) (hintsC hs m ((g 18).toNat + 1)) ∧
      HintsMov m.dmem st2.data.dmem (hF m) hs (base, 0) (Fw m) (hintsC hs m ((g 18).toNat + 1)) ∧
      Kp m st2.data.dmem ∧ SameOn st1.data.dmem st2.data.dmem (rootA m, 384) := by
  have hI := (pfIL1 hpre hA hm).1
  obtain ⟨hdi, hsi, -, hr8, -, -⟩ := pfRegs hpre hA hm
  obtain ⟨hpk, hidx, hc, hs', hsib, hleaf⟩ := pfEqs hpre hA hm
  have h' : stack + 1872 ≤ (rspOf m).toNat := hpre.sp
  have hrsp0 := At2H.rsp_call hA hm (by decide +kernel : frameCall cL.toCut vL.S0 560 = true)
  have hrsp : rspOf st1.data = rspOf m - BitVec.ofNat 64 560 := hrsp0
  have he := hq.2.1
  rw [show PfF.hOf st1.data = hF m from hr8, show PfF.hintsOf (hintsC hs m (g 18).toNat) st1.data =
    hintsC hs m ((g 18).toNat + 1) by unfold PfF.hintsOf; rw [hpk, hidx, hc, hs', hleaf]
                                      exact hintsF_congr (fun z hz => hsib z hz) 10 (Nat.le_refl _)] at he
  obtain ⟨hS, -⟩ := leafG hpre hA hm
  have hM := HintsMov.mov he.mov
  -- the callee's cells: its window the stack cell's start, the leaf's block and the output pieces of it
  have eF : W PfF.FR st1.data = W FRF m := by
    unfold W
    simp only [PfF.FR, FRF]
    rw [hrsp]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_below (by rw [toNat_below (by omega_only [h'])]; omega_only [h']), toNat_below (by omega_only [h']),
      toNat_below (by omega_only [h'])]
    omega_only [h']
  have ecur : PfF.curOf st1.data = W FRF m + BitVec.ofNat 64 (stack + 1424) := by
    rw [w_add hpre (o := stack + 1424) (x := 448) (by omega)]; exact hsi
  have eout : PfF.outOf st1.data = W FRF m + BitVec.ofNat 64 (stack + 1408) := by
    rw [w_add hpre (o := stack + 1408) (x := 464) (by omega)]; exact hdi
  have hwF : Wi (W FRF m, stack + PfF.FR) (W FRF m, stack + FRF) :=
    ⟨Nat.le_refl _, by show (W FRF m).toNat + (stack + 1312) ≤ (W FRF m).toNat + (stack + 1872); omega_only []⟩
  have hw0 : Wi (W FRF m, stack + PfF.FR) (W FRF m, stack + FRF + 8) := wi_ext hwF (by omega_only [])
  have hw : ∀ o l, o + l ≤ stack + 1872 → 0 < l → Wi (W FRF m + BitVec.ofNat 64 o, l) (W FRF m, stack + FRF + 8) :=
    fun o l h hl => wi_ext (stk_wi hpre h hl) (by omega_only [])
  have hFI : All2 (WIn (ownG m ++ [(hF m, 24)])) [5, 0, 0, 0]
      ((hF m, 24) :: [(W PfF.FR st1.data, stack + PfF.FR), (PfF.curOf st1.data, 16), (PfF.outOf st1.data, 16)]) := by
    rw [eF, ecur, eout]
    exact .cons ⟨_, rfl, wi_refl _⟩ (.cons ⟨_, rfl, hw0⟩
      (.cons ⟨_, rfl, hw _ _ (by omega_only []) (by omega_only [])⟩
        (.cons ⟨_, rfl, hw _ _ (by omega_only []) (by omega_only [])⟩ .nil)))
  have hFw : ∀ a, InC ((hF m, 24) :: [(W PfF.FR st1.data, stack + PfF.FR), (PfF.curOf st1.data, 16),
      (PfF.outOf st1.data, 16)]) a → InC ((hF m, 24) :: Fw m) a := fun a ⟨c, hc, h⟩ => by
    rw [eF, ecur, eout] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact ⟨_, List.mem_cons_self .., h⟩
    · obtain ⟨c', hc', h'⟩ := fw_in hpre hwF a h
      exact ⟨c', List.mem_cons_of_mem _ hc', h'⟩
    all_goals
      obtain ⟨c', hc', h'⟩ := fw_in hpre (stk_wi hpre (by omega_only []) (by omega_only [])) a h
      exact ⟨c', List.mem_cons_of_mem _ hc', h'⟩
  obtain ⟨hS2, hM2, hown, hro⟩ := hS.site (HintsMov.mov hI.2.2.1) hM he.cellsOk hFI hFw
  -- the roots array: a piece of the stack cell below the callee's cells
  have hn := hpre.hv.sep.nw (W FRF m, stack + FRF + 8) (by simp [own])
  have e2 : (rootA m).toNat = (rspOf m).toNat - 432 := toNat_below (by omega_only [h'])
  have e1 : (W FRF m).toNat = (rspOf m).toNat - (stack + 1872) := toNat_below h'
  have hwr : Wi (rootA m, 384) (W FRF m, stack + FRF + 8) :=
    ⟨by omega_only [e1, e2, h'], by show (rootA m).toNat + 384 ≤ (W FRF m).toNat + (stack + 1872 + 8)
                                    omega_only [e1, e2, h']⟩
  have hS0 : (W FRF m, stack + FRF + 8) ∈ ownG m ++ [(hF m, 24)] := List.mem_cons_self ..
  have hroot := hM.keepOn (hS.wIn (j := 0) ⟨_, rfl, hwr⟩).1 (roots_nw hpre) (hS.wIn (j := 0) ⟨_, rfl, hwr⟩).2.2
    (fun a ha => hS.notC (List.mem_append_left _ hS0) (in_wi hwr hn ha))
    fun a ha ⟨c, hc, h⟩ => by
      rw [eF, ecur, eout] at hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl
      · exact hI.2.1.outX (iH := 1) rfl (.inl ⟨0, rfl, by decide⟩) (in_wi hwr hn ha) (.inl h)
      · refine before_roots hpre (nowrap_within hw0 hn) ?_ h ha
        show (W FRF m).toNat + (stack + 1312) ≤ _
        omega_only [e1, e2, h']
      · refine before_roots hpre (nowrap_within (hw _ _ (by omega_only []) (by omega_only [])) hn) ?_ h ha
        rw [w_add hpre (o := stack + 1424) (x := 448) (by omega_only []), toNat_below (by omega_only [h']), e2]
        omega_only [h']
      · refine before_roots hpre (nowrap_within (hw _ _ (by omega_only []) (by omega_only [])) hn) ?_ h ha
        rw [w_add hpre (o := stack + 1408) (x := 464) (by omega_only []), toNat_below (by omega_only [h']), e2]
        omega_only [h']
  refine ⟨hM, ⟨Sep.perm ((hdrPerm [(W FRF m, stack + FRF + 8)] _ _).append_right _).symm hS2, he.hat⟩,
    Mov.hints hM2, Kp.step hI.2.2.2.2.2 (fun i c hc hi => ?_) hro, hroot⟩
  rcases i with _ | _ | _ | _ | _ | _ | i
  · omega
  · omega
  · exact hown 1 c hc (by decide)
  · exact hown 2 c hc (by decide)
  · exact hown 3 c hc (by decide)
  · exact hown 4 c hc (by decide)
  · exact absurd hc (by simp [own])

/-- **The root `path_fold` computed**: the frame's slot holds tree `c`'s root. -/
theorem pfRootV (hpre : PreV hs m) {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st st1 st2 : MachineState}
    (hA : At2H k (E0 hs m) 560 (allocO m 560 cW ++ J) cL (IL hs m) g st)
    (hm : Match (cL.envAt k g st.data) vL.S0 st1.data)
    (hq : PfF.PostV (hintsC hs m (g 18).toNat) st1.data st2.data) :
    dgAt st2.data.dmem (rspOf m - BitVec.ofNat 64 464) = rootF m (g 18).toNat := by
  obtain ⟨hdi, hsi, hdx, hr8, hr9, hcx⟩ := pfRegs hpre hA hm
  obtain ⟨hpk, hidx, hc, hs', hsib, hleaf⟩ := pfEqs hpre hA hm
  have h0 := hq.1
  rw [show PfF.outOf st1.data = rspOf m - BitVec.ofNat 64 464 from hdi] at h0
  rw [h0]
  unfold PfF.rootOf rootF
  rw [hpk, hidx, hc, hs', hleaf]
  exact foldF_congr (fun z hz => hsib z hz) 10 (Nat.le_refl _)

/-- **The call to `path_fold`**. -/
theorem stepPf (hp : Placed code k) (hpre : PreV hs m)
    (hpf : ∀ hs' : List Strm, Spec (Labels.label X86.Code.F.Keccak256_path_fold_ec9af614.sym) (PfF.PreV hs')
      (PfF.PostV hs'))
    (hJ : J1 (E0 hs m) J) (hA : At2H k (E0 hs m) 560 (allocO m 560 cW ++ J) cL (IL hs m) g st) :
    Eventually (stepX) (fun st2 => ∃ J', J1 (E0 hs m) J' ∧ ∃ g',
      At2H k (E0 hs m) 560 (allocO m 560 cW ++ J') cP (IP hs m) g' st2 ∧ g' 18 = g 18) st := by
  have hb : ((Sym.var 18).eval (cL.envAt k g st.data)).toNat < 24 := hA.p.1.1
  refine At2H.walkB hp hA hb vL (by walk_ret) ?_
  auto_leaves (fail "no ret") (fail "no cut")
    (intro st1 hl
     refine (At2H.callG hA e0G hJ (allocWinE hpre) (hpf _) (σ0 := []) (res := [])
       (resM := [(0, 96, 30), (0, 104, 31)]) (clim := [(0, 0, 8), (0, 96, 128)]) (K := stack + 1312) FRecC.okPath rfl
       (by show stack + 1312 ≤ stack + 1312; omega) (footPf hpre hA) (ro := ro m)
       (Cf := fun d => hintsCells d (hF m) (hintsC hs m (g 18).toNat)) (fun st1' hm => leafG hpre hA hm)
       (fun st1' hm _ _ hdf hr _ _ _ _ => pfPreV hpre hA hm hr (hdf.trans hpre.df))
       (fun st1' st2 hm hq => ?_) st1 hl).mono fun st2 ⟨J', hJ', h⟩ => ⟨J', hJ', _, h, by auto_ghosts⟩
     obtain ⟨hM, hV2, hM2, hK2, hrs⟩ := pfMovG hpre hA hm hq
     have hI := pfIL1 hpre hA hm
     obtain ⟨hdi, hsi, -, -, -, -⟩ := pfRegs hpre hA hm
     have hb0 : (cL.envAt k g st.data).regions[0]? = some (g 17, 568) := by
       show (cL.regions g)[0]? = _
       rw [Cut.regions_get]
       rfl
     have hf17 : g 17 = rspOf m - BitVec.ofNat 64 560 := Fixed.frame (m0 := E0 hs m) hA.fixed
     have hcur : PfF.curOf st1'.data = fb (E0 hs m) 560 + BitVec.ofNat 64 112 := by
       show reg st1'.data .rsi = _
       rw [hsi, ← fr_add hpre (o := 112) (x := 448) (by omega)]
       rfl
     have hout : PfF.outOf st1'.data = fb (E0 hs m) 560 + BitVec.ofNat 64 96 := by
       show reg st1'.data .rdi = _
       rw [hdi, ← fr_add hpre (o := 96) (x := 464) (by omega)]
       rfl
     refine ⟨_, _, hM, fun a ⟨c, hc, h⟩ => ?_, hq.2.2.1, hq.2.2.2, ?_⟩
     · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
       rcases hc with rfl | rfl | rfl | rfl
       · exact .inr (.inr ⟨_, List.mem_singleton_self _, h⟩)
       · exact .inr (.inl h)
       · rw [hcur] at h
         exact .inl (At2H.inLimFr hA rfl (lo := 96) (hi := 128) (by simp) (by omega) (by omega) (by omega) (by omega) h)
       · rw [hout] at h
         exact .inl (At2H.inLimFr hA rfl (lo := 96) (hi := 128) (by simp) (by omega) (by omega) (by omega) (by omega) h)
     have hroot := pfRootV hpre hA hm hq
     have e18 : gCH [] [] [(0, 96, 30), (0, 104, 31)] cL cP (relinE [] cL.toCut cP.toCut vL.S0)
         (cL.envAt k g st.data) st2.data 18 = g 18 := by auto_ghosts
     have e30 : gCH [] [] [(0, 96, 30), (0, 104, 31)] cL cP (relinE [] cL.toCut cP.toCut vL.S0)
         (cL.envAt k g st.data) st2.data 30 = word st2.data.dmem (g 17 + BitVec.ofNat 64 96) := by
       show word st2.data.dmem ((cL.envAt k g st.data).base 0 + BitVec.ofNat 64 96) = _
       rw [Env.base_eq hb0]
     have e31 : gCH [] [] [(0, 96, 30), (0, 104, 31)] cL cP (relinE [] cL.toCut cP.toCut vL.S0)
         (cL.envAt k g st.data) st2.data 31 = word st2.data.dmem (g 17 + BitVec.ofNat 64 104) := by
       show word st2.data.dmem ((cL.envAt k g st.data).base 0 + BitVec.ofNat 64 104) = _
       rw [Env.base_eq hb0]
     unfold IP
     rw [e18, e30, e31]
     refine ⟨hI.1.1, hV2, hM2, roots_keep (by have := hI.1.1; omega) hI.1.2.2.2.1 hrs (roots_nw hpre), ?_, hK2, ?_⟩
     · show st2.data.regs.get64 .r14 = _
       rw [show st2.data.regs.get64 .r14 = st1'.data.regs.get64 .r14 from hq.2.2.1 .r14 rfl]
       exact hI.1.2.2.2.2.1
     · rw [← hroot]
       unfold dgAt
       rw [hf17, fr_add hpre (o := 96) (x := 464) (by omega), fr_add hpre (o := 104) (x := 456) (by omega),
         rsp_sub_add hpre (x := 464) (o := 8) (y := 456) (by omega) (by omega)])
    (fail "no trap")

end

end

end X86.Auto.FRec
