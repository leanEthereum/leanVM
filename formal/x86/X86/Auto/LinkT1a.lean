module

public import X86.Auto.LinkS0p
public import X86.Auto.ViewFn
public meta import X86.Auto.LinkTWalks

/-!
# `Mem::link` by autoproof, turn 1: turn 1 begins
Turn 0's steps again at turn 1's cuts (the same proofs, the named values' numbers 20 higher).
-/

namespace X86.Auto.Link

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ExecPages X86.Pilot.PushKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsCuts
open X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsLink X86.Pilot.PBits X86.Pilot.ExecScalarsRead
open X86.Pilot.ExecScalarsCongr X86.Code.F.Link_365d34c1 X86.Auto.LinkT

@[expose] public section

variable [AllocModel] [XHost] {k : Nat} {m : MachineData}

/-- At the call of `Mem::at`: the `Mem` so far, RDI the header, ESI the cell. -/
theorem pre1 {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st st1 : MachineState} (hpre : Pre m)
    (hA : At2H k (E0 m) 96 (OA m ++ J) cH1 (IH 1 m) g st) (hm : Match (cH1.envAt k g st.data) wH1.S0 st1.data) :
    Ef m (MOf m) st1.data (mOf m 1) ∧ st1.data.regs.get64 .rdi = reg m .rdi ∧
      (reg st1.data .rsi).toNat = xOf m 1 := by
  have hdi := regM hA rfl hm (r := .rdi) (o := 0) (by decide +kernel)
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at hdi
  refine ⟨Ef.walk hpre.1.memAt hA.p (hm.sameOutside_within hA.wf (writesWithin_limOf _))
    (fun q h => inLimWin hpre hA rfl (by decide +kernel) h) (hm.kept hA.wf), hdi, ?_⟩
  unfold reg
  have e4 : g 3 = reg m .rdx := hA.fixed.regs .rdx
  rw [hm.regs .rsi (.un .trunc .W32 (.var 3)) (by decide +kernel), ev_un, trunc_toNat, ev_var, vars_envAt, e4]
  rfl

/-- **`Mem::at(a)`**: from the head, back with the cell's address. -/
theorem stepH1 (hp : Placed code k) (hpre : Pre m) (hat : AtSpec) {J : List (BitVec 64 × Nat)}
    {g : Nat → BitVec 64} {st : MachineState} (hJ : J1 (E0 m) J)
    (hA : At2H k (E0 m) 96 (OA m ++ J) cH1 (IH 1 m) g st) :
    Eventually (stepX) (fun st => ∃ J, J1 (E0 m) J ∧ ∃ g, At2H k (E0 m) 96 (OA m ++ J) cA1 (IA 1 m) g st) st := by
  have hM := hpre.1.memAt
  refine hA.walk hp wH1 (by walk_ret) ?_
  auto_leaves (fail "no return") (fail "no cut")
    (refine fun st1 hl => (At2H.callOJ hA hJ (allocWin hpre) hat (σ0 := []) (res := [(.rax, 41)]) (resM := [])
       (clim := [(0, 0, 8), (1, 0, 144)]) atOk1 rfl (K := stack + cW) (Nat.le_refl _) ?_ ?_ st1 hl).mono
       fun st2 ⟨J', hJ', h⟩ => ⟨J', hJ', _, h⟩
     · intro st1 hm _ _ hdf hr _ _ _ _
       obtain ⟨he1, hdi, hsi⟩ := pre1 hpre hA hm
       refine ⟨?_, ?_⟩
       · unfold reg
         rw [hdi]
         exact Ef.callAt hM he1 hdf hr
       · rw [hsi]
         exact Nat.mod_lt _ (by decide)
     · intro st1 st2 hm hfoot hq
       obtain ⟨he2, hlt, hrax, hregs⟩ := hq
       have hr := At2H.rsp_call hA hm (by decide +kernel : frameCall cH1.toCut wH1.S0 96 = true)
       obtain ⟨he1, hdi, hsi⟩ := pre1 hpre hA hm
       have hdi' : reg st1.data .rdi = MOf m := hdi
       rw [hdi', hsi, he1.dec] at he2
       rw [hdi', hsi] at hlt hrax
       obtain ⟨c1, c2, c3, c4⟩ := callFrame hpre hA rfl rfl rfl (by decide +kernel) hfoot he1 hr he2 hregs
       refine ⟨c1, c2, c3, c4, Ef.call hM he1 hr he2, ?_, hlt⟩
       show gCH [] [(.rax, 41)] [] cH1 cA1 _ _ st2.data 41 = _
       rw [gCH_res]
       exact hrax)

omit [AllocModel] [XHost] in
theorem oEq1 : cO1 = { cA1 with heap := cA1.heap ++ [(.var 41, .lit 24)], hregs := [] } := rfl

omit [AllocModel] [XHost] in
theorem dEq1 : cD1 = { cJ1 with heap := [], hregs := [] } := rfl

/-- A leaf at the join after the state byte: the cell given back to the outer ranges. -/
theorem leafJ1 {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState} (hJ : J1 (E0 m) J)
    (hC : At2H k (E0 m) 96 (OA m ++ J) cC1 (IC 1 m) g st)
    (hE : ∀ i < 24, (E0 m).dmem.get? (g 41 + BitVec.ofNat 64 i) = none) {cs : List (SBool × Bool)} {S S0 : SState}
    (hok : nextOkH [] cC1 cJ1 S0 = true) (hS : S = S0) (he21 : edgeG [] cC1 cJ1 S (cC1.envAt k g st.data) 41 = g 41)
    (hP : ∀ st' : MachineState, Match (cC1.envAt k g st.data) S st'.data → CondsOk (cC1.envAt k g st.data) cs →
      IJ 1 m (edgeG [] cC1 cJ1 S (cC1.envAt k g st.data)) st'.data) :
    ∀ st', Leaf.Holds (cC1.envAt k g st.data) k ⟨cs, S, .at cJ1.i⟩ st' →
      Eventually (stepX) (fun st => ∃ J, J1 (E0 m) J ∧ ∃ g, At2H k (E0 m) 96 (OA m ++ J) cD1 (IJ 1 m) g st)
        st' := by
  subst hS
  refine leafToH hC hok fun st' hm hc => ⟨fun q hq => ?_, hP st' hm hc, fun hB => ?_⟩
  · rw [show cJ1.hregs = [] from rfl] at hq
    cases hq
  have hD := At2H.heapToOut hB rfl (T := []) (e := (.var 41, .lit 24)) rfl
    (x := edgeG [] cC1 cJ1 S (cC1.envAt k g st.data) 41) (l := 24) rfl (by decide +kernel)
  rw [← dEq1, List.append_assoc] at hD
  refine ⟨_, hJ.append (J1.bytes fun i hi => ?_), _, hD⟩
  rw [he21]
  exact hE i hi

/-- **The cell's state byte**: from back at `Mem::at` to the join, the cell given back. -/
theorem stepA1 (hp : Placed code k) (hpre : Pre m) {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {st : MachineState} (hJ : J1 (E0 m) J) (hA : At2H k (E0 m) 96 (OA m ++ J) cA1 (IA 1 m) g st) :
    Eventually (stepX) (fun st => ∃ J, J1 (E0 m) J ∧ ∃ g, At2H k (E0 m) 96 (OA m ++ J) cD1 (IJ 1 m) g st) st := by
  have hM := hpre.1.memAt
  obtain ⟨he, hc, hx⟩ := id hA.p
  replace hc : g 41 = cellAddr st.data.dmem (MOf m) (xOf m 1) := hc
  obtain ⟨hpg, hw⟩ := cellIn he hx
  obtain ⟨cn, cm, cO, cF, cH, cE⟩ := slotOK hpre he hpg hw (by decide)
  have hO := At2H.outToHeap hA rfl hJ.2 (e := (.var 41, .lit 24)) (x := cellAddr st.data.dmem (MOf m) (xOf m 1))
    (l := 24) (by rw [← hc]; rfl) cn cm (fun _ o ho => cO o ho) (fun y hy => by cases hy)
    (fun r b n hb => by
      have hb' : [(g 17, 104), (g 5, 144)][r]? = some (b, n) := hb
      rcases r with _ | _ | r <;> simp at hb' <;> obtain ⟨rfl, rfl⟩ := hb'
      · rw [hA.fixed.base_eq]; exact .inr (.inr (apart_symm cF))
      · rw [show g 5 = MOf m from hA.fixed.regs .rdi]; exact .inr (.inr (apart_symm cH))) hA.p
  rw [← oEq1] at hO
  have hC := At2H.carveH hO 42 24 0 (.var 41) (B := cC1) (P' := IC 1 m) cellOk1
    (y := (cellAddr st.data.dmem (MOf m) (xOf m 1), 24)) (by rw [← hc]; rfl) (by
      auto_ghosts
      rw [hc]
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩) (by
      refine ⟨?_, ?_⟩
      · auto_ghosts
        exact hA.p
      · auto_ghosts)
  have h21 : carveG cO1 cC1 42 (.var 41) (cO1.envAt k g st.data) 41 = g 41 := by auto_ghosts
  have h22 : carveG cO1 cC1 42 (.var 41) (cO1.envAt k g st.data) 42 = g 41 := by auto_ghosts
  have hE : ∀ i < 24, (E0 m).dmem.get? (carveG cO1 cC1 42 (.var 41) (cO1.envAt k g st.data) 41 +
      BitVec.ofNat 64 i) = none := fun i hi => by rw [h21, hc]; exact cE i hi
  have hb2 : (cC1.regions (carveG cO1 cC1 42 (.var 41) (cO1.envAt k g st.data)))[2]? =
      some (cellAddr st.data.dmem (MOf m) (xOf m 1), 24) := by
    rw [Cut.regions_get]
    show some (_, 24) = _
    rw [h22, hc]
  have hst : (((mOf m 1).ensure (xOf m 1)).cell (xOf m 1)).st = ((Sym.load 2 20 1).eval
      (cC1.envAt k (carveG cO1 cC1 42 (.var 41) (cO1.envAt k g st.data)) st.data)).toNat := by
    rw [ev_loadN hb2 cm (by decide), ← he.dec, cellSt hx]
  have h8 := (hC.m.loadSym hC.wf hb2 (o := 20) (n := 1) (by decide) (by decide)).2
  rw [show loadSym cC1.toCut2.S.mem 2 20 1 = .load 2 20 1 from rfl] at h8
  have hcw : Within (cellAddr st.data.dmem (MOf m) (xOf m 1)) 24 (cellAddr st.data.dmem (MOf m) (xOf m 1)) 24 :=
    ⟨Nat.le_refl _, Nat.le_refl _⟩
  refine hC.walk hp wC1 (by walk_ret) ?_
  auto_leaves (fail "no return")
    (first
      | refine leafJ1 (hJ.filter _) hC hE joinOk1a rfl (by auto_ghosts) fun st' hm hcd => ?_
        have hcd' := hcd.1
        simp only [SBool.eval, ev_lit, cmp8_zero, Bool.not_eq_true', decide_eq_false_iff_not] at hcd'
        show Ef m (MOf m) st'.data (lkA (mOf m 1) (xOf m 1))
        rw [lkA_ne (by rw [hst]; omega)]
        exact Ef.walk hM he (hm.sameOutside_within hC.wf (writesWithin_limOf _))
          (fun q h => by obtain ⟨_, hq, _⟩ := h; cases hq) (hm.kept hC.wf)
      | refine leafJ1 (hJ.filter _) hC hE joinOk1b rfl (by auto_ghosts) fun st' hm hcd => ?_
        have hcd' := hcd.1
        simp only [SBool.eval, ev_lit, cmp8_zero, Bool.not_eq_false', decide_eq_true_eq] at hcd'
        show Ef m (MOf m) st'.data (lkA (mOf m 1) (xOf m 1))
        rw [lkA_eq (by rw [hst]; omega)]
        refine Ef.st hM he hx (fun q hq => (hm.sameOutside_within hC.wf (writesWithin_limOf _)) q fun h => hq ?_)
          (hm.kept hC.wf) ?_
        · refine .inr ?_
          rw [show limOf wC1.S1 = [(2, 20, 21)] by decide +kernel] at h
          have hq := inLim_one hb2 h
          have cn' : (cellAddr st.data.dmem (reg m .rdi) (xOf m 1)).toNat + 24 ≤ 2 ^ 64 := cn
          change (cellAddr st.data.dmem (reg m .rdi) (xOf m 1)).toNat + 20 ≤ q.toNat ∧
            q.toNat < (cellAddr st.data.dmem (reg m .rdi) (xOf m 1)).toNat + 21 at hq
          have e20 : (cellAddr st.data.dmem (reg m .rdi) (xOf m 1) + BitVec.ofNat 64 20).toNat =
              (cellAddr st.data.dmem (reg m .rdi) (xOf m 1)).toNat + 20 := X86.Sym.toNat_add_ofNat _ _ (by omega)
          show InRange (cellAddr st.data.dmem (reg m .rdi) (xOf m 1) + BitVec.ofNat 64 20) 1 q
          rw [X86.Sym.inRange_iff (by rw [e20]; omega), e20]
          omega
        · rw [show at' (cellAddr st.data.dmem (MOf m) (xOf m 1)) 20 =
            cellAddr st.data.dmem (MOf m) (xOf m 1) + BitVec.ofNat 64 20 from rfl,
            wordN_leaf hm hC.wf hb2 (by decide) (by decide)]
          rw [show loadSym wC1.S1.mem 2 20 1 = .lit 1 by decide +kernel]
          rfl)
    (fail "no call")

omit [AllocModel] [XHost] in
/-- The key: the cell as a 64-bit value. -/
theorem key1 {g : Nat → BitVec 64} (hf : Fixed (E0 m) 96 g) :
    UnOp.apply .trunc .W32 (g 3) = BitVec.ofNat 64 (xOf m 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [trunc_toNat, show g 3 = reg m .rdx from hf.regs .rdx, BitVec.toNat_ofNat]
  show _ = (reg m .rdx).toNat % 2 ^ 32 % 2 ^ 64
  omega

/-- At the call of `get_or_insert`: the `Mem` so far, RDI the links, RSI the cell, RDX the chains' length. -/
theorem preD1 {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st st1 : MachineState} (hpre : Pre m)
    (hA : At2H k (E0 m) 96 (OA m ++ J) cD1 (IJ 1 m) g st) (hm : Match (cD1.envAt k g st.data) wD1.S0 st1.data) :
    Ef m (MOf m) st1.data (mA m 1) ∧ reg st1.data .rdi = at' (MOf m) 24 ∧
      reg st1.data .rsi = BitVec.ofNat 64 (xOf m 1) ∧ (reg st1.data .rdx).toNat = (mA m 1).nch := by
  have hdi := regM hA rfl hm (r := .rdi) (o := 24) (by decide +kernel)
  have hok := okT hpre (t := 1) (by decide)
  refine ⟨Ef.walk hpre.1.memAt hA.p (hm.sameOutside_within hA.wf (writesWithin_limOf _))
    (fun q h => inLimWin hpre hA rfl (by decide +kernel) h) (hm.kept hA.wf), hdi, ?_, ?_⟩
  · unfold reg
    rw [hm.regs .rsi (.un .trunc .W32 (.var 3)) (by decide +kernel), ev_un, ev_var, vars_envAt]
    exact key1 hA.fixed
  · unfold reg
    have hb : (cD1.regions g)[1]? = some (MOf m, 144) := by
      rw [Cut.regions_get]
      show some (g 5, 144) = _
      rw [show g 5 = MOf m from hA.fixed.regs .rdi]
    rw [hm.regs .rdx (.load 1 72 4) (by decide +kernel), ev_loadN hb (hpre.1.memAt.hdrMap hA.p.kept)
      (by decide), nch32 hpre hA.p (by rw [mA_nch]; exact Nat.lt_of_succ_lt (ok_nch hok))]

/-- **`get_or_insert(x, chains.len())`**: back with the chain. -/
theorem stepD1 (hp : Placed code k) (hpre : Pre m) (hgoi : GoiSpec) {J : List (BitVec 64 × Nat)}
    {g : Nat → BitVec 64} {st : MachineState} (hJ : J1 (E0 m) J)
    (hA : At2H k (E0 m) 96 (OA m ++ J) cD1 (IJ 1 m) g st) :
    Eventually (stepX) (fun st => ∃ J, J1 (E0 m) J ∧ ∃ g, At2H k (E0 m) 96 (OA m ++ J) cG1 (IG 1 m) g st) st := by
  have hM := hpre.1.memAt
  have hok := okT hpre (t := 1) (by decide)
  refine hA.walk hp wD1 (by walk_ret) ?_
  auto_leaves (fail "no return") (fail "no cut")
    (refine fun st1 hl => (At2H.callOJ hA hJ (allocWin hpre) hgoi (σ0 := [(44, .load 1 72 4)])
       (res := [(.rax, 43)]) (resM := []) (clim := [(0, 0, 8), (1, 0, 144)]) goiOk1 rfl (K := stack + cW)
       (Nat.le_refl _) ?_ ?_ st1 hl).mono fun st2 ⟨J', hJ', h⟩ => ⟨J', hJ', _, h⟩
     · intro st1 hm _ _ hdf hr _ _ _ _
       obtain ⟨he1, hdi, hsi, hdx⟩ := preD1 hpre hA hm
       have hdec := he1.dec
       refine ⟨MOf m, hdi, Ef.callAt hM he1 hdf hr, ?_, ?_, ?_, ?_⟩
       · rw [hsi, BitVec.toNat_ofNat]
         exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by show (reg m .rdx).toNat % 2 ^ 32 < 2 ^ 32; omega)
       · rw [hdx, mA_nch]
         exact Nat.lt_of_succ_lt (ok_nch hok)
       · rw [hdec, mA_links]
         exact ok_len hok
       · rw [hdec, mA_links]
         exact ok_l0 hok
     · intro st1 st2 hm hfoot hq
       have hr := At2H.rsp_call hA hm (by decide +kernel : frameCall cD1.toCut wD1.S0 96 = true)
       obtain ⟨he1, hdi, hsi, hdx⟩ := preD1 hpre hA hm
       obtain ⟨hrax, he2, hregs⟩ := hq (MOf m) hdi (Ef.callAt hM he1 (hm.df.trans hA.df) hr)
       rw [he1.dec, hsi, hdx] at hrax he2
       obtain ⟨c1, c2, c3, c4⟩ := callFrame hpre hA rfl rfl rfl (by decide +kernel) hfoot he1 hr he2 hregs
       refine ⟨c1, c2, c3, c4, Ef.call hM he1 hr he2, ?_, ?_⟩
       · show (gCH _ [(.rax, 43)] [] cD1 cG1 _ _ st2.data 43).toNat = _
         rw [gCH_res]
         exact hrax
       · have hb : (cD1.regions g)[1]? = some (MOf m, 144) := by
           rw [Cut.regions_get]
           show some (g 5, 144) = _
           rw [show g 5 = MOf m from hA.fixed.regs .rdi]
         have hl := ev_loadN (k := k) (d := st.data) (o := 72) (w := 4) hb (hM.hdrMap hA.p.kept) (by decide)
         have hn := nch32 hpre hA.p (by rw [mA_nch]; exact Nat.lt_of_succ_lt (ok_nch hok))
         rw [mA_nch, ← hl] at hn
         show (gCH _ [(.rax, 43)] [] cD1 cG1 _ _ st2.data 44).toNat = _
         auto_ghosts
         exact hn)


end

end X86.Auto.Link
