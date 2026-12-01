module

public import X86.Auto.LinkT1a
public import X86.Auto.ViewFn
public meta import X86.Auto.LinkTWalks

/-!
# `Mem::link` by autoproof, turn 1: turn 1, after get_or_insert
Turn 0's steps again at turn 1's cuts (the same proofs, the named values' numbers 20 higher).
-/

namespace X86.Auto.Link

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ExecPages X86.Pilot.PushKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsCuts
open X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsLink X86.Pilot.PBits X86.Pilot.ExecScalarsRead
open X86.Pilot.ExecScalarsCongr X86.Code.F.Link_365d34c1 X86.Auto.LinkT

@[expose] public section

variable [AllocModel] [XHost] {k : Nat} {m : MachineData}

/-- The chains' header words at the cut after `get_or_insert`, as `stepG` reads them. -/
theorem gFacts {A : Cut2H} {P : (Nat → BitVec 64) → MachineData → Prop} {O : List (BitVec 64 × Nat)}
    {g : Nat → BitVec 64} {st : MachineState} {t : Nat} (hpre : Pre m) (hA : At2H k (E0 m) 96 O A P g st)
    (hr1 : A.rs[1]? = some (5, 144)) (he : Ef m (MOf m) st.data (mB m t)) :
    (word st.data.dmem (at' (MOf m) 72)).toNat = (mOf m t).nch ∧
      (Sym.load 1 72 8).eval (A.envAt k g st.data) = word st.data.dmem (at' (MOf m) 72) ∧
      (Sym.load 1 56 8).eval (A.envAt k g st.data) = word st.data.dmem (at' (MOf m) 56) ∧
      (Sym.load 1 64 8).eval (A.envAt k g st.data) = word st.data.dmem (at' (MOf m) 64) ∧
      (word st.data.dmem (at' (MOf m) 72)).toNat ≤ (word st.data.dmem (at' (MOf m) 56)).toNat := by
  refine ⟨?_, hdrW hpre hA hr1 he (o := 72) (by decide), hdrW hpre hA hr1 he (o := 56) (by decide),
    hdrW hpre hA hr1 he (o := 64) (by decide), ?_⟩
  · rw [← mB_nch, ← he.dec]
    exact len_w.symm
  · have := he.inv.chains.le
    rw [len_w] at this
    exact this

/-- **After `get_or_insert`**: to the edges (an old chain), the chains' block loaded (a new one with room), or
`grow_one` on the chains (a new one, the chains full). -/
theorem stepG1 (hp : Placed code k) (hpre : Pre m) (hgr : GrowPSpec) {J : List (BitVec 64 × Nat)}
    {g : Nat → BitVec 64} {st : MachineState} (hJ : J1 (E0 m) J)
    (hA : At2H k (E0 m) 96 (OA m ++ J) cG1 (IG 1 m) g st) :
    Eventually (stepX) (fun st => (∃ J, J1 (E0 m) J ∧ ∃ g, At2H k (E0 m) 96 (OA m ++ J) cT1 (IF 1 m) g st) ∨
      (∃ J, J1 (E0 m) J ∧ ∃ g, At2H k (E0 m) 96 (OA m ++ J) cS1 (IS 1 m) g st) ∨
      (∃ J, J1 (E0 m) J ∧ ∃ g, At2H k (E0 m) 96 (OA m ++ J) cR1 (IR 1 m) g st)) st := by
  have hM := hpre.1.memAt
  have hok := okT hpre (t := 1) (by decide)
  obtain ⟨he, h23, h24⟩ := id hA.p
  replace h23 : (g 43).toNat = iOf m 1 := h23
  replace h24 : (g 44).toNat = (mOf m 1).nch := h24
  have hil := iOf_le hok
  have hn32 := ok_nch hok
  obtain ⟨hlen, hl72, hl56, hl64, hvle⟩ := gFacts hpre hA rfl he
  have hcap : capAt st.data.dmem (at' (MOf m) 56) = (word st.data.dmem (at' (MOf m) 56)).toNat := rfl
  refine hA.walk hp wG1 (by walk_ret) ⟨?_, ?_, ?_, trivial⟩
  · refine leafToH hA (σ0 := []) (B := cT1) (P' := IF 1 m) gtOk1 fun st' hm hc =>
      ⟨fun q hq => ?_, ?_, fun hB => Or.inl ⟨_, hJ, _, hB⟩⟩
    · rw [show cT1.hregs = [] from rfl] at hq; cases hq
    · have hc' := hc.1
      simp only [SBool.eval, ev_var, vars_envAt, cmp32 (x := g 43) (y := g 44) (by omega) (by omega), h23, h24,
        Bool.not_eq_true',
        decide_eq_false_iff_not] at hc'
      refine ⟨?_, ?_⟩
      · rw [mC_of_ne hc']
        show MemEff m.dmem st'.data.dmem _ _ _
        rw [dmem_of hm hA.wf (by decide +kernel)]
        exact he
      · show (edgeG [] cG1 cT1 wG1.S0 _ 43).toNat = _
        auto_ghosts
        exact h23
  · refine leafToH hA (σ0 := []) (B := cS1) (P' := IS 1 m) gsOk1 fun st' hm hc =>
      ⟨fun q hq => ?_, ?_, fun hB => Or.inr (Or.inl ⟨_, hJ, _, hB⟩)⟩
    · rw [show cS1.hregs = [] from rfl] at hq; cases hq
    · have hc1 := hc.1
      have hc2 := hc.2.1
      simp only [SBool.eval, ev_var, vars_envAt, cmp32 (x := g 43) (y := g 44) (by omega) (by omega), h23, h24,
        Bool.not_eq_false',
        decide_eq_true_eq] at hc2
      simp only [SBool.eval, cmp_eq, hl72, hl56, Bool.not_eq_true', beq_eq_false_iff_ne] at hc1
      have hd := dmem_of hm hA.wf (by decide +kernel)
      have hne : (word st.data.dmem (at' (MOf m) 72)).toNat ≠ (word st.data.dmem (at' (MOf m) 56)).toNat :=
        fun h => hc1 (BitVec.eq_of_toNat_eq h)
      refine ⟨⟨?_, ?_, hc2, ?_, ?_⟩, ?_⟩
      · show MemEff m.dmem st'.data.dmem _ _ _
        rw [hd]
        exact he
      · show (edgeG [] cG1 cS1 wG1.S1 _ 43).toNat = _
        auto_ghosts
        exact h23
      · show (edgeG [] cG1 cS1 wG1.S1 _ 45).toNat = _
        auto_ghosts
        rw [hl72]
        exact hlen
      · show lenAt st'.data.dmem _ < capAt st'.data.dmem _
        rw [show st'.data.dmem = st.data.dmem from hd, len_w, hcap]
        show (word st.data.dmem (at' (MOf m) 72)).toNat < _
        omega
      · show edgeG [] cG1 cS1 wG1.S1 _ 53 = _
        auto_ghosts
        rw [hl64, show st'.data.dmem = st.data.dmem from hd, ptr_w]
  · refine fun st1 hl => (At2H.callOJ hA hJ (allocWin hpre) hgr (σ0 := [(45, .load 1 72 8)])
      (res := []) (resM := []) (clim := [(0, 0, 8), (1, 0, 144)]) grOk1 rfl (K := stack + cW)
      (Nat.le_refl _) ?_ ?_ st1 hl).mono fun st2 ⟨J', hJ', h⟩ => Or.inr (Or.inr ⟨J', hJ', _, h⟩)
    all_goals obtain ⟨_, hc, _⟩ := hl
    all_goals have hc1 := hc.1
    all_goals have hc2 := hc.2.1
    all_goals simp only [SBool.eval, ev_var, vars_envAt, cmp32 (x := g 43) (y := g 44) (by omega) (by omega), h23, h24,
      Bool.not_eq_false', decide_eq_true_eq] at hc2
    all_goals simp only [SBool.eval, cmp_eq, hl72, hl56, Bool.not_eq_false', beq_iff_eq] at hc1
    all_goals have heq := congrArg BitVec.toNat hc1
    all_goals rw [hlen] at heq
    · intro st1' hm _ _ hdf hr _ _ _ _
      have he1 : Ef m (MOf m) st1'.data (mB m 1) := Ef.walk hM he
        (hm.sameOutside_within hA.wf (writesWithin_limOf _)) (fun q h => inLimWin hpre hA rfl
          (by decide +kernel) h) (hm.kept hA.wf)
      have hdi := regM hA rfl hm (r := .rdi) (o := 56) (by decide +kernel)
      have hcp := hdrKeep hpre hA rfl hm (by decide +kernel) (o := 56) (by decide)
      have hln : lenAt st1'.data.dmem (at' (MOf m) 56) = (mOf m 1).nch := by rw [← mB_nch, ← he1.dec]; rfl
      refine ⟨MOf m, 56, .inl rfl, hdi, Ef.callAt hM he1 hdf hr, ?_, ?_⟩
      · rw [hln]
        show _ = (word st1'.data.dmem (at' (MOf m) 56)).toNat
        rw [hcp]
        omega
      · show (word st1'.data.dmem (at' (MOf m) 56)).toNat < _
        rw [hcp]
        omega
    · intro st1' st2 hm hfoot hq
      have hr := At2H.rsp_call hA hm (by decide +kernel : frameCall cG1.toCut wG1.S2 96 = true)
      have he1 : Ef m (MOf m) st1'.data (mB m 1) := Ef.walk hM he
        (hm.sameOutside_within hA.wf (writesWithin_limOf _)) (fun q h => inLimWin hpre hA rfl
          (by decide +kernel) h) (hm.kept hA.wf)
      have hdi := regM hA rfl hm (r := .rdi) (o := 56) (by decide +kernel)
      obtain ⟨he2, hroom, hregs⟩ := hq (MOf m) 56 (.inl rfl) hdi (Ef.callAt hM he1 (hm.df.trans hA.df) hr)
      rw [he1.dec] at he2
      obtain ⟨c1, c2, c3, c4⟩ := callFrame hpre hA rfl rfl rfl (by decide +kernel) hfoot he1 hr he2 hregs
      refine ⟨c1, c2, c3, c4, Ef.call hM he1 hr he2, ?_, hc2, ?_, hroom⟩
      · show (gCH _ [] [] cG1 cR1 _ _ st2.data 43).toNat = _
        auto_ghosts
        exact h23
      · show (gCH _ [] [] cG1 cR1 _ _ st2.data 45).toNat = _
        auto_ghosts
        rw [hl72]
        exact hlen
/-- **Back from `grow_one` on the chains**: the chains' block loaded. -/
theorem stepR1 (hp : Placed code k) (hpre : Pre m) {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {st : MachineState} (hJ : J1 (E0 m) J) (hA : At2H k (E0 m) 96 (OA m ++ J) cR1 (IR 1 m) g st) :
    Eventually (stepX) (fun st => ∃ J, J1 (E0 m) J ∧ ∃ g, At2H k (E0 m) 96 (OA m ++ J) cS1 (IS 1 m) g st) st := by
  obtain ⟨he, h23, hi, h25, hroom⟩ := id hA.p
  replace h23 : (g 43).toNat = iOf m 1 := h23
  replace h25 : (g 45).toNat = (mOf m 1).nch := h25
  have hl64 := hdrW hpre hA rfl he (o := 64) (by decide)
  refine hA.walk hp wR1 (by walk_ret) ?_
  auto_leaves (fail "no return")
    (refine leafToH hA (σ0 := []) (B := cS1) (P' := IS 1 m) rsOk1 fun st' hm hc =>
       ⟨fun q hq => ?_, ?_, fun hB => ⟨_, hJ, _, hB⟩⟩
     · rw [show cS1.hregs = [] from rfl] at hq; cases hq
     · have hd := dmem_of hm hA.wf (by decide +kernel)
       refine ⟨⟨?_, ?_, hi, ?_, ?_⟩, ?_⟩
       · show MemEff m.dmem st'.data.dmem _ _ _
         rw [hd]
         exact he
       · show (edgeG [] cR1 cS1 wR1.S0 _ 43).toNat = _
         auto_ghosts
         exact h23
       · show (edgeG [] cR1 cS1 wR1.S0 _ 45).toNat = _
         auto_ghosts
         exact h25
       · show lenAt st'.data.dmem _ < capAt st'.data.dmem _
         rw [show st'.data.dmem = st.data.dmem from hd]
         exact hroom
       · show edgeG [] cR1 cS1 wR1.S0 _ 53 = _
         auto_ghosts
         rw [hl64, show st'.data.dmem = st.data.dmem from hd, ptr_w])
    (fail "no call")


end

end X86.Auto.Link
