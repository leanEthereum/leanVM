module

public import X86.Auto.LinkS0d
public meta import X86.Auto.LinkTWalks

/-!
# `Mem::link` by autoproof: after `get_or_insert`

The chain not new (to the edges), new with room (the chains' block loaded), or new with the chains full (`grow_one`).
-/

namespace X86.Auto.Link

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ExecPages X86.Pilot.PushKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsCuts
open X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsLink X86.Pilot.PBits X86.Pilot.ExecScalarsRead
open X86.Pilot.ExecScalarsCongr X86.Code.F.Link_365d34c1 X86.Auto.LinkT

@[expose] public section

variable [AllocModel] [XHostV] {k : Nat} {m : MachineData}

/-- A header word after a leaf that writes only the frame below the return address. -/
theorem hdrKeep {A : Cut2H} {P : (Nat → BitVec 64) → MachineData → Prop} {O : List (BitVec 64 × Nat)}
    {g : Nat → BitVec 64} {st st1 : MachineState} {S : SState} (hpre : Pre m) (hA : At2H k (E0 m) 96 O A P g st)
    (hr0 : A.rs[0]? = some (17, 104)) (hm : Match (A.envAt k g st.data) S st1.data)
    (hl : (limOf S).all (fun q => q.1 == 0 && decide (q.2.2 ≤ 104)) = true) {o : Nat} (ho : o + 8 ≤ 144) :
    word st1.data.dmem (at' (MOf m) o) = word st.data.dmem (at' (MOf m) o) := by
  have hM := hpre.1.memAt
  obtain ⟨e0, e1, hsp, hn⟩ := frame hpre
  have hW := hM.hW
  have hMn : (MOf m).toNat + 144 ≤ 2 ^ 64 := hM.hNw
  unfold Apart at hW
  have hl' := lStk_eq
  have ea : (at' (MOf m) o).toNat = (MOf m).toNat + o := X86.Sym.toNat_add_ofNat _ _ (by omega)
  refine At2H.keep_word hA hm (writesWithin_limOf S) (by unfold NoWrap; omega) fun q hq b nr hb => ?_
  have hq' := List.all_eq_true.mp hl q hq
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
  rw [hq'.1, Cut.regions_get, hr0] at hb
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  rw [hA.fixed.base_eq, show rspOf (E0 m) = rspOf m from rfl, e0, ea]
  change (reg m .rdi).toNat + 144 ≤ (W lStk m).toNat ∨ (W lStk m).toNat + (stack + lStk + 8) ≤ (reg m .rdi).toNat
    at hW
  change (reg m .rdi).toNat + 144 ≤ 2 ^ 64 at hMn
  show (rspOf m).toNat - 96 + q.2.2 ≤ (reg m .rdi).toNat + o ∨ (reg m .rdi).toNat + o + 8 ≤ _
  rw [e1] at hW
  omega_only [hW, hMn, hsp, hn, hl', hq'.2, ho]

attribute [local irreducible] mOf

per_turn [0, 1] shift 20 in
/-- **After `get_or_insert`**: to the edges (an old chain), the chains' block loaded (a new one with room), or
`grow_one` on the chains (a new one, the chains full). -/
theorem stepGₜ (hp : Placed code k) (hpre : Pre m) (hgr : GrowPSpec) {J : List (BitVec 64 × Nat)}
    {g : Nat → BitVec 64} {st : MachineState} (hJ : J1 (E0 m) J)
    (hA : At2H k (E0 m) 96 (OA m ++ J) cGₜ (IG tₜ m) g st) :
    Eventually (stepX) (fun st => (∃ J, J1 (E0 m) J ∧ ∃ g, At2H k (E0 m) 96 (OA m ++ J) cTₜ (IF tₜ m) g st) ∨
      (∃ J, J1 (E0 m) J ∧ ∃ g, At2H k (E0 m) 96 (OA m ++ J) cSₜ (IS tₜ m) g st) ∨
      (∃ J, J1 (E0 m) J ∧ ∃ g, At2H k (E0 m) 96 (OA m ++ J) cRₜ (IR tₜ m) g st)) st := by
  have hM := hpre.1.memAt
  have hok := okT hpre (t := tₜ) (by decide)
  obtain ⟨he, h23, h24⟩ := id hA.p
  replace h23 : (g gₜ(23)).toNat = iOf m tₜ := h23
  replace h24 : (g gₜ(24)).toNat = (mOf m tₜ).nch := h24
  have hil := iOf_le hok
  have hn32 := ok_nch hok
  have hlen : (word st.data.dmem (at' (MOf m) 72)).toNat = (mOf m tₜ).nch := by
    rw [← mB_nch, ← he.dec]
    exact len_w.symm
  have hl72 := hdrW hpre hA rfl he (o := 72) (by decide)
  have hl56 := hdrW hpre hA rfl he (o := 56) (by decide)
  have hl64 := hdrW hpre hA rfl he (o := 64) (by decide)
  have hvle : (word st.data.dmem (at' (MOf m) 72)).toNat ≤ (word st.data.dmem (at' (MOf m) 56)).toNat := by
    have := he.inv.chains.le
    rw [len_w] at this
    exact this
  have hcap : capAt st.data.dmem (at' (MOf m) 56) = (word st.data.dmem (at' (MOf m) 56)).toNat := rfl
  refine hA.walk hp wGₜ (by walk_ret) ?_
  auto_leaves (fail "no return")
    (first
      | refine leafToH hA (σ0 := []) (B := cTₜ) (P' := IF tₜ m) gtOkₜ fun st' hm hc =>
          ⟨fun q hq => ?_, ?_, fun hB => Or.inl ⟨_, hJ, _, hB⟩⟩
        · rw [show cTₜ.hregs = [] from rfl] at hq; cases hq
        · have hc' := hc.1
          simp only [SBool.eval, ev_var, vars_envAt, cmp32 (x := g gₜ(23)) (y := g gₜ(24)) (by omega) (by omega),
            h23, h24, Bool.not_eq_true',
            decide_eq_false_iff_not] at hc'
          refine ⟨?_, ?_⟩
          · rw [mC_of_ne hc']
            show MemEff m.dmem st'.data.dmem _ _ _
            rw [dmem_of hm hA.wf (by decide +kernel)]
            exact he
          · show (edgeG [] cGₜ cTₜ wGₜ.S0 _ gₜ(23)).toNat = _
            auto_ghosts
            exact h23
      | refine leafToH hA (σ0 := []) (B := cSₜ) (P' := IS tₜ m) gsOkₜ fun st' hm hc =>
          ⟨fun q hq => ?_, ?_, fun hB => Or.inr (Or.inl ⟨_, hJ, _, hB⟩)⟩
        · rw [show cSₜ.hregs = [] from rfl] at hq; cases hq
        · have hc1 := hc.1
          have hc2 := hc.2.1
          simp only [SBool.eval, ev_var, vars_envAt, cmp32 (x := g gₜ(23)) (y := g gₜ(24)) (by omega) (by omega),
            h23, h24, Bool.not_eq_false',
            decide_eq_true_eq] at hc2
          simp only [SBool.eval, cmp_eq, hl72, hl56, Bool.not_eq_true', beq_eq_false_iff_ne] at hc1
          have hd := dmem_of hm hA.wf (by decide +kernel)
          have hne : (word st.data.dmem (at' (MOf m) 72)).toNat ≠ (word st.data.dmem (at' (MOf m) 56)).toNat :=
            fun h => hc1 (BitVec.eq_of_toNat_eq h)
          refine ⟨⟨?_, ?_, hc2, ?_, ?_⟩, ?_⟩
          · show MemEff m.dmem st'.data.dmem _ _ _
            rw [hd]
            exact he
          · show (edgeG [] cGₜ cSₜ wGₜ.S1 _ gₜ(23)).toNat = _
            auto_ghosts
            exact h23
          · show (edgeG [] cGₜ cSₜ wGₜ.S1 _ gₜ(25)).toNat = _
            auto_ghosts
            rw [hl72]
            exact hlen
          · show lenAt st'.data.dmem _ < capAt st'.data.dmem _
            rw [show st'.data.dmem = st.data.dmem from hd, len_w, hcap]
            show (word st.data.dmem (at' (MOf m) 72)).toNat < _
            omega
          · show edgeG [] cGₜ cSₜ wGₜ.S1 _ gₜ(33) = _
            auto_ghosts
            rw [hl64, show st'.data.dmem = st.data.dmem from hd, ptr_w])
    (refine fun st1 hl => (At2H.callOJ hA hJ (allocWin hpre) hgr (σ0 := [(gₜ(25), .load 1 72 8)])
       (res := []) (resM := []) (clim := [(0, 0, 8), (1, 0, 144)]) grOkₜ rfl (K := stack + cW)
       (Nat.le_refl _) ?_ ?_ st1 hl).mono fun st2 ⟨J', hJ', h⟩ => Or.inr (Or.inr ⟨J', hJ', _, h⟩)
     all_goals obtain ⟨_, hc, _⟩ := hl
     all_goals have hc1 := hc.1
     all_goals have hc2 := hc.2.1
     all_goals simp only [SBool.eval, ev_var, vars_envAt, cmp32 (x := g gₜ(23)) (y := g gₜ(24)) (by omega) (by omega),
       h23, h24, Bool.not_eq_false', decide_eq_true_eq] at hc2
     all_goals simp only [SBool.eval, cmp_eq, hl72, hl56, Bool.not_eq_false', beq_iff_eq] at hc1
     all_goals have heq := congrArg BitVec.toNat hc1
     all_goals rw [hlen] at heq
     · intro st1' hm _ _ hdf hr _ _ _ _
       have he1 : Ef m (MOf m) st1'.data (mB m tₜ) := Ef.walk hM he
         (hm.sameOutside_within hA.wf (writesWithin_limOf _)) (fun q h => inLimWin hpre hA rfl
           (by decide +kernel) h) (hm.kept hA.wf)
       have hdi := regM hA rfl hm (r := .rdi) (o := 56) (by decide +kernel)
       have hcp := hdrKeep hpre hA rfl hm (by decide +kernel) (o := 56) (by decide)
       have hln : lenAt st1'.data.dmem (at' (MOf m) 56) = (mOf m tₜ).nch := by rw [← mB_nch, ← he1.dec]; rfl
       refine ⟨MOf m, 56, .inl rfl, hdi, Ef.callAt hM he1 hdf hr, ?_, ?_⟩
       · rw [hln]
         show _ = (word st1'.data.dmem (at' (MOf m) 56)).toNat
         rw [hcp]
         omega
       · show (word st1'.data.dmem (at' (MOf m) 56)).toNat < _
         rw [hcp]
         omega
     · intro st1' st2 hm hfoot hq
       have hr := At2H.rsp_call hA hm (by decide +kernel : frameCall cGₜ.toCut wGₜ.S2 96 = true)
       have he1 : Ef m (MOf m) st1'.data (mB m tₜ) := Ef.walk hM he
         (hm.sameOutside_within hA.wf (writesWithin_limOf _)) (fun q h => inLimWin hpre hA rfl
           (by decide +kernel) h) (hm.kept hA.wf)
       have hdi := regM hA rfl hm (r := .rdi) (o := 56) (by decide +kernel)
       obtain ⟨he2, hroom, hregs⟩ := hq (MOf m) 56 (.inl rfl) hdi (Ef.callAt hM he1 (hm.df.trans hA.df) hr)
       rw [he1.dec] at he2
       obtain ⟨c1, c2, c3, c4⟩ := callFrame hpre hA rfl rfl rfl (by decide +kernel) hfoot he1 hr he2 hregs
       refine ⟨c1, c2, c3, c4, Ef.call hM he1 hr he2, ?_, hc2, ?_, hroom⟩
       · show (gCH _ [] [] cGₜ cRₜ _ _ st2.data gₜ(23)).toNat = _
         auto_ghosts
         exact h23
       · show (gCH _ [] [] cGₜ cRₜ _ _ st2.data gₜ(25)).toNat = _
         auto_ghosts
         rw [hl72]
         exact hlen)

per_turn [0, 1] shift 20 in
/-- **Back from `grow_one` on the chains**: the chains' block loaded. -/
theorem stepRₜ (hp : Placed code k) (hpre : Pre m) {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {st : MachineState} (hJ : J1 (E0 m) J) (hA : At2H k (E0 m) 96 (OA m ++ J) cRₜ (IR tₜ m) g st) :
    Eventually (stepX) (fun st => ∃ J, J1 (E0 m) J ∧ ∃ g, At2H k (E0 m) 96 (OA m ++ J) cSₜ (IS tₜ m) g st) st := by
  obtain ⟨he, h23, hi, h25, hroom⟩ := id hA.p
  replace h23 : (g gₜ(23)).toNat = iOf m tₜ := h23
  replace h25 : (g gₜ(25)).toNat = (mOf m tₜ).nch := h25
  have hl64 := hdrW hpre hA rfl he (o := 64) (by decide)
  refine hA.walk hp wRₜ (by walk_ret) ?_
  auto_leaves (fail "no return")
    (refine leafToH hA (σ0 := []) (B := cSₜ) (P' := IS tₜ m) rsOkₜ fun st' hm hc =>
       ⟨fun q hq => ?_, ?_, fun hB => ⟨_, hJ, _, hB⟩⟩
     · rw [show cSₜ.hregs = [] from rfl] at hq; cases hq
     · have hd := dmem_of hm hA.wf (by decide +kernel)
       refine ⟨⟨?_, ?_, hi, ?_, ?_⟩, ?_⟩
       · show MemEff m.dmem st'.data.dmem _ _ _
         rw [hd]
         exact he
       · show (edgeG [] cRₜ cSₜ wRₜ.S0 _ gₜ(23)).toNat = _
         auto_ghosts
         exact h23
       · show (edgeG [] cRₜ cSₜ wRₜ.S0 _ gₜ(25)).toNat = _
         auto_ghosts
         exact h25
       · show lenAt st'.data.dmem _ < capAt st'.data.dmem _
         rw [show st'.data.dmem = st.data.dmem from hd]
         exact hroom
       · show edgeG [] cRₜ cSₜ wRₜ.S0 _ gₜ(33) = _
         auto_ghosts
         rw [hl64, show st'.data.dmem = st.data.dmem from hd, ptr_w])
    (fail "no call")

end

end X86.Auto.Link
