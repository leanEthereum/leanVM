module

public import X86.Auto.LinkS0f
public meta import X86.Auto.LinkTWalks

/-!
# `Mem::link` by autoproof: the new edge's room
After the chains: the edges' length against their capacity, `grow_one` on the edges when full, then the edges' block
loaded (`IE`).
-/

namespace X86.Auto.Link

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ExecPages X86.Pilot.PushKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsCuts
open X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsLink X86.Pilot.PBits X86.Pilot.ExecScalarsRead
open X86.Pilot.ExecScalarsCongr X86.Code.F.Link_365d34c1 X86.Auto.LinkT

@[expose] public section

variable [AllocModel]

/-- Back from `grow_one` on the edges: room, the edges' length (27). -/
def IRe (t : Nat) (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Ef m (MOf m) d (mC m t) ∧ (g (gv t 23)).toNat = iOf m t ∧ (g (gv t 27)).toNat = (mC m t).ned ∧
    lenAt d.dmem (at' (MOf m) 80) < capAt d.dmem (at' (MOf m) 80)

/-- The edges' block loaded (32). -/
def IE (t : Nat) (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  IRe t m g d ∧ g (gv t 32) = ptrAt d.dmem (at' (MOf m) 80)

variable [XHostV] {k : Nat} {m : MachineData}

attribute [local irreducible] mOf

per_turn [0, 1] shift 20 in
/-- **The edges' room**: to the edges' block loaded, or `grow_one` on the edges first. -/
theorem stepTₜ (hp : Placed code k) (hpre : Pre m) (hgr : GrowPSpec) {J : List (BitVec 64 × Nat)}
    {g : Nat → BitVec 64} {st : MachineState} (hJ : J1 (E0 m) J)
    (hA : At2H k (E0 m) 96 (OA m ++ J) cTₜ (IF tₜ m) g st) :
    Eventually (stepX) (fun st => (∃ J, J1 (E0 m) J ∧ ∃ g, At2H k (E0 m) 96 (OA m ++ J) cEₜ (IE tₜ m) g st) ∨
      (∃ J, J1 (E0 m) J ∧ ∃ g, At2H k (E0 m) 96 (OA m ++ J) cReₜ (IRe tₜ m) g st)) st := by
  have hM := hpre.1.memAt
  have hok := okT hpre (t := tₜ) (by decide)
  obtain ⟨he, h23⟩ := id hA.p
  replace h23 : (g gₜ(23)).toNat = iOf m tₜ := h23
  have hned : (mC m tₜ).ned = (mOf m tₜ).ned := by
    unfold mC
    rw [lkC_ned]
    exact mA_ned m tₜ
  have hlen : (word st.data.dmem (at' (MOf m) 96)).toNat = (mC m tₜ).ned := by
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
  refine hA.walk hp wTₜ (by walk_ret) ?_
  auto_leaves (fail "no return")
    (refine leafToH hA (σ0 := []) (B := cEₜ) (P' := IE tₜ m) teOkₜ fun st' hm hc =>
        ⟨fun q hq => ?_, ?_, fun hB => Or.inl ⟨_, hJ, _, hB⟩⟩
     · rw [show cEₜ.hregs = [] from rfl] at hq; cases hq
     · have hc1 := hc.1
       simp only [SBool.eval, cmp_eq, hl96, hl80, Bool.not_eq_true', beq_eq_false_iff_ne] at hc1
       have hd := dmem_of hm hA.wf (by decide +kernel)
       have hne : (word st.data.dmem (at' (MOf m) 96)).toNat ≠ (word st.data.dmem (at' (MOf m) 80)).toNat :=
         fun h => hc1 (BitVec.eq_of_toNat_eq h)
       refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
       · show MemEff m.dmem st'.data.dmem _ _ _
         rw [hd]
         exact he
       · show (edgeG [] cTₜ cEₜ wTₜ.S0 _ gₜ(23)).toNat = _
         auto_ghosts
         exact h23
       · show (edgeG [] cTₜ cEₜ wTₜ.S0 _ gₜ(27)).toNat = _
         auto_ghosts
         rw [hl96]
         exact hlen
       · show lenAt st'.data.dmem _ < capAt st'.data.dmem _
         rw [show st'.data.dmem = st.data.dmem from hd, len_w, hcap]
         show (word st.data.dmem (at' (MOf m) 96)).toNat < _
         omega
       · show edgeG [] cTₜ cEₜ wTₜ.S0 _ gₜ(32) = _
         auto_ghosts
         rw [hl88, show st'.data.dmem = st.data.dmem from hd, ptr_w])
    (refine fun st1 hl => (At2H.callOJ hA hJ (allocWin hpre) hgr (σ0 := [(gₜ(27), .load 1 96 8)])
       (res := []) (resM := []) (clim := [(0, 0, 8), (1, 0, 144)]) trOkₜ rfl (K := stack + cW)
       (Nat.le_refl _) ?_ ?_ st1 hl).mono fun st2 ⟨J', hJ', h⟩ => Or.inr ⟨J', hJ', _, h⟩
     all_goals obtain ⟨_, hc, _⟩ := hl
     all_goals have hc1 := hc.1
     all_goals simp only [SBool.eval, cmp_eq, hl96, hl80, Bool.not_eq_false', beq_iff_eq] at hc1
     all_goals have heq := congrArg BitVec.toNat hc1
     all_goals rw [hlen] at heq
     · intro st1' hm _ _ hdf hr _ _ _ _
       have he1 : Ef m (MOf m) st1'.data (mC m tₜ) := Ef.walk hM he
         (hm.sameOutside_within hA.wf (writesWithin_limOf _)) (fun q h => inLimWin hpre hA rfl
           (by decide +kernel) h) (hm.kept hA.wf)
       have hdi := regM hA rfl hm (r := .rdi) (o := 80) (by decide +kernel)
       have hcp := hdrKeep hpre hA rfl hm (by decide +kernel) (o := 80) (by decide)
       have hln : lenAt st1'.data.dmem (at' (MOf m) 80) = (mC m tₜ).ned := by rw [← he1.dec]; rfl
       refine ⟨MOf m, 80, .inr rfl, hdi, Ef.callAt hM he1 hdf hr, ?_, ?_⟩
       · rw [hln]
         show _ = (word st1'.data.dmem (at' (MOf m) 80)).toNat
         rw [hcp]
         omega
       · show (word st1'.data.dmem (at' (MOf m) 80)).toNat < _
         rw [hcp]
         omega
     · intro st1' st2 hm hfoot hq
       have hr := At2H.rsp_call hA hm (by decide +kernel : frameCall cTₜ.toCut wTₜ.S1 96 = true)
       have he1 : Ef m (MOf m) st1'.data (mC m tₜ) := Ef.walk hM he
         (hm.sameOutside_within hA.wf (writesWithin_limOf _)) (fun q h => inLimWin hpre hA rfl
           (by decide +kernel) h) (hm.kept hA.wf)
       have hdi := regM hA rfl hm (r := .rdi) (o := 80) (by decide +kernel)
       obtain ⟨he2, hroom, hregs⟩ := hq (MOf m) 80 (.inr rfl) hdi (Ef.callAt hM he1 (hm.df.trans hA.df) hr)
       rw [he1.dec] at he2
       obtain ⟨c1, c2, c3, c4⟩ := callFrame hpre hA rfl rfl rfl (by decide +kernel) hfoot he1 hr he2 hregs
       refine ⟨c1, c2, c3, c4, Ef.call hM he1 hr he2, ?_, ?_, hroom⟩
       · show (gCH _ [] [] cTₜ cReₜ _ _ st2.data gₜ(23)).toNat = _
         auto_ghosts
         exact h23
       · show (gCH _ [] [] cTₜ cReₜ _ _ st2.data gₜ(27)).toNat = _
         auto_ghosts
         rw [hl96]
         exact hlen)

per_turn [0, 1] shift 20 in
/-- **Back from `grow_one` on the edges**: the edges' block loaded. -/
theorem stepReₜ (hp : Placed code k) (hpre : Pre m) {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {st : MachineState} (hJ : J1 (E0 m) J) (hA : At2H k (E0 m) 96 (OA m ++ J) cReₜ (IRe tₜ m) g st) :
    Eventually (stepX) (fun st => ∃ J, J1 (E0 m) J ∧ ∃ g, At2H k (E0 m) 96 (OA m ++ J) cEₜ (IE tₜ m) g st) st := by
  obtain ⟨he, h23, h27, hroom⟩ := id hA.p
  replace h23 : (g gₜ(23)).toNat = iOf m tₜ := h23
  replace h27 : (g gₜ(27)).toNat = (mC m tₜ).ned := h27
  have hl88 := hdrW hpre hA rfl he (o := 88) (by decide)
  refine hA.walk hp wReₜ (by walk_ret) ?_
  auto_leaves (fail "no return")
    (refine leafToH hA (σ0 := []) (B := cEₜ) (P' := IE tₜ m) reOkₜ fun st' hm hc =>
       ⟨fun q hq => ?_, ?_, fun hB => ⟨_, hJ, _, hB⟩⟩
     · rw [show cEₜ.hregs = [] from rfl] at hq; cases hq
     · have hd := dmem_of hm hA.wf (by decide +kernel)
       refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
       · show MemEff m.dmem st'.data.dmem _ _ _
         rw [hd]
         exact he
       · show (edgeG [] cReₜ cEₜ wReₜ.S0 _ gₜ(23)).toNat = _
         auto_ghosts
         exact h23
       · show (edgeG [] cReₜ cEₜ wReₜ.S0 _ gₜ(27)).toNat = _
         auto_ghosts
         exact h27
       · show lenAt st'.data.dmem _ < capAt st'.data.dmem _
         rw [show st'.data.dmem = st.data.dmem from hd]
         exact hroom
       · show edgeG [] cReₜ cEₜ wReₜ.S0 _ gₜ(32) = _
         auto_ghosts
         rw [hl88, show st'.data.dmem = st.data.dmem from hd, ptr_w])
    (fail "no call")

end

end X86.Auto.Link
