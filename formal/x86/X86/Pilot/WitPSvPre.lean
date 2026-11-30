module

public import X86.Pilot.WitPSvKit
public import X86.Cfg.Tac2

/-!
# `Witness::prove`'s `sample_vec` calls: the callee's precondition

At a call site (`SvAt`): `sample_vec`'s stacks below the call, the result slot in the frame, the prover state, the
round constants, as `SampleVec.Pre` asks.
-/

namespace X86.Pilot.WitPChal

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.RustAllocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **`sample_vec`'s precondition** at a call site. -/
theorem svPre {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 : MachineState} (bd : Body K m st) {o L n : Nat} (h : SvAt K m o L n st st1) :
    SampleVec.Pre st1.data := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have h0 := gm.h0
  have h8 := gm.h8
  have a1 := gm.al1
  have a2 := gm.al2
  have hs1 := gm.s1
  have hs2 := gm.s2
  have hL := h.L1
  have hL8 := h.L8
  have ho := h.o2
  have hn5 := h.n5
  obtain ⟨hWR, hT⟩ := sv_nums hK hpre h
  have hk01 : Kept m.dmem st1.data.dmem := bd.cf.kept.trans h.k1
  have hr1 : (rspOf st1.data).toNat = (G m).toNat + 24 := by
    rw [h.sp, toNat_add_ofNat _ _ (by omega_only [hg, h0, h8, a1, a2])]
  have e24 : (G m + BitVec.ofNat 64 24).toNat = (G m).toNat + 24 :=
    toNat_add_ofNat _ _ (by omega_only [hg, h0, h8, a1, a2])
  have eo : (G m + BitVec.ofNat 64 o).toNat = (G m).toNat + o :=
    toNat_add_ofNat _ _ (by omega_only [hg, h0, h8, a1, a2, ho])
  obtain ⟨wM, wN, wG⟩ := stackPart hpre (b := WR 80 st1.data) (n := stack + 120)
    (by omega_only [hWR, hg, h0, a1, a2, hK]) (by omega_only [hWR, hg, h0, a1, a2, hK])
  obtain ⟨tM, tN, tG⟩ := stackPart hpre (b := SampleVec.T st1.data) (n := 392)
    (by omega_only [hT, hg, h0, a1, a2, hK]) (by omega_only [hT, hg, h0, a1, a2, hK])
  obtain ⟨oM, oN, oG⟩ := stackPart hpre (b := G m + BitVec.ofNat 64 o) (n := 24)
    (by rw [eo]; omega_only [hg, h0, a1, a2, hK]) (by rw [eo]; omega_only [hg, h0, a1, a2, ho, hK])
  have psS := hpre.psS
  have psN := hpre.psN
  have psG := hpre.psG
  unfold Apart at psS psG
  unfold NoWrap at psN
  rw [hs1, hs2] at psS
  obtain ⟨rM, rN, rS, rG, rO, rP⟩ := hpre.rc
  have rS' := rS
  have rP' := rP
  have rN' := rN
  unfold Apart at rS' rP'
  unfold NoWrap at rN'
  rw [hs1, hs2] at rS'
  refine ⟨⟨by omega_only [hr1, hg, h0, a1, hK], wM.of_kept hk01, wN, wG, ?_⟩, ?_,
    by omega_only [hr1, hg, h0, a1, hK], tM.of_kept hk01, tN, tG, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, rN, ?_, ?_, ?_, rG⟩
  · rw [h.df]; exact bd.cf.df.trans hpre.stk.df
  · rw [h.dx]; omega_only [hn5]
  · rw [h.di]; exact oM.of_kept hk01
  · rw [h.di]; exact oN
  · rw [h.di]; unfold Apart; rw [hWR, eo]; omega_only [hL, hL8, hg, h0, a1, a2, hK]
  · rw [h.di]; unfold Apart; rw [hT, eo]; omega_only [hL, hL8, hg, h0, a1, a2, hK]
  · rw [h.di]; exact oG
  · rw [h.si]; exact (hpre.psM.mono (by decide)).of_kept hk01
  · rw [h.si]; exact hpre.psN.mono (by decide)
  · rw [h.si]; unfold Apart; rw [hWR]; omega_only [psS, hg, h0, h8, a1, a2, hK]
  · rw [h.si]; unfold Apart; rw [hT]; omega_only [psS, hg, h0, h8, a1, a2, hK]
  · rw [h.si]; unfold Apart; omega_only [psG]
  · rw [h.si, h.di]; unfold Apart; rw [eo]; omega_only [psS, hg, h0, h8, a1, a2, ho, hK]
  · intro j hj
    rw [← rc_at hpre (by omega) bd j hj]
    refine h.f1 _ fun hx => ?_
    have hj' : j < 192 := KeccakF.rcBytes_length ▸ hj
    rw [inRange_iff (by rw [e24]; omega_only [hg, h0, h8, a1, a2, hL, ho]), e24,
      toNat_add_ofNat _ _ (by omega_only [rN', hj'])] at hx
    omega_only [hx, rS', hj', hg, h0, h8, a1, a2, hL, ho, hK]
  · unfold Apart; rw [hWR]; omega_only [rS', hg, h0, h8, a1, a2, hK]
  · unfold Apart; rw [hT]; omega_only [rS', hg, h0, h8, a1, a2, hK]
  · rw [h.si]; unfold Apart; omega_only [rP']

end

end

end X86.Pilot.WitPChal
