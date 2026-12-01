module

public import X86.Pilot.ExecDlogAtMid
public import X86.Cfg.Tac2

/-!
# `cpu::execute::dlog_at`: the call to `dlog`

`dlog`'s precondition at its call (`dpre_of`), from the entry's and the steps' facts; what its contract gives against
the entry (`after_dlog`): `G` over `Chg`, `GPost` and `Box2`.
-/

namespace X86.Pilot.ExecDlogAt

open X86.Sym X86.Code.F.Execute_dlog_at_8e8a41e6 X86.Alloc X86.AllocModel X86.Pilot.MallocKit

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- The `GPow`'s box word kept by a change in `Y`. -/
theorem box_keep {m : MachineData} (hpre : Pre m) {d d' : DataMem} (hgm : Mapped d (gOf m) 96)
    (hf : SameOutside d d' (Y m d)) : Dlog.boxOf d' (gOf m) = Dlog.boxOf d (gOf m) := by
  have w' : NoWrap (W 400 m) (stack + 400) := hpre.wNw.mono (by omega)
  unfold Dlog.boxOf
  refine hf.word fun i hi hx => ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
  rcases hx with h | h | h | h
  · exact not_inRange_of_apart (i := 88 + i) (hpre.gW.mono (Nat.le_refl _) (by omega)) hpre.gNw w' (by omega) h
  · exact not_inRange_of_apart (i := 88 + i) hpre.gO hpre.gNw hpre.oNw (by omega) h
  · exact not_inRange_of_apart (i := 88 + i) hpre.gG hpre.gNw base_nw (by omega) h
  · exact absurd (hgm (88 + i) (by omega)) (by rw [h]; decide)

/-- `dlog`'s window as numbers. -/
theorem wd_nat {m d : MachineData} (hpre : Pre m) (hsp : rspOf d = R 112 m) :
    (Dlog.WD d).toNat = (rspOf m).toNat - (stack + 400) := by
  obtain ⟨hR, hW, ht⟩ := geo hpre.sp hpre.wNw
  have sp := hpre.sp
  unfold Dlog.WD
  rw [hsp, toNat_below (x := R 112 m) (c := stack + 288) (by rw [hR]; omega), hR]
  omega

/-- **`dlog`'s precondition** at its call: RSP the frame's base, RDI the frame at 8, RSI the `GPow`. -/
theorem dpre_of {m d : MachineData} (hpre : Pre m) (hsp : rspOf d = R 112 m)
    (hdi : reg d .rdi = R 112 m + BitVec.ofNat 64 8) (hsi : reg d .rsi = gOf m)
    (hY : SameOutside m.dmem d.dmem (Y m m.dmem)) (hk : Kept m.dmem d.dmem) (hdf : d.df = m.df)
    (hb : Box2 m d.dmem) : Dlog.Pre d := by
  obtain ⟨hR, hW, ht⟩ := geo hpre.sp hpre.wNw
  have sp := hpre.sp
  have eWD := wd_nat hpre hsp
  have w' : NoWrap (W 400 m) (stack + 400) := hpre.wNw.mono (by omega)
  have e8 : (R 112 m + BitVec.ofNat 64 8).toNat = (rspOf m).toNat - 104 := by
    rw [toNat_add_ofNat _ _ (by rw [hR]; omega), hR]
    omega
  have h1 : (W 400 m).toNat ≤ (Dlog.WD d).toNat := by rw [hW, eWD]; exact Nat.le_refl _
  have h2 : (Dlog.WD d).toNat + (stack + 296) ≤ (W 400 m).toNat + (stack + 432) := by
    rw [hW, eWD]; exact Nat.add_le_add_left (by omega) _
  obtain ⟨hwm, hwn⟩ := part_ok hpre.wMap hpre.wNw hk h1 h2
  obtain ⟨hrm, hrn⟩ := frame_ok hpre hk (o := 8) (n := 32) (by decide) (by decide)
  have hbw : Dlog.boxOf d.dmem (Dlog.selfOf d) = Dlog.boxOf d.dmem (gOf m) := by unfold Dlog.selfOf; rw [hsi]
  have hwg : Apart (Dlog.WD d) (stack + 296) base size := (apart_in hpre.wG.symm h1 h2).symm
  have htw : Apart F64Inv.T 128 (Dlog.WD d) (stack + 296) := apart_in hpre.tW h1 h2
  clear ht
  refine ⟨?_, ?_, hwm, hwn, hwg, hdf.trans hpre.df, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpre.tNw, hpre.tG, htw,
    ?_, ?_, ?_⟩
  · rw [hsp, hR]; omega_only [sp]
  · have := hpre.al; rw [hsp, hR]; omega_only [this, sp]
  · unfold Dlog.selfOf; rw [hsi]; exact hpre.gMap.of_kept hk
  · unfold Dlog.selfOf; rw [hsi]; exact hpre.gNw
  · unfold Dlog.selfOf; rw [hsi]; exact hpre.gG
  · unfold Dlog.selfOf; rw [hsi]; exact apart_in hpre.gW h1 h2
  · unfold Dlog.retP; rw [hdi]; exact hrm
  · unfold Dlog.retP; rw [hdi]; exact hrn
  · unfold Dlog.retP; rw [hdi]; exact frame_apart hpre hpre.wG (o := 8) (n := 32) (by decide) (by decide)
  · unfold Dlog.retP Apart; rw [hdi, e8, eWD]; omega_only [sp]
  · unfold Dlog.retP Dlog.selfOf; rw [hdi, hsi]
    exact frame_apart hpre hpre.gW.symm (o := 8) (n := 32) (by decide) (by decide)
  · intro i hi
    rw [hY _ fun h => ?_]
    · exact hpre.tAt i hi
    · have hi' : i < 128 := F64Inv.stepBytes_length ▸ hi
      have h4 : stack + 400 ≤ stack + 432 := by omega_only []
      clear hi
      rcases h with h | h | h | h
      · exact not_inRange_of_apart (hpre.tW.mono (Nat.le_refl _) h4) hpre.tNw w' hi' h
      · exact not_inRange_of_apart hpre.tO hpre.tNw hpre.oNw hi' h
      · exact not_inRange_of_apart hpre.tG hpre.tNw base_nw hi' h
      · have := hpre.tAt i (F64Inv.stepBytes_length ▸ hi')
        rw [h] at this
        exact absurd this (by simp)
  · unfold Dlog.retP; rw [hdi]
    exact (frame_apart hpre hpre.tW.symm (o := 8) (n := 32) (by decide) (by decide)).symm
  · unfold Dlog.selfOf; rw [hsi]; exact hpre.tS
  · rw [hbw]
    intro hne
    obtain ⟨hb0, hA, hO, -⟩ := hb hne
    refine ⟨hb0, ⟨apart_in hA.b h1 h2, apart_in hA.t h1 h2⟩, ?_, ?_⟩
    · unfold Dlog.retP; rw [hdi]
      exact (frame_apart hpre hA.b.symm (o := 8) (n := 32) (by decide) (by decide)).symm
    · unfold Dlog.retP; rw [hdi]
      exact (frame_apart hpre hA.t.symm (o := 8) (n := 32) (by decide) (by decide)).symm

end

end

end X86.Pilot.ExecDlogAt
