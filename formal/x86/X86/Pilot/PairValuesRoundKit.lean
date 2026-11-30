module

public import X86.Pilot.PairValuesCallKit
public import X86.Pilot.PairValuesTurn

/-!
# `keccak_gkr::table::pair_values` (`Table_pair_values`): what the written path's calls keep, and the pair's tail

Frame bytes outside `transpose_bytes`' output and stack (`tb_notin`) and outside `map_sums`' frame and output
(`ms_notin`); the rows' bytes off our stack (`rows_notWl`). `pair_tail`: from the call of `Summand::pair` over the
rows' halves (RSP at `F0 + 24`, the output at frame 96), through 244, to the tail.
-/

namespace X86.Pilot.PairValuesRoundKit

open X86.Sym X86.Code.F.Table_pair_values X86.Pilot.PairValuesModel X86.Pilot.PairValuesDefs
open X86.Pilot.PairValuesWalks X86.Pilot.PairValuesKit X86.Pilot.PairValuesStore X86.Pilot.PairValuesTurn
open X86.Pilot.PairValuesCongr (Xo V_congr RowsOk_congr)

@[expose] public section

variable [XHost]

theorem fb_nat {m : MachineData} (hpre : Pre m) {o : Nat} (ho : o ≤ 5632) :
    (FB m + BitVec.ofNat 64 o).toNat = (F0 m).toNat + 32 + o := by
  obtain ⟨g1, g2, -, g4, g5⟩ := geo hpre
  have := hpre.sp
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

/-- A frame byte outside `transpose_bytes`' output (frame 448 to 1472) is not written by it. -/
theorem tb_notin {m : MachineData} (hpre : Pre m) {d : MachineData} (hsp : rspOf d = F0 m + BitVec.ofNat 64 24)
    (hdi : d.regs.get64 .rdi = FB m + BitVec.ofNat 64 448) {o : Nat} (ho : o < 448 ∨ 1472 ≤ o) (ho' : o < 5632) :
    ¬(InRange (TransposeBytes.outOf d) 1024 (FB m + BitVec.ofNat 64 o) ∨
      InRange (TransposeBytes.W d) 4304 (FB m + BitVec.ofNat 64 o)) := by
  obtain ⟨g1, g2, -, g4, g5⟩ := geo hpre
  have := hpre.sp
  have hs : (rspOf d).toNat = (F0 m).toNat + 24 := by rw [hsp, toNat_add_ofNat _ _ (by omega)]
  have hW : (TransposeBytes.W d).toNat = (F0 m).toNat - 4280 := by
    unfold TransposeBytes.W
    rw [BitVec.toNat_sub, hs, BitVec.toNat_ofNat]
    omega
  have hf := fb_nat hpre (o := o) (by omega)
  have h448 := fb_nat hpre (o := 448) (by omega)
  rintro (h | h)
  · rw [show TransposeBytes.outOf d = FB m + BitVec.ofNat 64 448 from hdi, inRange_iff (by omega), hf, h448] at h
    omega
  · rw [inRange_iff (by omega), hf, hW] at h
    omega

/-- A frame byte is not written by `map_sums` (its frame below `FB - 8`, its output in the rows). -/
theorem ms_notin {m : MachineData} (hpre : Pre m) {d : MachineData} (hsp : rspOf d = F0 m + BitVec.ofNat 64 24)
    {P : BitVec 64} (h9 : d.regs.get64 .r9 = P) (hP : P.toNat + 1024 ≤ 2 ^ 64)
    (hPf : Apart P 1024 (F0 m) 5664) {o : Nat} (ho : o < 5632) :
    ¬(InRange (MapSums.Fb d) 6472 (FB m + BitVec.ofNat 64 o) ∨
      InRange (MapSums.outA d) 1024 (FB m + BitVec.ofNat 64 o)) := by
  obtain ⟨g1, g2, -, g4, g5⟩ := geo hpre
  have := hpre.sp
  have hs : (rspOf d).toNat = (F0 m).toNat + 24 := by rw [hsp, toNat_add_ofNat _ _ (by omega)]
  have hFb : (MapSums.Fb d).toNat = (F0 m).toNat - 6448 := by
    unfold MapSums.Fb
    rw [BitVec.toNat_sub, hs, BitVec.toNat_ofNat]
    omega
  have hf := fb_nat hpre (o := o) (by omega)
  unfold Apart at hPf
  rintro (h | h)
  · rw [inRange_iff (by omega), hf, hFb] at h
    omega
  · rw [show MapSums.outA d = P from h9, inRange_iff hP, hf] at h
    omega

/-- The rows' bytes are off our stack. -/
theorem rows_notWl {m : MachineData} (hpre : Pre m) {o : Nat} (ho : o < 16 * rowsN m) :
    ¬Wl m (rowsP m + BitVec.ofNat 64 o) := by
  obtain ⟨g1, g2, -, g4, g5⟩ := geo hpre
  have := hpre.sp
  have rk := hpre.rK
  have rn := hpre.rNw
  unfold Apart at rk
  unfold NoWrap at rn
  rw [Wl, toNat_add_ofNat _ _ (by omega)]
  omega

/-- **The pair's tail**: from the call of `Summand::pair` (back at 244) to the tail, the values `Summand::pair`'s. -/
theorem pair_tail {k : Nat} (hp : Placed code k)
    (hpr : Spec (Labels.label pairL) (fun d => PairModel.Pre d ∧ PairSteps.Apt d) PairModel.Post)
    {m : MachineData} (hpre : Pre m) (hr : 3200 ≤ rowsN m)
    (hV : ∀ d j c, V m d j c = pairV d (smP m) (rowsP m) (rowsP m + BitVec.ofNat 64 25600) j c)
    {E : Env} {st' : MachineState} (hpc' : Stop.Ok E k st' (.call pairL 244)) (hfix : Fix m st')
    (hfr1 : SameOutside m.dmem st'.data.dmem (Wr m)) (hsp1 : rspOf st'.data = F0 m + BitVec.ofNat 64 24)
    (hdi : st'.data.regs.get64 .rdi = FB m + BitVec.ofNat 64 96) (hsi : st'.data.regs.get64 .rsi = smP m)
    (hdx : st'.data.regs.get64 .rdx = rowsP m) (hcx : st'.data.regs.get64 .rcx = rowsP m + BitVec.ofNat 64 25600)
    (h8 : (st'.data.regs.get64 .r8).toNat = rowsN m - 1600) (h14 : st'.data.regs.get64 .r14 = outP m)
    (hrows : RowsOk m st'.data.dmem) : Eventually (stepX) (C261 k m) st' := by
  have hk1 := hfix.kept
  have hP := pair_pre hpre hr hk1 hfr1 (hfix.df.trans hpre.df) hsp1 hdi hsi hdx hcx h8
  refine call_leaf (env := E) hpc' hpr hP fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨hout, hf2, hsv2⟩ := hq
  have hcs : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st'.data.regs.get64 r := hsv2.1
  have hk2 : Kept m.dmem st2.data.dmem := fun p h => hsv2.2.1 p (hk1 p h)
  obtain ⟨m02, n02⟩ := f0_map hpre hk2
  let E2 := Env.ofMachine st2.data [(F0 m, 5664)] (fun _ => 0) 0
  have hwf2 : E2.WF := Env.wf_of ⟨⟨m02, n02⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hsp3 : rspOf st2.data = FB m := by
    rw [hsp2, hsp1, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact f0_add m
  obtain ⟨hr02, hal2⟩ := match0 (R := [(F0 m, 5664)]) (ret := 0) hpre hsp3 rfl
  have hm20 : Match E2 (init [5664] [(.rsp, .ptr 0 32)]) st2.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hr02, trivial⟩ trivial trivial trivial
  have hm2 : Match E2 S244 st2.data := hm20.withAlign hal2
  ok_split w244_ok with xhsp xhbp xh14 xhmem
  refine walk_then hp w244 hwf2 (by walk_ret) hpc2 hm2 ⟨fun st3 ⟨hm3, _, hpc3⟩ => .done _ ?_, trivial⟩
  have hd3 : st3.data.dmem = st2.data.dmem := hm3.dmem_eq hwf2 xhmem
  have hf2w : SameOutside st'.data.dmem st2.data.dmem (Wl m) := hf2.mono fun _ h => pair_wl hpre hsp1 hdi h
  have hf3 : SameOutside st'.data.dmem st3.data.dmem (Xo m) := by
    rw [hd3]
    exact hf2w.mono fun _ h => .inr (wl_wb hpre h)
  have hF : SameOutside st'.data.dmem st3.data.dmem (Wf m) := by
    rw [hd3]
    exact hf2w.mono fun _ h => .inl h
  refine ⟨hpc3, ⟨rsp_fb hm3 rfl xhsp, Fix.step hpre hfix hF ((X86.Cfg.reg_of hm3 xhbp).trans (hcs .rbp rfl))
      (fun p h => hm3.kept hwf2 p (hsv2.2.1 p h)) (hm3.df.trans hsv2.2.2),
      (hfr1.trans hF).mono fun _ h => h.elim id (wf_wr hpre)⟩,
    (X86.Cfg.reg_of hm3 xh14).trans ((hcs .r14 rfl).trans h14), fun j hj c hc => ?_, RowsOk_congr hpre hf3 hrows⟩
  rw [V_congr hpre hfr1 hf3, hV]
  unfold fwd
  rw [hd3, show FB m + BitVec.ofNat 64 (96 + 16 * j + 8 * c) =
    PairModel.outP st'.data + BitVec.ofNat 64 (16 * j + 8 * c) by
      rw [show PairModel.outP st'.data = FB m + BitVec.ofNat 64 96 from hdi, BitVec.add_assoc, ← BitVec.ofNat_add,
        Nat.add_assoc],
    hout j hj c hc, outV_eq, show PairModel.selfP st'.data = smP m from hsi,
    show PairModel.lowP st'.data = rowsP m from hdx, show PairModel.highP st'.data = _ from hcx]

end

end X86.Pilot.PairValuesRoundKit
