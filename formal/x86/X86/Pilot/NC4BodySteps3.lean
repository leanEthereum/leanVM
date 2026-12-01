module

public import X86.Pilot.NC4BodySteps2

/-!
# `skip::sums`' fold body (`New_call_4`), stage 1: the call to `Layer::state`

From the walk's call leaf after either `DIV` (`vOk`), `Layer::state`'s contract, back at 110 (`vcall`).
-/

namespace X86.Pilot.NC4BodySteps3

open X86.Sym X86.Cfg X86.Code.F.New_call_abe710e4 X86.Pilot.NC4Walks X86.Pilot.NC4Model X86.Pilot.NC4Steps1
open X86.Pilot.NC4BodyModel X86.Pilot.NC4BodyWalks1 X86.Pilot.NC4BodySteps1 X86.Pilot.NC4BodySteps2

@[expose] public section

/-- The regions from 81: the frame, the saves, the closure, the layer, the witness. -/
abbrev RV (m : MachineData) : List (BitVec 64 × Nat) :=
  [(F m, 92032), (SA m, 56), (fcP m, 40), (lyP m, 16), (wtP m, 56)]

section
variable [XHostV]

/-- **The call to `Layer::state`**, from the call leaf with the task's quotient `q` and remainder `r`. -/
theorem vcall {k : Nat} (hls : Spec (Labels.label lsL) LayerState.Pre LayerState.Post)
    {c : Cf} {m : MachineData} (hpre : Pre m) (hb : BP1 m) {i j : Nat} (ht : TP m j) {st : MachineState}
    (hV : V81 k c m i j st) {E : Env}
    (hE : E = Env.ofMachine st.data (RV m) (fun _ => 0) (Host.addrOf (k + 110)).toBitVec)
    (hwf : E.WF) {S : SState} {q r : Sym} (hok : vOk S q r = true) {st3 : MachineState} (hm3 : Match E S st3.data)
    (hpc3 : Stop.Ok E k st3 (.call lsL 110)) (hq : q.eval E = sg m j) (hr : r.eval E = gb m j) :
    Eventually (stepX) (R110 k c m i j) st3 := by
  subst hE
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hB := hV.bk
  have hI := hB.it
  have hle := Nat.le_of_lt hI.lt
  have hk := hI.fx.cf.kept
  have hjl : j < 2 ^ 64 := Nat.lt_trans hB.lt (hiV m i).isLt
  unfold vOk at hok
  ok_split hok with hc hdi hsi hdx hcx kp12 h64 h72 ww rg
  unfold callOk at hc
  ok_split hc with hsp hbp
  unfold kp at kp12
  have hf3 := frW hm3 hwf ww (m := m) (sz := 92032) rfl (by decide)
  have hk3 := hm3.kept hwf
  have hsp3 : rspOf st3.data = F m + BitVec.ofNat 64 24 := by reg_auto []
  have hrbp3 : st3.data.regs.get64 .rbp = st.data.regs.get64 .rbp := by reg_auto [hI.fx.rbp]
  have hmL : Mapped st.data.dmem (lyP m) 16 := hb.lMap.of_kept hk
  have hl0 := rdW hpre hle hI.dn.frame hb.lNw hb.lK hb.lO (o := 0) (by decide)
  have hl8 := rdW hpre hle hI.dn.frame hb.lNw hb.lK hb.lO (o := 8) (by decide)
  rw [BitVec.add_zero] at hl0
  have hdi3 : st3.data.regs.get64 .rdi = wtP m := by
    rw [reg_of hm3 hdi, show (Sym.load 3 0 8).eval _ = Env.load _ 3 0 8 from rfl, load_eq rfl hmL (by decide),
      BitVec.add_zero, hl0]; rfl
  have hsi3 : st3.data.regs.get64 .rsi = stp m := by
    rw [reg_of hm3 hsi, show (Sym.load 3 8 8).eval _ = Env.load _ 3 8 8 from rfl, load_eq rfl hmL (by decide),
      hl8]; rfl
  have hD3 := dn_keep hpre hle hI.dn hf3 (limF_lo g1 (by decide))
  obtain ⟨hP, hblk⟩ := ls_pre hpre hb ht hle hD3.frame (hk.trans hk3) hdi3 hsi3 ((reg_of hm3 hdx).trans hq)
    ((reg_of hm3 hcx).trans hr) hsp3
  have hF3 := fx_keep hpre hI.fx hf3 (fun p hp => ⟨limF_lo g1 (by decide) p hp, limF_cs (by decide) (by decide) p hp⟩)
    hrbp3 hm3.df hk3
  refine CallFrame.step hF3.cf hpc3 hls hP (X := fun _ => False)
    (fun d' hq => ⟨fun p _ => by rw [hq.2.2.1], hq.2.2.2⟩) (fun _ _ _ _ h => h)
    fun st4 hpc4 hsp4 hq hcf4 hcs4 => .done _ ?_
  obtain ⟨hax, -, hd4, -⟩ := hq
  have hf4 : SameOutside st.data.dmem st4.data.dmem (limF m [(0, 24, 32), (0, 64, 80)]) := fun p hp => by
    rw [hd4]; exact hf3 p hp
  have h34 : ∀ o, fw m st4.data.dmem o = fw m st3.data.dmem o := fun o => by unfold fw; rw [hd4]
  have hW : ∀ o, o + 8 ≤ 92032 → fw m st4.data.dmem o = (loadSym S.mem 0 o 8).eval
      (Env.ofMachine st.data (RV m) (fun _ => 0) (Host.addrOf (k + 110)).toBitVec) := fun o ho =>
    (h34 o).trans (hm3.word hwf (r := 0) (sz := 92032) (by rw [rg]; rfl) rfl ho)
  have hr8 : (Sym.reg .r8).eval (Env.ofMachine st.data (RV m) (fun _ => 0) (Host.addrOf (k + 110)).toBitVec) =
    BitVec.ofNat 64 j := hV.r8
  refine ⟨hpc4, bk_keep hpre hB hf4 (limF_bw g1 (by decide) (by decide) (by decide) (by decide))
    (rsp_back hsp3 hsp4) (by rw [hcs4 .r12 rfl]; reg_auto [hI.r12]) (by rw [hcs4 .rbp rfl]; exact hrbp3)
    (hcf4.df.trans hI.fx.cf.df.symm) (by rw [hd4]; exact hk3), by rw [hax, hblk], ?_, ?_, fun t' ht' x hx => ?_⟩
  · rw [hW 64 (by decide), h64]
    val_auto [hV.r8]
  · rw [hW 72 (by decide), h72]
    exact hr8
  · rw [h34, fw_keep hpre hf3 (by omega) fun p ⟨q, hq, a, b⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> simp only at a b <;> omega]
    exact hV.rows t' ht' x hx

end

end

end X86.Pilot.NC4BodySteps3
