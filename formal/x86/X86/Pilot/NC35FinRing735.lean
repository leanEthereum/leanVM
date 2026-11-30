module

public import X86.Pilot.NC35FinRingKit
public import X86.Pilot.NC35FinRingWalks
import all X86.Pilot.NC35FinRingWalks

/-!
# `Terms::project`'s pool task (`New_call_35`): a sum reduced

From the reductions' head (735) at sum `j`: `Acc8::reduce` of the sum's copy into frame 4768, back at 740 (`R740`,
`s735a`).
-/

namespace X86.Pilot.NC35FinRing735

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyWalks X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre1
open X86.Pilot.NC35BodyPre2 X86.Pilot.NC35BodyPre3 X86.Pilot.NC35BodyPre7 X86.Pilot.NC35FinDefs
open X86.Pilot.NC35FinKit X86.Pilot.NC35FinRingKit X86.Pilot.NC35FinRingWalks

@[expose] public section

variable [AllocModel] [XHost]

/-- **Back from `reduce`** (740) at sum `j`: sum `j`'s eight reduced elements at frame 4768; R14 sum `j + 1`'s copy. -/
structure R740 (k : Nat) (m : MachineData) (t : Nat) (d0 : DataMem) (A : Alc) (rc rp : BitVec 64) (b j : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 740)
  fb : FB m t d0 A rc rp st
  lt : b < rgN m
  jlt : j < 8
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (128 * j)
  r13 : st.data.regs.get64 .r13 = G m + BitVec.ofNat 64 4768
  r14 : st.data.regs.get64 .r14 = G m + BitVec.ofNat 64 (1696 + 256 * (j + 1))
  wr : WordsAt st.data.dmem (G m) ((96, BitVec.ofNat 64 b) :: tbR m rp)
  cp : ∀ i < 256, fwd m st.data.dmem (1696 + 8 * i) = (rnB m t b).sig i
  sl : ∀ n < 8 * j, ∀ c < 2, fwd m st.data.dmem (3744 + 16 * n + 8 * c) = slice (rnB m t b) n c
  out : ∀ e < 8, ∀ c < 2, fwd m st.data.dmem (4768 + 16 * e + 8 * c) = slice (rnB m t b) (8 * j + e) c
  row : RowAt m st.data.dmem rp (rowR m t b)

/-- **A sum reduced** (735 to 740). -/
theorem s735a {k : Nat} (hp : Placed code k) (hred : Spec (Labels.label redL) AccReduce.Pre AccReduce.Post)
    {m : MachineData} (hpre : Pre m) (hP : BP m) {t : Nat} {d0 : DataMem} {A : Alc} {rc rp : BitVec 64} {b j : Nat}
    (st : MachineState) (hC : C735 k m t d0 A rc rp b j st) :
    Eventually stepX (R740 k m t d0 A rc rp b j) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hF := hC.fb
  have hk := hF.bd.k0.trans hF.bd.kp
  have hj := hC.jlt
  let E := Env.ofMachine st.data [(F m, 5920)] (fun _ => 0) (Host.addrOf (k + 740)).toBitVec
  have hwf : E.WF := envF hpre hk _ _
  have hm : Match E SF st.data := matchF hpre hF.bd.rsp _ _
  ok_split w735_ok with hdi hsp hkp h14 hww hrg
  walk_open hp w735 hwf hC.pc hm [] [] as st1 hm1 hc1 hpc1
  have hk1 := hm1.kept hwf
  have hf1 := walkW hpre hm1 hwf hww (by decide) (by decide)
  have hsp1 : rspOf st1.data = F m + BitVec.ofNat 64 24 := (reg_of hm1 hsp).trans (eval_ptr rfl 24)
  have hsp1n : (rspOf st1.data).toNat + 8 = (G m).toNat := by
    rw [hsp1, f_add hpre (by decide)]; omega_only [f0, g3]
  have hacc : AccReduce.accOf st1.data = G m + BitVec.ofNat 64 (1696 + 256 * j) := by
    show st1.data.regs.get64 .rsi = _
    rw [reg_all hm1 hkp (.head _)]; exact hC.rsi
  have hout : AccReduce.outOf st1.data = G m + BitVec.ofNat 64 4768 := by
    show st1.data.regs.get64 .rdi = _
    rw [reg_of hm1 hdi]; exact hC.r13
  have ga := g_add hpre (o := 1696 + 256 * j) (by omega_only [hj])
  have go := g_add hpre (o := 4768) (by decide)
  obtain ⟨tM, tN, tZ, -, -⟩ := hP.ro .gs trivial
  have tN' : AccReduce.T.toNat + 16 ≤ 2 ^ 64 := tN
  have tZ' : AccReduce.T.toNat + 16 ≤ (Z m).toNat ∨ (Z m).toNat + (stack + 8200) ≤ AccReduce.T.toNat := tZ
  have hW0 : SameOutside d0 st1.data.dmem (W0 m d0) := (hF.bd.fr.trans hf1).mono fun q h =>
    h.elim id fun h => .inl (stk_z hpre (fun _ h => win_stk hpre h) h)
  have hT : ∀ o, o + 8 ≤ 16 → word st1.data.dmem (AccReduce.T + BitVec.ofNat 64 o) =
      word m.dmem (AccReduce.T + BitVec.ofNat 64 o) := fun o ho =>
    ro_word hpre hP (o := .gs) trivial hF.bd.k0 hF.bd.hi hF.bd.h0 hW0 ho
  have hsN : (rspOf st1.data).toNat + 8 ≤ 2 ^ 64 := by omega_only [hsp1n, g4, g0, g1, g5]
  obtain ⟨aM, aN⟩ := stk_map hpre (hk.trans hk1) (a := G m + BitVec.ofNat 64 (1696 + 256 * j)) (n := 256)
    (by omega_only [ga, g3]) (by omega_only [ga, hj, g4, g0, g1])
  obtain ⟨oM, oN⟩ := stk_map hpre (hk.trans hk1) (a := G m + BitVec.ofNat 64 4768) (n := 128)
    (by omega_only [go, g3]) (by omega_only [go, g4, g0, g1])
  obtain ⟨kM, kN⟩ := stk_map hpre (hk.trans hk1) (a := rspOf st1.data) (n := 8)
    (by omega_only [hsp1n, g3]) (by omega_only [hsp1n, g4, g0, g1])
  have hPr : AccReduce.Pre st1.data := by
    refine ⟨hacc ▸ aM, hacc ▸ aN, hout ▸ oM, hout ▸ oN, kM, kN, tM.of_kept (hk.trans hk1), tN, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := hT 0 (by decide); rw [BitVec.add_zero] at this; rw [this]; exact hP.gs0
    · rw [hT 8 (by decide)]; exact hP.gs1
    · rw [hacc, ga]; have : (G m).toNat % 32 = 0 := g2; omega_only [this]
    · rw [hout, go]; have : (G m).toNat % 32 = 0 := g2; omega_only [this]
    · rw [hacc, hout]; unfold Apart; rw [ga, go]; omega_only [hj]
    · rw [hacc]; unfold Apart; rw [ga]; omega_only [hsp1n, hj]
    · rw [hacc]; unfold Apart; rw [ga]; omega_only [tZ', hj, g3, g4, g0, g1]
    · rw [hout]; unfold Apart; rw [go]; omega_only [hsp1n]
    · rw [hout]; unfold Apart; rw [go]; omega_only [tZ', g3, g4, g0, g1]
    · unfold Apart; omega_only [tZ', hsp1n, g3, g4, g0, g1]
  have hcp1 : ∀ i < 256, word st1.data.dmem (G m + BitVec.ofNat 64 (1696 + 8 * i)) = (rnB m t b).sig i :=
    fun i hi => (fwd_winP hpre hf1 (o := 1696 + 8 * i) (by omega_only [hi]) fun w hw => by
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
      subst hw; exact .inr (by omega_only [])).trans (hC.cp i hi)
  have hacc' : ∀ e < 8, ∀ c < 2, ∀ h < 2, AccReduce.accW st1.data e c h =
      (rnB m t b).sig (32 * j + 8 * (e / 2) + 4 * c + 2 * (e % 2) + h) := by
    intro e he c hc h hh
    unfold AccReduce.accW
    rw [hacc, add_off]
    exact (congrArg (fun x => word st1.data.dmem (G m + BitVec.ofNat 64 x)) (by omega_only [])).trans
      (hcp1 _ (by omega_only [hj, he, hc, hh]))
  refine call_leaf hpc1 hred hPr fun st2 hpc2 hsp2 hQ => ?_
  obtain ⟨hval, hf2, hsv2⟩ := hQ
  have hf2' : SameOutside st1.data.dmem st2.data.dmem (InWin m [(4768, 4768 + 128)]) :=
    hf2.mono fun q h => out_win hpre (by decide) q (by rw [hout] at h; exact h)
  have hf : SameOutside st.data.dmem st2.data.dmem (InWin m ([(0, 0)] ++ [(4768, 4768 + 128)])) := win_app hf1 hf2'
  have hcs : ∀ q ∈ [Reg64.rbp, .r12, .r13, .r15], st2.data.regs.get64 q = st.data.regs.get64 q := fun q hq => by
    have hcq : calleeSaved q = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> rfl
    rw [hsv2.1 q hcq, reg_all hm1 hkp (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢; rcases hq with rfl | rfl | rfl | rfl <;> simp)]
    rfl
  have hav : ∀ o, o + 8 ≤ 4768 → ∀ w ∈ [(0, 0)] ++ [(4768, 4768 + 128)], o + 8 ≤ w.1 ∨ w.2 ≤ o :=
      fun o ho w hw => by
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact .inr (by omega_only [])
    · exact .inl (by omega_only [ho])
  refine .done _ ⟨hpc2, fb_win hpre hF hf (by decide) (hk1.trans hsv2.2.1) (hsv2.2.2.trans hm1.df)
      ((rsp_back hsp1 hsp2).trans (f32 m)) ((hcs .rbp (.head _)).trans hF.bd.rbp)
      ((hcs .r15 (by simp)).trans hF.bd.r15), hC.lt, hj, (hcs .r12 (by simp)).trans hC.r12,
    (hcs .r13 (by simp)).trans hC.r13, ?_, ws_win hpre hf hC.wr [96, 224, 256, 416, 128] rfl (by decide),
    fun i hi => (fwd_winP hpre hf (by omega_only [hi]) (hav _ (by omega_only [hi]))).trans (hC.cp i hi),
    fun n hn c hc => (fwd_winP hpre hf (by omega_only [hn, hc, hj])
      (hav _ (by omega_only [hn, hc, hj]))).trans (hC.sl n hn c hc), ?_, row_win hpre hF hf hC.row⟩
  · rw [hsv2.1 .r14 rfl, reg_of hm1 h14, show 1696 + 256 * (j + 1) = 1696 + 256 * j + 256 by omega_only []]
    simp only [E, Sym.eval, Env.ofMachine_regs, BinOp.apply, low_W64, ext_W64, hC.rsi, add_off]
  · intro e he c hc
    unfold fwd
    rw [show 4768 + 16 * e + 8 * c = 4768 + (16 * e + 8 * c) by omega_only [], ← add_off, ← hout, hval e he c hc,
      hacc' e he c hc 0 (by decide), hacc' e he c hc 1 (by decide)]
    simp only [slice]
    rw [show (8 * j + e) % 8 = e by omega_only [he], show (8 * j + e) / 8 = j by omega_only [he]]
    rfl

end

end X86.Pilot.NC35FinRing735
