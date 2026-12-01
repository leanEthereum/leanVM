module

public import X86.Cfg.SpecWNC4Body1
public import X86.Cfg.SpecWEmbedRun
public import X86.Pilot.NC4BodySteps8

/-!
# `skip::sums`' fold body, every step's writes confined: the rows' heads and `embed_run`
-/

namespace X86.Pilot.NC4BodySteps6

open X86.Sym X86.Cfg X86.Code.F.New_call_abe710e4 X86.Pilot.NC4Walks X86.Pilot.NC4Model X86.Pilot.NC4Steps1
open X86.Pilot.NC4BodyModel X86.Pilot.NC4BodyModel2 X86.Pilot.NC4BodyWalks2 X86.Pilot.NC4BodySteps1

@[expose] public section

section
variable [XHostV]

/-- **From 117 to row 0's head**: the rows zero. -/
theorem s117W {k : Nat} (hp : Placed code k) {c : Cf} {m : MachineData} (hpre : Pre m) {i j : Nat}
    (st : MachineState) (hM : M117 k c m i j st) :
    Eventually (X86.wstep (Wt m)) (H120 k c m i j 0 fun _ _ => 0) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hI := hM.bk.it
  have hk := hI.fx.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  rw [NoWrap] at hnF hnS
  pre_facts hpre
  let E := Env.ofMachine st.data [(F m, 92032), (SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E (fr []) st.data := by match_auto using [fr] [hI.rsp, hI.fx.rbp]
  ok_split w117_ok with f0 rax0 rcx0 kp0 mem0 rg0
  unfold kp at kp0
  unfold frOk at f0
  ok_split f0 with hsp hbp
  walk_leavesW hp w117 hwf (allWithin_box (r := 0) (lo := 0) (hi := 92032) w117 w117_w rfl (by decide) (covF hpre))
    hM.pc hm []
  have hww : writesWithin w117.S0 [] = true := by rw [writesWithin, mem0]; rfl
  have hf1 := frW hm' hwf hww rfl (by decide)
  have hK : Kz c m i j (fun _ _ => 0) st :=
    ⟨hM.bk, hM.r13, hM.w64, hM.w72, hM.w136, fun t ht x hx => hM.rows t ht x hx⟩
  refine .done _ ⟨hpc', kz_keep hpre hK hf1 (fun p hp => ?_) (by reg_auto [hI.rsp]) (by reg_auto [hI.r12])
    (by reg_auto [hI.fx.rbp]) hm'.df (hm'.kept hwf) (by reg_auto []), by decide, by reg_auto [], by reg_auto []⟩
  obtain ⟨q, hq, -⟩ := hp
  exact absurd hq (List.not_mem_nil)

/-- **A row's head to step 0's.** -/
theorem s120W {k : Nat} (hp : Placed code k) {c : Cf} {m : MachineData} (hpre : Pre m) {i j r : Nat}
    {ra : Nat → Nat → BitVec 64} (st : MachineState) (hH : H120 k c m i j r ra st) :
    Eventually (X86.wstep (Wt m)) (H126 k c m i j r 0 ra) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hK := hH.kz
  have hI := hK.bk.it
  have hk := hI.fx.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  rw [NoWrap] at hnF hnS
  pre_facts hpre
  let E := Env.ofMachine st.data [(F m, 92032), (SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E (fr []) st.data := by match_auto using [fr] [hI.rsp, hI.fx.rbp]
  ok_split w120_ok with f0 rbx0 rcx0 kp0 h104 h112 ww0 rg0
  unfold kp at kp0
  unfold frOk at f0
  ok_split f0 with hsp hbp
  walk_leavesW hp w120 hwf (allWithin_box (r := 0) (lo := 0) (hi := 92032) w120 w120_w rfl (by decide) (covF hpre))
    hH.pc hm []
  have hf1 := frW hm' hwf ww0 rfl (by decide)
  have hW : ∀ o, o + 8 ≤ 92032 → fw m st'.data.dmem o = (loadSym w120.S0.mem 0 o 8).eval E :=
    fun o ho => hm'.word hwf (r := 0) (sz := 92032) (by rw [rg0]; rfl) rfl ho
  have hc1 : rcx1.eval E = BitVec.ofNat 64 (r + 1) := by
    show BinOp.apply .add .W64 (st.data.regs.get64 .rcx) (BitVec.ofNat 64 1) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hH.rcx, ← BitVec.ofNat_add]
  refine .done _ ⟨hpc', kz_keep hpre hK hf1 (limF_kw g1 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)) (by reg_auto [hI.rsp]) (by reg_auto [hI.r12]) (by reg_auto [hI.fx.rbp]) hm'.df (hm'.kept hwf)
    (by reg_auto []), hH.lt, by decide, by reg_auto [], ?_, ?_, ?_⟩
  · rw [show jsN r 0 0 = 320 * r by unfold jsN; omega]
    reg_auto [hH.rax]
  · rw [hW 104 (by decide), h104, hc1]
  · rw [hW 112 (by decide), h112]
    exact hH.rax

/-- **A step's head to run 0's**: the five positions stored. -/
theorem s126W {k : Nat} (hp : Placed code k) {c : Cf} {m : MachineData} (hpre : Pre m) {i j r z : Nat}
    {ra : Nat → Nat → BitVec 64} (st : MachineState) (hH : H126 k c m i j r z ra st) :
    Eventually (X86.wstep (Wt m)) (H144 k c m i j r z 0 ra) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hK := hH.kz
  have hI := hK.bk.it
  have hk := hI.fx.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  rw [NoWrap] at hnF hnS
  pre_facts hpre
  let E := Env.ofMachine st.data [(F m, 92032), (SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E (fr []) st.data := by match_auto using [fr] [hI.rsp, hI.fx.rbp]
  ok_split w126_ok with f0 rbx0 r150 kp0 h120 h128 hpos ww0 rg0
  unfold kp at kp0
  unfold frOk at f0
  ok_split f0 with hsp hbp
  walk_leavesW hp w126 hwf (allWithin_box (r := 0) (lo := 0) (hi := 92032) w126 w126_w rfl (by decide) (covF hpre))
    hH.pc hm []
  have hf1 := frW hm' hwf ww0 rfl (by decide)
  have hW : ∀ o, o + 8 ≤ 92032 → fw m st'.data.dmem o = (loadSym w126.S0.mem 0 o 8).eval E :=
    fun o ho => hm'.word hwf (r := 0) (sz := 92032) (by rw [rg0]; rfl) rfl ho
  have hX : ∀ p, limF m [(0, 120, 136), (0, 160, 200), (0, 928, 968)] p →
      (F m).toNat + 120 ≤ p.toNat ∧ p.toNat < (F m).toNat + 968 := by
    rintro p ⟨q, hq, a, b⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> simp only at a b <;> omega
  have hK1 := kz_keep hpre hK hf1 (limF_kw g1 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)) (by reg_auto [hI.rsp]) (by reg_auto [hI.r12]) (by reg_auto [hI.fx.rbp]) hm'.df (hm'.kept hwf)
    (by reg_auto [])
  have hw : ∀ o, o + 8 ≤ 120 → fw m st'.data.dmem o = fw m st.data.dmem o := fun o ho =>
    fw_keep hpre hf1 (by omega) fun p hp => by have := hX p hp; omega
  refine .done _ ⟨hpc', ⟨hK1, hH.lr, hH.lz, (hw 104 (by omega)).trans hH.w104, (hw 112 (by omega)).trans hH.w112,
    ?_, ?_, fun c hc => ?_⟩, by decide, by reg_auto [], ?_, fun q hq => absurd hq (Nat.not_lt_zero _)⟩
  · rw [hW 120 (by decide), h120]
    exact hH.rax
  · rw [hW 128 (by decide), h128]
    exact hH.rbx
  · rw [hW _ (by omega), beq_iff_eq.mp (List.all_eq_true.mp hpos c (List.mem_range.mpr hc)), eval_posS,
      show E.regs .rax = st.data.regs.get64 .rax from rfl, hH.rax, ← BitVec.ofNat_add]
    unfold jsN
    congr 1
  · rw [Nat.mul_zero, Nat.add_zero]
    reg_auto []

end

end

end X86.Pilot.NC4BodySteps6

namespace X86.Pilot.NC4BodySteps7

open X86.Sym X86.Cfg X86.Code.F.New_call_abe710e4 X86.Pilot.NC4Walks X86.Pilot.NC4Model X86.Pilot.NC4Steps1
open X86.Pilot.NC4Steps2 X86.Pilot.NC4BodyModel X86.Pilot.NC4BodyModel2 X86.Pilot.NC4BodyWalks2
open X86.Pilot.NC4BodySteps1 X86.Pilot.NC4BodySteps2 X86.Pilot.NC4BodySteps6

@[expose] public section

section
variable [XHostV]

/-- **Run `q`**: from its head to `embed_run` and back. -/
theorem qstepW {k : Nat} (hp : Placed code k) (her : SpecW (Labels.label erL) EmbedRun.Pre EmbedRun.Wt EmbedRun.Post)
  {c : Cf}
    {m : MachineData} (hpre : Pre m) (hb : BP2 m) {i j r z q : Nat} (ht : TP2 m j) {ra : Nat → Nat → BitVec 64}
    (st : MachineState) (hH : H144 k c m i j r z q ra st) :
    Eventually (X86.wstep (Wt m)) (C153 k c m i j r z q ra) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hR := hH.rz
  have hK := hR.kz
  have hI := hK.bk.it
  have hle := Nat.le_of_lt hI.lt
  have hk := hI.fx.cf.kept
  have hq := hH.lq
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  rw [NoWrap] at hnF hnS
  pre_facts hpre
  obtain ⟨lf, hfe, hE⟩ := wQ_some hq
  unfold qLeaf at hE
  ok_split hE with hstop hreg hcall hdi hsi hdx h14 h15 hbx hkp hww
  unfold callOk at hcall
  ok_split hcall with hsp hbp
  unfold kp at hkp
  let E := Env.ofMachine st.data [(F m, 92032), (SA m, 56)] (fun _ => 0) (Host.addrOf (k + 153)).toBitVec
  have hwf : E.WF := by env_auto
  have hr := hR.lr
  have hz := hR.lz
  have hbx0 : st.data.regs.get64 .rbx = (Sym.ptr 0 (8736 + 10368 * (q : Int))).eval E := by
    rw [hH.rbx]; exact (ptr_q (E := E) rfl 8736 q).symm
  have hm : Match E (SQ q) st.data := by match_auto using [SQ, fr] [hI.rsp, hI.fx.rbp, hH.r15, hbx0]
  refine walk_thenW hp hfe hwf ⟨by simp only [hstop]; rfl, trivial⟩
    (allWithin_box (r := 0) (lo := 0) (hi := 92032) hfe (wQ_w q hq) rfl (by decide) (covF hpre))
    hH.pc hm ⟨fun st3 ⟨hm3, _, hpc3⟩ => ?_, trivial⟩
  rw [hstop] at hpc3
  have hf3 := frW hm3 hwf hww (m := m) (sz := 92032) rfl (by decide)
  have hk3 := hm3.kept hwf
  have hsp3 : rspOf st3.data = F m + BitVec.ofNat 64 24 := by reg_auto []
  have hrbp3 : st3.data.regs.get64 .rbp = st.data.regs.get64 .rbp := by reg_auto [hI.fx.rbp]
  have hD3 := dn_keep hpre hle hI.dn hf3 (limF_lo g1 (by decide))
  have hF3 := fx_keep hpre hI.fx hf3 (fun p hp => ⟨limF_lo g1 (by decide) p hp, limF_cs (by decide) (by decide) p hp⟩)
    hrbp3 hm3.df hk3
  have hdi3 : st3.data.regs.get64 .rdi = blkT m j := by
    rw [reg_of hm3 hdi, show (Sym.load 0 136 8).eval E = E.load 0 136 8 from rfl, load_eq rfl hmF (by decide)]
    exact hK.w136
  have hsi3 : st3.data.regs.get64 .rsi = BitVec.ofNat 64 (jsN r z q) := by
    rw [reg_of hm3 hsi, show (Sym.load 0 (160 + 8 * q) 8).eval E = E.load 0 (160 + 8 * q) 8 from rfl,
      load_eq rfl hmF (by omega)]
    exact hR.pos q hq
  have hdx3 : st3.data.regs.get64 .rdx = F m + BitVec.ofNat 64 (6752 + 10368 * q) := by
    rw [reg_of hm3 hdx]; exact ptr_q (E := E) rfl 6752 q
  have hdf3 : st3.data.df = false := hm3.df.trans (hI.fx.cf.df.trans hpre.df)
  have hP := er_pre hpre hb ht hle hD3.frame (hk.trans hk3) hR.lr hR.lz hq hdi3 hsi3 hdx3 hsp3 hdf3
  refine CallFrame.stepW (env := E) hF3.cf hpc3 her hP
    (fun p h => loW hpre (by have := erw hpre hq hdx3 hsp3 h; have := gp hpre; unfold Lo; omega))
      (fun d' hq' => ⟨hq'.2.1, hq'.2.2⟩)
    (ws_avoid hpre fun p hp => by have := erw hpre hq hdx3 hsp3 hp; unfold Lo; omega)
    fun st4 hpc4 hsp4 hq4 hcf4 hcs4 => .done _ ?_
  have hX : ∀ p, (limF m [(0, 24, 32)] p ∨ EmbedRun.Wr st3.data p) →
      (F m).toNat + 6752 + 10368 * q ≤ p.toNat ∧ p.toNat < (F m).toNat + 6752 + 10368 * q + 2048 ∨
        (F m).toNat - 1776 ≤ p.toNat ∧ p.toNat < (F m).toNat + 32 := fun p hp => by
    rcases hp with ⟨q', hq', a, b⟩ | hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      subst hq'
      simp only at a b
      omega
    · have := erw hpre hq hdx3 hsp3 hp; omega
  have hf4 : SameOutside st.data.dmem st4.data.dmem (fun p => limF m [(0, 24, 32)] p ∨ EmbedRun.Wr st3.data p) :=
    (hf3.trans hq4.2.1).mono fun _ h => h
  have hk4 : Kept st.data.dmem st4.data.dmem := hk3.trans hq4.2.2.2.1
  have hR4 := rz_keep hpre hR hf4 (fun p hp => by have := hX p hp; unfold Rw Kw Bw Lo Cs; omega)
    (rsp_back hsp3 hsp4) (by rw [hcs4 .r12 rfl]; reg_auto [hI.r12]) (by rw [hcs4 .rbp rfl]; exact hrbp3)
    (hcf4.df.trans hI.fx.cf.df.symm) hk4 (by rw [hcs4 .r13 rfl]; reg_auto [])
  refine ⟨hpc4, hR4, hq, by rw [hcs4 .r15 rfl]; reg_auto [hH.r15],
    by rw [hcs4 .rbx rfl, reg_of hm3 hbx]; exact ptr_q (E := E) rfl 8736 q,
    by rw [hcs4 .r14 rfl, reg_of hm3 h14]; exact ptr_q (E := E) rfl 6752 q, fun q' hq' n hn x hx => ?_,
    fun n hn x hx => ?_⟩
  · have htn : NC4BodyModel2.tern n ≤ 121 := by unfold NC4BodyModel2.tern; omega
    rw [fw_keep hpre hf4 (by omega) fun p hp => by have := hX p hp; omega]
    exact hH.ext q' hq' n hn x hx
  · have h1 := hq4.1 (n / 4) (by omega) (n % 4) (Nat.mod_lt _ (by decide)) x hx
    rw [show 4 * (n / 4) + n % 4 = n from Nat.div_add_mod n 4] at h1
    unfold EmbedRun.outA at h1
    rw [hdx3, BitVec.add_assoc, ← BitVec.ofNat_add] at h1
    unfold fw
    rw [show 6752 + 10368 * q + 64 * n + 8 * x = 6752 + 10368 * q + (64 * n + 8 * x) by omega, h1]
    unfold EmbedRun.posW EmbedRun.slice EmbedRun.P EmbedRun.jOf emb
    rw [hdi3, hsi3, js_toNat hr hz hq, blk_word hpre ht hle hD3.frame (by unfold jsN; omega)]

end

end

end X86.Pilot.NC4BodySteps7

namespace X86.Pilot.NC4BodySteps8

open X86.Sym X86.Cfg X86.Code.F.New_call_abe710e4 X86.Pilot.NC4Walks X86.Pilot.NC4Model X86.Pilot.NC4Steps1
open X86.Pilot.NC4BodyModel X86.Pilot.NC4BodyModel2 X86.Pilot.NC4BodyWalks2P X86.Pilot.NC4BodySteps1
open X86.Pilot.NC4BodySteps6 X86.Pilot.NC4BodySteps7

@[expose] public section

section
variable [XHostV]

/-- **The packs of run `q` moved**: to run `q + 1`'s head, or 190 after the last. -/
theorem pstepW {k : Nat} (hp : Placed code k) {c : Cf} {m : MachineData} (hpre : Pre m) {i j r z q : Nat}
    {ra : Nat → Nat → BitVec 64} (st : MachineState) (hC : C153 k c m i j r z q ra st) :
    Eventually (X86.wstep (Wt m)) (fun st' => H144 k c m i j r z (q + 1) ra st' ∨ H190 k c m i j r z ra st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hI := hC.rz.kz.bk.it
  have hk := hI.fx.cf.kept
  have hq := hC.lq
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  rw [NoWrap] at hnF hnS
  pre_facts hpre
  obtain ⟨lf, hfe, hE⟩ := wP_some hq
  unfold pLeaf at hE
  ok_split hE with hreg hfr hkp h12 hif hpk hww
  unfold kp at hkp
  unfold frOk at hfr
  ok_split hfr with hsp hbp
  simp only [List.all_cons, List.all_nil, Bool.and_true, beq_iff_eq] at hkp
  let E := Env.ofMachine st.data [(F m, 92032), (SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hbx0 : st.data.regs.get64 .rbx = (Sym.ptr 0 (8736 + 10368 * (q : Int))).eval E := by
    rw [hC.rbx]; exact (ptr_q (E := E) rfl 8736 q).symm
  have h140 : st.data.regs.get64 .r14 = (Sym.ptr 0 (6752 + 10368 * (q : Int))).eval E := by
    rw [hC.r14]; exact (ptr_q (E := E) rfl 6752 q).symm
  have h120 : st.data.regs.get64 .r12 = (Sym.lit 0).eval E := by rw [hI.r12]; rfl
  have hm : Match E (NC4BodyWalks2P.SP q) st.data := by
    have h0 : Match E (init [92032, 56] [(.rsp, .ptr 0 32), (.rbp, .ptr 1 40), (.r14, .ptr 0 (6752 + 10368 * q)),
        (.rbx, .ptr 0 (8736 + 10368 * q)), (.r15, .lit q), (.r12, .lit 0)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hI.rsp.trans (eval_ptr rfl 32).symm,
        hI.fx.rbp.trans (eval_ptr rfl 40).symm, h140, hbx0, hC.r15, h120, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) (by apply align_nat rfl; omega)
  split at hif
  · next hq4 =>
    ok_split hif with hstop h15 hbx
    refine walk_thenW hp hfe hwf ⟨by show lf.stop.RetOk E k; rw [hstop]; trivial, trivial⟩
      (allWithin_box (r := 0) (lo := 0) (hi := 92032) hfe (wP_w hq) rfl (by decide) (covF hpre)) hC.pc hm
      ⟨fun st' ⟨hm', _, hpc'⟩ => ?_, trivial⟩
    rw [hstop] at hpc'
    obtain ⟨h1, h2⟩ := ppost hpre hC rfl hwf hm' hreg hsp hbp hkp h12 hpk hww
    refine .done _ (.inl ⟨hpc', h1, by omega, by reg_auto [], ?_, h2⟩)
    rw [reg_of hm' hbx]
    exact ptr_q (E := E) rfl 8736 (q + 1)
  · next hq4 =>
    refine walk_thenW hp hfe hwf ⟨by show lf.stop.RetOk E k; rw [beq_iff_eq.mp hif]; trivial, trivial⟩
      (allWithin_box (r := 0) (lo := 0) (hi := 92032) hfe (wP_w hq) rfl (by decide) (covF hpre)) hC.pc hm
      ⟨fun st' ⟨hm', _, hpc'⟩ => ?_, trivial⟩
    rw [beq_iff_eq.mp hif] at hpc'
    obtain ⟨h1, h2⟩ := ppost hpre hC rfl hwf hm' hreg hsp hbp hkp h12 hpk hww
    obtain rfl : q = 4 := by omega
    exact .done _ (.inr ⟨hpc', h1, h2⟩)

end

end

end X86.Pilot.NC4BodySteps8
