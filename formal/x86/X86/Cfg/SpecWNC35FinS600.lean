module

public import X86.Cfg.SpecWNC35Kit2
public import X86.Cfg.SpecWNC35Walks
public import X86.Cfg.SpecWNC35Div
public import X86.Pilot.NC35FinS600
public import X86.Cfg.SpecWEndRun
public import X86.Cfg.SpecWFromElemF128
import all X86.Pilot.NC35FinWalks

/-!
# `Terms::project`'s pool task, every step's writes confined: `NC35FinS600`

`step600`, `s600` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC35FinS600

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre1 X86.Pilot.NC35BodyPre2
open X86.Pilot.NC35BodyPre3 X86.Pilot.NC35BodyPre7 X86.Pilot.NC35FinDefs X86.Pilot.NC35FinKit X86.Pilot.NC35FinKit2
open X86.Pilot.NC35FinEnd X86.Pilot.NC35FinWalks
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- **`end_run` and `from_elem`** (600 to 612). -/
theorem step600W {k : Nat} (hp : Placed code k) (her : SpecWX Alloc.Reg (Labels.label erL) EndRun.Pre
    EndRun.Wt EndRun.Post)
    (hfe : SpecWX Alloc.Reg (Labels.label X86.Pilot.NC35BodyWalks.feL) FromElemF128.Pre FromElemF128.Wt FeLv) {m :
        MachineData} (hpre : Pre m)
    (hP : BP m) {t : Nat} {d0 : DataMem} {A : Alc} (st : MachineState) (hA : At600 k m t d0 A st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => ∃ rc rp, A612 k m t d0 A rc rp st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hB := hA.bd
  have hk0 := hB.k0
  have hk := hk0.trans hB.kp
  have hH := hB.heap
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  let E := Env.ofMachine st.data [(F m, 5920)] (fun _ => 0) (Host.addrOf (k + 607)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by rw [rsp_fold, hB.rsp, f32]
  have hal : (F m).toNat % 2 ^ 5 = 0 := by omega_only [f0, g2, g3]
  have hm : Match E SF st.data := by match_with using [SF] [hrsp] [hal]
  walk_openWX hp w600 hwf (allWithin_box w600 w600_w (r := 0) (lo := 0) (hi := 5920) rfl (by decide) (covF hpre)) hA.pc
      hm [] [] as st1 hm1 hc1 hpc1
  ok_split w600_ok with a0sp a0kp a0w480 a0w512 a0ww a0rg
  have hf1 := frR hm1 hwf a0ww (r := 0) rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hX1 : ∀ q : BitVec 64, (∃ p ∈ [(0, 24, 32), (0, 480, 488), (0, 512, 520)],
      (F m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (F m).toNat + p.2.2) →
      StkW m [(448, 456), (480, 488)] q := by
    intro q ⟨p, hp, a, b⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨⟨by omega_only [a, f1], by omega_only [b, f2]⟩, .inr (.inl (by omega_only [b, f0, g3]))⟩
    · exact ⟨⟨by omega_only [a, f1], by omega_only [b, f2]⟩,
        .inl ⟨(448, 456), by simp, by omega_only [a, f0, g3], by omega_only [b, f0, g3]⟩⟩
    · exact ⟨⟨by omega_only [a, f1], by omega_only [b, f2]⟩,
        .inl ⟨(480, 488), by simp, by omega_only [a, f0, g3], by omega_only [b, f0, g3]⟩⟩
  have hcf1 := hB.cf.keep hf1 (sv_safe hpre hk fun q h => .inl (hX1 q h).1.2) hm1.df hk1
  have hsp1 : rspOf st1.data = F m + BitVec.ofNat 64 24 := (reg_of hm1 a0sp).trans (eval_ptr rfl 24)
  have hdi1 : st1.data.regs.get64 .rdi = A.rp := (reg_all hm1 a0kp (q := .rdi) (by simp)).trans hA.rdi
  have hsi1 : st1.data.regs.get64 .rsi = ew m (tmP m) 64 := (reg_all hm1 a0kp (q := .rsi) (by simp)).trans hA.rsi
  have hrg64 : rgN m < 2 ^ 64 := (ew m (tmP m) 64).isLt
  have hPof : EndRun.Pof st1.data = A.rp := hdi1
  have hnOf : EndRun.nOf st1.data = rgN m := by unfold EndRun.nOf; rw [hsi1]; rfl
  have hT : (EndRun.T st1.data).toNat = (F m).toNat - 584 := by
    unfold EndRun.T; rw [BitVec.toNat_sub, hsp1, f_add hpre (by decide), BitVec.toNat_ofNat]
    omega_only [f1, f2, g0, g1]
  have hSl := (SA m).isLt
  -- The runs against the stack.
  have hrp0 := hH.rp0
  have aRT : Apart A.rp (3136 * rgN m) (EndRun.T st1.data) 616 := by
    by_cases h0 : rgN m = 0
    · rw [hrp0 h0]; unfold Apart; rw [hT, h0]; left; simp; omega_only [f1]
    · have hrb := hH.rb h0
      have := apart_fresh (hpre.kMap.of_kept hk0) hpre.kNw (by omega_only []) hrb.fresh hrb.nw
        (by omega_only [h0])
      unfold Apart at this ⊢; rw [hT]; omega_only [this, f1, f2, g0, g1]
  have hPre : EndRun.Pre st1.data := by
    refine ⟨by rw [hPof]; exact hH.ral, ?_, ?_, by rw [hsp1, f_add hpre (by decide)]; omega_only [f1],
      (mapped_sub hpre.kMap hpre.kNw (by rw [hT]; omega_only [f1]) (by rw [hT]; omega_only [f1, f2, g0, g1]))
        |>.of_kept (hk.trans hk1), by unfold NoWrap; rw [hT]; omega_only [f1, f2, hSl],
      by rw [hPof, hnOf]; exact aRT⟩
    · rw [hPof, hnOf]
      by_cases h0 : rgN m = 0
      · intro i hi; rw [h0] at hi; omega_only [hi]
      · exact (hH.rb h0).map.of_kept hk1
    · rw [hPof, hnOf]
      by_cases h0 : rgN m = 0
      · unfold NoWrap; rw [hrp0 h0, h0]; simp
      · exact (hH.rb h0).nw
  -- `end_run`'s bytes: the runs (fresh at `d0`), its stack.
  have hXe : ∀ q, (InRange (EndRun.Pof st1.data) (3136 * EndRun.nOf st1.data) q ∨
      InRange (EndRun.T st1.data) 608 q) → StkW m [] q ∨ d0.get? q = none := by
    intro q h
    rw [hPof, hnOf] at h
    rcases h with h | h
    · have h0 : rgN m ≠ 0 := fun e => by unfold InRange at h; rw [e] at h; omega_only [h]
      obtain ⟨i, hi, rfl⟩ := in_off h
      exact .inr ((hH.rb h0).fresh i hi)
    · rw [inRange_iff (by omega_only [hT, f1, f2, hSl]), hT] at h
      exact .inl ⟨⟨by omega_only [h, f1], by omega_only [h, f2]⟩, .inr (.inl (by omega_only [h, f0, g3]))⟩
  have kG := hpre.kG
  have hbw := AllocModel.base_nw
  unfold Apart at kG
  unfold NoWrap at hbw
  have zreg : ∀ q : BitVec 64, (Z m).toNat ≤ q.toNat ∧ q.toNat < (SA m).toNat → ¬InRange base size q :=
    fun q hq hb => by rw [inRange_iff hbw] at hb; omega_only [hb, hq, kG, g0, g1]
  have hXe' : ∀ q, (InRange (EndRun.Pof st1.data) (3136 * EndRun.nOf st1.data) q ∨
      InRange (EndRun.T st1.data) 608 q) → ¬InRange base size q := by
    intro q h
    rw [hPof, hnOf] at h
    rcases h with h | h
    · have h0 : rgN m ≠ 0 := fun e => by unfold InRange at h; rw [e] at h; omega_only [h]
      exact fun hb => nb_out hpre hk0 (hH.rb h0) (.inr (.inl hb)) h
    · rw [inRange_iff (by omega_only [hT, f1, f2, hSl]), hT] at h
      exact zreg q ⟨by omega_only [h, f1], by omega_only [h, f2]⟩
  refine CallFrame.stepWX hcf1 hpc1 her hPre (fun q h => (hXe q h).elim (wtStk hpre) (wtNone hk0)) (X := fun q =>
      InRange (EndRun.Pof st1.data)
    (3136 * EndRun.nOf st1.data) q ∨ InRange (EndRun.T st1.data) 608 q) (fun d' hq => ⟨hq.2.1, hq.2.2⟩)
    (sv_safe hpre hk0 fun q h => (hXe q h).elim (fun h => .inl h.1.2) (fun h => .inr (.inr h)))
    fun st2 hpc2 hsp2 hq2 hcf2 hcs2 => ?_
  have hk2 : Kept st1.data.dmem st2.data.dmem := hq2.2.2.2.1
  have hf2 : SameOutside st.data.dmem st2.data.dmem _ := hf1.trans hq2.2.1
  have hsp2' : rspOf st2.data = G m := by rw [rsp_back hsp1 hsp2]; exact f32 m
  have hB2 : Body m t d0 A st2 := by
    refine body_gen hpre hB hf2 (lim := [(448, 456), (480, 488)]) (fun q h => ?_) (by decide) (by decide)
      (hk1.trans hk2) (fun q _ => by
        rw [MallocKit.live_eq hq2.2.1 (fun i hi h => hXe' _ h (in_at hbw hi)) q,
          MallocKit.live_eq hf1 (fun i hi h => zreg _ (hX1 _ h).1 (in_at hbw hi)) q])
      (hq2.2.2.2.2.trans hm1.df) hsp2' ?_ ?_
    · rcases h with h | h
      · exact .inl (hX1 q h)
      · rcases hXe q h with h | h
        · exact .inl ⟨h.1, by have := h.2; simp only [List.not_mem_nil, false_and, exists_false,
            false_or] at this; exact .inr this⟩
        · exact .inr (.inr h)
    · rw [hcs2 .rbp rfl, reg_all hm1 a0kp (q := .rbp) (by simp)]; exact hB.rbp
    · rw [hcs2 .r15 rfl, reg_all hm1 a0kp (q := .r15) (by simp)]; exact hB.r15
  -- The model's state after `end_run`.
  have ps1 : PsMem m t st1.data.dmem A (psAt m t (bL m t)) :=
    ps_gen hpre hk0 hf1 (fun q h => .inl (hX1 q h).1) hH hA.ps
  have hqw : ∀ i < 2 * nq m t, word st2.data.dmem (A.qp + BitVec.ofNat 64 (8 * i)) =
      word st1.data.dmem (A.qp + BitVec.ofNat 64 (8 * i)) := fun i hi => by
    have hc := hH.qcap
    have h0 : A.qc ≠ 0 := fun e => by rw [e] at hc; simp at hc; omega_only [hi, hc]
    have hqb := hH.qb h0
    have hqn := hqb.nw
    unfold NoWrap at hqn
    refine hq2.2.1.word fun j hj hx => ?_
    have hin : InRange A.qp (16 * A.qc.toNat) (A.qp + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j) := by
      rw [add_off]; exact in_at hqb.nw (by omega_only [hi, hj, hc])
    rw [hPof, hnOf] at hx
    rcases hx with h | h
    · have hr0 : rgN m ≠ 0 := fun e => by unfold InRange at h; rw [e] at h; omega_only [h]
      have ap := hH.qr h0 hr0
      have hrn := (hH.rb hr0).nw
      unfold Apart at ap
      unfold NoWrap at hrn
      rw [inRange_iff hqn] at hin
      rw [inRange_iff hrn] at h
      omega_only [ap, hin, h]
    · rw [inRange_iff (by omega_only [hT, f1, f2, hSl]), hT] at h
      exact nb_out hpre hk0 hqb (.inl (stk_z hpre (X := fun q => (Z m).toNat ≤ q.toNat ∧ q.toNat < (SA m).toNat)
        (fun _ h => h) ⟨by omega_only [h, f1], by omega_only [h, f2]⟩)) hin
  have ps2 : PsMem m t st2.data.dmem A (fS m t) :=
    ps_end hPof rfl ps1 (fun r hr => hq2.1 r (by rw [hnOf]; exact hr)) hqw
  -- The frame words 448 and 480.
  have hw1 : ∀ o, o + 8 ≤ 5920 → word st1.data.dmem (F m + BitVec.ofNat 64 o) =
      (loadSym w600.S0.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 5920) (by rw [a0rg]; rfl) rfl ho
  have hT1 : WordsAt st1.data.dmem (G m) [(448, A.qc), (480, ew m (tmP m) 64)] := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · show word _ (G m + BitVec.ofNat 64 448) = _
      rw [← f_g m 448, hw1 _ (by decide), show 448 + 32 = 480 from rfl, a0w480]
      show E.load 0 1144 8 = _
      rw [load_eq (r := 0) rfl hmF (by decide), show F m + BitVec.ofNat 64 1144 = G m + BitVec.ofNat 64 1112 from
        f_g m 1112]
      exact hB.ws (1112, A.qc) (by simp [tbl])
    · show word _ (G m + BitVec.ofNat 64 480) = _
      rw [← f_g m 480, hw1 _ (by decide), show 480 + 32 = 512 from rfl, a0w512]
      show E.load 0 1168 8 = _
      rw [load_eq (r := 0) rfl hmF (by decide), show F m + BitVec.ofNat 64 1168 = G m + BitVec.ofNat 64 1136 from
        f_g m 1136]
      exact hB.ws (1136, ew m (tmP m) 64) (by simp [tbl])
  have hT2 := ws_keep hpre hT1 hq2.2.1 [] (fun q h => by
      rcases hXe q h with h | h
      · have := h.2; simp only [List.not_mem_nil, false_and, exists_false, false_or] at this; exact .inr this
      · exact .inr (out_frame hpre hk0 (.inl h))) [448, 480] rfl (by decide)
  -- To `from_elem`.
  have hk02 : Kept m.dmem st2.data.dmem := hk.trans (hk1.trans hk2)
  obtain ⟨hmF2, hnF2⟩ := mapF hpre hk02
  obtain ⟨hm4, hn4⟩ := ro_map hP (o := .terms) trivial hk02
  have z4 := (hP.ro .terms trivial).2.2.1
  dsimp only [oAt] at z4
  unfold Apart at z4
  let E2 := Env.ofMachine st2.data [(F m, 5920), (tmP m, 72)] (fun _ => 0) (Host.addrOf (k + 612)).toBitVec
  have hwf2 : E2.WF := by env_with [⟨hmF2, hnF2⟩, ⟨hm4, hn4⟩] [z4, f1, f2, g0, g1]
  have hsp2r : st2.data.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by rw [rsp_fold, hsp2', f32]
  have hbx2 : st2.data.regs.get64 .rbx = tmP m :=
    (hcs2 .rbx rfl).trans ((reg_all hm1 a0kp (q := .rbx) (by simp)).trans hA.rbx)
  have hm2 : Match E2 SR st2.data := by match_with using [SR] [hsp2r, hbx2] [hal]
  walk_openWX hp w607 hwf2 (allWithin_box w607 w607_w (r := 0) (lo := 0) (hi := 5920) rfl (by decide) (covF hpre)) hpc2
      hm2 [] [] as st3 hm3 hc3 hpc3
  ok_split w607_ok with b0sp b0di b0si b0kp b0ww b0rg
  have hf3 := frR hm3 hwf2 b0ww (r := 0) rfl (by decide)
  have hk3 : Kept st2.data.dmem st3.data.dmem := hm3.kept hwf2
  have hX3 : ∀ q : BitVec 64, (∃ p ∈ [(0, 24, 32)], (F m).toNat + p.2.1 ≤ q.toNat ∧
      q.toNat < (F m).toNat + p.2.2) → (F m).toNat + 24 ≤ q.toNat ∧ q.toNat < (F m).toNat + 32 :=
    fun q h => inLim (by decide) h
  have hcf3 := hcf2.keep hf3 (sv_safe hpre hk02 fun q h => .inl (by have := hX3 q h; omega_only [this, f2]))
    hm3.df hk3
  have ro16 : ∀ j, j + 8 ≤ 72 → E2.load 1 j 8 = ew m (tmP m) j := fun j hj => by
    rw [load_eq (r := 1) rfl hm4 hj]
    exact ro_word hpre hP (o := .terms) trivial hk0 hB.hi hB.h0 hB2.fr (j := j) hj
  have hsi3 : st3.data.regs.get64 .rsi = nTW m := by
    rw [reg_of hm3 b0si]
    show BinOp.apply .add .W64 (E2.load 1 16 8) (BinOp.apply .shl .W64 (E2.load 1 64 8) (BitVec.ofNat 64 7)) = _
    rw [ro16 16 (by decide), ro16 64 (by decide)]
    unfold nTW
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 7) = 7 from rfl,
      BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_mul, BitVec.toNat_ofNat]
    rfl
  have hnT : nT m = clN m + 128 * rgN m := by
    have h16 := hP.nt16
    unfold nT nTW
    rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    show ((ew m (tmP m) 16).toNat + (ew m (tmP m) 64).toNat * (128 % 2 ^ 64) % 2 ^ 64) % 2 ^ 64 = _
    unfold clN rgN at *
    omega_only [h16]
  have hnOf3 : FromElemF128.nOf st3.data = nT m := by
    unfold FromElemF128.nOf reg; rw [hsi3]; rfl
  have hsp3 : rspOf st3.data = F m + BitVec.ofNat 64 24 := (reg_of hm3 b0sp).trans (eval_ptr rfl 24)
  have hdi3 : st3.data.regs.get64 .rdi = G m + BitVec.ofNat 64 192 :=
    (reg_of hm3 b0di).trans ((eval_ptr rfl 224).trans (f_g m 192))
  have hdf3 : st3.data.df = false := hm3.df.trans (hcf2.df.trans hpre.df)
  have hk03 := hk02.trans hk3
  have hPre3 := fe_pre hpre hk03 hsp3 (o := 192) (by decide) hdi3
    (by rw [hnOf3, hnT]; have := hP.nt16; omega_only [this]) hdf3
  have hout : FromElemF128.outOf st3.data = G m + BitVec.ofNat 64 192 := hdi3
  have hW : (FromElemF128.W st3.data).toNat + (stack + 296) = (F m).toNat + 24 := by
    unfold FromElemF128.W
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, hsp3, f_add hpre (by decide)]
    omega_only [f1]
  have hG192 : (G m + BitVec.ofNat 64 192).toNat = (G m).toNat + 192 := toNat_add_ofNat _ _ (by
    omega_only [g4, g0, g1, g5])
  have hXc : ∀ q, (InRange (FromElemF128.outOf st3.data) 24 q ∨ InRange base size q ∨
      InRange (FromElemF128.W st3.data) (stack + 296) q ∨ st3.data.dmem.get? q = none) →
      StkW m [(192, 216)] q ∨ InRange base size q ∨ st3.data.dmem.get? q = none := by
    intro q h
    rcases h with h | h | h | h
    · rw [hout, inRange_iff (by omega_only [hG192, g4, g0, g1, g5]), hG192] at h
      exact .inl ⟨⟨by omega_only [h, g3], by omega_only [h, g4]⟩,
        .inl ⟨(192, 216), by simp, by omega_only [h], by omega_only [h]⟩⟩
    · exact .inr (.inl h)
    · rw [inRange_iff (by omega_only [hW, f2, g0, g1, g5])] at h
      exact .inl ⟨⟨by omega_only [h, hW, f1], by omega_only [h, hW, f2]⟩, .inr (.inl (by
        omega_only [h, hW, f0, g3]))⟩
    · exact .inr (.inr h)
  refine CallFrame.stepWX hcf3 hpc3 hfe hPre3 (fun q h => wtSBN hpre hk03 (hXc q (h.elim .inl fun h => .inr (.inr h))))
      (X := fun q => InRange (FromElemF128.outOf st3.data) 24 q ∨
    InRange base size q ∨ InRange (FromElemF128.W st3.data) (stack + 296) q ∨ st3.data.dmem.get? q = none)
    (fun d' hq => ⟨hq.1.2.2.2.2.2.2.1, hq.1.2.2.2.2.2.2.2⟩)
    (sv_safe hpre hk03 fun q h => by
      rcases hXc q h with h | h | h
      · exact .inl h.1.2
      · exact .inr (.inl h)
      · exact .inr (.inr h))
    fun st4 hpc4 hsp4 hq4 hcf4 hcs4 => .done _
      ⟨word st4.data.dmem (G m + BitVec.ofNat 64 192), word st4.data.dmem (G m + BitVec.ofNat 64 200), ?_⟩
  obtain ⟨⟨q1, q2, q3, q4, q5, -, q7, q8⟩, qlv⟩ := hq4
  have hcap : FromElemF128.capO st3.data st4.data = (word st4.data.dmem (G m + BitVec.ofNat 64 192)).toNat := by
    unfold FromElemF128.capO; rw [hout]; rfl
  have hptr : FromElemF128.ptrO st3.data st4.data = word st4.data.dmem (G m + BitVec.ofNat 64 200) := by
    unfold FromElemF128.ptrO; rw [hout]
    show word st4.data.dmem (G m + BitVec.ofNat 64 192 + BitVec.ofNat 64 8) = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hk4 : Kept st3.data.dmem st4.data.dmem := q8.2.1
  have none3 : ∀ q, st3.data.dmem.get? q = none → d0.get? q = none := fun q h => by
    cases e : d0.get? q with
    | none => rfl
    | some v => have := (hB2.kp.trans hk3) q (by rw [e]; rfl); rw [h] at this; exact absurd this (by decide)
  have none32 : ∀ q, st3.data.dmem.get? q = none → st2.data.dmem.get? q = none := fun q h => by
    cases e : st2.data.dmem.get? q with
    | none => rfl
    | some v => have := hk3 q (by rw [e]; rfl); rw [h] at this; exact absurd this (by decide)
  have hX34 : ∀ q, ((∃ p ∈ [(0, 24, 32)], (F m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (F m).toNat + p.2.2) ∨
      (InRange (FromElemF128.outOf st3.data) 24 q ∨ InRange base size q ∨
        InRange (FromElemF128.W st3.data) (stack + 296) q ∨ st3.data.dmem.get? q = none)) →
      StkW m [(192, 216)] q ∨ InRange base size q ∨ st2.data.dmem.get? q = none := by
    intro q h
    rcases h with h | h
    · have := hX3 q h
      exact .inl ⟨⟨by omega_only [this, f1], by omega_only [this, f2]⟩, .inr (.inl (by omega_only [this, f0, g3]))⟩
    · rcases hXc q h with h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (none32 q h))
  have hcap0 : ∀ q, (st3.data.dmem.get? q).isSome → (FromElemF128.nOf st3.data ≠ 0 →
      q ≠ FromElemF128.ptrO st3.data st4.data) := fun q hq hn e => by
    have hc0 : FromElemF128.capO st3.data st4.data ≠ 0 := by omega_only [q2, hn]
    have := (q4 hc0).2.1.2.1 0 (by omega_only [hc0])
    rw [BitVec.add_zero, ← e] at this
    rw [this] at hq
    exact absurd hq (by decide)
  have hlv4 : ∀ q, (st2.data.dmem.get? q).isSome → live st4.data.dmem q = live st2.data.dmem q := fun q hq => by
    have h3 := hk3 q hq
    rw [qlv q (hcap0 q h3) h3, MallocKit.live_eq hf3 (fun i hi h => by
      have := hX3 _ h
      exact zreg _ ⟨by omega_only [this, f1], by omega_only [this, f2]⟩ (in_at hbw hi)) q]
  have hf4 : SameOutside st2.data.dmem st4.data.dmem _ := hf3.trans q7
  have hdf4 : st4.data.df = st2.data.df := q8.2.2.trans hm3.df
  have hsp4' : rspOf st4.data = G m := by rw [rsp_back hsp3 hsp4]; exact f32 m
  have hbp4 : st4.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40 := by
    rw [hcs4 .rbp rfl, reg_all hm3 b0kp (q := .rbp) (by simp)]; exact hB2.rbp
  have h154 : st4.data.regs.get64 .r15 = G m + BitVec.ofNat 64 544 := by
    rw [hcs4 .r15 rfl, reg_all hm3 b0kp (q := .r15) (by simp)]; exact hB2.r15
  have hB4 : Body m t d0 A st4 := body_gen hpre hB2 hf4 (lim := [(192, 216)]) (fun q h => by
      rcases hX34 q h with h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (by
          cases e : d0.get? q with
          | none => rfl
          | some v => have := hB2.kp q (by rw [e]; rfl); rw [h] at this; exact absurd this (by decide))))
    (by decide) (by decide) (hk3.trans hk4) hlv4 hdf4 hsp4' hbp4 h154
  have hO4 : ∀ q, _ → Out m st2.data.dmem q := fun q h => by
    rcases hX34 q h with h | h | h
    · exact .inl h.1
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  have hrc0 : ∀ rc : BitVec 64, rc ≠ 0 → rc.toNat ≠ 0 := fun rc h e => h (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
  refine ⟨hpc4, ⟨hB4, ?_, ps_gen hpre hk0 hf4 hO4 hB2.heap ps2, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · -- `finish`'s frame words.
    have h448 := ws_keep hpre hT2 hf4 [(192, 216)] (fun q h => by
      rcases hX34 q h with h | h | h
      · exact h.2
      · exact .inr (out_frame hpre hk0 (.inr h))
      · exact .inr (out_frame hpre (hk0.trans hB2.kp) (.inl h))) [448, 480] rfl (by decide)
    intro p hp
    simp only [ftb, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · show word _ (G m + BitVec.ofNat 64 208) = _
      rw [show G m + BitVec.ofNat 64 208 = FromElemF128.outOf st3.data + BitVec.ofNat 64 16 by
        rw [hout, BitVec.add_assoc, ← BitVec.ofNat_add], q1]
      exact hsi3
    · exact h448 (448, A.qc) (by simp)
    · exact h448 (480, ew m (tmP m) 64) (by simp)
  · rw [← hcap, ← hnOf3]; exact q2
  · rw [← hcap]; exact q3
  · intro h0
    have hc0 : FromElemF128.capO st3.data st4.data ≠ 0 := by rw [hcap]; exact hrc0 _ h0
    obtain ⟨hne, hF, hlv⟩ := q4 hc0
    rw [hptr] at hne
    rw [hptr, hcap] at hF hlv
    rw [Nat.mul_comm] at hF hlv
    exact ⟨hne, hF.1, hF.2.2.1, hF.2.2.2, fun i hi => none3 _ (hF.2.1 i hi), hlv⟩
  · intro h0 hq0
    have hc0 : FromElemF128.capO st3.data st4.data ≠ 0 := by rw [hcap]; exact hrc0 _ h0
    obtain ⟨-, hF, -⟩ := q4 hc0
    rw [hptr, hcap, Nat.mul_comm] at hF
    have hqb := hB2.heap.qb hq0
    have := apart_fresh (hqb.map.of_kept hk3) hqb.nw (by have := hrc0 _ hq0; omega_only [this]) hF.2.1 hF.1
      (by have := hrc0 _ h0; omega_only [this])
    unfold Apart at this ⊢
    omega_only [this]
  · intro h0 hr0
    have hc0 : FromElemF128.capO st3.data st4.data ≠ 0 := by rw [hcap]; exact hrc0 _ h0
    obtain ⟨-, hF, -⟩ := q4 hc0
    rw [hptr, hcap, Nat.mul_comm] at hF
    have hrb := hB2.heap.rb hr0
    have := apart_fresh (hrb.map.of_kept hk3) hrb.nw (by omega_only [hr0]) hF.2.1 hF.1
      (by have := hrc0 _ h0; omega_only [this])
    unfold Apart at this ⊢
    omega_only [this]
  · rw [hcs4 .rbx rfl, reg_all hm3 b0kp (q := .rbx) (by simp)]; exact hbx2
  · intro a ha
    obtain ⟨z0, z1⟩ := q5 (a / 2) (by rw [hnOf3]; omega_only [ha])
    rw [hptr] at z0 z1
    rcases Nat.mod_two_eq_zero_or_one a with h | h
    · rw [show 8 * a = 16 * (a / 2) by omega_only [h]]; exact z0
    · rw [show 8 * a = 16 * (a / 2) + 8 by omega_only [h]]; exact z1

/-- **`S600`**. -/
theorem s600W {k : Nat} (hp : Placed code k) (her : SpecWX Alloc.Reg (Labels.label erL) EndRun.Pre
    EndRun.Wt EndRun.Post)
    (hfe : SpecWX Alloc.Reg (Labels.label X86.Pilot.NC35BodyWalks.feL) FromElemF128.Pre FromElemF128.Wt
        FeLv) : S600W k :=
  fun _ hpre hP _ _ _ st h => step600W hp her hfe hpre hP st h

end

end X86.Pilot.NC35FinS600

end
