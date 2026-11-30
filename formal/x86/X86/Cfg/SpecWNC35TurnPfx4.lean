module

public import X86.Cfg.SpecWNC35Kit2
public import X86.Cfg.SpecWNC35Walks
public import X86.Cfg.SpecWNC35Div
public import X86.Pilot.NC35TurnPfx4
public import X86.Cfg.SpecWNC35BodyPre2
public import X86.Cfg.SpecWNC35BodyPre4
public import X86.Cfg.SpecWNC35BodyPre5
public import X86.Cfg.SpecWNC35BodyPre6
public import X86.Cfg.SpecWNC35BodyPre8
public import X86.Cfg.SpecWNC35BodyPre9
public import X86.Cfg.SpecWNC35BodyTask
public import X86.Cfg.SpecWNC35TurnPfx1
public import X86.Cfg.SpecWNC35TurnPfx2
public import X86.Cfg.SpecWEndRun
import all X86.Pilot.NC35TurnWalks

/-!
# `Terms::project`'s pool task, every step's writes confined: `NC35TurnPfx4`

`step251`, `pfxOk` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC35TurnPfx4

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyWalks X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre2
open X86.Pilot.NC35BodyPre1 X86.Pilot.NC35BodyPre3 X86.Pilot.NC35BodyPre6 X86.Pilot.NC35BodyPre7
open X86.Pilot.NC35TurnDefs X86.Pilot.NC35TurnKit X86.Pilot.NC35TurnKit2 X86.Pilot.NC35TurnWalks
open X86.Pilot.NC35TurnPfx1 X86.Pilot.NC35TurnPfx2 X86.Pilot.NC35TurnPfx3
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- **`end_run` and `last = Some(words)`.** -/
theorem step251W {k : Nat} (hp : Placed code k) (hend : SpecWX Alloc.Reg (Labels.label endL) EndRun.Pre
    EndRun.Wt EndRun.Post)
    (hmc : SpecWX Alloc.Reg (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt Memcpy.Post) {m : MachineData} (hpre :
        Pre m) {t h : Nat}
    {d0 : DataMem} {A : Alc} (st : MachineState) (hN : N251 k m t h d0 A st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (F262 k m t h d0 A) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hT := hN.tk
  have hB := hT.bd
  have hk := hB.cf.kept
  have hSl := (SA m).isLt
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  let E := Env.ofMachine st.data [(F m, 5920)] (fun _ => 0) (Host.addrOf (k + 255)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by rw [rsp_fold, hB.rsp, f32]
  have hal : (F m).toNat % 2 ^ 5 = 0 := by omega_only [f0, g2, g3]
  have hm : Match E SF st.data := by match_with using [SF] [hrsp] [hal]
  have hld : ∀ o, o + 8 ≤ 5888 → E.load 0 (o + 32) 8 = fwd m st.data.dmem o := fun o ho => by
    unfold fwd; rw [load_eq (r := 0) rfl hmF (by omega_only [ho]), f_g]
  have l56 : E.load 0 56 8 = A.rp := (hld 24 (by decide)).trans (hB.ws _ (.head _))
  have l64 : E.load 0 64 8 = ew m (tmP m) 64 := (hld 32 (by decide)).trans (hB.ws _ (.tail _ (.head _)))
  ok_split w251_ok with adi asi asp acs aww arg
  walk_openWX hp w251 hwf (allWithin_box w251 w251_w (r := 0) (lo := 0) (hi := 5920) rfl (by decide) (covF hpre)) hN.pc
      hm [] [] as st1 hm1 hc1 hpc1
  have hk1 := hm1.kept hwf
  have hf1 := frR hm1 hwf aww (r := 0) rfl (by decide)
  have hin1 : ∀ q : BitVec 64, (∃ p ∈ [(0, 24, 32)], (F m).toNat + p.2.1 ≤ q.toNat ∧
      q.toNat < (F m).toNat + p.2.2) → (F m).toNat + 24 ≤ q.toNat ∧ q.toNat < (F m).toNat + 32 :=
    fun q h => inLim (by decide) h
  have hcf1 := hB.cf.keep hf1 (sv_safe hpre hk fun q h => .inl (by have := hin1 q h; omega_only [this, f2]))
    hm1.df hk1
  have hsp1 : rspOf st1.data = F m + BitVec.ofNat 64 24 := (reg_of hm1 asp).trans (eval_ptr rfl 24)
  have hP1 : EndRun.Pof st1.data = A.rp := (reg_of hm1 adi).trans l56
  have hN1 : EndRun.nOf st1.data = rgN m := by
    show (st1.data.regs.get64 .rsi).toNat = _
    rw [reg_of hm1 asi]
    exact congrArg BitVec.toNat l64
  have hT1 : (EndRun.T st1.data).toNat = (F m).toNat + 24 - 608 := by
    unfold EndRun.T
    rw [BitVec.toNat_sub, hsp1, f_add hpre (by decide), BitVec.toNat_ofNat]
    omega_only [f1, f2, hSl]
  -- The runs apart from the stack, the registry; fresh at `d0`.
  have hRZ : rgN m ≠ 0 → Apart (Z m) (stack + 8200) A.rp (3136 * rgN m) := fun h0 =>
    apart_fresh (hpre.kMap.of_kept hB.k0) hpre.kNw (by omega_only []) (hB.heap.rb h0).fresh (hB.heap.rb h0).nw
      (by omega_only [h0])
  have hPre : EndRun.Pre st1.data := by
    refine ⟨by rw [hP1]; exact hB.heap.ral, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hP1, hN1]
      by_cases h0 : rgN m = 0
      · rw [h0, Nat.mul_zero]; exact fun i hi => absurd hi (Nat.not_lt_zero _)
      · exact (hB.heap.rb h0).map.of_kept hk1
    · rw [hP1, hN1]
      by_cases h0 : rgN m = 0
      · rw [h0, Nat.mul_zero]; unfold NoWrap; have := A.rp.isLt; omega_only [this]
      · exact (hB.heap.rb h0).nw
    · rw [hsp1, f_add hpre (by decide)]; omega_only [f1]
    · exact (mapped_sub hpre.kMap hpre.kNw (by rw [hT1]; omega_only [f1]) (by rw [hT1]; omega_only [f1, f2, g0,
        g1])).of_kept (hk.trans hk1)
    · unfold NoWrap; rw [hT1]; omega_only [f1, f2, hSl]
    · rw [hP1, hN1]
      by_cases h0 : rgN m = 0
      · rw [h0, Nat.mul_zero, hB.heap.rp0 h0]
        unfold Apart
        rw [hT1]
        exact .inl (by show 32 + 0 ≤ _; omega_only [f1])
      · have a := hRZ h0
        unfold Apart at a ⊢
        rw [hT1]
        omega_only [a, f1, f2, g0, g1]
  let X2 : BitVec 64 → Prop := fun q =>
    InRange (EndRun.Pof st1.data) (3136 * EndRun.nOf st1.data) q ∨ InRange (EndRun.T st1.data) 608 q
  have hX2 : ∀ q, X2 q → ((Z m).toNat ≤ q.toNat ∧ q.toNat < (F m).toNat + 24) ∨
      (d0.get? q = none ∧ ¬InRange base size q) := by
    intro q hq
    rcases hq with hq | hq
    · rw [hP1, hN1] at hq
      obtain ⟨i, hi, rfl⟩ := in_off hq
      have h0 : rgN m ≠ 0 := fun h0 => by rw [h0] at hi; omega_only [hi]
      have hrb := hB.heap.rb h0
      refine .inr ⟨hrb.fresh i hi, fun hb => ?_⟩
      have rg := hrb.rg
      have nw := hrb.nw
      have hbw := AllocModel.base_nw
      unfold Apart at rg
      unfold NoWrap at nw hbw
      rw [inRange_iff hbw, toNat_add_ofNat _ _ (by omega_only [nw, hi])] at hb
      omega_only [hb, rg, hi]
    · rw [inRange_iff (by omega_only [hT1, f1, f2, hSl]), hT1] at hq
      exact .inl ⟨by omega_only [hq, f1], by omega_only [hq, f1]⟩
  refine CallFrame.stepWX hcf1 hpc1 hend hPre (fun q h => (hX2 q h).elim (fun h => wtZSA hpre ⟨h.1, by omega_only [h,
      f2]⟩) fun h => wtNone hB.k0 h.1) (X := X2) (fun d' hq => ⟨hq.2.1, hq.2.2⟩)
    (sv_safe' hpre fun q h => by
      rcases hX2 q h with a | ⟨a, _⟩
      · exact .inl (by omega_only [a, f2])
      · exact .inr fun hz => by
          have := mapped_some (hpre.kMap.of_kept hB.k0) hz
          rw [a] at this
          exact absurd this (by decide)) fun st2 hpc2 hsp2 hq2 hcf2 hcs2 => ?_
  -- After `end_run`: the runs ended, `q` kept.
  have hk2 : Kept st1.data.dmem st2.data.dmem := hq2.2.2.2.1
  have hf2 := hq2.2.1
  have hk02 := (hk.trans hk1).trans hk2
  have hXs1 : ∀ q : BitVec 64, (∃ p ∈ [(0, 24, 32)], (F m).toNat + p.2.1 ≤ q.toNat ∧
      q.toNat < (F m).toNat + p.2.2) → (Z m).toNat ≤ q.toNat ∧ q.toNat < (SA m).toNat := fun q h => by
    have := hin1 q h; omega_only [this, f1, f2]
  have hH1 := heap_stk hpre hf1 hXs1 hB.heap hk1
  have hps1 := ps_stk hpre hB.k0 hB.heap hf1 hXs1 hN.ps
  have gX2 : GX m d0 [] X2 := fun q h => by
    rcases hX2 q h with a | a
    · exact .inl ⟨⟨a.1, by omega_only [a, f2]⟩, .inr (.inl (by omega_only [a, f0, g3]))⟩
    · exact .inr a
  have hH2 := heap_gen hpre hH1 hf2 gX2 hk2
  have hps2 : PsMem m t st2.data.dmem A ((st0 m t h).endRuns m) := by
    refine ps_endRun hps1 rfl hP1 (fun r hr => hq2.1 r (by rw [hN1]; exact hr)) fun i hi => ?_
    have hcap := hH1.qcap
    have h0 : A.qc ≠ 0 := fun h => by
      have : A.qc.toNat = 0 := by rw [h]; rfl
      omega_only [hcap, this, hi]
    refine nb_word (hH1.qb h0) hf2 (fun q hq hin => ?_) (by omega_only [hcap, hi])
    rcases hq with hq | hq
    · rw [hP1, hN1] at hq
      have hr0 : rgN m ≠ 0 := fun hr => by
        obtain ⟨j, hj, _⟩ := in_off hq; rw [hr] at hj; omega_only [hj]
      have ap := hB.heap.qr h0 hr0
      have qn := (hH1.qb h0).nw
      have rn := (hB.heap.rb hr0).nw
      unfold Apart at ap
      unfold NoWrap at qn rn
      rw [inRange_iff qn] at hin
      rw [inRange_iff rn] at hq
      omega_only [hin, hq, ap]
    · exact nb_out hpre hB.k0 (hH1.qb h0) (.inl (by
        rw [inRange_iff (by omega_only [hT1, f1, f2, hSl]), hT1] at hq
        rw [inRange_iff (by omega_only [g5])]
        omega_only [hq, f1, f2, g0, g1])) hin
  -- `memcpy(last, words, 512)`.
  obtain ⟨hmF2, hnF2⟩ := mapF hpre hk02
  let E2 := Env.ofMachine st2.data [(F m, 5920)] (fun _ => 0) (Host.addrOf (k + 259)).toBitVec
  have hwf2 : E2.WF := Env.wf_of ⟨⟨hmF2, hnF2⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hsp2' : st2.data.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by rw [rsp_fold, rsp_back hsp1 hsp2]
  have hm2 : Match E2 SF st2.data := by match_with using [SF] [hsp2'] [hal]
  ok_split w255_ok with cdi csi cdx csp ccs cww crg
  walk_openWX hp w255 hwf2 (allWithin_box w255 w255_w (r := 0) (lo := 0) (hi := 5920) rfl (by decide) (covF hpre)) hpc2
      hm2 [] [] as st3 hm3 hc3 hpc3
  have hk3 := hm3.kept hwf2
  have hf3 := frR hm3 hwf2 cww (r := 0) rfl (by decide)
  have hk03 := hk02.trans hk3
  have hcf3 := hcf2.keep hf3 (sv_safe hpre hk02 fun q h => .inl (by have := hin1 q h; omega_only [this, f2]))
    hm3.df hk3
  have hsp3 : rspOf st3.data = F m + BitVec.ofNat 64 24 := (reg_of hm3 csp).trans (eval_ptr rfl 24)
  have hdst : Memcpy.dst st3.data = F m + BitVec.ofNat 64 632 := (reg_of hm3 cdi).trans (eval_ptr rfl 632)
  have hsrc : Memcpy.src st3.data = F m + BitVec.ofNat 64 1216 := (reg_of hm3 csi).trans (eval_ptr rfl 1216)
  have hlen : Memcpy.len st3.data = 512 := by
    show (st3.data.regs.get64 .rdx).toNat = _
    rw [reg_of hm3 cdx]; rfl
  have hzt : (Memcpy.zone st3.data).toNat = (F m).toNat - 16 := by
    unfold Memcpy.zone
    rw [BitVec.toNat_sub, hsp3, f_add hpre (by decide), BitVec.toNat_ofNat]
    omega_only [f1, f2, hSl]
  have hDt : (F m + BitVec.ofNat 64 632).toNat = (F m).toNat + 632 := f_add hpre (by decide)
  have hSt : (F m + BitVec.ofNat 64 1216).toNat = (F m).toNat + 1216 := f_add hpre (by decide)
  obtain ⟨hmF3, hnF3⟩ := mapF hpre hk03
  have hP3 : Memcpy.Pre st3.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hdst, hlen]; exact mapped_sub hmF3 hnF3 (by rw [hDt]; omega_only []) (by rw [hDt]; omega_only [])
    · rw [hdst, hlen]; unfold NoWrap; rw [hDt]; omega_only [f2, hSl]
    · rw [hsrc, hlen]; exact mapped_sub hmF3 hnF3 (by rw [hSt]; omega_only []) (by rw [hSt]; omega_only [])
    · rw [hsrc, hlen]; unfold NoWrap; rw [hSt]; omega_only [f2, hSl]
    · rw [hdst, hsrc, hlen]; unfold Apart; rw [hDt, hSt]; omega_only []
    · exact (mapped_sub hpre.kMap hpre.kNw (by rw [hzt]; omega_only [f1]) (by rw [hzt]; omega_only [f1, f2, g0,
        g1])).of_kept hk03
    · unfold NoWrap; rw [hzt]; omega_only [f1, f2, hSl]
    · rw [hdst, hlen]; unfold Apart; rw [hDt, hzt]; omega_only [f1]
    · rw [hsrc, hlen]; unfold Apart; rw [hSt, hzt]; omega_only [f1]
    · rw [hsp3, f_add hpre (by decide)]; omega_only [f0, g2, g3]
    · exact hm3.df.trans (hm2.df.trans (hcf2.df.trans hpre.df))
  let Xm : BitVec 64 → Prop := fun q =>
    InRange (Memcpy.dst st3.data) (Memcpy.len st3.data) q ∨ InRange (Memcpy.zone st3.data) 40 q
  have hXm : ∀ q, Xm q → ((G m).toNat + 600 ≤ q.toNat ∧ q.toNat < (G m).toNat + 1112) ∨
      ((F m).toNat - 16 ≤ q.toNat ∧ q.toNat < (F m).toNat + 24) := by
    intro q h
    rcases h with h | h
    · rw [hdst, hlen, inRange_iff (by omega_only [hDt, f2, hSl]), hDt] at h
      exact .inl ⟨by omega_only [h, f0, g3], by omega_only [h, f0, g3]⟩
    · rw [inRange_iff (by omega_only [hzt, f1, f2, hSl]), hzt] at h
      exact .inr ⟨h.1, by omega_only [h.2, f1]⟩
  refine CallFrame.stepWX hcf3 hpc3 hmc hP3 (fun q h => (hXm q h).elim (fun h => covG hpre q (by omega_only [h])
      (by omega_only [h])) fun h =>
      wtZSA hpre ⟨by omega_only [h, f1], by omega_only [h, f2]⟩) (X := Xm) (fun d' hq => ⟨hq.2.2.1, hq.2.2.2⟩)
    (sv_safe hpre hk03 fun q h => .inl (by rcases hXm q h with h | h <;> omega_only [h, f0, f2, g3, g4]))
    fun st4 hpc4 hsp4 hq4 hcf4 hcs4 => ?_
  -- 168 one, the flag zero, to 262.
  have hk4 : Kept st3.data.dmem st4.data.dmem := hq4.2.2.2.2.1
  have hf4 := hq4.2.2.1
  have hk04 := hk03.trans hk4
  obtain ⟨hmF4, hnF4⟩ := mapF hpre hk04
  let E4 := Env.ofMachine st4.data [(F m, 5920)] (fun _ => 0) 0
  have hwf4 : E4.WF := Env.wf_of ⟨⟨hmF4, hnF4⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hsp4' : st4.data.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by rw [rsp_fold, rsp_back hsp3 hsp4]
  have hm4 : Match E4 SF st4.data := by match_with using [SF] [hsp4'] [hal]
  ok_split w259_ok with dsp dkp d200 dfw dww drg
  walk_openWX hp w259 hwf4 (allWithin_box w259 w259_w (r := 0) (lo := 0) (hi := 5920) rfl (by decide) (covF hpre)) hpc4
      hm4 [] [] as st5 hm5 hc5 hpc5
  have hk5 := hm5.kept hwf4
  have hf5 := frR hm5 hwf4 dww (r := 0) rfl (by decide)
  have hin5 : ∀ q : BitVec 64, (∃ p ∈ [(0, 76, 80), (0, 200, 208)], (F m).toNat + p.2.1 ≤ q.toNat ∧
      q.toNat < (F m).toNat + p.2.2) → ((G m).toNat + 44 ≤ q.toNat ∧ q.toNat < (G m).toNat + 48) ∨
      ((G m).toNat + 168 ≤ q.toNat ∧ q.toNat < (G m).toNat + 176) := by
    intro q ⟨p, hp, a, b⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact .inl ⟨by omega_only [a, f0, g3], by omega_only [b, f0, g3]⟩
    · exact .inr ⟨by omega_only [a, f0, g3], by omega_only [b, f0, g3]⟩
  have hcf5 := hcf4.keep hf5 (sv_safe hpre hk04 fun q h => .inl (by
    rcases hin5 q h with h | h <;> omega_only [h, g4])) hm5.df hk5
  have hcsr : ∀ q ∈ [Reg64.rbp, .r12, .r15], st5.data.regs.get64 q = st.data.regs.get64 q := fun q hq => by
    have hc : calleeSaved q = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> rfl
    rw [reg_all hm5 dkp hq]
    show st4.data.regs.get64 q = _
    rw [hcs4 q hc, reg_cs hm3 ccs hc]
    show st2.data.regs.get64 q = _
    rw [hcs2 q hc, reg_cs hm1 acs hc]
    rfl
  -- The whole change from 251.
  have hfa := (((hf1.trans hf2).trans hf3).trans hf4).trans hf5
  have gXa : GX m d0 [(44, 48), (168, 176), (600, 1112)] (fun q => ((((∃ p ∈ [(0, 24, 32)],
      (F m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (F m).toNat + p.2.2) ∨ X2 q) ∨ (∃ p ∈ [(0, 24, 32)],
      (F m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (F m).toNat + p.2.2)) ∨ Xm q) ∨
      (∃ p ∈ [(0, 76, 80), (0, 200, 208)],
      (F m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (F m).toNat + p.2.2)) := by
    intro q h
    rcases h with (((h | h) | h) | h) | h
    · have := hin1 q h
      exact .inl ⟨⟨by omega_only [this, f1], by omega_only [this, f2]⟩,
        .inr (.inl (by omega_only [this, f0, g3]))⟩
    · rcases hX2 q h with a | a
      · exact .inl ⟨⟨a.1, by omega_only [a, f2]⟩, .inr (.inl (by omega_only [a, f0, g3]))⟩
      · exact .inr a
    · have := hin1 q h
      exact .inl ⟨⟨by omega_only [this, f1], by omega_only [this, f2]⟩,
        .inr (.inl (by omega_only [this, f0, g3]))⟩
    · rcases hXm q h with a | a
      · exact .inl ⟨⟨by omega_only [a, f0, f1, g3], by omega_only [a, g4]⟩,
          .inl ⟨(600, 1112), .tail _ (.tail _ (.head _)), a.1, a.2⟩⟩
      · exact .inl ⟨⟨by omega_only [a, f1], by omega_only [a, f2]⟩, .inr (.inl (by omega_only [a, f0, g3]))⟩
    · rcases hin5 q h with a | a
      · exact .inl ⟨⟨by omega_only [a, f0, f1, g3], by omega_only [a, g4]⟩,
          .inl ⟨(44, 48), .head _, a.1, a.2⟩⟩
      · exact .inl ⟨⟨by omega_only [a, f0, f1, g3], by omega_only [a, g4]⟩,
          .inl ⟨(168, 176), .tail _ (.head _), a.1, a.2⟩⟩
  have hka : Kept st.data.dmem st5.data.dmem := (((hk1.trans hk2).trans hk3).trans hk4).trans hk5
  have hsp5 : rspOf st5.data = G m := (reg_of hm5 dsp).trans ((eval_ptr rfl 32).trans (f32 m))
  have hT5 := tk_gen hpre hT hfa gXa (by decide +kernel) (by decide) hka hcf5 hsp5
    ((hcsr .rbp (.head _)).trans hB.rbp) ((hcsr .r15 (.tail _ (.tail _ (.head _)))).trans hB.r15)
    ((hcsr .r12 (.tail _ (.head _))).trans hT.r12)
  have hwa := gx_w hpre hB.k0 gXa
  -- The heap and the model's state.
  have hX3s : ∀ q : BitVec 64, (∃ p ∈ [(0, 24, 32)], (F m).toNat + p.2.1 ≤ q.toNat ∧
      q.toNat < (F m).toNat + p.2.2) → (Z m).toNat ≤ q.toNat ∧ q.toNat < (SA m).toNat := hXs1
  have hXms : ∀ q, Xm q → (Z m).toNat ≤ q.toNat ∧ q.toNat < (SA m).toNat := fun q h => by
    rcases hXm q h with a | a
    · exact ⟨by omega_only [a, f0, f1, g3], by omega_only [a, g4]⟩
    · exact ⟨by omega_only [a, f1], by omega_only [a, f2]⟩
  have hX5s : ∀ q : BitVec 64, (∃ p ∈ [(0, 76, 80), (0, 200, 208)], (F m).toNat + p.2.1 ≤ q.toNat ∧
      q.toNat < (F m).toNat + p.2.2) → (Z m).toNat ≤ q.toNat ∧ q.toNat < (SA m).toNat := fun q h => by
    rcases hin5 q h with a | a <;> exact ⟨by omega_only [a, f0, f1, g3], by omega_only [a, g4]⟩
  have hH3 := heap_stk hpre hf3 hX3s hH2 hk3
  have hH4 := heap_stk hpre hf4 hXms hH3 hk4
  have hps5 := ps_stk hpre hB.k0 hH4 hf5 hX5s (ps_stk hpre hB.k0 hH3 hf4 hXms (ps_stk hpre hB.k0 hH2 hf3 hX3s hps2))
  -- `last` (600) the copied `words` (1184).
  have hb4 : bytesOf st4.data.dmem (F m + BitVec.ofNat 64 632) 512 =
      bytesOf st3.data.dmem (F m + BitVec.ofNat 64 1216) 512 := by
    have := hq4.1
    rwa [hdst, hsrc, hlen] at this
  have hw3 : ∀ x < 64, word st3.data.dmem (F m + BitVec.ofNat 64 1216 + BitVec.ofNat 64 (8 * x)) =
      blk m t h x := fun x hx => by
    have hf13 := (hf1.trans hf2).trans hf3
    have g13 : GX m d0 [] (fun q => ((∃ p ∈ [(0, 24, 32)], (F m).toNat + p.2.1 ≤ q.toNat ∧
        q.toNat < (F m).toNat + p.2.2) ∨ X2 q) ∨ (∃ p ∈ [(0, 24, 32)], (F m).toNat + p.2.1 ≤ q.toNat ∧
        q.toNat < (F m).toNat + p.2.2)) := fun q h => by
      rcases h with (h | h) | h
      · have := hin1 q h
        exact .inl ⟨⟨by omega_only [this, f1], by omega_only [this, f2]⟩,
        .inr (.inl (by omega_only [this, f0, g3]))⟩
      · rcases hX2 q h with a | a
        · exact .inl ⟨⟨a.1, by omega_only [a, f2]⟩, .inr (.inl (by omega_only [a, f0, g3]))⟩
        · exact .inr a
      · have := hin1 q h
        exact .inl ⟨⟨by omega_only [this, f1], by omega_only [this, f2]⟩,
        .inr (.inl (by omega_only [this, f0, g3]))⟩
    rw [← hN.wd x hx, add_off, show 1216 + 8 * x = (1184 + 8 * x) + 32 by omega, f_g]
    exact fwd_win hpre hf13 (gx_w hpre hB.k0 g13) (lo := 1184) (hi := 1696) (fun w hw => absurd hw List.not_mem_nil)
      (by decide) (by omega_only []) (by omega_only [hx])
  refine .done _ ⟨hpc5, ⟨hT5, ?_, ?_, fun x hx => ?_, fun x hx => ?_⟩, ?_⟩
  · have hb := hm5.bytesAt_write (r := 0) (o := 76) (n := 1) rfl (by decide) (fun i hi => by
      obtain rfl : i = 0 := by omega
      exact dfw)
    have := hb 0 (by simp)
    simp only [BitVec.add_zero, List.range_one, List.map_cons, List.map_nil, List.getElem_cons_zero] at this
    rw [← f_g m 44, show 44 + 32 = 76 from rfl, this, hN.nsm]
    simp [Sym.eval, byteOf]
  · show word _ (G m + BitVec.ofNat 64 168) = _
    rw [← f_g m 168, hm5.word hwf4 (r := 0) (sz := 5920) (by rw [drg]; rfl) rfl (by decide), d200]
    rfl
  · rw [fwd_win hpre hfa hwa (lo := 1184) (hi := 1696) (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> exact .inl (by decide)) (by decide) (by omega_only []) (by omega_only [hx])]
    exact hN.wd x hx
  · rw [fwd_keep hpre hf5 (lo := 600) (hi := 1112) (by decide) (fun q h => by
      rcases hin5 q h with a | a <;> exact .inl (by omega_only [a])) (by omega_only []) (by omega_only [hx])]
    unfold fwd
    rw [show G m + BitVec.ofNat 64 (600 + 8 * x) = F m + BitVec.ofNat 64 632 + BitVec.ofNat 64 (8 * x) by
      rw [add_off, show 632 + 8 * x = (600 + 8 * x) + 32 by omega, f_g]]
    rw [word_of_bytesOf hb4 (mapped_sub (mapF hpre hk03).1 (mapF hpre hk03).2 (by rw [hSt]; omega_only [])
      (by rw [hSt]; omega_only [])) (mapped_sub hmF4 hnF4 (by rw [hDt]; omega_only []) (by rw [hDt]; omega_only []))
      (by omega_only [hx])]
    exact hw3 x hx
  · rw [pq0_nsm hN.nsm]
    exact ⟨hps5.q, hps5.tag, hps5.fold, hps5.mass, hps5.sig⟩

/-- **`feed`'s prefix** (234 to 262). -/
theorem pfxOkW {k : Nat} (hp : Placed code k) (hend : SpecWX Alloc.Reg (Labels.label endL) EndRun.Pre
    EndRun.Wt EndRun.Post)
    (hmc : SpecWX Alloc.Reg (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt Memcpy.Post) : PfxOkW k :=
  fun _ hpre _ _ _ _ _ st hA => Eventually.bindWX (toEndW hp hpre st hA) fun st1 h1 =>
    h1.elim (fun h1 => step251W hp hend hmc hpre st1 h1) fun h1 => .done _ h1

end

end X86.Pilot.NC35TurnPfx4

end
