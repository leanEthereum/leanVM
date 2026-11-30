module

public import X86.Cfg.SpecWNC35Kit2
public import X86.Cfg.SpecWNC35Walks
public import X86.Cfg.SpecWNC35Div
public import X86.Pilot.NC35BodyPre8
public import X86.Cfg.SpecWNC35BodyPre2
public import X86.Cfg.SpecWNC35BodyPre4
public import X86.Cfg.SpecWNC35BodyPre5
public import X86.Cfg.SpecWNC35BodyPre6
import all X86.Pilot.NC35BodyWalks

/-!
# `Terms::project`'s pool task, every step's writes confined: `NC35BodyPre8`

`step104` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC35BodyPre8

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyWalks X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre1
open X86.Pilot.NC35BodyPre2 X86.Pilot.NC35BodyPre3 X86.Pilot.NC35BodyPre5 X86.Pilot.NC35BodyPre6
open X86.Pilot.NC35BodyPre7
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- **The `Projection`'s fields.** -/
theorem step104W {k : Nat} (hp : Placed code k) (hms : SpecWX Alloc.Reg (Labels.label "memset") Memset.Pre
    Memset.Wt Memset.Post)
    {m : MachineData} (hpre : Pre m) {t : Nat} {d0 : DataMem} {A : Alc} (st : MachineState)
    (hC : C104 k m t d0 A st) : Eventually (wstepX Alloc.Reg (Wt m)) (A121 k m t d0 A) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hF := hC.fx
  have hk := hF.k0.trans hF.kp
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  let E := Env.ofMachine st.data [(F m, 5920)] (fun _ => 0) (Host.addrOf (k + 121)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by rw [rsp_fold, hF.rsp, f32]
  have hal : (F m).toNat % 2 ^ 5 = 0 := by omega_only [f0, g2, g3]
  have hm : Match E SF st.data := by match_with using [SF] [hrsp] [hal]
  have hld : ∀ o, o + 8 ≤ 5888 → E.load 0 (o + 32) 8 = fwd m st.data.dmem o := fun o ho => by
    unfold fwd; rw [load_eq (r := 0) rfl hmF (by omega_only [ho]), f_g]
  have hws := hC.ws
  have l96 : E.load 0 96 8 = BitVec.ofNat 64 (bS m t) := (hld 64 (by decide)).trans (hws _ (.head _))
  have l104 : E.load 0 104 8 = BitVec.ofNat 64 (bE m t) := (hld 72 (by decide)).trans (hws _ (.tail _ (.head _)))
  have l1728 : E.load 0 1728 8 = ew m (tmP m) 64 :=
    (hld 1696 (by decide)).trans (hws (1696, ew m (tmP m) 64) (List.mem_append_right _ (.head _)))
  have l1736 : E.load 0 1736 8 = A.rp :=
    (hld 1704 (by decide)).trans (hws (1704, A.rp) (List.mem_append_right _ (.tail _ (.head _))))
  ok_split w104_ok with hbx hdx hsi hdi hsp h12 h14 hkp w624 w1208 w1200 w1192 w1176 w1168 w1184 hww hrg
  walk_openWX hp w104 hwf (allWithin_box w104 w104_w (r := 0) (lo := 0) (hi := 5920) rfl (by decide) (covF hpre)) hC.pc
      hm [] [] as st1 hm1 hc1 hpc1
  have hf1 := frR hm1 hwf hww (r := 0) rfl (by decide)
  have hk1 := hm1.kept hwf
  have hin1 : ∀ q : BitVec 64, (∃ p ∈ [(0, 24, 32), (0, 624, 632), (0, 1168, 1216), (0, 1744, 1752)],
      (F m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (F m).toNat + p.2.2) →
      (F m).toNat + 24 ≤ q.toNat ∧ q.toNat < (F m).toNat + 1752 := fun q h => inLim (by decide) h
  have hw1 : ∀ q : BitVec 64, (∃ p ∈ [(0, 24, 32), (0, 624, 632), (0, 1168, 1216), (0, 1744, 1752)],
      (F m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (F m).toNat + p.2.2) →
      (∃ w ∈ [(592, 600), (1136, 1184), (1712, 1720)], (G m).toNat + w.1 ≤ q.toNat ∧
        q.toNat < (G m).toNat + w.2) ∨ q.toNat < (G m).toNat ∨ (G m).toNat + 5888 ≤ q.toNat := by
    intro q ⟨p, hp, a, b⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact .inr (.inl (by omega_only [b, f0, g3]))
    · exact .inl ⟨(592, 600), by simp, by omega_only [a, f0, g3], by omega_only [b, f0, g3]⟩
    · exact .inl ⟨(1136, 1184), by simp, by omega_only [a, f0, g3], by omega_only [b, f0, g3]⟩
    · exact .inl ⟨(1712, 1720), by simp, by omega_only [a, f0, g3], by omega_only [b, f0, g3]⟩
  have hk01 := hk.trans hk1
  have hcf1 := hF.cf.keep hf1 (sv_safe hpre hk01 fun q h => .inl (by have := hin1 q h; omega_only [this, f2]))
    hm1.df hk1
  have hsp1 : rspOf st1.data = F m + BitVec.ofNat 64 24 := (reg_of hm1 hsp).trans (eval_ptr rfl 24)
  have hdst : Memset.dst st1.data = F m + BitVec.ofNat 64 1216 := (reg_of hm1 hdi).trans (eval_ptr rfl 1216)
  have hlen : Memset.len st1.data = 512 := by
    show (st1.data.regs.get64 .rdx).toNat = _
    rw [reg_of hm1 hdx]; rfl
  have hSl := (SA m).isLt
  have hzt : (Memset.zone st1.data).toNat = (F m).toNat - 16 := by
    unfold Memset.zone
    rw [BitVec.toNat_sub, hsp1, f_add hpre (by decide), BitVec.toNat_ofNat]
    omega_only [f1, f2, hSl]
  have hDt : (F m + BitVec.ofNat 64 1216).toNat = (F m).toNat + 1216 := f_add hpre (by decide)
  have hP : Memset.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hm1.df.trans (hF.cf.df.trans hpre.df)⟩
    · rw [hdst, hlen]; exact mapped_sub (hmF.of_kept hk1) hnF (by rw [hDt]; omega_only []) (by rw [hDt]; omega_only [])
    · rw [hdst, hlen]; unfold NoWrap; rw [hDt]; omega_only [f2, hSl]
    · exact (mapped_sub hpre.kMap hpre.kNw (by rw [hzt]; omega_only [f1]) (by rw [hzt]; omega_only [f1, f2, g0,
        g1])).of_kept hk01
    · unfold NoWrap; rw [hzt]; omega_only [f1, f2, hSl]
    · unfold Apart; rw [hdst, hlen, hDt, hzt]; omega_only [f1]
    · rw [hsp1, f_add hpre (by decide)]; omega_only [f0, g2, g3]
  have hxm : ∀ q, (InRange (Memset.dst st1.data) (Memset.len st1.data) q ∨ InRange (Memset.zone st1.data) 40 q) →
      ((G m).toNat + 1184 ≤ q.toNat ∧ q.toNat < (G m).toNat + 1696) ∨
        ((F m).toNat - 16 ≤ q.toNat ∧ q.toNat < (F m).toNat + 24) := by
    intro q h
    rcases h with h | h
    · rw [hdst, hlen, inRange_iff (by omega_only [hDt, f2, hSl]), hDt] at h
      exact .inl ⟨by omega_only [h, f0, g3], by omega_only [h, f0, g3]⟩
    · rw [inRange_iff (by omega_only [hzt, f1, f2, hSl]), hzt] at h
      exact .inr ⟨h.1, by omega_only [h.2, f1]⟩
  refine CallFrame.stepWX hcf1 hpc1 hms hP (fun q h => (hxm q h).elim (fun h => covG hpre q (by omega_only [h])
      (by omega_only [h])) fun h =>
      wtZSA hpre ⟨by omega_only [h, f1], by omega_only [h, f2]⟩) (X := fun q => InRange (Memset.dst st1.data)
          (Memset.len st1.data) q ∨
    InRange (Memset.zone st1.data) 40 q) (fun d' hq => ⟨hq.2.2.1, hq.2.2.2⟩)
    (sv_safe hpre hk01 fun q h => .inl (by rcases hxm q h with h | h <;> omega_only [h, f0, f2, g3, g4]))
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  have hk2 : Kept st.data.dmem st2.data.dmem := hk1.trans hq.2.2.2.2.1
  have hfs := hf1.trans hq.2.2.1
  have hXs : ∀ q : BitVec 64, ((∃ p ∈ [(0, 24, 32), (0, 624, 632), (0, 1168, 1216), (0, 1744, 1752)],
      (F m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (F m).toNat + p.2.2) ∨
      (InRange (Memset.dst st1.data) (Memset.len st1.data) q ∨ InRange (Memset.zone st1.data) 40 q)) →
      (Z m).toNat ≤ q.toNat ∧ q.toNat < (SA m).toNat := fun q h => by
    rcases h with h | h
    · have := hin1 q h; exact ⟨by omega_only [this, f1], by omega_only [this, f2]⟩
    · rcases hxm q h with h | h
      · exact ⟨by omega_only [h, f0, f1, g3], by omega_only [h, g4]⟩
      · exact ⟨by omega_only [h, f1], by omega_only [h, f2]⟩
  have hw2 : ∀ q, (InRange (Memset.dst st1.data) (Memset.len st1.data) q ∨ InRange (Memset.zone st1.data) 40 q) →
      (∃ w ∈ [(1184, 1696)], (G m).toNat + w.1 ≤ q.toNat ∧ q.toNat < (G m).toNat + w.2) ∨
        q.toNat < (G m).toNat ∨ (G m).toNat + 5888 ≤ q.toNat := fun q h => by
    rcases hxm q h with h | h
    · exact .inl ⟨(1184, 1696), by simp, h.1, h.2⟩
    · exact .inr (.inl (by omega_only [h, f0, g3]))
  have co : (cstT m).map Prod.fst = [16, 48, 320, 328, 344, 352, 360] := rfl
  have hr : ∀ q, calleeSaved q = true → q ∈ [Reg64.rbp, .r13, .r15] →
      st2.data.regs.get64 q = st.data.regs.get64 q := fun q hc hq => by
    rw [hcs2 q hc, reg_all hm1 hkp hq]; rfl
  have hwd : ∀ o, o + 8 ≤ 5920 → word st1.data.dmem (F m + BitVec.ofNat 64 o) =
      (loadSym w104.S0.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 5920) (by rw [hrg]; rfl) rfl ho
  have hT1 : WordsAt st1.data.dmem (G m) [(1136, ew m (tmP m) 64), (1144, A.rp), (1152, ew m (tmP m) 64),
      (1160, tmP m), (1168, BitVec.ofNat 64 (bS m t)), (1176, BitVec.ofNat 64 (bE m t)), (592, 0)] := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show word _ (G m + BitVec.ofNat 64 1136) = _
      rw [← f_g m 1136, hwd _ (by decide), show 1136 + 32 = 1168 from rfl, w1168]; exact l1728
    · show word _ (G m + BitVec.ofNat 64 1144) = _
      rw [← f_g m 1144, hwd _ (by decide), show 1144 + 32 = 1176 from rfl, w1176]; exact l1736
    · show word _ (G m + BitVec.ofNat 64 1152) = _
      rw [← f_g m 1152, hwd _ (by decide), show 1152 + 32 = 1184 from rfl, w1184]; exact hC.rbx
    · show word _ (G m + BitVec.ofNat 64 1160) = _
      rw [← f_g m 1160, hwd _ (by decide), show 1160 + 32 = 1192 from rfl, w1192]; exact hC.rcx
    · show word _ (G m + BitVec.ofNat 64 1168) = _
      rw [← f_g m 1168, hwd _ (by decide), show 1168 + 32 = 1200 from rfl, w1200]; exact l96
    · show word _ (G m + BitVec.ofNat 64 1176) = _
      rw [← f_g m 1176, hwd _ (by decide), show 1176 + 32 = 1208 from rfl, w1208]; exact l104
    · show word _ (G m + BitVec.ofNat 64 592) = _
      rw [← f_g m 592, hwd _ (by decide), show 592 + 32 = 624 from rfl, w624]; rfl
  refine ⟨hpc2, fx_of hF ((rsp_back hsp1 hsp2).trans (f32 m)) ((hr .rbp rfl (.head _)).trans hF.rbp)
    ((hr .r13 rfl (.tail _ (.head _))).trans hF.r13) ((hr .r15 rfl (.tail _ (.tail _ (.head _)))).trans hF.r15)
    hcf2 (ws_cst (ws_keep hpre (ws_keep hpre (cst_ws hF.cst) hf1 _ hw1 _ co (by decide)) hq.2.2.1 _ hw2 _ co
      (by decide))) hfs (fun q h => .inl (stk_z hpre hXs h)) hk2 (fun q _ => live_stk hpre hfs hXs q),
    WordsAt.append (ws_keep hpre (ws_keep hpre (WordsAt.sub hws fun p hp => List.mem_append_left _ hp) hf1 _ hw1
      [64, 72, 80, 336, 368, 1112, 1120, 1128] rfl (by decide)) hq.2.2.1 _ hw2 [64, 72, 80, 336, 368, 1112, 1120,
      1128] rfl (by decide)) (ws_keep hpre hT1 hq.2.2.1 _ hw2 [1136, 1144, 1152, 1160, 1168, 1176, 592] rfl
      (by decide)),
    qh_stk hpre hfs hXs hF.k0 hC.qh hk2, ?_, ?_, ?_, heap_stk hpre hfs hXs hC.heap hk2,
    init_stk hpre hfs hXs hF.k0 hC.heap (Nat.le_refl _) hC.init⟩
  · rw [hcs2 .rbx rfl, reg_of hm1 hbx]; exact hC.rcx
  · rw [hcs2 .r12 rfl, reg_of hm1 h12]; exact l96
  · rw [hcs2 .r14 rfl, reg_of hm1 h14]; exact l104

end

end X86.Pilot.NC35BodyPre8

end
