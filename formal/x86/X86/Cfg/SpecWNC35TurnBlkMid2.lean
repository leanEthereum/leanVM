module

public import X86.Cfg.SpecWNC35Kit2
public import X86.Cfg.SpecWNC35Walks
public import X86.Cfg.SpecWNC35Div
public import X86.Pilot.NC35TurnBlkMid2
public import X86.Cfg.SpecWNC35BodyPre2
public import X86.Cfg.SpecWNC35BodyPre4
public import X86.Cfg.SpecWNC35BodyPre5
public import X86.Cfg.SpecWNC35BodyPre6
public import X86.Cfg.SpecWNC35BodyPre8
public import X86.Cfg.SpecWNC35BodyPre9
public import X86.Cfg.SpecWNC35BodyTask
public import X86.Cfg.SpecWNC35TurnBlkHead
public import X86.Cfg.SpecWNC35TurnBlkMid
public import X86.Cfg.SpecWRows
import all X86.Pilot.NC35TurnBlkWalks

/-!
# `Terms::project`'s pool task, every step's writes confined: `NC35TurnBlkMid2`

`from197` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC35TurnBlkMid2

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyWalks X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre2
open X86.Pilot.NC35BodyPre1 X86.Pilot.NC35BodyPre3 X86.Pilot.NC35BodyPre7
open X86.Pilot.NC35TurnDefs X86.Pilot.NC35TurnKit X86.Pilot.NC35TurnBlkWalks X86.Pilot.NC35TurnBlkDefs
open X86.Pilot.NC35TurnBlkHead X86.Pilot.NC35TurnBlkCall X86.Pilot.NC35TurnBlkMid
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- **From 197**: `FoldedXf`'s lane and its slice stored, to its loop's head. -/
theorem from197W {k : Nat} (hp : Placed code k) (hrow : SpecWX Alloc.Reg (Labels.label r16L) WhirRow.Pre
    WhirRow.Wt WhirRow.Post)
    {m : MachineData} (hpre : Pre m) (hP : BP m) {t h : Nat} {d0 : DataMem} {A : Alc} (st : MachineState)
    (hR : R197 k m t h d0 A st) : Eventually (wstepX Alloc.Reg (Wt m)) (C212 k m t h d0 A 0) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hK := hR.kb
  have hB := hK.tk.bd
  have hk := hB.cf.kept
  have hfo : Ob.ok m .fold := hR.tag
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hm1, hn1⟩ := ro_map hP (o := .seqs) trivial hk
  obtain ⟨hm2, hn2⟩ := ro_map hP (o := .fold) hfo hk
  have z1 := (hP.ro .seqs trivial).2.2.1
  have z2 := (hP.ro .fold hfo).2.2.1
  have a12 := hP.ap .seqs .fold trivial hfo (by decide)
  dsimp only [oAt] at hm1 hn1 hm2 hn2 z1 z2 a12
  unfold Apart at z1 z2 a12
  let E := Env.ofMachine st.data [(F m, 5920), (sqP m, 32), (fdP m, 40)] (fun _ => 0)
    (Host.addrOf (k + 207)).toBitVec
  have hwf : E.WF := by env_with [⟨hmF, hnF⟩, ⟨hm1, hn1⟩, ⟨hm2, hn2⟩] [z1, z2, a12, f1, f2, g0, g1]
  have hrsp : st.data.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by rw [rsp_fold, hB.rsp, f32]
  have hal : (F m).toNat % 2 ^ 5 = 0 := by omega_only [f0, g2, g3]
  have hm : Match E S197 st.data := by
    match_with using [S197] [hrsp] [hal]
    · exact alias_ld (r0 := 0) (r := 1) (o := 80) rfl hmF (by decide) rfl
        ((congrArg (word st.data.dmem) (f_g m 48)).trans hB.cst.c48)
    · exact alias_ld (r0 := 1) (r := 2) (o := 8) rfl hm1 (by decide) rfl
        (ro_w hpre hP (o := .seqs) trivial hB (j := 8) (by exact (by decide : 8 + 8 ≤ 32)))
  have rw2 : ∀ j, j + 8 ≤ 40 → E.load 2 j 8 = ew m (fdP m) j := fun j hj => by
    have e := ro_w hpre hP (o := .fold) hfo hB hj
    dsimp only [oAt] at e
    rw [load_eq (r := 2) rfl hm2 hj, e]
    rfl
  have hq62 : seqOf m t < 2 ^ 62 := by
    have := Nat.div_le_self t (nr m)
    have := hP.e62
    have := hB.hi
    unfold seqOf
    omega
  have hq : qd m t ≤ seqOf m t := Nat.div_le_self _ _
  ok_split w197_ok with adi asi adx acx asp acs aww arg
  walk_openWX hp w197 hwf (allWithin_box w197 w197_w (r := 0) (lo := 0) (hi := 5920) rfl (by decide) (covF hpre)) hR.pc
      hm [] [] as st1 hm1' hc1 hpc1
  have hk1 := hm1'.kept hwf
  have hf1 := frR hm1' hwf aww (r := 0) rfl (by decide)
  have hsx1 := sx_fr hpre (lim := [(0, 24, 32)]) (by decide)
  have hcf1 : CallFrame m (SA m) (svWs m) st1.data :=
    hB.cf.keep hf1 (sv_safe hpre hk fun q h => .inl (hsx1 q h).1.2) hm1'.df hk1
  have hsp1 : rspOf st1.data = F m + BitVec.ofNat 64 24 := (reg_of hm1' asp).trans (eval_ptr rfl 24)
  obtain ⟨hmF1, hnF1⟩ := mapF hpre (hk.trans hk1)
  have hF24 : (F m + BitVec.ofNat 64 24).toNat = (F m).toNat + 24 := f_add hpre (by decide)
  have hPre : WhirRow.Pre st1.data := by
    rw [WhirRow.Pre, hsp1]
    exact ⟨mapped_sub hmF1 hnF1 (by rw [hF24]; omega_only []) (by rw [hF24]; omega_only []),
      by unfold NoWrap; rw [hF24]; omega_only [f2, (SA m).isLt]⟩
  have r_di : st1.data.regs.get64 .rdi = ew m (fdP m) 8 := (reg_of hm1' adi).trans (rw2 8 (by decide))
  have r_si : st1.data.regs.get64 .rsi = ew m (fdP m) 16 := (reg_of hm1' asi).trans (rw2 16 (by decide))
  have r_dx : st1.data.regs.get64 .rdx = ew m (fdP m) 32 := (reg_of hm1' adx).trans (rw2 32 (by decide))
  have r_cx : st1.data.regs.get64 .rcx = sl m t := by
    rw [reg_of hm1' acx]
    show BinOp.apply .add .W64 (st.data.regs.get64 .rax) (st.data.regs.get64 .rax) = _
    rw [hR.rax, addN]
    unfold sl
    congr 1
    omega
  refine CallFrame.stepWX hcf1 hpc1 hrow hPre (fun _ h => h.elim) (X := fun _ => False)
    (fun d' hq => ⟨SameOutside.of_eq hq.2.2.1 _, hq.2.2.2⟩) (fun _ _ _ _ h => h)
    fun st2 hpc2 hsp2 hq2 hcf2 hcs2 => ?_
  have hd2 : st2.data.dmem = st1.data.dmem := hq2.2.2.1
  have hcs : ∀ q, calleeSaved q = true → st2.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    (hcs2 q hq).trans (reg_cs hm1' acs hq)
  have hsxa := hsx1.or (Y := fun _ => False) fun _ h => h.elim
  have hfa := hf1.trans (SameOutside.of_eq hd2 (fun _ => False))
  have hK2 := kb_stk hpre hK hfa hsxa (by decide +kernel) (hk1.trans hq2.2.2.2.2.1) (hq2.2.2.2.2.2.trans hm1'.df)
    ((rsp_back hsp1 hsp2).trans (f32 m)) ((hcs .rbp rfl).trans hB.rbp) ((hcs .r15 rfl).trans hB.r15)
    ((hcs .r12 rfl).trans hK.tk.r12) (by decide +kernel)
  have hax2 : st2.data.regs.get64 .rax = fP m t := by
    rw [hq2.1]; unfold WhirRow.bad; rw [r_cx, r_dx, r_si, r_di]; rfl
  have hdx2 : st2.data.regs.get64 .rdx = fN m t := by
    rw [hq2.2.1]; unfold WhirRow.bad; rw [r_cx, r_dx, r_si]; rfl
  have h96 : fwd m st2.data.dmem 96 = BitVec.ofNat 64 (64 * h) :=
    (fwd_sx hpre hfa hsxa (o := 96) (by decide) (by decide)).trans hR.w96
  -- 207: the slice stored.
  obtain ⟨hmF2, hnF2⟩ := mapF hpre ((hk.trans hk1).trans hq2.2.2.2.2.1)
  let E2 := Env.ofMachine st2.data [(F m, 5920)] (fun _ => 0) 0
  have hwf2 : E2.WF := Env.wf_of ⟨⟨hmF2, hnF2⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hsp2' : st2.data.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by rw [rsp_fold, rsp_back hsp1 hsp2]
  have hm2 : Match E2 SF st2.data := by match_with using [SF] [hsp2'] [hal]
  have l128 : E2.load 0 128 8 = BitVec.ofNat 64 (64 * h) := by
    rw [load_eq (r := 0) (off := 128) rfl hmF2 (by decide),
      show F m + BitVec.ofNat 64 128 = G m + BitVec.ofNat 64 96 from f_g m 96]
    exact h96
  ok_split w207_ok with cax cbx c14 csp ckp c160 c256 cww crg
  walk_openWX hp w207 hwf2 (allWithin_box w207 w207_w (r := 0) (lo := 0) (hi := 5920) rfl (by decide) (covF hpre)) hpc2
      hm2 [] [] as st3 hm3 hc3 hpc3
  have hf3 := frR hm3 hwf2 cww (r := 0) rfl (by decide)
  have hsx3 := sx_fr hpre (lim := [(0, 160, 168), (0, 256, 264)]) (by decide)
  refine .done _ ⟨hpc3, kb_stk hpre hK2 hf3 hsx3 (by decide +kernel) (hm3.kept hwf2) hm3.df
    ((reg_of hm3 csp).trans ((eval_ptr rfl 32).trans (f32 m))) ((reg_all hm3 ckp (.head _)).trans hK2.tk.bd.rbp)
    ((reg_all hm3 ckp (.tail _ (.tail _ (.tail _ (.head _))))).trans hK2.tk.bd.r15)
    ((reg_all hm3 ckp (.tail _ (.head _))).trans hK2.tk.r12) (by decide +kernel), hR.tag, by decide,
    (reg_of hm3 c14).trans rfl, (reg_of hm3 cbx).trans rfl, (reg_of hm3 cax).trans l128,
    (reg_all hm3 ckp (.tail _ (.tail _ (.head _)))).trans ((hcs .r13 rfl).trans hR.r13),
    (fwd_sx hpre hf3 hsx3 (o := 96) (by decide) (by decide)).trans h96, ?_, ?_,
    fun y hy => absurd hy (Nat.not_lt_zero _)⟩
  · show word st3.data.dmem (G m + BitVec.ofNat 64 128) = _
    rw [← f_g m 128, hm3.word hwf2 (r := 0) (sz := 5920) (by rw [crg]; rfl) rfl (by decide), c160]
    exact hax2
  · show word st3.data.dmem (G m + BitVec.ofNat 64 224) = _
    rw [← f_g m 224, hm3.word hwf2 (r := 0) (sz := 5920) (by rw [crg]; rfl) rfl (by decide), c256]
    exact hdx2

end

end X86.Pilot.NC35TurnBlkMid2

end
