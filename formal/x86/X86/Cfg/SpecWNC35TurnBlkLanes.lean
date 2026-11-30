module

public import X86.Cfg.SpecWNC35Kit2
public import X86.Cfg.SpecWNC35Walks
public import X86.Cfg.SpecWNC35Div
public import X86.Pilot.NC35TurnBlkLanes
public import X86.Cfg.SpecWNC35BodyPre2
public import X86.Cfg.SpecWNC35BodyPre4
public import X86.Cfg.SpecWNC35BodyPre5
public import X86.Cfg.SpecWNC35BodyPre6
public import X86.Cfg.SpecWNC35BodyPre8
public import X86.Cfg.SpecWNC35BodyPre9
public import X86.Cfg.SpecWNC35BodyTask
public import X86.Cfg.SpecWNC35TurnBlkHead
import all X86.Pilot.NC35TurnBlkWalks

/-!
# `Terms::project`'s pool task, every step's writes confined: `NC35TurnBlkLanes`

`zeroed`, `copied`, `lanes` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC35TurnBlkLanes

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyWalks X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre2
open X86.Pilot.NC35BodyPre1 X86.Pilot.NC35BodyPre3 X86.Pilot.NC35BodyPre6 X86.Pilot.NC35BodyPre7
open X86.Pilot.NC35TurnDefs X86.Pilot.NC35TurnKit X86.Pilot.NC35TurnBlkWalks X86.Pilot.NC35TurnBlkDefs
open X86.Pilot.NC35TurnBlkHead X86.Pilot.NC35TurnBlkCall
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- `words` zeroed: `memset` at a leaf of the walk from 187. -/
theorem zeroedW {k : Nat} (hms : SpecWX Alloc.Reg (Labels.label "memset") Memset.Pre Memset.Wt Memset.Post)
    {m : MachineData} (hpre : Pre m) {t h : Nat} {d0 : DataMem} {A : Alc} (st : MachineState)
    (hK : KB m t h d0 A st) (st1 : MachineState) {S : SState} (asi : S.reg .rsi = some (.lit 0))
    (adx : S.reg .rdx = some (.lit 512)) (adi : S.reg .rdi = some (.ptr 0 1216)) (asp : S.reg .rsp = some (.ptr 0 24))
    (akp : kps S [.rbx, .rbp, .r12, .r15] = true) (aww : writesWithin S [(0, 24, 32)] = true)
    (hm1 : Match (Env.ofMachine st.data [(F m, 5920)] (fun _ => 0) (Host.addrOf (k + 234)).toBitVec) S st1.data)
    (hpc1 : Stop.Ok (Env.ofMachine st.data [(F m, 5920)] (fun _ => 0) (Host.addrOf (k + 234)).toBitVec) k st1
      (.call "memset" 234))
    (hz : ∀ x < 64, blk m t h x = 0) : Eventually (wstepX Alloc.Reg (Wt m)) (B234 k m t h d0 A) st1 := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hB := hK.tk.bd
  have hk := hB.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  have hwf : (Env.ofMachine st.data [(F m, 5920)] (fun _ => 0) (Host.addrOf (k + 234)).toBitVec).WF :=
    Env.wf_of ⟨⟨hmF, hnF⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hk1 := hm1.kept hwf
  have hf1 := frR hm1 hwf aww (r := 0) rfl (by decide)
  have hsx1 := sx_fr hpre (lim := [(0, 24, 32)]) (by decide)
  have hcf1 := hB.cf.keep hf1 (sv_safe hpre hk fun q h => .inl (hsx1 q h).1.2) hm1.df hk1
  have hMA : MemAt m st1.data :=
    ⟨(reg_of hm1 asp).trans (eval_ptr rfl 24), (reg_of hm1 adi).trans (eval_ptr rfl 1216),
      (reg_of hm1 adx).trans rfl⟩
  have hsx := mem_sx hpre hMA
  refine CallFrame.stepWX hcf1 hpc1 hms (ms_pre hpre (hk.trans hk1) hMA (hm1.df.trans (hB.cf.df.trans hpre.df))) (fun q
      h => wtZSA hpre (hsx q h).1)
    (fun d' hq => ⟨hq.2.2.1, hq.2.2.2⟩) (sv_safe hpre (hk.trans hk1) fun q h => .inl (hsx q h).1.2)
    fun st2 hpc2 hsp2 hq2 hcf2 hcs2 => ?_
  have hk2 : Kept st1.data.dmem st2.data.dmem := hq2.2.2.2.2.1
  have hK2 := kb_stk hpre hK (hf1.trans hq2.2.2.1)
    ((hsx1.mono (lim' := [(0, 0), (1184, 1696)]) (by decide)).or (hsx.mono (by decide))) (by decide +kernel)
    (hk1.trans hk2) (hq2.2.2.2.2.2.trans hm1.df) ((rsp_back hMA.sp hsp2).trans (f32 m))
    ((hcs2 .rbp rfl).trans ((reg_all hm1 akp (.tail _ (.head _))).trans hB.rbp))
    ((hcs2 .r15 rfl).trans ((reg_all hm1 akp (.tail _ (.tail _ (.tail _ (.head _))))).trans hB.r15))
    ((hcs2 .r12 rfl).trans ((reg_all hm1 akp (.tail _ (.tail _ (.head _)))).trans hK.tk.r12)) (by decide +kernel)
  refine .done _ (b234_of hpc2 hK2 fun x hx => ?_)
  have hb := hq2.1
  have hby : Memset.byte st1.data = 0 := by
    show byteOf (st1.data.regs.get64 .rsi) 0 = 0
    rw [reg_of hm1 asi]
    show byteOf (BitVec.ofNat 64 0) 0 = 0
    decide
  rw [show Memset.dst st1.data = F m + BitVec.ofNat 64 1216 from hMA.di,
    show Memset.len st1.data = 512 by show (st1.data.regs.get64 .rdx).toNat = _; rw [hMA.dx]; rfl, hby] at hb
  have hD : (F m + BitVec.ofNat 64 1216).toNat = (F m).toNat + 1216 := f_add hpre (by decide)
  obtain ⟨hmF2, hnF2⟩ := mapF hpre ((hk.trans hk1).trans hk2)
  rw [hz x hx, fwd_w]
  exact word_zero_of hb (mapped_sub hmF2 hnF2 (by rw [hD]; omega_only []) (by rw [hD]; omega_only []))
    (by omega_only [hx])

/-- `words` the row's 512 bytes from `64 h`: from 192, `memcpy`, to 234. -/
theorem copiedW {k : Nat} (hp : Placed code k) (hmc : SpecWX Alloc.Reg (Labels.label "memcpy") Memcpy.Pre
    Memcpy.Wt Memcpy.Post)
    {m : MachineData} (hpre : Pre m) (hP : BP m) {t h : Nat} {d0 : DataMem} {A : Alc} (st : MachineState)
    (hK : KB m t h d0 A st) (hpc : st.pc = Host.addrOf (k + 192)) (htag : sqT m = 0)
    (hax : st.data.regs.get64 .rax = sqA m 16 + lL m t * sqA m 8 * 8)
    (hbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (64 * h))
    (hgood : rowBad (lL m t) (sqA m 8) (sqA m 24) = false) (hlt : 64 * h + 63 < (sqA m 8).toNat)
    (hlN : lN m t = sqA m 8) (hlP : lP m t = sqA m 16 + lL m t * sqA m 8 * 8) (hp0 : lP m t ≠ 0) :
    Eventually (wstepX Alloc.Reg (Wt m)) (B234 k m t h d0 A) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hB := hK.tk.bd
  have hk := hB.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  let E := Env.ofMachine st.data [(F m, 5920)] (fun _ => 0) (Host.addrOf (k + 196)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by rw [rsp_fold, hB.rsp, f32]
  have hal : (F m).toNat % 2 ^ 5 = 0 := by omega_only [f0, g2, g3]
  have hm : Match E SF st.data := by match_with using [SF] [hrsp] [hal]
  -- The source: inside `words` of the `Sequences`.
  have hin := row_in hgood
  have hsd := hP.ro .sdat (by show sqT m ≠ 2; rw [htag]; decide) (by simp only [oAt]; omega_only [hin, hlt])
  dsimp only [oAt] at hsd
  obtain ⟨hsm, hsn, hsz, -, -⟩ := hsd
  have hn := hsn
  unfold NoWrap at hn
  unfold Apart at hsz
  have hh := h57 hP hK.tk
  have hj : 8 * ((lL m t * sqA m 8).toNat + 64 * h) + 512 ≤ 8 * (sqA m 24).toNat := by
    omega_only [hin, hlt]
  have hsrc : BinOp.apply .add .W64 (st.data.regs.get64 .rax)
      (BinOp.apply .mul .W64 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 8)) =
      sqA m 16 + BitVec.ofNat 64 (8 * ((lL m t * sqA m 8).toNat + 64 * h)) := by
    rw [hax, hbx, mulN]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show 64 * h * 8 = 8 * (64 * h) by omega, row_addr8]
  have hS : (sqA m 16 + BitVec.ofNat 64 (8 * ((lL m t * sqA m 8).toNat + 64 * h))).toNat =
      (sqA m 16).toNat + 8 * ((lL m t * sqA m 8).toNat + 64 * h) := toNat_add_ofNat _ _ (by omega_only [hn, hj])
  ok_split w192_ok with adi asi adx asp akp aww arg
  walk_openWX hp w192 hwf (allWithin_box w192 w192_w (r := 0) (lo := 0) (hi := 5920) rfl (by decide) (covF hpre)) hpc
      hm [] [] as st1 hm1 hc1 hpc1
  have hk1 := hm1.kept hwf
  have hf1 := frR hm1 hwf aww (r := 0) rfl (by decide)
  have hsx1 := sx_fr hpre (lim := [(0, 24, 32)]) (by decide)
  have hcf1 := hB.cf.keep hf1 (sv_safe hpre hk fun q h => .inl (hsx1 q h).1.2) hm1.df hk1
  have hMA : MemAt m st1.data :=
    ⟨(reg_of hm1 asp).trans (eval_ptr rfl 24), (reg_of hm1 adi).trans (eval_ptr rfl 1216),
      (reg_of hm1 adx).trans rfl⟩
  have hsx := mem_sx hpre hMA
  have hsi : st1.data.regs.get64 .rsi = sqA m 16 + BitVec.ofNat 64 (8 * ((lL m t * sqA m 8).toNat + 64 * h)) :=
    (reg_of hm1 asi).trans hsrc
  have hsm1 : Mapped st1.data.dmem (sqA m 16 + BitVec.ofNat 64 (8 * ((lL m t * sqA m 8).toNat + 64 * h))) 512 :=
    mapped_sub (hsm.of_kept (hk.trans hk1)) hsn (by rw [hS]; omega_only []) (by rw [hS]; omega_only [hj])
  refine CallFrame.stepWX hcf1 hpc1 hmc (mc_pre hpre (hk.trans hk1) hMA (hm1.df.trans (hB.cf.df.trans hpre.df)) hsi
      hsm1 (by unfold NoWrap; rw [hS]; omega_only [hn, hj]) (by unfold Apart; rw [hS]; omega_only [hsz, hj])) (fun q h
          => wtZSA hpre (hsx q h).1)
    (fun d' hq => ⟨hq.2.2.1, hq.2.2.2⟩) (sv_safe hpre (hk.trans hk1) fun q h => .inl (hsx q h).1.2)
    fun st2 hpc2 hsp2 hq2 hcf2 hcs2 => ?_
  have hk2 : Kept st1.data.dmem st2.data.dmem := hq2.2.2.2.2.1
  -- 196 to 234.
  obtain ⟨hmF2, hnF2⟩ := mapF hpre ((hk.trans hk1).trans hk2)
  let E2 := Env.ofMachine st2.data [(F m, 5920)] (fun _ => 0) 0
  have hwf2 : E2.WF := Env.wf_of ⟨⟨hmF2, hnF2⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hsp2' : st2.data.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by rw [rsp_fold, rsp_back hMA.sp hsp2]
  have hm2 : Match E2 SF st2.data := by match_with using [SF] [hsp2'] [hal]
  ok_split w196_ok with bsp bkp bww brg
  walk_openWX hp w196 hwf2 (allWithin_box w196 w196_w (r := 0) (lo := 0) (hi := 5920) rfl (by decide) (covF hpre)) hpc2
      hm2 [] [] as st3 hm3 hc3 hpc3
  have hk3 := hm3.kept hwf2
  have hf3 := frR hm3 hwf2 bww (r := 0) rfl (by decide)
  have hsx3 := sx_fr hpre (lim := []) (by decide)
  have hcs : ∀ q, calleeSaved q = true → q ∈ [Reg64.rbp, .r12, .r15] →
      st3.data.regs.get64 q = st.data.regs.get64 q := fun q hq hq' =>
    (reg_all hm3 bkp hq').trans ((hcs2 q hq).trans (reg_all hm1 akp hq'))
  have hK3 := kb_stk hpre hK ((hf1.trans hq2.2.2.1).trans hf3)
    (((hsx1.mono (lim' := [(0, 0), (1184, 1696)]) (by decide)).or (hsx.mono (by decide))).or
      (hsx3.mono (by decide))) (by decide +kernel)
    ((hk1.trans hk2).trans hk3) (hm3.df.trans (hq2.2.2.2.2.2.trans hm1.df))
    ((reg_of hm3 bsp).trans ((eval_ptr rfl 32).trans (f32 m))) ((hcs .rbp rfl (.head _)).trans hB.rbp)
    ((hcs .r15 rfl (.tail _ (.tail _ (.head _)))).trans hB.r15)
    ((hcs .r12 rfl (.tail _ (.head _))).trans hK.tk.r12) (by decide +kernel)
  refine .done _ (b234_of hpc3 hK3 fun x hx => ?_)
  have hb := hq2.1
  rw [show Memcpy.dst st1.data = F m + BitVec.ofNat 64 1216 from hMA.di, show Memcpy.src st1.data = _ from hsi,
    show Memcpy.len st1.data = 512 by show (st1.data.regs.get64 .rdx).toNat = _; rw [hMA.dx]; rfl] at hb
  have hD : (F m + BitVec.ofNat 64 1216).toNat = (F m).toNat + 1216 := f_add hpre (by decide)
  rw [fwd_sx hpre hf3 hsx3 (o := 1184 + 8 * x) rfl (by omega_only [hx]), fwd_w,
    word_of_bytesOf hb hsm1 (mapped_sub hmF2 hnF2 (by rw [hD]; omega_only []) (by rw [hD]; omega_only []))
      (by omega_only [hx]),
    BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * ((lL m t * sqA m 8).toNat + 64 * h) + 8 * x =
      8 * ((lL m t * sqA m 8).toNat + 64 * h + x) by omega]
  have e := ro_keep hpre hP (o := .sdat) (by show sqT m ≠ 2; rw [htag]; decide) hf1 hsx1
    (j := 8 * ((lL m t * sqA m 8).toNat + 64 * h + x)) (by show _ ≤ 8 * (sqA m 24).toNat; omega_only [hj, hx])
  have e2 := ro_w hpre hP (o := .sdat) (by show sqT m ≠ 2; rw [htag]; decide) hB
    (j := 8 * ((lL m t * sqA m 8).toNat + 64 * h + x)) (by show _ ≤ 8 * (sqA m 24).toNat; omega_only [hj, hx])
  dsimp only [oAt] at e e2
  rw [e, e2, blk_l htag]
  simp only [show 64 * h + 63 < (lN m t).toNat by rw [hlN]; exact hlt, hp0, ne_eq, not_false_eq_true, and_self,
    ↓reduceIte]
  rw [hlP, row_addr8, show (lL m t * sqA m 8).toNat + 64 * h + x = (lL m t * sqA m 8).toNat + (64 * h + x) by omega]

/-- **`Lanes`' block** from its row (187). -/
theorem lanesW {k : Nat} (hp : Placed code k) (hms : SpecWX Alloc.Reg (Labels.label "memset") Memset.Pre
    Memset.Wt Memset.Post)
    (hmc : SpecWX Alloc.Reg (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt Memcpy.Post) {m : MachineData} (hpre :
        Pre m) (hP : BP m)
    {t h : Nat} {d0 : DataMem} {A : Alc} (st : MachineState) (hR : R187 k m t h d0 A st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (B234 k m t h d0 A) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hK := hR.kb
  have hB := hK.tk.bd
  have hk := hB.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  let E := Env.ofMachine st.data [(F m, 5920)] (fun _ => 0) (Host.addrOf (k + 234)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by rw [rsp_fold, hB.rsp, f32]
  have hal : (F m).toNat % 2 ^ 5 = 0 := by omega_only [f0, g2, g3]
  have hm : Match E SF st.data := by match_with using [SF] [hrsp] [hal]
  have hh := h57 hP hK.tk
  have r_bx := hR.rbx
  have r_dx : st.data.regs.get64 .rdx = BitVec.ofNat 64 (lN m t).toNat := hR.rdx.trans (toN _)
  have r_ax : st.data.regs.get64 .rax = BitVec.ofNat 64 (lP m t).toNat := hR.rax.trans (toN _)
  have hN64 := (lN m t).isLt
  have hP64 := (lP m t).isLt
  ok_split w187_ok with adi asi adx asp akp aww arg bsp bkp bww brg
  walk_openWX hp w187 hwf (allWithin_box w187 w187_w (r := 0) (lo := 0) (hi := 5920) rfl (by decide) (covF hpre)) hR.pc
      hm [r_bx, r_dx, r_ax] [hh, hN64, hP64] as st1 hm1 hc1 hpc1
  · have hn : ¬64 * h + 63 < (lN m t).toNat := by leaf_only hc1 [r_bx, r_dx, r_ax] [hh, hN64, hP64]
    exact zeroedW hms hpre st hK st1 asi adx adi asp akp aww hm1 hpc1 fun x hx => by
      rw [blk_l hR.tag]
      simp only [hn, false_and, ↓reduceIte]
  · have hn : (lP m t).toNat = 0 := by leaf_only hc1 [r_bx, r_dx, r_ax] [hh, hN64, hP64]
    exact zeroedW hms hpre st hK st1 asi adx adi asp akp aww hm1 hpc1 fun x hx => by
      rw [blk_l hR.tag]
      simp only [BitVec.eq_of_toNat_eq (y := 0) hn, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
  · have hlt : 64 * h + 63 < (lN m t).toNat := by leaf_only hc1 [r_bx, r_dx, r_ax] [hh, hN64, hP64]
    have hp0 : ¬(lP m t).toNat = 0 := by leaf_only hc1 [r_bx, r_dx, r_ax] [hh, hN64, hP64]
    have hgood : rowBad (lL m t) (sqA m 8) (sqA m 24) = false := by
      cases hb : rowBad (lL m t) (sqA m 8) (sqA m 24)
      · rfl
      · unfold lN at hlt
        rw [hb] at hlt
        exact absurd hlt (by simp)
    have hlN : lN m t = sqA m 8 := by unfold lN; rw [hgood]; rfl
    have hlP : lP m t = sqA m 16 + lL m t * sqA m 8 * 8 := by unfold lP; rw [hgood]; rfl
    have hk1 := hm1.kept hwf
    have hf1 := frR hm1 hwf bww (r := 0) rfl (by decide)
    exact copiedW hp hmc hpre hP st1 (kb_stk hpre hK hf1 (sx_fr hpre (lim := []) (by decide)) (by decide +kernel)
      hk1 hm1.df ((reg_of hm1 bsp).trans ((eval_ptr rfl 32).trans (f32 m)))
      ((reg_all hm1 bkp (.tail _ (.tail _ (.head _)))).trans hB.rbp)
      ((reg_all hm1 bkp (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))).trans hB.r15)
      ((reg_all hm1 bkp (.tail _ (.tail _ (.tail _ (.head _))))).trans hK.tk.r12) (by decide +kernel))
      hpc1 hR.tag ((reg_all hm1 bkp (.head _)).trans (hR.rax.trans hlP))
      ((reg_all hm1 bkp (.tail _ (.head _))).trans hR.rbx) hgood (hlN ▸ hlt) hlN hlP
      fun e => hp0 (by rw [e]; rfl)

end

end X86.Pilot.NC35TurnBlkLanes

end
