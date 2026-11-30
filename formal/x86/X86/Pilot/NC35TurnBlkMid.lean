module

public import X86.Pilot.NC35TurnBlkHead
public import X86.Pilot.NC35TurnBlkXat
public import X86.Pilot.WhirRow
import all X86.Pilot.NC35TurnBlkWalks

/-!
# `Terms::project`'s pool task (`New_call_35`): `sequences.block`'s rows for `x_at`

From 150 (`R150`): `StackXf`'s row (`whir_lanes::row::<F64>`) to its `x_at` loop's head (165, `C165 0`), or 197
(`R197`); from 197 `FoldedXf`'s lane (`whir_lanes::row::<F128>`) to its loop's head (212, `C212 0`). The row's slice is
stored at frame 128 and 224, `64 h` at 96.
-/

namespace X86.Pilot.NC35TurnBlkMid

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyWalks X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre2
open X86.Pilot.NC35BodyPre1 X86.Pilot.NC35BodyPre3 X86.Pilot.NC35BodyPre7
open X86.Pilot.NC35TurnDefs X86.Pilot.NC35TurnKit X86.Pilot.NC35TurnBlkWalks X86.Pilot.NC35TurnBlkDefs
open X86.Pilot.NC35TurnBlkHead X86.Pilot.NC35TurnBlkCall

@[expose] public section

/-- `whir_lanes::row::<F128>`'s label. -/
def r16L : Label := X86.Code.F.Whir_lanes_row.sym

theorem eq32 {x : BitVec 64} (h : x = 0 ∨ x = 1 ∨ x = 2) :
    CmpOp.apply .eq .W32 x (BitVec.ofNat 64 1) = decide (x = 1) := by
  rcases h with rfl | rfl | rfl <;> decide

variable [XHost] [AllocModel]

/-- **`StackXf`'s loop head** (165) at word `x`: RDX `x`, R13 `8 x`; frame 96 `64 h`, 128 and 224 the row; `words`
below `x` done. -/
structure C165 (k : Nat) (m : MachineData) (t h : Nat) (d0 : DataMem) (A : Alc) (x : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 165)
  kb : KB m t h d0 A st
  tag : sqT m = 1
  lt : x < 64
  rdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 x
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (8 * x)
  w96 : fwd m st.data.dmem 96 = BitVec.ofNat 64 (64 * h)
  w128 : fwd m st.data.dmem 128 = sP m t
  w224 : fwd m st.data.dmem 224 = sN m t
  wd : ∀ y < x, fwd m st.data.dmem (1184 + 8 * y) = blk m t h y

/-- **`FoldedXf`'s start** (197): RAX and R13 the quotient and remainder, frame 96 `64 h`. -/
structure R197 (k : Nat) (m : MachineData) (t h : Nat) (d0 : DataMem) (A : Alc) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 197)
  kb : KB m t h d0 A st
  tag : sqT m = 2
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (qd m t)
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (qr m t)
  w96 : fwd m st.data.dmem 96 = BitVec.ofNat 64 (64 * h)

/-- **`FoldedXf`'s loop head** (212) at word `x`: R14 `x`, RBX `8 x`, RAX `64 h`, R13 the limb. -/
structure C212 (k : Nat) (m : MachineData) (t h : Nat) (d0 : DataMem) (A : Alc) (x : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 212)
  kb : KB m t h d0 A st
  tag : sqT m = 2
  lt : x < 64
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 x
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (8 * x)
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (64 * h)
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (qr m t)
  w96 : fwd m st.data.dmem 96 = BitVec.ofNat 64 (64 * h)
  w128 : fwd m st.data.dmem 128 = fP m t
  w224 : fwd m st.data.dmem 224 = fN m t
  wd : ∀ y < x, fwd m st.data.dmem (1184 + 8 * y) = blk m t h y

/-- **From 150**: `StackXf`'s row and its slice stored, to its loop's head; or to 197. -/
theorem from150 {k : Nat} (hp : Placed code k) (hrow : Spec (Labels.label r8L) WhirRow8.Pre WhirRow8.Post)
    {m : MachineData} (hpre : Pre m) (hP : BP m) {t h : Nat} {d0 : DataMem} {A : Alc} (st : MachineState)
    (hR : R150 k m t h d0 A st) :
    Eventually (stepX) (fun st' => C165 k m t h d0 A 0 st' ∨ R197 k m t h d0 A st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hK := hR.kb
  have hB := hK.tk.bd
  have hk := hB.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hm1, hn1⟩ := ro_map hP (o := .seqs) trivial hk
  have z1 := (hP.ro .seqs trivial).2.2.1
  dsimp only [oAt] at hm1 hn1 z1
  unfold Apart at z1
  let E := Env.ofMachine st.data [(F m, 5920), (sqP m, 32)] (fun _ => 0) (Host.addrOf (k + 161)).toBitVec
  have hwf : E.WF := by env_with [⟨hmF, hnF⟩, ⟨hm1, hn1⟩] [z1, f1, f2, g0, g1]
  have hrsp : st.data.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by rw [rsp_fold, hB.rsp, f32]
  have hal : (F m).toNat % 2 ^ 5 = 0 := by omega_only [f0, g2, g3]
  have hm : Match E S150 st.data := by
    match_with using [S150] [hrsp] [hal]
    exact alias_ld (r0 := 0) (r := 1) (o := 80) rfl hmF (by decide) rfl
      ((congrArg (word st.data.dmem) (f_g m 48)).trans hB.cst.c48)
  have rw1 : ∀ j, j + 8 ≤ 32 → E.load 1 j 8 = word m.dmem (sqP m + BitVec.ofNat 64 j) := fun j hj => by
    have e := ro_w hpre hP (o := .seqs) trivial hB hj
    dsimp only [oAt] at e
    rw [load_eq (r := 1) rfl hm1 hj, e]
  have hcnd : CmpOp.apply .eq .W32 (Sym.eval E (.reg .rcx)) (Sym.eval E (.lit 1)) = decide (sqT m = 1) := by
    show CmpOp.apply .eq .W32 (st.data.regs.get64 .rcx) (BitVec.ofNat 64 1) = _
    rw [hR.rcx, eq32 hP.tag]
  have hrbp := hB.rbp
  have hr15 := hB.r15
  have hr12 := hK.tk.r12
  ok_split w150_ok with asp akp a128 aww arg bdi bsi bdx bcx bsp bcs b128 bww brg
  walk_open hp w150 hwf hR.pc hm [] [] as st1 hm1' hc1 hpc1
  all_goals have hk1 := hm1'.kept hwf
  · -- To 197.
    have h1 : sqT m ≠ 1 := by
      have := hc1.1
      simp only [SBool.eval, hcnd, Bool.not_eq_true', decide_eq_false_iff_not] at this
      exact this
    have h2 : sqT m = 2 := by
      rcases hP.tag with e | e | e
      · exact absurd e hR.tag
      · exact absurd e h1
      · exact e
    have hf1 := frR hm1' hwf aww (r := 0) rfl (by decide)
    refine .done _ (.inr ⟨hpc1, kb_stk hpre hK hf1 (sx_fr hpre (lim := [(0, 128, 136)]) (by decide))
      (by decide +kernel) hk1 hm1'.df ((reg_of hm1' asp).trans ((eval_ptr rfl 32).trans (f32 m)))
      ((reg_all hm1' akp (.tail _ (.tail _ (.head _)))).trans hrbp)
      ((reg_all hm1' akp (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))).trans hr15)
      ((reg_all hm1' akp (.tail _ (.tail _ (.tail _ (.head _))))).trans hr12) (by decide +kernel), h2,
      (reg_all hm1' akp (.head _)).trans hR.rax,
      (reg_all hm1' akp (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))).trans hR.r13, ?_⟩)
    show word st1.data.dmem (G m + BitVec.ofNat 64 96) = _
    rw [← f_g m 96, hm1'.word hwf (r := 0) (sz := 5920) (by rw [arg]; rfl) rfl (by decide), a128]
    exact hR.rbx
  · -- `StackXf`: `whir_lanes::row`.
    have h1 : sqT m = 1 := by
      have := hc1.1
      simp only [SBool.eval, hcnd, Bool.not_eq_false', decide_eq_true_eq] at this
      exact this
    have hf1 := frR hm1' hwf bww (r := 0) rfl (by decide)
    have hsx1 := sx_fr hpre (lim := [(0, 24, 32), (0, 128, 136)]) (by decide)
    have hcf1 : CallFrame m (SA m) (svWs m) st1.data :=
      hB.cf.keep hf1 (sv_safe hpre hk fun q h => .inl (hsx1 q h).1.2) hm1'.df hk1
    have hsp1 : rspOf st1.data = F m + BitVec.ofNat 64 24 := (reg_of hm1' bsp).trans (eval_ptr rfl 24)
    obtain ⟨hmF1, hnF1⟩ := mapF hpre (hk.trans hk1)
    have hF24 : (F m + BitVec.ofNat 64 24).toNat = (F m).toNat + 24 := f_add hpre (by decide)
    have hPre : WhirRow8.Pre st1.data := by
      rw [WhirRow8.Pre, hsp1]
      exact ⟨mapped_sub hmF1 hnF1 (by rw [hF24]; omega_only []) (by rw [hF24]; omega_only []),
        by unfold NoWrap; rw [hF24]; omega_only [f2, (SA m).isLt]⟩
    have hq : qd m t ≤ seqOf m t := Nat.div_le_self _ _
    have hq62 : seqOf m t < 2 ^ 62 := by
      have := Nat.div_le_self t (nr m)
      have := hP.e62
      have := hB.hi
      unfold seqOf
      omega
    have r_di : st1.data.regs.get64 .rdi = sqA m 16 := (reg_of hm1' bdi).trans (rw1 16 (by decide))
    have r_si : st1.data.regs.get64 .rsi = sqA m 24 := (reg_of hm1' bsi).trans (rw1 24 (by decide))
    have r_dx : st1.data.regs.get64 .rdx = sqA m 8 := (reg_of hm1' bdx).trans (rw1 8 (by decide))
    have r_cx : st1.data.regs.get64 .rcx = sl m t := by
      rw [reg_of hm1' bcx]
      show BinOp.apply .add .W64 (st.data.regs.get64 .rax) (st.data.regs.get64 .rax) = _
      rw [hR.rax, addN]
      unfold sl
      congr 1
      omega
    refine CallFrame.step hcf1 hpc1 hrow hPre (X := fun _ => False)
      (fun d' hq => ⟨SameOutside.of_eq hq.2.2.1 _, hq.2.2.2⟩) (fun _ _ _ _ h => h)
      fun st2 hpc2 hsp2 hq2 hcf2 hcs2 => ?_
    have hd2 : st2.data.dmem = st1.data.dmem := hq2.2.2.1
    have hcs : ∀ q, calleeSaved q = true → st2.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
      (hcs2 q hq).trans (reg_cs hm1' bcs hq)
    have hK2 := kb_stk hpre hK (hf1.trans (SameOutside.of_eq hd2 _)) (hsx1.or (Y := fun _ => False) fun _ h => h.elim)
      (by decide +kernel) (hk1.trans hq2.2.2.2.2.1) (hq2.2.2.2.2.2.trans hm1'.df) ((rsp_back hsp1 hsp2).trans (f32 m))
      ((hcs .rbp rfl).trans hrbp) ((hcs .r15 rfl).trans hr15) ((hcs .r12 rfl).trans hr12) (by decide +kernel)
    have hax2 : st2.data.regs.get64 .rax = sP m t := by
      rw [hq2.1]; unfold WhirRow8.bad; rw [r_cx, r_dx, r_si, r_di]; rfl
    have hdx2 : st2.data.regs.get64 .rdx = sN m t := by
      rw [hq2.2.1]; unfold WhirRow8.bad; rw [r_cx, r_dx, r_si]; rfl
    have h96 : fwd m st2.data.dmem 96 = BitVec.ofNat 64 (64 * h) := by
      show word st2.data.dmem (G m + BitVec.ofNat 64 96) = _
      rw [hd2, ← f_g m 96, hm1'.word hwf (r := 0) (sz := 5920) (by rw [brg]; rfl) rfl (by decide), b128]
      exact hR.rbx
    -- 161: the slice stored.
    obtain ⟨hmF2, hnF2⟩ := mapF hpre ((hk.trans hk1).trans hq2.2.2.2.2.1)
    let E2 := Env.ofMachine st2.data [(F m, 5920)] (fun _ => 0) 0
    have hwf2 : E2.WF := Env.wf_of ⟨⟨hmF2, hnF2⟩, trivial⟩ (List.pairwise_singleton _ _)
    have hsp2' : st2.data.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by rw [rsp_fold, rsp_back hsp1 hsp2]
    have hm2 : Match E2 SF st2.data := by match_with using [SF] [hsp2'] [hal]
    ok_split w161_ok with cdx c13 csp ckp c160 c256 cww crg
    walk_open hp w161 hwf2 hpc2 hm2 [] [] as st3 hm3 hc3 hpc3
    have hf3 := frR hm3 hwf2 cww (r := 0) rfl (by decide)
    have hsx3 := sx_fr hpre (lim := [(0, 160, 168), (0, 256, 264)]) (by decide)
    refine .done _ (.inl ⟨hpc3, kb_stk hpre hK2 hf3 hsx3 (by decide +kernel) (hm3.kept hwf2) hm3.df
      ((reg_of hm3 csp).trans ((eval_ptr rfl 32).trans (f32 m))) ((reg_all hm3 ckp (.head _)).trans hK2.tk.bd.rbp)
      ((reg_all hm3 ckp (.tail _ (.tail _ (.head _)))).trans hK2.tk.bd.r15)
      ((reg_all hm3 ckp (.tail _ (.head _))).trans hK2.tk.r12) (by decide +kernel), h1, by decide,
      (reg_of hm3 cdx).trans rfl, (reg_of hm3 c13).trans rfl,
      (fwd_sx hpre hf3 hsx3 (o := 96) (by decide) (by decide)).trans h96, ?_, ?_,
      fun y hy => absurd hy (Nat.not_lt_zero _)⟩)
    · show word st3.data.dmem (G m + BitVec.ofNat 64 128) = _
      rw [← f_g m 128, hm3.word hwf2 (r := 0) (sz := 5920) (by rw [crg]; rfl) rfl (by decide), c160]
      exact hax2
    · show word st3.data.dmem (G m + BitVec.ofNat 64 224) = _
      rw [← f_g m 224, hm3.word hwf2 (r := 0) (sz := 5920) (by rw [crg]; rfl) rfl (by decide), c256]
      exact hdx2

end

end X86.Pilot.NC35TurnBlkMid
