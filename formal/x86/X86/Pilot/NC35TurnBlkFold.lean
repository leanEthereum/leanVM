module

public import X86.Pilot.NC35TurnBlkStack
import all X86.Pilot.NC35TurnBlkWalks

/-!
# `Terms::project`'s pool task (`New_call_35`): `FoldedXf`'s `x_at` loop

A turn: from the head (212) `x_at(lane, 64 h + x)` (`xmul::x_at::<F128>`), its limbs at frame 1696, limb `j` picked
(223, `turn212a`); stored at `words[x]` (the walk from 223, whose region is that word), to the next turn or past the
64th to 234 (`turn212b`). The loop (`loop212`).
-/

namespace X86.Pilot.NC35TurnBlkFold

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyWalks X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre2
open X86.Pilot.NC35BodyPre1 X86.Pilot.NC35BodyPre3 X86.Pilot.NC35BodyPre7
open X86.Pilot.NC35TurnDefs X86.Pilot.NC35TurnKit X86.Pilot.NC35TurnBlkWalks X86.Pilot.NC35TurnBlkDefs
open X86.Pilot.NC35TurnBlkHead X86.Pilot.NC35TurnBlkCall X86.Pilot.NC35TurnBlkXat X86.Pilot.NC35TurnBlkMid
open X86.Pilot.NC35TurnBlkStack

@[expose] public section

/-- `xmul::x_at::<F128>`'s label. -/
def xa2L : Label := X86.Code.F.Xmul_x_at.sym

variable [XHost] [AllocModel]

/-- **Limb `j` picked** (223): RAX `words[x]`'s value, R14 `x + 1`. -/
structure D223 (k : Nat) (m : MachineData) (t h : Nat) (d0 : DataMem) (A : Alc) (x : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 223)
  kb : KB m t h d0 A st
  tag : sqT m = 2
  lt : x < 64
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (x + 1)
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (8 * x)
  rax : st.data.regs.get64 .rax = blk m t h x
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (qr m t)
  w96 : fwd m st.data.dmem 96 = BitVec.ofNat 64 (64 * h)
  w128 : fwd m st.data.dmem 128 = fP m t
  w224 : fwd m st.data.dmem 224 = fN m t
  wd : ∀ y < x, fwd m st.data.dmem (1184 + 8 * y) = blk m t h y

/-- The limb's index below 2. -/
theorem qr2 {m : MachineData} (hP : BP m) (t : Nat) : qr m t < 2 := by
  have hs : 0 < (sW m).toNat := by rcases hP.s12 with e | e <;> rw [e] <;> decide
  have h := Nat.mod_lt (seqOf m t) hs
  have : (sW m).toNat ≤ 2 := by rcases hP.s12 with e | e <;> rw [e] <;> decide
  unfold qr
  omega

/-- **`x_at` and the limb.** -/
theorem turn212a {k : Nat} (hp : Placed code k) (hxa : Spec (Labels.label xa2L) XmulXAtF128.Pre XmulXAtF128.Post)
    {m : MachineData} (hpre : Pre m) (hP : BP m) {t h : Nat} {d0 : DataMem} {A : Alc} {x : Nat} (st : MachineState)
    (hC : C212 k m t h d0 A x st) : Eventually (stepX) (D223 k m t h d0 A x) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hK := hC.kb
  have hB := hK.tk.bd
  have hk := hB.cf.kept
  have hx := hC.lt
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  let E := Env.ofMachine st.data [(F m, 5920)] (fun _ => 0) (Host.addrOf (k + 217)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by rw [rsp_fold, hB.rsp, f32]
  have hal : (F m).toNat % 2 ^ 5 = 0 := by omega_only [f0, g2, g3]
  have hm : Match E SF st.data := by match_with using [SF] [hrsp] [hal]
  have ld : ∀ o, o + 8 ≤ 5888 → E.load 0 (o + 32) 8 = fwd m st.data.dmem o := fun o ho => by
    unfold fwd; rw [load_eq (r := 0) rfl hmF (by omega_only [ho]), f_g]
  have hco : Ob.ok m .coefs := hC.tag
  have hrw := sl_f (t := t) (hP.xr.2 hC.tag)
  ok_split w212_ok with adx adi asi asp acs aww arg
  walk_open hp w212 hwf hC.pc hm [] [] as st1 hm1 hc1 hpc1
  have hk1 := hm1.kept hwf
  have hf1 := frR hm1 hwf aww (r := 0) rfl (by decide)
  have hsx1 := sx_fr hpre (lim := [(0, 24, 32)]) (by decide)
  have hcf1 := hB.cf.keep hf1 (sv_safe hpre hk fun q h => .inl (hsx1 q h).1.2) hm1.df hk1
  have hsp1 : rspOf st1.data = F m + BitVec.ofNat 64 24 := (reg_of hm1 asp).trans (eval_ptr rfl 24)
  have r_di : st1.data.regs.get64 .rdi = fP m t := (reg_of hm1 adi).trans ((ld 128 (by decide)).trans hC.w128)
  have r_si : st1.data.regs.get64 .rsi = fN m t := (reg_of hm1 asi).trans ((ld 224 (by decide)).trans hC.w224)
  have r_dx : st1.data.regs.get64 .rdx = BitVec.ofNat 64 (64 * h + x) := by
    rw [reg_of hm1 adx]
    show BinOp.apply .add .W64 (st.data.regs.get64 .r14) (st.data.regs.get64 .rax) = _
    rw [hC.r14, hC.rax, addN, Nat.add_comm]
  -- The callee's frame: the 120 bytes below its return address.
  have hF24 : (F m + BitVec.ofNat 64 24).toNat = (F m).toNat + 24 := f_add hpre (by decide)
  have hSl := (SA m).isLt
  have hBt : (XmulXAtF128.B st1.data).toNat = (F m).toNat - 96 := by
    unfold XmulXAtF128.B
    rw [BitVec.toNat_sub, hsp1, hF24, BitVec.toNat_ofNat]
    omega_only [f1, f2, hSl]
  have hsxB : SX m [] (InRange (XmulXAtF128.B st1.data) 120) := fun q hq => by
    rw [inRange_iff (by omega_only [hBt, f1, f2, hSl]), hBt] at hq
    exact ⟨⟨by omega_only [hq, f1], by omega_only [hq, f2]⟩, .inr (.inl (by omega_only [hq, f0, g3]))⟩
  refine CallFrame.step hcf1 hpc1 hxa (xa2_pre hpre hP hco (by decide) hrw (hk.trans hk1) hsp1 r_di
      (by rw [r_si])) (fun d' hq => ⟨hq.2.2.1, hq.2.2.2⟩)
    (sv_safe hpre (hk.trans hk1) fun q h => .inl (hsxB q h).1.2) fun st2 hpc2 hsp2 hq2 hcf2 hcs2 => ?_
  have hk2 : Kept st1.data.dmem st2.data.dmem := hq2.2.2.2.2.1
  have hv : XmulXAtF128.xAt2 st1.data.dmem (fP m t) (fN m t).toNat XmulXAt.T (BitVec.ofNat 64 (64 * h + x)) =
      XmulXAtF128.xAt2 m.dmem (fP m t) (fN m t).toNat XmulXAt.T (BitVec.ofNat 64 (64 * h + x)) :=
    xa2_val hpre hP hco hrw hB hf1 hsx1 _
  have hax2 : st2.data.regs.get64 .rax =
      (XmulXAtF128.xAt2 m.dmem (fP m t) (fN m t).toNat XmulXAt.T (BitVec.ofNat 64 (64 * h + x))).1 := by
    rw [hq2.1, ← hv]
    show (XmulXAtF128.xAt2 st1.data.dmem (st1.data.regs.get64 .rdi) (st1.data.regs.get64 .rsi).toNat XmulXAt.T
      (st1.data.regs.get64 .rdx)).1 = _
    rw [r_di, r_si, r_dx]
  have hdx2 : st2.data.regs.get64 .rdx =
      (XmulXAtF128.xAt2 m.dmem (fP m t) (fN m t).toNat XmulXAt.T (BitVec.ofNat 64 (64 * h + x))).2 := by
    rw [hq2.2.1, ← hv]
    show (XmulXAtF128.xAt2 st1.data.dmem (st1.data.regs.get64 .rdi) (st1.data.regs.get64 .rsi).toNat XmulXAt.T
      (st1.data.regs.get64 .rdx)).2 = _
    rw [r_di, r_si, r_dx]
  have hcs : ∀ q, calleeSaved q = true → st2.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    (hcs2 q hq).trans (reg_cs hm1 acs hq)
  have hfa2 := hf1.trans hq2.2.2.1
  have hsxa2 := (hsx1.mono (lim' := [(0, 0)]) (by decide)).or (hsxB.mono (by decide))
  -- 217: the limb.
  have hk02 := (hk.trans hk1).trans hk2
  obtain ⟨hmF2, hnF2⟩ := mapF hpre hk02
  let E2 := Env.ofMachine st2.data [(F m, 5920)] (fun _ => 0) 0
  have hwf2 : E2.WF := Env.wf_of ⟨⟨hmF2, hnF2⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hsp2' : st2.data.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by rw [rsp_fold, rsp_back hsp1 hsp2]
  have hq2' := qr2 hP t
  have r_132 : st2.data.regs.get64 .r13 = BitVec.ofNat 64 (qr m t) := (hcs .r13 rfl).trans hC.r13
  have hm2 : Match E2 S217 st2.data := by
    match_with using [S217, SF] [hsp2'] [hal]
    show (st2.data.regs.get64 .r13).toNat < 2
    rw [r_132, BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hq2'
  ok_split w217_ok with bax b14 bsp bkp bww brg
  walk_open hp w217 hwf2 hpc2 hm2 [r_132] [hq2'] as st3 hm3 hc3 hpc3
  have hf3 := frR hm3 hwf2 bww (r := 0) rfl (by decide)
  have hsx3 := sx_fr hpre (lim := [(0, 1728, 1744)]) (by decide)
  have hfa := hfa2.trans hf3
  have hsxa := (hsxa2.mono (lim' := [(0, 0), (1696, 1712)]) (by decide)).or (hsx3.mono (by decide))
  have r_bp3 : st3.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40 :=
    (reg_all hm3 bkp (q := .rbp) (by simp)).trans ((hcs .rbp rfl).trans hB.rbp)
  have r_153 : st3.data.regs.get64 .r15 = G m + BitVec.ofNat 64 544 :=
    (reg_all hm3 bkp (q := .r15) (by simp)).trans ((hcs .r15 rfl).trans hB.r15)
  have r_123 : st3.data.regs.get64 .r12 = BitVec.ofNat 64 h :=
    (reg_all hm3 bkp (q := .r12) (by simp)).trans ((hcs .r12 rfl).trans hK.tk.r12)
  have hK3 := kb_stk hpre hK hfa hsxa (by decide +kernel) (((hk1.trans hk2)).trans (hm3.kept hwf2))
    (hm3.df.trans (hq2.2.2.2.2.2.trans hm1.df)) ((reg_of hm3 bsp).trans ((eval_ptr rfl 32).trans (f32 m)))
    r_bp3 r_153 r_123 (by decide +kernel)
  have kw : ∀ o, (o + 8 ≤ 1696 ∨ (1712 ≤ o ∧ o + 8 ≤ 5888)) →
      fwd m st3.data.dmem o = fwd m st.data.dmem o :=
    fun o ho => fwd_sx hpre hfa hsxa (o := o) (by
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      omega_only [ho]) (by omega_only [ho])
  refine .done _ ⟨hpc3, hK3, hC.tag, hx, ?_,
    (reg_all hm3 bkp (q := .rbx) (by simp)).trans ((hcs .rbx rfl).trans hC.rbx),
    ?_, (reg_all hm3 bkp (q := .r13) (by simp)).trans r_132, (kw 96 (by decide)).trans hC.w96,
    (kw 128 (by decide)).trans hC.w128, (kw 224 (by decide)).trans hC.w224, fun y hy => ?_⟩
  · rw [reg_of hm3 b14]
    show BinOp.apply .add .W64 (st2.data.regs.get64 .r14) (BitVec.ofNat 64 1) = _
    rw [hcs .r14 rfl, hC.r14, addN]
  · rw [reg_of hm3 bax, blk_f hC.tag]
    show (if CmpOp.apply .eq .W64 (st2.data.regs.get64 .r13) (BitVec.ofNat 64 0) = true then
      st2.data.regs.get64 .rax else st2.data.regs.get64 .rdx) = _
    rw [r_132, hax2, hdx2]
    by_cases hj : qr m t = 0
    · simp only [hj, ↓reduceIte]
      rfl
    · have : CmpOp.apply .eq .W64 (BitVec.ofNat 64 (qr m t)) (BitVec.ofNat 64 0) = false := by
        have h1 : qr m t = 1 := by omega_only [hj, hq2']
        rw [h1]
        rfl
      simp only [this, hj, Bool.false_eq_true, ↓reduceIte]
  · rw [kw (1184 + 8 * y) (by omega_only [hy, hx])]; exact hC.wd y hy

/-- **`words[x]` stored**, on to the next turn or 234. -/
theorem turn212b {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {t h : Nat} {d0 : DataMem}
    {A : Alc} {x : Nat} (st : MachineState) (hD : D223 k m t h d0 A x st) :
    Eventually (stepX) (fun st' => C212 k m t h d0 A (x + 1) st' ∨ B234 k m t h d0 A st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hK := hD.kb
  have hB := hK.tk.bd
  have hk := hB.cf.kept
  have hx := hD.lt
  obtain ⟨hmW, hnW⟩ := mapG hpre hk (o := 1184 + 8 * x) (n := 8) (by omega_only [hx])
  let E := Env.ofMachine st.data [(G m + BitVec.ofNat 64 (1184 + 8 * x), 8)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmW, hnW⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E S223 st.data := by
    match_with using [S223] [] []
    show BinOp.apply .add .W64 (BinOp.apply .add .W64 (st.data.regs.get64 .rsp) (st.data.regs.get64 .rbx))
      (BitVec.ofNat 64 1184) = E.base 0 + BitVec.ofInt 64 0
    rw [Env.base_eq rfl, rsp_fold, hB.rsp, hD.rbx, show BitVec.ofInt 64 0 = BitVec.ofNat 64 0 by decide,
      BitVec.add_zero]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm (8 * x)]
  ok_split w223_ok with akp a0 aww arg
  walk_open hp w223 hwf hD.pc hm [] [] as st1 hm1 hc1 hpc1
  have hk1 := hm1.kept hwf
  have hf1 := frR hm1 hwf aww (r := 0) rfl (by decide)
  have hthis : fwd m st1.data.dmem (1184 + 8 * x) = blk m t h x :=
    (fwd_this hm1 hwf (by rw [arg]; rfl) rfl a0).trans hD.rax
  have r1 : ∀ q ∈ [Reg64.rax, .rsp, .rbx, .rbp, .r12, .r13, .r14, .r15],
      st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq => reg_all hm1 akp hq
  have hK1 := kb_stk hpre hK hf1 (sx_word hpre hx) (by decide +kernel) hk1 hm1.df
    ((r1 .rsp (by simp)).trans hB.rsp) ((r1 .rbp (by simp)).trans hB.rbp) ((r1 .r15 (by simp)).trans hB.r15)
    ((r1 .r12 (by simp)).trans hK.tk.r12) (by decide +kernel)
  have kw : ∀ o, o + 8 ≤ 1184 → fwd m st1.data.dmem o = fwd m st.data.dmem o := fun o ho =>
    fwd_sx hpre hf1 (sx_word hpre hx) (o := o) (by
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq]
      omega_only [ho]) (by omega_only [ho])
  -- 224: on.
  obtain ⟨hmF, hnF⟩ := mapF hpre (hk.trans hk1)
  let E2 := Env.ofMachine st1.data [(F m, 5920)] (fun _ => 0) 0
  have hwf2 : E2.WF := Env.wf_of ⟨⟨hmF, hnF⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st1.data.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by
    rw [r1 .rsp (by simp), rsp_fold, hB.rsp, f32]
  have hal : (F m).toNat % 2 ^ 5 = 0 := by omega_only [f0, g2, g3]
  have hm2 : Match E2 SF st1.data := by match_with using [SF] [hrsp] [hal]
  have r_bx1 : st1.data.regs.get64 .rbx = BitVec.ofNat 64 (8 * x) := (r1 .rbx (by simp)).trans hD.rbx
  have l128 : E2.load 0 128 8 = BitVec.ofNat 64 (64 * h) := by
    rw [load_eq (r := 0) (off := 128) rfl hmF (by decide),
      show F m + BitVec.ofNat 64 128 = G m + BitVec.ofNat 64 96 from f_g m 96]
    exact (kw 96 (by decide)).trans hD.w96
  ok_split w224_ok with bax bbx bsp bkp bww brg
  walk_open hp w224 hwf2 hpc1 hm2 [r_bx1] [hx] as st2 hm3 hc3 hpc3
  all_goals have hf3 := frR hm3 hwf2 bww (r := 0) rfl (by decide)
  all_goals have hsx3 := sx_fr hpre (lim := []) (by decide)
  all_goals have hK2 := kb_stk hpre hK1 hf3 hsx3 (by decide +kernel) (hm3.kept hwf2) hm3.df
                  ((reg_of hm3 bsp).trans ((eval_ptr rfl 32).trans (f32 m)))
                  ((reg_all hm3 bkp (q := .rbp) (by simp)).trans hK1.tk.bd.rbp)
                  ((reg_all hm3 bkp (q := .r15) (by simp)).trans hK1.tk.bd.r15)
                  ((reg_all hm3 bkp (q := .r12) (by simp)).trans hK1.tk.r12) (by decide +kernel)
  all_goals have kw3 : ∀ o, o + 8 ≤ 5888 → fwd m st2.data.dmem o = fwd m st1.data.dmem o := fun o ho =>
                  fwd_sx hpre hf3 hsx3 (o := o) rfl ho
  all_goals have hwds : ∀ y < x + 1, fwd m st2.data.dmem (1184 + 8 * y) = blk m t h y := fun y hy => by
                  rw [kw3 _ (by omega_only [hy, hx])]
                  by_cases hyx : y < x
                  · rw [fwd_other hpre hx (by omega_only [hy, hx]) (by omega_only [hyx]) hf1]; exact hD.wd y hyx
                  · rw [show y = x by omega_only [hy, hyx]]; exact hthis
  · -- On to `x + 1`.
    have hlt : x + 1 < 64 := by leaf_only hc3 [r_bx1] [hx]
    refine .done _ (.inl ⟨hpc3, hK2, hD.tag, hlt, (reg_all hm3 bkp (q := .r14) (by simp)).trans
      ((r1 .r14 (by simp)).trans hD.r14), ?_, (reg_of hm3 bax).trans l128,
      (reg_all hm3 bkp (q := .r13) (by simp)).trans ((r1 .r13 (by simp)).trans hD.r13),
      (kw3 96 (by decide)).trans ((kw 96 (by decide)).trans hD.w96),
      (kw3 128 (by decide)).trans ((kw 128 (by decide)).trans hD.w128),
      (kw3 224 (by decide)).trans ((kw 224 (by decide)).trans hD.w224), hwds⟩)
    rw [reg_of hm3 bbx]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (st1.data.regs.get64 .rbx) = _
    rw [r_bx1, addN]
    congr 1
    omega
  · -- Past the last word: 234.
    have heq : x = 63 := by leaf_only hc3 [r_bx1] [hx]
    subst heq
    exact .done _ (.inr (b234_of hpc3 hK2 hwds))

/-- **`FoldedXf`'s loop**: from word `x`'s head to the block built. -/
theorem loop212 {k : Nat} (hp : Placed code k) (hxa : Spec (Labels.label xa2L) XmulXAtF128.Pre XmulXAtF128.Post)
    {m : MachineData} (hpre : Pre m) (hP : BP m) {t h : Nat} {d0 : DataMem} {A : Alc} {x : Nat} (st : MachineState)
    (hC : C212 k m t h d0 A x st) : Eventually (stepX) (B234 k m t h d0 A) st :=
  Sym.loop (Q := B234 k m t h d0 A) (fun n st => ∃ x, n = 64 - x ∧ C212 k m t h d0 A x st)
    (fun _ st ⟨x, hn, hC⟩ => Eventually.bind (turn212a hp hxa hpre hP st hC) fun st1 hD =>
      Eventually.mono (turn212b hp hpre st1 hD) fun st' h' =>
        h'.elim (fun h' => .inr ⟨_, by have := hC.lt; have := h'.lt; omega, x + 1, rfl, h'⟩) .inl)
    ⟨x, rfl, hC⟩

end

end X86.Pilot.NC35TurnBlkFold
