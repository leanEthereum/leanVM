module

public import X86.Pilot.NC35TurnBlkMid
import all X86.Pilot.NC35TurnBlkWalks

/-!
# `Terms::project`'s pool task (`New_call_35`): `StackXf`'s `x_at` loop

A turn (165, `turn165`): `x_at(row, 64 h + x)` (`xmul::x_at::<F64>`), stored at `words[x]` (the walk from 172, whose
region is that word), to the next turn or past the 64th to 234. The loop (`loop165`).
-/

namespace X86.Pilot.NC35TurnBlkStack

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyWalks X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre2
open X86.Pilot.NC35BodyPre1 X86.Pilot.NC35BodyPre3 X86.Pilot.NC35BodyPre7
open X86.Pilot.NC35TurnDefs X86.Pilot.NC35TurnKit X86.Pilot.NC35TurnBlkWalks X86.Pilot.NC35TurnBlkDefs
open X86.Pilot.NC35TurnBlkHead X86.Pilot.NC35TurnBlkCall X86.Pilot.NC35TurnBlkXat X86.Pilot.NC35TurnBlkMid

@[expose] public section

/-- `xmul::x_at::<F64>`'s label. -/
def xaL : Label := X86.Code.F.Xmul_x_at_2.sym

variable [XHost] [AllocModel]

omit [XHost] in
/-- **`words[x]`'s store**: a walk whose region 0 is the word at `G + 1184 + 8 x` changes only it. -/
theorem sx_word {m : MachineData} (hpre : Pre m) {x : Nat} (hx : x < 64) :
    SX m [(1184, 1696)] (fun q => ∃ p ∈ [(0, 0, 8)],
      (G m + BitVec.ofNat 64 (1184 + 8 * x)).toNat + p.2.1 ≤ q.toNat ∧
      q.toNat < (G m + BitVec.ofNat 64 (1184 + 8 * x)).toNat + p.2.2) := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  intro q ⟨p, hp, a, b⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst hp
  rw [g_add hpre (by omega_only [hx])] at a b
  exact ⟨⟨by omega_only [a, g3], by omega_only [b, g4, hx]⟩,
    .inl ⟨(1184, 1696), .head _, by omega_only [a], by omega_only [b, hx]⟩⟩

omit [XHost] in
/-- A word of `words` other than `x` through `words[x]`'s store. -/
theorem fwd_other {m : MachineData} (hpre : Pre m) {d d' : DataMem} {x y : Nat} (hx : x < 64) (hy : y < 64)
    (hxy : y ≠ x) (hf : SameOutside d d' (fun q => ∃ p ∈ [(0, 0, 8)],
      (G m + BitVec.ofNat 64 (1184 + 8 * x)).toNat + p.2.1 ≤ q.toNat ∧
      q.toNat < (G m + BitVec.ofNat 64 (1184 + 8 * x)).toNat + p.2.2)) :
    fwd m d' (1184 + 8 * y) = fwd m d (1184 + 8 * y) := by
  refine fwd_win hpre hf (lim := [(1184 + 8 * x, 1192 + 8 * x)]) (fun q ⟨p, hp, a, b⟩ => ?_) (fun w hw => ?_)
    (by omega_only [hy]) (Nat.le_refl _) (Nat.le_refl _)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    rw [g_add hpre (by omega_only [hx])] at a b
    exact .inl ⟨_, .head _, by omega_only [a], by omega_only [b]⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw
    omega_only [hxy]

omit [AllocModel] in
/-- `words[x]` the walk's stored word. -/
theorem fwd_this {m : MachineData} {x : Nat} {E : Env} {S : SState} {d : MachineData}
    (hm : Match E S d) (hwf : E.WF) (hr : S.regions[0]? = some 8)
    (hb : E.regions[0]? = some (G m + BitVec.ofNat 64 (1184 + 8 * x), 8)) {v : Sym} (hv : loadSym S.mem 0 0 8 = v) :
    fwd m d.dmem (1184 + 8 * x) = v.eval E := by
  have := hm.word hwf (r := 0) (o := 0) hr hb (by decide)
  rwa [BitVec.add_zero, hv] at this

/-- **A turn of `StackXf`'s loop.** -/
theorem turn165 {k : Nat} (hp : Placed code k) (hxa : Spec (Labels.label xaL) XmulXAt.Pre XmulXAt.Post)
    {m : MachineData} (hpre : Pre m) (hP : BP m) {t h : Nat} {d0 : DataMem} {A : Alc} {x : Nat} (st : MachineState)
    (hC : C165 k m t h d0 A x st) :
    Eventually (stepX) (fun st' => C165 k m t h d0 A (x + 1) st' ∨ B234 k m t h d0 A st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hK := hC.kb
  have hB := hK.tk.bd
  have hk := hB.cf.kept
  have hx := hC.lt
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  let E := Env.ofMachine st.data [(F m, 5920)] (fun _ => 0) (Host.addrOf (k + 172)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by rw [rsp_fold, hB.rsp, f32]
  have hal : (F m).toNat % 2 ^ 5 = 0 := by omega_only [f0, g2, g3]
  have hm : Match E SF st.data := by match_with using [SF] [hrsp] [hal]
  have ld : ∀ o, o + 8 ≤ 5888 → E.load 0 (o + 32) 8 = fwd m st.data.dmem o := fun o ho => by
    unfold fwd; rw [load_eq (r := 0) rfl hmF (by omega_only [ho]), f_g]
  have hsd : Ob.ok m .sdat := by show sqT m ≠ 2; rw [hC.tag]; decide
  have hrw := sl_s (t := t) (hP.xr.1 hC.tag)
  ok_split w165_ok with abx a14 adx adi asi asp akp aww arg
  walk_open hp w165 hwf hC.pc hm [] [] as st1 hm1 hc1 hpc1
  have hk1 := hm1.kept hwf
  have hf1 := frR hm1 hwf aww (r := 0) rfl (by decide)
  have hsx1 := sx_fr hpre (lim := [(0, 24, 32)]) (by decide)
  have hcf1 := hB.cf.keep hf1 (sv_safe hpre hk fun q h => .inl (hsx1 q h).1.2) hm1.df hk1
  have hsp1 : rspOf st1.data = F m + BitVec.ofNat 64 24 := (reg_of hm1 asp).trans (eval_ptr rfl 24)
  have r_di : st1.data.regs.get64 .rdi = sP m t := (reg_of hm1 adi).trans ((ld 128 (by decide)).trans hC.w128)
  have r_si : st1.data.regs.get64 .rsi = sN m t := (reg_of hm1 asi).trans ((ld 224 (by decide)).trans hC.w224)
  have r_dx : st1.data.regs.get64 .rdx = BitVec.ofNat 64 (64 * h + x) := by
    rw [reg_of hm1 adx]
    show BinOp.apply .add .W64 (E.load 0 128 8) (st.data.regs.get64 .rdx) = _
    rw [ld 96 (by decide), hC.w96, hC.rdx, addN]
  refine CallFrame.step hcf1 hpc1 hxa (xa_pre hpre hP hsd (by decide) hrw (hk.trans hk1) hsp1 r_di
      (by rw [r_si])) (X := fun _ => False)
    (fun d' hq => ⟨SameOutside.of_eq hq.2.1 _, hq.2.2⟩) (fun _ _ _ _ h => h)
    fun st2 hpc2 hsp2 hq2 hcf2 hcs2 => ?_
  have hd2 : st2.data.dmem = st1.data.dmem := hq2.2.1
  have hk2 : Kept st1.data.dmem st2.data.dmem := hq2.2.2.2.1
  have hval : st2.data.regs.get64 .rax = blk m t h x := by
    rw [hq2.1]
    show XmulXAt.xAt st1.data.dmem (st1.data.regs.get64 .rdi) (st1.data.regs.get64 .rsi).toNat XmulXAt.T
      (st1.data.regs.get64 .rdx) = _
    rw [r_di, r_si, r_dx, xa_val hpre hP hsd hrw hB hf1 hsx1, blk_s hC.tag]
  have hcs : ∀ q ∈ [Reg64.rbp, .r12, .r13, .r15], st2.data.regs.get64 q = st.data.regs.get64 q := fun q hq => by
    have hc : calleeSaved q = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> rfl
    exact (hcs2 q hc).trans (reg_all hm1 akp hq)
  have r_sp2 : st2.data.regs.get64 .rsp = G m := by rw [rsp_fold, rsp_back hsp1 hsp2, f32]
  have r_132 : st2.data.regs.get64 .r13 = BitVec.ofNat 64 (8 * x) := (hcs .r13 (by simp)).trans hC.r13
  have r_bx2 : st2.data.regs.get64 .rbx = BitVec.ofNat 64 (8 * x + 8) := by
    rw [hcs2 .rbx rfl, reg_of hm1 abx]
    show BinOp.apply .add .W64 (st.data.regs.get64 .r13) (BitVec.ofNat 64 8) = _
    rw [hC.r13, addN]
  have r_142 : st2.data.regs.get64 .r14 = BitVec.ofNat 64 (x + 1) := by
    rw [hcs2 .r14 rfl, reg_of hm1 a14]
    show BinOp.apply .add .W64 (st.data.regs.get64 .rdx) (BitVec.ofNat 64 1) = _
    rw [hC.rdx, addN]
  -- 172: `words[x]`.
  have hk02 := (hk.trans hk1).trans hk2
  obtain ⟨hmW, hnW⟩ := mapG hpre hk02 (o := 1184 + 8 * x) (n := 8) (by omega_only [hx])
  let E2 := Env.ofMachine st2.data [(G m + BitVec.ofNat 64 (1184 + 8 * x), 8)] (fun _ => 0) 0
  have hwf2 : E2.WF := Env.wf_of ⟨⟨hmW, hnW⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm2 : Match E2 S172 st2.data := by
    match_with using [S172] [] []
    show BinOp.apply .add .W64 (BinOp.apply .add .W64 (st2.data.regs.get64 .rsp) (st2.data.regs.get64 .r13))
      (BitVec.ofNat 64 1184) = E2.base 0 + BitVec.ofInt 64 0
    rw [Env.base_eq rfl, r_sp2, r_132, show BitVec.ofInt 64 0 = BitVec.ofNat 64 0 by decide, BitVec.add_zero]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm (8 * x)]
  ok_split w172_ok with bdx b13 bkp b0 bww brg
  walk_open hp w172 hwf2 hpc2 hm2 [r_bx2] [hx] as st3 hm3 hc3 hpc3
  all_goals have hk3 := hm3.kept hwf2
  all_goals have hf3 := frR hm3 hwf2 bww (r := 0) rfl (by decide)
  all_goals have hfa := (hf1.trans (SameOutside.of_eq hd2 (fun _ => False))).trans hf3
  all_goals have hsxa := ((hsx1.or (Y := fun _ => False) fun _ h => h.elim).mono
              (lim' := [(0, 0), (1184, 1696)]) (by decide)).or (sx_word hpre hx |>.mono (by decide))
  all_goals have r_bp3 : st3.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40 :=
              (reg_all hm3 bkp (q := .rbp) (by simp)).trans ((hcs .rbp (by simp)).trans hB.rbp)
  all_goals have r_153 : st3.data.regs.get64 .r15 = G m + BitVec.ofNat 64 544 :=
              (reg_all hm3 bkp (q := .r15) (by simp)).trans ((hcs .r15 (by simp)).trans hB.r15)
  all_goals have r_123 : st3.data.regs.get64 .r12 = BitVec.ofNat 64 h :=
              (reg_all hm3 bkp (q := .r12) (by simp)).trans ((hcs .r12 (by simp)).trans hK.tk.r12)
  all_goals have hK3 := kb_stk hpre hK hfa hsxa (by decide +kernel) ((hk1.trans hk2).trans hk3)
              (hm3.df.trans (hq2.2.2.2.2.trans hm1.df))
              ((reg_all hm3 bkp (.head _)).trans r_sp2) r_bp3 r_153 r_123 (by decide +kernel)
  all_goals have hthis : fwd m st3.data.dmem (1184 + 8 * x) = blk m t h x :=
              (fwd_this hm3 hwf2 (by rw [brg]; rfl) rfl b0).trans hval
  all_goals have hold : ∀ y < x, fwd m st3.data.dmem (1184 + 8 * y) = blk m t h y := fun y hy => by
              rw [fwd_other hpre hx (by omega_only [hy, hx]) (by omega_only [hy]) hf3, hd2,
              fwd_sx hpre hf1 hsx1 (o := 1184 + 8 * y) rfl (by omega_only [hy, hx])]
              exact hC.wd y hy
  all_goals have hwds : ∀ y < x + 1, fwd m st3.data.dmem (1184 + 8 * y) = blk m t h y := fun y hy => by
              by_cases hyx : y < x
              · exact hold y hyx
              · rw [show y = x by omega_only [hy, hyx]]; exact hthis
  · -- On to `x + 1`.
    have hlt : x + 1 < 64 := by leaf_only hc3 [r_bx2] [hx]
    refine .done _ (.inl ⟨hpc3, hK3, hC.tag, hlt, (reg_of hm3 bdx).trans r_142,
      (reg_of hm3 b13).trans (r_bx2.trans (by congr 1)), ?_, ?_, ?_, hwds⟩)
    · rw [fwd_sx hpre hfa hsxa (o := 96) (by decide) (by decide)]; exact hC.w96
    · rw [fwd_sx hpre hfa hsxa (o := 128) (by decide) (by decide)]; exact hC.w128
    · rw [fwd_sx hpre hfa hsxa (o := 224) (by decide) (by decide)]; exact hC.w224
  · -- Past the last word: 234.
    have heq : x = 63 := by leaf_only hc3 [r_bx2] [hx]
    subst heq
    exact .done _ (.inr (b234_of hpc3 hK3 hwds))

/-- **`StackXf`'s loop**: from word `x`'s head to the block built. -/
theorem loop165 {k : Nat} (hp : Placed code k) (hxa : Spec (Labels.label xaL) XmulXAt.Pre XmulXAt.Post)
    {m : MachineData} (hpre : Pre m) (hP : BP m) {t h : Nat} {d0 : DataMem} {A : Alc} {x : Nat} (st : MachineState)
    (hC : C165 k m t h d0 A x st) : Eventually (stepX) (B234 k m t h d0 A) st :=
  Sym.loop (Q := B234 k m t h d0 A) (fun n st => ∃ x, n = 64 - x ∧ C165 k m t h d0 A x st)
    (fun _ st ⟨x, hn, hC⟩ => Eventually.mono (turn165 hp hxa hpre hP st hC) fun st' h' =>
      h'.elim (fun h' => .inr ⟨_, by have := hC.lt; have := h'.lt; omega, x + 1, rfl, h'⟩) .inl)
    ⟨x, rfl, hC⟩

end

end X86.Pilot.NC35TurnBlkStack
