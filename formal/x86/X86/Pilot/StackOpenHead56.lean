module

public import X86.Pilot.StackOpenHead47a

/-!
# `stack_open::open`'s head: a collect turn (`h56`)

Walk `StackOpenWalksI.wC`: slot `j` of the claims' block (region 1, inside the block) gets point claim `j`'s address;
the next turn (`At56 (j + 1)`) or, after the last, cut 62.
-/

namespace X86.Pilot.StackOpenHead

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenWalksI X86.Code.F.Stack_open_open

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **A collect turn.** -/
theorem h56 {C : Callees} {K k : Nat} (hp : Placed code k) : H56 C K k := by
  intro m hpre j st a
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨gM, gN, gA⟩ := stackPart hpre (b := G m) (n := 5456) (by omega) (by omega)
  have hk := a.kp
  have hal := hpre.al
  have hGa : (G m).toNat % 16 = 0 := by omega
  have hcl := clN_lt hpre
  have hj := a.lt
  have hb := a.cb.blk
  have hbn := hb.nw
  unfold NoWrap at hbn
  have eS : (at' (reg st.data .rax) (8 * j)).toNat = (reg st.data .rax).toNat + 8 * j :=
    toNat_add_ofNat _ _ (by omega)
  obtain ⟨sM, sN⟩ := part_ok hb.map hb.nw (Kept.refl _) (b := at' (reg st.data .rax) (8 * j)) (n := 8)
    (by omega) (by omega)
  have hsl : ∀ q, InRange (at' (reg st.data .rax) (8 * j)) 8 q → InRange (reg st.data .rax) ((clN m + 1) * 8) q :=
    fun q h => inR_shift (o := 8 * j) h (by omega)
  have ap : Apart (G m) 5456 (at' (reg st.data .rax) (8 * j)) 8 := apart_nb (by decide) (by decide) fun q h1 h2 =>
    blk_stk hpre hb (hsl q h2) (inStk_of hpre (stack_in hpre (b := G m) (n := 5456) (by omega) (by omega) h1))
  unfold Apart at ap
  let E := Env.ofMachine st.data [(G m, 5456), (at' (reg st.data .rax) (8 * j), 8)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨gM.of_kept hk, gN⟩, ⟨sM, sN⟩] [hG, h0, h8, eS, ap, hbn, hj, hcl]
  have hr12 : st.data.regs.get64 .r12 = G m + BitVec.ofNat 64 1296 := a.r12.trans (aG hpre 1264)
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := a.bd.rsp.trans (bG hpre)
  have hrdi : st.data.regs.get64 .rdi = BitVec.ofNat 64 j := a.rdi
  have h14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (clN m) := a.r14.trans (r8_eq m)
  have hm : Match E SA56 st.data := by
    match_with using [SA56] [hr12, hrsp, hrdi] [hG, hal, h0, h8, hGa, eS, hbn, hj, hcl]
    have hb1 : E.base 1 = at' (reg st.data .rax) (8 * j) := Env.base_eq rfl
    rw [hb1]
    simp only [Sym.eval]
    rw [show E.regs .rdi = BitVec.ofNat 64 j from hrdi, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, mulN,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.mul_comm j 8]
    simp only [BinOp.apply, low_W64, ext_W64]
    rfl
  have hc := a.cont
  rw [psOf_congr a.psb] at hc
  have hZ : ∀ q, InRange (reg st.data .rax) ((clN m + 1) * 8) q → ¬InStk K m q := fun q h => blk_stk hpre hb h
  walk_keep hp wC hwf a.pc hm as st1 hm1 hc1 hpc1
  all_goals
    cnd hc1
    ok_split wC_ok with kp0 di0 sp0 r120 r150 l0 ww0 rg0
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hf0 : SameOutside st.data.dmem st1.data.dmem
        (InRange (at' (reg st.data .rax) (8 * j) + BitVec.ofNat 64 0) (8 - 0)) :=
      hm1.sameOutside_range hwf ww0 (r := 1) (sz := 8) (lo := 0) (hi := 8) rfl sN (by decide)
    have hf1 : SameOutside st.data.dmem st1.data.dmem
        (fun q => False ∨ InRange (reg st.data .rax) ((clN m + 1) * 8) q) :=
      hf0.mono fun q h => .inr (hsl q (by rwa [BitVec.add_zero] at h))
    have hsp1 : rspOf st1.data = B m := by
      show st1.data.regs.get64 .rsp = _
      rw [reg_of hm1 sp0]
      exact (eval_ptr rfl 32).trans (bG hpre).symm
    obtain ⟨hbd, hkp1, hps1, hl1⟩ := body_blk hpre a.bd a.kp hb (Y := fun _ => False) (fun _ h => h.elim) hf1 hk1
      hsp1 hm1.df fun _ _ _ _ h => h
    have kw : ∀ o, o + 8 ≤ 5424 → word st1.data.dmem (at' (B m) o) = word st.data.dmem (at' (B m) o) := fun o ho =>
      word_sr hpre (a := 0) (b := 0) hf1 (fun q h => h.elim (fun h => h.elim) .inr) hZ ho (.inr (Nat.zero_le _))
    have hcfg : CfgF m st1.data.dmem := CfgF.keepX a.cfg hf1 hk1 hl1
      (fun q h => h.elim (fun h => h.elim) fun h => a.cb.cm q h) (fun o _ => kw o (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at *
        omega))
    have hrax : reg st1.data .rax = reg st.data .rax := reg_all hm1 kp0 (q := .rax) (by simp)
    have hslot : word st1.data.dmem (at' (reg st.data .rax) (8 * j)) = at' (clP m) (32 * j) := by
      have e := hm1.word hwf (r := 1) (sz := 8) (o := 0) (by rw [rg0]; rfl) rfl (by decide)
      rw [BitVec.add_zero] at e
      rw [e, l0]
      exact a.r15
    have hel : ∀ i < j + 1, word st1.data.dmem (at' (reg st.data .rax) (8 * i)) = at' (clP m) (32 * i) := by
      intro i hi
      rcases Nat.lt_or_ge i j with hij | hij
      · rw [← a.cb.el i hij]
        refine hf0.word fun t ht h => ?_
        rw [BitVec.add_zero] at h
        have e2 : (at' (reg st.data .rax) (8 * i) + BitVec.ofNat 64 t).toNat =
            (reg st.data .rax).toNat + 8 * i + t := by
          simp only [at']
          rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
          omega
        rw [inRange_iff (by rw [eS]; omega), eS, e2] at h
        omega
      · rw [show i = j by omega]; exact hslot
    have hcb : ClBlk m st1.data.dmem (reg st1.data .rax) (j + 1) := by
      rw [hrax]
      exact ⟨blk_keep hb hk1 (hl1 _), hel, a.cb.cm.congr fun o _ => kw o (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at *
        omega)⟩
    have hws : WordsAt st1.data.dmem (B m) (headWs m) := a.ws.keep hf1 fun p hp i hi h =>
      h.elim (fun h => h.elim) fun h => hZ _ h (inStk_frame hpre (by have := headWs_le m p hp; omega) hi)
    have hri : Alloc.RegInv st1.data.dmem := Reg0Alloc.regInv_same a.ri hl1 hk1
    have hpsb : ∀ q, PsBytes m.dmem (psP m) q → st1.data.dmem.get? q = m.dmem.get? q :=
      fun q hq => (hps1 q hq).trans (a.psb q hq)
    have hc1' : Cont (whole C m) (psOf m.dmem (psP m)) (whole C m) (psOf st1.data.dmem (psP m)) := by
      rw [psOf_congr hpsb]; exact hc
    have hdi : reg st1.data .rdi = BitVec.ofNat 64 (j + 1) := by
      refine (reg_of hm1 di0).trans ?_
      simp only [Sym.eval]
      rw [show E.regs .rdi = BitVec.ofNat 64 j from hrdi, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, addN]
  · -- the next slot
    have hn : j + 1 < clN m := by
      have := hc1
      rw [show E.regs .r14 = BitVec.ofNat 64 (clN m) from h14, show E.regs .rdi = BitVec.ofNat 64 j from hrdi,
        show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, addN, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
      omega_only [this, hj, hcl]
    refine .done _ (.inl ⟨hpc1, hbd, hcfg, hn, hdi, ?_, (reg_all hm1 kp0 (q := .r14) (by simp)).trans a.r14,
      (reg_all hm1 kp0 (q := .rbx) (by simp)).trans a.rbx,
      (reg_of hm1 r120).trans ((eval_ptr rfl 1296).trans (aG hpre 1264).symm), hcb,
      (kw 1264 (by decide)).trans a.w1264, hws, hpsb, hkp1, hri, hc1'⟩)
    refine (reg_of hm1 r150).trans ?_
    simp only [Sym.eval]
    rw [show E.regs .r15 = at' (clP m) (32 * j) from a.r15, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl]
    simp only [BinOp.apply, low_W64, ext_W64, at']
    rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add, show 32 * j + 32 = 32 * (j + 1) by omega]
  · -- the last slot
    have hn : j + 1 = clN m := by
      have := hc1
      rw [show E.regs .r14 = BitVec.ofNat 64 (clN m) from h14, show E.regs .rdi = BitVec.ofNat 64 j from hrdi,
        show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, addN, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
      omega_only [this, hj, hcl]
    refine .done _ (.inr ⟨hpc1, hbd, hcfg, by rw [hdi, hn], (reg_all hm1 kp0 (q := .r14) (by simp)).trans a.r14,
      (reg_all hm1 kp0 (q := .rbx) (by simp)).trans a.rbx, by rw [← hn]; exact hcb,
      (kw 1264 (by decide)).trans a.w1264, hws, hpsb, hkp1, hri, hc1'⟩)

end

end

end X86.Pilot.StackOpenHead
