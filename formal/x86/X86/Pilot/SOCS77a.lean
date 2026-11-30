module

public import X86.Pilot.SOCS70e
public import X86.Pilot.SOCFree

/-!
# `stack_open::commit`: the sums freed (`S77`), the walk and `free`'s precondition

Walk `w77`: the sums' capacity tested (nonzero: the return without `free` is refuted), `free(sums.ptr)`; the machine
at the call (`C77`) and `free`'s precondition there (`pre77`).
-/

namespace X86.Pilot.SOCS77

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.SOCModel
  X86.Pilot.SOCCuts X86.Pilot.SOCKit X86.Pilot.SOCBody X86.Pilot.SOCStep X86.Pilot.SOCFresh X86.Pilot.SOCT
  X86.Pilot.SOCCall X86.Pilot.SOCKeep X86.Pilot.StackOpenPs X86.Cfg X86.Code.F.Stack_open_commit
open X86.Pilot.StackOpenDefs (at' PsBytes psOf vecE esAt)

@[expose] public section

section
variable [XHost] [AllocModel]

/-- The result's bytes are outside the stream's block at the entry. -/
theorem o_notB {K : Nat} {m : MachineData} (hpre : Pre K m) {q : BitVec 64} (hq : InRange (outP m) 112 q) :
    ¬PsBlk m q := fun hb => by
  obtain ⟨hc, e1, e2, hv⟩ := sblk hpre hb
  have ha := hpre.oB hc
  rw [e1, e2] at ha
  exact not_both ha hpre.oN hv hq hb

/-- The result's 112 bytes at a cut: data memory, apart from the frame. -/
theorem out_ok {K : Nat} {m : MachineData} (hpre : Pre K m) {st : MachineState} (bd : Body K m st) :
    Mapped st.data.dmem (outP m) 112 ∧ Apart (B m) 232 (outP m) 112 := by
  obtain ⟨hB, hS1, hS2, h0, h8⟩ := geo hpre
  refine ⟨fun i hi => bd.cf.kept _ (o_notB hpre (inR hi)) (hpre.oM i hi), ?_⟩
  exact (apart_part hpre hpre.oS (b := B m) (k := 232) (by omega) (by omega)).symm

/-- The sums' block: its capacity nonzero, the block as a range. -/
theorem sm77 {K k : Nat} {m : MachineData} {st : MachineState} (a77 : A77 K k m st) :
    capAt st.data.dmem (at' (B m) 64) ≠ 0 ∧
      blkAt st.data.dmem (at' (B m) 64) 16 = capAt st.data.dmem (at' (B m) 64) * 16 := by
  have hle := a77.sm.vec.le
  rw [a77.smN] at hle
  have hc : capAt st.data.dmem (at' (B m) 64) ≠ 0 := by omega
  exact ⟨hc, by unfold blkAt; simp only [hc, ite_false]⟩

/-- The machine at `free`'s call. -/
structure C77 (m : MachineData) (st : MachineState) (d : MachineData) : Prop where
  rsp : rspOf d = B m + BitVec.ofNat 64 16
  rdi : reg d .rdi = ptrAt st.data.dmem (at' (B m) 64)
  kr : ∀ r ∈ [Reg64.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15],
    reg d r = reg st.data r
  rbp : reg d .rbp = B m + BitVec.ofNat 64 40
  cf : CallFrame st.data (B m) (ws m) d
  fr : SameOutside st.data.dmem d.dmem (InRange (B m + BitVec.ofNat 64 16) 8)
  lv : ∀ q, live d.dmem q = live st.data.dmem q

/-- **The walk to `free`'s call.** -/
theorem walk77 {K k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre K m) {st : MachineState}
    (a77 : A77 K k m st) {R : MachineState → Prop}
    (cont : ∀ st1, C77 m st st1.data → st1.pc = Labels.label "free" ∧ retOf st1.data = Host.addrOf (k + 81) →
      Eventually stepX R st1) : Eventually stepX R st := by
  obtain ⟨hB, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨fM, fN, fG⟩ := frame_map hpre a77.bd.cf
  obtain ⟨oM, aFO⟩ := out_ok hpre a77.bd
  have eB : ∀ o, o ≤ 224 → (B m + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 224 + o := fun o ho => bN hpre ho
  let E := Env.ofMachine st.data [(B m, 232), (outP m, 112)] (fun _ => 0) (Host.addrOf (k + 81)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨fM, fN⟩, ⟨oM, hpre.oN⟩, trivial⟩ (List.pairwise_pair.mpr aFO)
  have hrsp : st.data.regs.get64 .rsp = B m + BitVec.ofNat 64 24 := a77.rsp
  have hrbp : st.data.regs.get64 .rbp = B m + BitVec.ofNat 64 40 := a77.rbp
  have hr15 : st.data.regs.get64 .r15 = outP m := a77.bd.r15
  have hm : Match E SOCWalks.S77 st.data := by
    match_with using [SOCWalks.S77] [hrsp, hrbp, hr15] [hB, h0, h8]
  have c0 : (SBool.cmp .eq .W64 (.load 0 64 8) (.lit 0)).eval E = false := by
    have hc := (sm77 a77).1
    simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, beq_eq_false_iff_ne, ne_eq]
    rw [show E.load 0 64 8 = word st.data.dmem (at' (B m) 64) from load_eq rfl fM (by decide)]
    intro h
    exact hc (by unfold capAt; rw [h]; rfl)
  refine walk_then hp SOCWalks.w77 hwf (by walk_ret) a77.pc hm ⟨fun st' ⟨_, hc, _⟩ =>
    absurd (c0.symm.trans hc.1) (by decide), fun st1 ⟨hm1, _, hpc1⟩ => cont st1 ?_ hpc1, trivial⟩
  ok_split SOCWalks.w77_ok with k0 a0 b0 p0 s0 q12 q13 q14 q15 m88 m104 m96 m24 m16 m8 m0 m56 m48 m40 m32 m72 m64
    m80 ww0 rg0 kp di bp sp ra ww rg
  have hf1 := hm1.sameOutside_range hwf ww (r := 0) (sz := 232) (lo := 16) (hi := 24) rfl (fN.mono (by decide))
    (by decide)
  refine ⟨(reg_of hm1 sp).trans (eval_ptr rfl 16), (reg_of hm1 di).trans a77.r13,
    fun r hr => reg_of hm1 (keeps_reg kp hr), (reg_of hm1 bp).trans (eval_ptr rfl 40), ?_, hf1,
    live_eq hf1 fun i hi h => not_both fG fN base_nw (h.widen (by decide) fN (by decide)) (inR hi)⟩
  exact (cf_start a77.bd.cf).keep hf1 (fun p hp j hj h => by
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    obtain ⟨o1, o2⟩ : 176 ≤ p.1 ∧ p.1 ≤ 224 := by
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (by rw [eB 16 (by decide)]; omega),
      eB 16 (by decide), toNat_add_ofNat _ _ (by omega), hB] at h
    omega) hm1.df (hm1.kept hwf)

/-- `free`'s stack window as numbers. -/
theorem win77 {K : Nat} {m : MachineData} (hpre : Pre K m) {d : MachineData}
    (hsp : rspOf d = B m + BitVec.ofNat 64 16) :
    (win d).toNat = (rspOf m).toNat - 224 + 16 - stack ∧ (rspOf m).toNat - (stack + 224 + K) ≤ (win d).toNat := by
  obtain ⟨hB, hS1, hS2, h0, h8⟩ := geo hpre
  have e16 : (rspOf d).toNat = (rspOf m).toNat - 224 + 16 := by rw [hsp]; exact bN hpre (by decide)
  have hw : (win d).toNat = (rspOf m).toNat - 224 + 16 - stack := by unfold win; rw [toNat_below (by omega), e16]
  exact ⟨hw, by omega⟩

/-- **`free`'s precondition at the call**: the sums' live block. -/
theorem pre77 {K k : Nat} {m : MachineData} (hpre : Pre K m) {st : MachineState} (a77 : A77 K k m st)
    {d : MachineData} (c : C77 m st d) : FreePre d ∧
      live d.dmem (reg d .rdi) = some (capAt st.data.dmem (at' (B m) 64) * 16) ∧ reg d .rdi ≠ 0 := by
  have bd := a77.bd
  obtain ⟨hB, hS1, hS2, h0, h8⟩ := geo hpre
  have e16 : (rspOf d).toNat = (rspOf m).toNat - 224 + 16 := by rw [c.rsp]; exact bN hpre (by decide)
  obtain ⟨hw, hw1⟩ := win77 hpre c.rsp
  obtain ⟨hc, -⟩ := sm77 a77
  obtain ⟨p0, pl, pM, pN, pG, -⟩ := a77.sm.vec.own hc
  obtain ⟨-, wN, wG⟩ := stackPart hpre (b := win d) (n := stack + 8) hw1 (by omega)
  have hsd : ∀ q, InRange (win d) (stack + 8) q → InRange (Stack K m).1 (Stack K m).2 q := fun q h =>
    stack_in hpre hw1 (by omega) h
  have hO : Owned d (ptrAt st.data.dmem (at' (B m) 64)) (capAt st.data.dmem (at' (B m) 64) * 16) :=
    ⟨by rw [c.lv]; exact pl, pM.of_kept c.cf.kept, pN, pG,
      newv_apart a77.sm hc wN (by omega) fun q hq => ⟨stk_m hpre (hsd q hq), stk_notB hpre (hsd q hq)⟩⟩
  refine ⟨⟨⟨by omega, fun i hi => c.cf.kept _ (stk_data hpre bd.cf (hsd _ (inR hi))), wN, wG,
    c.cf.df.trans (bd.cf.df.trans hpre.stk.df)⟩, .inr ⟨_, by rw [c.rdi]; exact hO⟩⟩,
    by rw [c.rdi, c.lv]; exact pl, by rw [c.rdi]; exact p0⟩

end

end

end X86.Pilot.SOCS77
