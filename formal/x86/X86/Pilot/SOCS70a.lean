module

public import X86.Pilot.SOCS60e
public import X86.Code.F.Add_scalar

/-!
# `stack_open::commit`: the sums' first element sent (`S70`), the walk

Walk `w70`: the sums' length checked (one, so the trap is refuted), `add_scalar(ps, sums[0])`, the sums' pointer in
R13; the machine at the call (`C70`).
-/

namespace X86.Pilot.SOCS70

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.SOCModel
  X86.Pilot.SOCCuts X86.Pilot.SOCKit X86.Pilot.SOCBody X86.Pilot.SOCStep X86.Pilot.SOCFresh X86.Pilot.SOCT
  X86.Pilot.SOCCall X86.Pilot.SOCKeep X86.Pilot.StackOpenPs X86.Cfg X86.Code.F.Stack_open_commit
open X86.Pilot.StackOpenDefs (at' PsBytes psOf vecE esAt)

@[expose] public section

/-- `add_scalar`'s label. -/
def asL : Label := X86.Code.F.Add_scalar.sym

section
variable [XHost] [AllocModel]

/-- The sums' pointer. -/
def sP (m : MachineData) (d : DataMem) : BitVec 64 := ptrAt d (at' (B m) 64)

/-- The machine at `add_scalar`'s call. -/
structure C70 (m : MachineData) (st : MachineState) (d : MachineData) : Prop where
  rsp : rspOf d = B m + BitVec.ofNat 64 16
  rdi : reg d .rdi = psA m
  rsi : reg d .rsi = word st.data.dmem (sP m st.data.dmem)
  rdx : reg d .rdx = word st.data.dmem (sP m st.data.dmem + BitVec.ofNat 64 8)
  r13 : reg d .r13 = sP m st.data.dmem
  kr : ∀ r ∈ [Reg64.rax, .rbx, .rcx, .r8, .r9, .r10, .r11, .r12, .r14, .r15], reg d r = reg st.data r
  rbp : reg d .rbp = B m + BitVec.ofNat 64 40
  cf : CallFrame st.data (B m) (ws m) d
  fr : SameOutside st.data.dmem d.dmem (InRange (B m + BitVec.ofNat 64 16) 8)
  lv : ∀ q, live d.dmem q = live st.data.dmem q

/-- The sums' length, one. -/
theorem len70 {K k : Nat} {m : MachineData} {st : MachineState} (a70 : A70 K k m st) :
    lenAt st.data.dmem (at' (B m) 64) = 1 := by
  have := congrArg List.length a70.smV
  simp only [vecE, esAt, LeafBalanceModel.eqSumsV, List.length_map, List.length_range, List.length_cons,
    List.length_nil] at this
  exact this

/-- **The walk to `add_scalar`'s call.** -/
theorem walk70 {K k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre K m) {st : MachineState}
    (a70 : A70 K k m st) {R : MachineState → Prop}
    (cont : ∀ st1, C70 m st st1.data → st1.pc = Labels.label asL ∧ retOf st1.data = Host.addrOf (k + 77) →
      Eventually stepX R st1) : Eventually stepX R st := by
  obtain ⟨hB, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨fM, fN, fG⟩ := frame_map hpre a70.bd.cf
  have eB : ∀ o, o ≤ 224 → (B m + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 224 + o := fun o ho => bN hpre ho
  have hl1 := len70 a70
  have hle := a70.sm.vec.le
  rw [hl1] at hle
  have hc : capAt st.data.dmem (at' (B m) 64) ≠ 0 := by omega
  obtain ⟨-, -, sM, sN, -, -⟩ := a70.sm.vec.own hc
  have h16 : 16 ≤ capAt st.data.dmem (at' (B m) 64) * 16 := by omega
  have aFS : Apart (B m) 232 (sP m st.data.dmem) 16 :=
    ((newv_apart a70.sm hc fN (by decide) fun q hq => ⟨stk_m hpre (frame_stk hpre (o := 0) (n := 232) (by decide)
      (by decide) (by simpa only [at', add_ofNat_zero] using hq)), stk_notB hpre (frame_stk hpre (o := 0) (n := 232)
        (by decide) (by decide) (by simpa only [at', add_ofNat_zero] using hq))⟩).mono h16 (Nat.le_refl _)).symm
  let E := Env.ofMachine st.data [(B m, 232), (sP m st.data.dmem, 16)] (fun _ => 0) (Host.addrOf (k + 77)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨fM, fN⟩, ⟨sM.mono h16, sN.mono h16⟩, trivial⟩ (List.pairwise_pair.mpr aFS)
  have hrsp : st.data.regs.get64 .rsp = B m + BitVec.ofNat 64 24 := a70.rsp
  have hrbp : st.data.regs.get64 .rbp = B m + BitVec.ofNat 64 40 := a70.rbp
  have hr13 : st.data.regs.get64 .r13 = B m + BitVec.ofNat 64 64 := a70.r13
  have l72 : E.load 0 72 8 = sP m st.data.dmem := by
    rw [load_eq rfl fM (by decide)]; unfold sP ptrAt; simp only [at', BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  have l80 : E.load 0 80 8 = BitVec.ofNat 64 1 := by
    rw [load_eq rfl fM (by decide)]
    apply BitVec.eq_of_toNat_eq
    have : lenAt st.data.dmem (at' (B m) 64) = 1 := hl1
    unfold lenAt at this
    simp only [at', BitVec.add_assoc, BitVec.ofNat_add_ofNat] at this
    rw [this]; rfl
  have hm : Match E SOCWalks.S70 st.data := by
    match_with using [SOCWalks.S70] [hrsp, hrbp, hr13] [hB, h0, h8]
  have c0 : (SBool.cmp .eq .W64 (.load 0 80 8) (.lit 0)).eval E = false := by
    simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, l80]
    decide
  refine walk_then hp SOCWalks.w70 hwf (by walk_ret) a70.pc hm ⟨fun st' ⟨_, hc, _⟩ =>
    absurd (c0.symm.trans hc.1) (by decide), fun st1 ⟨hm1, _, hpc1⟩ => cont st1 ?_ hpc1, trivial⟩
  ok_split SOCWalks.w70_ok with kp0 bp0 sp0 r130 mem0 rg0 kp dx si di bp sp r13 ra ww rg
  have hf1 := hm1.sameOutside_range hwf ww (r := 0) (sz := 232) (lo := 16) (hi := 24) rfl (fN.mono (by decide))
    (by decide)
  refine ⟨(reg_of hm1 sp).trans (eval_ptr rfl 16), (reg_of hm1 di).trans a70.bd.r12,
    (reg_of hm1 si).trans ((load_eq rfl (sM.mono h16) (by decide)).trans (by rw [add_ofNat_zero]; rfl)),
    (reg_of hm1 dx).trans (load_eq rfl (sM.mono h16) (by decide)), (reg_of hm1 r13).trans l72,
    fun r hr => reg_of hm1 (keeps_reg kp hr), (reg_of hm1 bp).trans (eval_ptr rfl 40), ?_, hf1,
    live_eq hf1 fun i hi h => not_both fG fN base_nw (h.widen (by decide) fN (by decide)) (inR hi)⟩
  exact (cf_start a70.bd.cf).keep hf1 (fun p hp j hj h => by
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    obtain ⟨o1, o2⟩ : 176 ≤ p.1 ∧ p.1 ≤ 224 := by
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (by rw [eB 16 (by decide)]; omega),
      eB 16 (by decide), toNat_add_ofNat _ _ (by omega), hB] at h
    omega) hm1.df (hm1.kept hwf)

end

end

end X86.Pilot.SOCS70
