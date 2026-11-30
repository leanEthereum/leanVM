module

public import X86.Pilot.ConstraintsProveCall
public import X86.Pilot.ConstraintsProveKit3
public import X86.Pilot.ConstraintsProveEntry2
import all X86.Pilot.ConstraintsProveWalksA
public meta import X86.Code.F.Constraints_prove
public meta import X86.Sym

/-!
# `constraints::prove`: the tables' block (`AllocOk`)

Walk `w44`: `72 nA` in RDI and RBX, 8 in RSI, the call to `__rust_alloc` (its return address below the frame);
the callee writes below the frame, the registry and its fresh block; walk `w50`: a null result traps (refuted:
`NonNull`), else the block in R13 and RAX cleared, to 54. The block is the first owned one (`heap_add`).
-/

namespace X86.Pilot.ConstraintsProveAlloc

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProveSteps X86.Pilot.ConstraintsProveKit
open X86.Pilot.ConstraintsProveWalksA X86.Code.F.Constraints_prove
open X86.Pilot.ConstraintsProveEntry (test_eq)
open X86.Pilot.ConstraintsProveMax (toN)
open X86.Pilot.StackOpenDefs (at' PsBytes)

@[expose] public section

theorem w50_nil : w50.S1.mem = [] := by decide +kernel

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **The tables' block** (44 to 54). -/
theorem allocOk {k : Nat} : AllocOk k K Kc D := by
  intro hp hc m hpre st h
  obtain ⟨g1, g2, g3, gw, gs, gg, gr, ga⟩ := geo hpre
  obtain ⟨r1, r2⟩ := r0_in hpre
  have hB := h.bd
  obtain ⟨m0, n0⟩ := r0_map hpre hB.ko
  have hn32 := hpre.n32
  have hpos := h.pos
  let E := Env.ofMachine st.data [(R0 m, 832)] (fun _ => 0) (Host.addrOf (k + 50)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨m0, n0⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = R0 m + BitVec.ofNat 64 32 := hB.rsp.trans (r0_32 m).symm
  have hm : Match E S44 st.data := by
    have h0 : Match E (init [832] [(.rsp, .ptr 0 32)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hrsp.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlign (r := 0) (k := 5) ?_
    rw [Env.base_eq (b := R0 m) (n := 832) rfl]; omega
  ok_split w44_ok with kp ax bx si di sp ra ww rg
  have h15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (nA m) := h.r15
  have h72 : (Sym.bin .add .W64 (.bin .mul .W64 (.reg .r15) (.lit 8))
      (.bin .mul .W64 (.bin .mul .W64 (.reg .r15) (.lit 8)) (.lit 8))).eval E = BitVec.ofNat 64 (72 * nA m) := by
    show BinOp.apply .add .W64 (BinOp.apply .mul .W64 (st.data.regs.get64 .r15) (BitVec.ofNat 64 8))
      (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (st.data.regs.get64 .r15) (BitVec.ofNat 64 8))
        (BitVec.ofNat 64 8)) = _
    rw [h15, X86.Cfg.mulN, X86.Cfg.mulN, X86.Cfg.addN]
    congr 1
    omega
  refine walk_then hp w44 hwf (by walk_ret) h.pc hm ⟨fun ⟨d1, pc1⟩ ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have kp1 : ∀ q ∈ [Reg64.rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15],
      d1.regs.get64 q = st.data.regs.get64 q := fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp q hq))
  have hr0 : [(R0 m, 832)][0]? = some (R0 m, 832) := rfl
  have hf1 : SameOutside st.data.dmem d1.dmem (Xof m [(0, 24, 32)]) := frR hm1 hwf ww hr0 (by decide)
  have hk1 : Kept st.data.dmem d1.dmem := hm1.kept hwf
  have hsp1 : rspOf d1 = R0 m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ sp).trans (eval_ptr hr0 24)
  have hs1 : (rspOf d1).toNat = (G m).toNat - 8 := by
    rw [hsp1, toNat_add_ofNat _ _ (by omega)]; omega
  have hdi1 : reg d1 .rdi = BitVec.ofNat 64 (72 * nA m) := (hm1.regs .rdi _ di).trans h72
  have hsi1 : reg d1 .rsi = BitVec.ofNat 64 8 := hm1.regs .rsi _ si
  have hX1 : ∀ q, Xof m [(0, 24, 32)] q → (W K m).toNat ≤ q.toNat ∧ q.toNat < (G m).toNat := by
    rintro q ⟨p, hp', a, b⟩
    simp only [List.mem_singleton] at hp'
    subst hp'
    simp only at a b
    omega
  have hLo : ∀ q, Xof m [(0, 24, 32)] q → Lo K m q := fun q hq =>
    ⟨(hX1 q hq).1, by have := (hX1 q hq).2; omega⟩
  have hlv1 : ∀ q, live d1.dmem q = live st.data.dmem q :=
    live_eq hf1 fun i hi hx => lo_reg hpre (hLo _ hx) i hi rfl
  -- The callee's precondition.
  have hWd : (RustAlloc.W d1).toNat = (G m).toNat - 8 - (stack + 32) := by
    unfold RustAlloc.W; rw [toNat_below (by omega), hs1]
  have hP : RustAlloc.Pre d1 := by
    refine ⟨by unfold RustAlloc.alignOf; rw [hsi1]; decide, by omega, fun i hi => ?_, by unfold NoWrap; omega, ?_,
      hm1.df.trans (hB.df.trans hpre.df)⟩
    · have e : (RustAlloc.W d1 + BitVec.ofNat 64 i).toNat = (RustAlloc.W d1).toNat + i :=
        toNat_add_ofNat _ _ (by omega)
      exact hk1 _ (stk_byte hpre hB ⟨by rw [e]; omega, by rw [e]; omega⟩).1
    · have wG := hpre.stk.wG
      unfold Apart at wG ⊢
      rw [hWd]
      omega
  have hsz : RustAlloc.sizeOf d1 = 72 * nA m := by
    unfold RustAlloc.sizeOf
    rw [hdi1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine call_leaf (env := E) hpc1 hc.ra hP fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨⟨-, hok, hsv⟩, hnz⟩ := hq
  obtain ⟨hF, -, hadd, hf2⟩ := hok hnz
  rw [hsz] at hF hadd hf2
  have hk2 : Kept st.data.dmem st2.data.dmem := hk1.trans hsv.2.1
  have hsp2' : st2.data.regs.get64 .rsp = R0 m + BitVec.ofNat 64 32 := by
    show rspOf st2.data = _
    rw [hsp2, hsp1, BitVec.add_assoc]
    rfl
  let E3 := Env.ofMachine st2.data [(R0 m, 832)] (fun _ => 0) 0
  have hwf3 : E3.WF := Env.wf_of ⟨⟨m0.of_kept hk2, n0⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm3 : Match E3 S50 st2.data := by
    have h0 : Match E3 (init [832] [(.rsp, .ptr 0 32)]) st2.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hsp2'.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlign (r := 0) (k := 5) ?_
    rw [Env.base_eq (b := R0 m) (n := 832) rfl]; omega
  ok_split w50_ok with _cs0 _kp0 _sp0 _mem0 _rg0 kp3 ax3 sp3 r133 _mem3 _rg3
  have hrax : st2.data.regs.get64 .rax = BitVec.ofNat 64 (reg st2.data .rax).toNat := toN _
  refine walk_then hp w50 hwf3 (by walk_ret) hpc2 hm3 ⟨fun ⟨d3, pc3⟩ ⟨_, hc3, _⟩ => ?_,
    fun ⟨d3, pc3⟩ ⟨hm3', _, hpc3⟩ => ?_, trivial⟩
  · have hc : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (st2.data.regs.get64 .rax) (st2.data.regs.get64 .rax))
        (BitVec.ofNat 64 0) = true := hc3.1
    rw [hrax, test_eq (BitVec.isLt _)] at hc
    exact absurd (BitVec.eq_of_toNat_eq (of_decide_eq_true hc)) hnz
  simp only [Stop.Ok] at hpc3
  have hd3 : d3.dmem = st2.data.dmem := hm3'.dmem_eq hwf3 w50_nil
  have kp3' : ∀ q ∈ [Reg64.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15],
      d3.regs.get64 q = st2.data.regs.get64 q := fun q hq =>
    hm3'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp3 q hq))
  have hcs : ∀ q, calleeSaved q = true → st2.data.regs.get64 q = d1.regs.get64 q := hsv.1
  have hf : SameOutside st.data.dmem d3.dmem (fun q => Xof m [(0, 24, 32)] q ∨
      (InRange (reg st2.data .rax) (72 * nA m) q ∨ InRange base size q ∨
        InRange (RustAlloc.W d1) (stack + 32) q)) := by
    rw [hd3]; exact hf1.trans hf2
  have hnone : ∀ q, InRange (reg st2.data .rax) (72 * nA m) q → st.data.dmem.get? q = none := fun q hq => by
    rcases hst : st.data.dmem.get? q with _ | x
    · rfl
    · have := hk1 q (by rw [hst]; rfl)
      rw [fresh_none hF hq] at this
      exact absurd this (by simp)
  have hG : ∀ q, (Xof m [(0, 24, 32)] q ∨ (InRange (reg st2.data .rax) (72 * nA m) q ∨ InRange base size q ∨
      InRange (RustAlloc.W d1) (stack + 32) q)) → CallG K m st.data.dmem q := by
    intro q hq
    rcases hq with hq | hq | hq | hq
    · exact .inl (hX1 q hq)
    · exact .inr (.inr (hnone q hq))
    · exact .inr (.inl hq)
    · refine .inl ?_
      rw [inRange_iff (by rw [hWd]; omega), hWd] at hq
      omega
  have hX : ∀ q, (Xof m [(0, 24, 32)] q ∨ (InRange (reg st2.data .rax) (72 * nA m) q ∨ InRange base size q ∨
      InRange (RustAlloc.W d1) (stack + 32) q)) → CallX K m st.data.dmem q := fun q hq => callG_callX hpre (hG q hq)
  have hk : Kept st.data.dmem d3.dmem := by rw [hd3]; exact hk2
  have hn0 : 0 < 72 * nA m := by omega
  have hlv : ∀ q, (st.data.dmem.get? q).isSome → live d3.dmem q = live st.data.dmem q := fun q hq => by
    rw [hd3]
    refine (hadd.2 q fun he => ?_).trans (hlv1 q)
    have h0 := fresh_none hF (q := reg st2.data .rax) (by unfold InRange; simp; omega)
    have := hk1 q hq
    rw [he, h0] at this
    exact absurd this (by simp)
  have hsp3 : rspOf d3 = G m := (hm3'.regs .rsp _ sp3).trans ((eval_ptr rfl 32).trans (r0_32 m))
  have hbp3 : reg d3 .rbp = SA m + 40#64 :=
    (kp3' .rbp (by simp)).trans ((hcs .rbp rfl).trans ((kp1 .rbp (by simp)).trans hB.rbp))
  have hdf3 : d3.df = st.data.df := hm3'.df.trans (hsv.2.2.trans hm1.df)
  have hps := ps_call hB hf hX
  have hH0 := heap_call hB h.hp hf hX hk hlv
  have hF3 : Fresh st.data.dmem d3.dmem (reg st2.data .rax) (72 * nA m) :=
    ⟨hF.1, fun i hi => hnone _ (by
      have hnw := hF.1
      unfold NoWrap at hnw
      unfold InRange
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact hi), by rw [hd3]; exact hF.2.2.1, hF.2.2.2⟩
  have hA0 : airA m 0 = airP m := by
    show airP m + BitVec.ofNat 64 (88 * 0) = airP m
    rw [Nat.mul_zero, add_ofNat_zero]
  refine .done _ ⟨reg st2.data .rax, hpc3, body_call hpre hB hf hX hk hlv hdf3 hsp3 hbp3, hpos,
    (hm3'.regs .rax _ ax3).trans rfl,
    (kp3' .rbx (by simp)).trans ((hcs .rbx rfl).trans ((hm1.regs .rbx _ bx).trans h72)),
    (kp3' .r12 (by simp)).trans ((hcs .r12 rfl).trans ((kp1 .r12 (by simp)).trans h.r12)),
    hm3'.regs .r13 _ r133,
    (kp3' .r14 (by simp)).trans ((hcs .r14 rfl).trans ((kp1 .r14 (by simp)).trans (h.r14.trans hA0.symm))),
    (kp3' .r15 (by simp)).trans ((hcs .r15 rfl).trans ((kp1 .r15 (by simp)).trans h.r15)),
    ws_call hpre hB h.ws hf hG (by
      intro p hp
      simp only [ws0, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> simp),
    fun t ht => absurd ht (Nat.not_lt_zero _),
    heap_add hpre hB h.hp hF3 hH0 (by rw [hd3]; exact hadd.1) hps,
    (X86.Pilot.StackOpenPs.psOf_congr hps).trans h.ps⟩

end

end

end X86.Pilot.ConstraintsProveAlloc
