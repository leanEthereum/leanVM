module

public import X86.Pilot.ConstraintsProveSetupNil
public import X86.Pilot.ConstraintsProveExit
public import X86.Pilot.ConstraintsProveEntry2
import all X86.Pilot.ConstraintsProveWalksA
import all X86.Pilot.ConstraintsProveWalksG
import all X86.Pilot.ConstraintsProveWalksS
public meta import X86.Code.F.Constraints_prove
public meta import X86.Sym

/-!
# `constraints::prove`: the setup (`SetupOk`)

From 71: the `eq` table (`ConstraintsProveSetupEq.toC83`), `chi` (`ConstraintsProveSetupFe.toC86`), then walk `w86s`:
to the first round for `n ≠ 0` (`ConstraintsProveSetupRound.toC102`), to the evaluations for `n = 0` with airs
(`ConstraintsProveSetupEval.toC766`), and without airs the result written, the `eq` table freed
(`ConstraintsProveSetupNil.toN812`), walk `w812` to the exit (`ConstraintsProveExit.exit`).
-/

namespace X86.Pilot.ConstraintsProveSetup

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProveSteps X86.Pilot.ConstraintsProveKit
open X86.Pilot.ConstraintsProveSetupEq X86.Pilot.ConstraintsProveSetupFe X86.Pilot.ConstraintsProveSetupW86
open X86.Pilot.ConstraintsProveSetupRound X86.Pilot.ConstraintsProveSetupEval X86.Pilot.ConstraintsProveSetupNil
open X86.Pilot.ConstraintsProveSetupPre (n40)
open X86.Pilot.ConstraintsProveWalksA X86.Pilot.ConstraintsProveWalksG X86.Pilot.ConstraintsProveWalksS
open X86.Code.F.Constraints_prove
open X86.Pilot.ConstraintsProveEntry (test_eq)
open X86.Pilot.ConstraintsProveMax (eqN toN)

@[expose] public section

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

omit [XHost] [AllocModel] in
/-- Without airs, the program returns `([], [])` at once. -/
theorem whole_nil (hA : nA m = 0) : whole m = .ret ([], []) := by
  unfold whole proveM
  rw [show airsOf m = [] by simp [airsOf, hA]]
  rfl

/-- **From 812 without airs to the return** (`w812`, the exit). -/
theorem fromN812 {k : Nat} (hp : Placed code k) (hpre : Pre K Kc D m) (hA : nA m = 0) {st : MachineState}
    (h : N812 k K m st) : Eventually stepX (Done K m) st := by
  obtain ⟨g1, g2, g3, gw, gs, gg, gr, ga⟩ := geo hpre
  have hB := h.bd
  obtain ⟨m0, n0⟩ := r0_map hpre hB.ko
  let E := Env.ofMachine st.data [(R0 m, 832)] (fun _ => 0) (Host.addrOf (k + 833)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨m0, n0⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = R0 m + BitVec.ofNat 64 32 := hB.rsp.trans (r0_32 m).symm
  have hm : Match E S812 st.data := by
    have h0 : Match E (init [832] [(.rsp, .ptr 0 32)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hrsp.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlign (r := 0) (k := 5) ?_
    rw [Env.base_eq (b := R0 m) (n := 832) rfl]; omega
  have hW : ∀ o, o + 8 ≤ 800 → (Sym.load 0 (o + 32) 8).eval E = word st.data.dmem (fa m o) := fun o ho => by
    rw [show (Sym.load 0 (o + 32) 8).eval E = E.load 0 (o + 32) 8 from rfl, load_eq (r := 0) rfl m0 (by omega),
      r0_add]
  ok_split w812_ok with kp0 sp0 _r150 hmem0 _rg0 _kp1 _di1 _sp1 _r151 _ra1 _ww1 _rg1 _kp2 _ax2 _bx2 _sp2 _r142 _r152
    _mem2 _rg2
  refine walk_then hp w812 hwf (by walk_ret) h.pc hm ⟨fun ⟨d3, pc3⟩ ⟨hm3, _, hpc3⟩ => ?_,
    fun ⟨d3, pc3⟩ ⟨_, hc3, _⟩ => ?_, fun ⟨d3, pc3⟩ ⟨_, hc3, _⟩ => ?_, trivial⟩
  · simp only [Stop.Ok] at hpc3
    have hd : d3.dmem = st.data.dmem := Match.dmem_eq hm3 hwf hmem0
    have hf : SameOutside st.data.dmem d3.dmem (fun _ => False) := by rw [hd]; exact fun _ _ => rfl
    have kp : ∀ q ∈ [Reg64.rbp], d3.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm3.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp0 q (by simp at hq; simp [hq])))
    have hsp3 : rspOf d3 = G m := (hm3.regs .rsp _ sp0).trans ((eval_ptr rfl 32).trans (r0_32 m))
    have hbd : Body K m ⟨d3, pc3⟩ :=
      body_lo hpre hB hf (fun _ h => h.elim) (by rw [hd]; exact Kept.refl _) hm3.df hsp3
        ((kp .rbp (by simp)).trans hB.rbp)
    refine ConstraintsProveExit.exit hp hpre hpc3 hbd ⟨[], [], ?_, ?_⟩
    · show Runs (whole m) (s0 m) ([], []) (psAt m d3.dmem)
      rw [hd, h.ps, whole_nil hA]
      exact .ret
    · show OutAt m d3.dmem (outP m) [] []
      rw [hd]; exact h.out
  · have hc : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.load 0 640 8).eval E) ((Sym.load 0 640 8).eval E))
        (BitVec.ofNat 64 0) = false := hc3.1
    rw [hW 608 (by decide), h.w608] at hc
    exact absurd hc (by decide)
  · have hc : CmpOp.apply .eq .W64 ((Sym.load 0 104 8).eval E) (BitVec.ofNat 64 0) = false := hc3.1
    rw [hW 72 (by decide), h.w72] at hc
    exact absurd hc (by decide)

/-- **The setup** (71 to 102, 766 or the return). -/
theorem setupOk {k : Nat} : SetupOk k K Kc D := by
  intro hp hc m hpre tp st h
  refine Eventually.bind (toC83 hp hc hpre h) fun st1 h1 => Eventually.bind (toC86 hp hc hpre h1) fun st2 h2 => ?_
  obtain ⟨hwf, hm⟩ := env86 hpre h2
  have hB := h2.bd
  have h40 := n40 hpre
  have hn32 := hpre.n32
  have hL : ∀ o, o + 8 ≤ 800 → (Sym.load 0 (o + 32) 8).eval (E86 k m st2) = word st2.data.dmem (fa m o) :=
    fun o ho => load86 hpre hB ho
  have h104 : (Sym.load 0 104 8).eval (E86 k m st2) = BitVec.ofNat 64 (nA m) :=
    (hL 72 (by decide)).trans (h2.ws (72, BitVec.ofNat 64 (nA m)) (by simp [wsE]))
  have hbx : (Sym.reg .rbx).eval (E86 k m st2) = BitVec.ofNat 64 (nOf m) := h2.rbx
  have hnA : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.load 0 104 8).eval (E86 k m st2))
      ((Sym.load 0 104 8).eval (E86 k m st2))) (BitVec.ofNat 64 0) = decide (nA m = 0) := by
    rw [h104, test_eq (by omega)]
  have hnn : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.reg .rbx).eval (E86 k m st2))
      ((Sym.reg .rbx).eval (E86 k m st2))) (BitVec.ofNat 64 0) = decide (nOf m = 0) := by
    rw [hbx, test_eq (by omega)]
  refine walk_then hp w86s hwf (by walk_ret) h2.pc hm ⟨fun ⟨d1, pc1⟩ ⟨hm1, hc1, hpc1⟩ => ?_,
    fun ⟨d1, pc1⟩ ⟨hm1, hc1, hpc1⟩ => ?_, fun ⟨d1, pc1⟩ ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · simp only [Stop.Ok] at hpc1
    have hc : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.load 0 104 8).eval (E86 k m st2))
        ((Sym.load 0 104 8).eval (E86 k m st2))) (BitVec.ofNat 64 0) = true := hc1.1
    rw [hnA] at hc
    have hA : nA m = 0 := of_decide_eq_true hc
    clear hc
    exact Eventually.mono (Eventually.bind (toN812 hp hc hpre h2 hm1 hpc1 hA) fun st3 h3 => fromN812 hp hpre hA h3)
      fun _ h => .inr (.inr h)
  · simp only [Stop.Ok] at hpc1
    have hc : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.load 0 104 8).eval (E86 k m st2))
        ((Sym.load 0 104 8).eval (E86 k m st2))) (BitVec.ofNat 64 0) = false := hc1.1
    have hc' : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.reg .rbx).eval (E86 k m st2))
        ((Sym.reg .rbx).eval (E86 k m st2))) (BitVec.ofNat 64 0) = true := hc1.2.1
    rw [hnA] at hc
    rw [hnn] at hc'
    exact .done _ (.inr (.inl (toC766 hpre h2 w86s_ok1 hm1 hpc1 (of_decide_eq_true hc') (of_decide_eq_false hc))))
  · simp only [Stop.Ok] at hpc1
    have hc : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.reg .rbx).eval (E86 k m st2))
        ((Sym.reg .rbx).eval (E86 k m st2))) (BitVec.ofNat 64 0) = false := hc1.1
    rw [hnn] at hc
    exact .done _ (.inl (toC102 hpre h2 w86s_ok2 hm1 hpc1 (of_decide_eq_false hc)))

end

end

end X86.Pilot.ConstraintsProveSetup
