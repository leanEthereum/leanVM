/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ChkdPartRes

  **Labels 2453 to 2456 and 2663 to 2667 of `verify_bus_balance`** (wave B2, parts B28 and B30): from `K4`,
  `evaluate`'s result read; its value `bytecode_value` passes the checks, to `Chkd` at 2668; another value (to 3504)
  or `evaluate`'s `Err` (to 2457) fails them without a panic (`KX`).

  ## Main definitions

  * `KX`: the checks failed without a panic, the kernel freed

  ## Main results

  * `or_xor_zero`: two words pairs equal as 2663 to 2667 test them
  * `Vx.b28_res`: the run
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ChkdPartEval

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Shared.Contracts (eqKernelD eqKernelP)

/-- **`KX`, labels 2457 and 3504**: the checks failed without a panic (the contract's run is `none`), the kernel
freed (`Kb` over `Bp`'s blocks), `ALLOC` in `x20`. -/
structure KX (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (R0 : Reg → Word)
    (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState)
    (bc : Model.BytecodeRust) (bL wb bp bm bk bb : List Hole) (V : Bcv) (tb : Model.TState) (liveC : List Hole)
    (regsC : Reg → Word) (mC : MachineState) : Prop where
  g : Kb env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb V tb liveC regsC mC
    (bpOwn bL wb bp bm bk bb R0 mC) (bpOwn bL wb bp bm bk bb R0 mC) (spentTo l bc 12 + eqKernelD 4)
  x20 : regs .x20 = allocW env
  model : (Model.verifyBusBalanceRust l bc).run t = none ∧ ¬ VerifyBusBalanceFail l bc t

/-- **Two pairs of words equal**, as `xor`, `xor`, `or` and a test against zero decide it. -/
theorem or_xor_zero {a b c d : Word} : (a ^^^ b ||| c ^^^ d) = 0#64 ↔ a = b ∧ c = d := by
  constructor
  · intro h
    have h1 : a ^^^ b = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have := congrArg (fun x => x.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero] at this
      simp only [BitVec.getLsbD_zero]
      cases h' : (a ^^^ b).getLsbD i <;> simp_all
    have h2 : c ^^^ d = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have := congrArg (fun x => x.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero] at this
      simp only [BitVec.getLsbD_zero]
      cases h' : (c ^^^ d).getLsbD i <;> simp_all
    exact ⟨by simpa using h1, by simpa using h2⟩
  · rintro ⟨rfl, rfl⟩; simp

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

/-- **Labels 2453 to 2456 and 2663 to 2667**: from `K4`, `evaluate`'s value `bytecode_value`, to `Chkd` at 2668;
another value, to `KX` at 3504; `evaluate`'s `Err`, to `KX` at 2457 with its word (a `VerifierError` variant) in
`x11`. -/
theorem b28_res {bL wb bp bm bk bb : List Hole} {B : Bcv} {tb : Model.TState} {liveC : List Hole}
    {regsC : Reg → Word} {mC : MachineState} {d : E}
    (h : K4 env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb B tb liveC regsC mC d)
    (hk : ∀ regs', Chkd env l t bs live0 R0 m0 τ0 live regs' m bc bL wb bp bm bk bb B tb →
      Run p i Q ret top rest m0 5336 regs' m)
    (hv : ∀ regs', KX env l t bs live0 R0 m0 τ0 live regs' m bc bL wb bp bm bk bb B tb liveC regsC mC →
      Run p i Q ret top rest m0 7008 regs' m)
    (he : ∀ regs', KX env l t bs live0 R0 m0 τ0 live regs' m bc bL wb bp bm bk bb B tb liveC regsC mC →
      (regs' .x11).toNat < errVariants → Run p i Q ret top rest m0 4914 regs' m) :
    Run p i Q ret top rest m0 4906 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hs := V.sp_toNat
  have hlim := V.lim
  have h16 := V.al
  have hwt := V.win.top_le
  have hw : WindowsH env top m := V.win.after hcd
  have G := h.k.g
  have hT := h.k.chk
  have e3c0 : top + 18446744073709551088#64 = spOf R0 + 960#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e3c8 : top + 18446744073709551096#64 = spOf R0 + 968#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e3d0 : top + 18446744073709551104#64 = spOf R0 + 976#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have hKX : ∀ {regs' : Reg → Word}, regs' .x2 = spOf R0 → regs' .x20 = regs .x20 → regs' .x21 = regs .x21 →
      regs' .x22 = regs .x22 → regs' .x23 = regs .x23 → regs' .x24 = regs .x24 →
      ((Model.verifyBusBalanceRust l bc).run t = none ∧ ¬ VerifyBusBalanceFail l bc t) →
      KX env l t bs live0 R0 m0 τ0 live regs' m bc bL wb bp bm bk bb B tb liveC regsC mC :=
    fun r2 r20 r21 r22 r23 r24 hm => ⟨G.rg r2 r21 r22 r23 r24, r20.trans h.k.x20, hm⟩
  have hR : regs .x2 = top + 18446744073709550128#64 := G.fr.sp.trans V.sp_eq
  have hbv : (regs .x27, regs .x25) = Model.limbs B.bv := by rw [h.k.x27, h.k.x25]; exact G.h.bv
  have hok : ∀ v, Model.evaluateRust bc (B.bpoint l) = some v → m.getMem (spOf R0 + 960#64) = 0#64 ∧
      m.getMem (spOf R0 + 968#64) = (Model.limbs v).1 ∧ m.getMem (spOf R0 + 976#64) = (Model.limbs v).2 := by
    intro v hv
    have hr := h.res
    rw [hv] at hr
    simpa [Spec.Transcript.ResultEAt, EAt, Layouts.ResultE.Ok.tag, Layouts.ResultE.Ok.f0, Layouts.E.c0,
      Layouts.E.c1, BitVec.add_assoc] using hr
  have hno : Model.evaluateRust bc (B.bpoint l) = none → m.getMem (spOf R0 + 960#64) ≠ 0#64 := by
    intro hv
    have hr := h.res
    rw [hv] at hr
    have h1 := hr.1
    simp only [BitVec.add_zero] at h1
    rw [show (960#64 : Word) = 0x3c0#64 from rfl, h1]; decide
  have e968 : spOf R0 + 0x3c0#64 + 8#64 = spOf R0 + 968#64 := by rw [BitVec.add_assoc]; rfl
  have hs14 : spentTo l bc 12 + eqKernelD 4 ≤ spentTo l bc 14 := by
    rw [spentTo_fourteen]; have e3 : eqKernelP 4 = eqKernelD 4 := by simp [eqKernelP]
    omega
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [4914, 7008, 5336] with [hL]
  all_goals subst hP
  all_goals simp only [e3c0, e3c8, e3d0] at *
  · have hm : (Model.verifyBusBalanceRust l bc).run t = none ∧ ¬ VerifyBusBalanceFail l bc t := by
      cases hev : Model.evaluateRust bc (B.bpoint l) with
      | none => exact absurd hc_1 (hno hev)
      | some v =>
        obtain ⟨-, h1, -⟩ := hok v hev
        refine chk_err G.h.model G.h.pt_mem G.h.pt_bc G.h.mem_len (not_chkFail h.k.dot h.eval) ?_
        rw [when_on hT]
        refine body_value h.k.dot h.k.cl hev fun hq => hc (or_xor_zero.2 ⟨?_, ?_⟩)
        · rw [h1, hq]; exact (congrArg Prod.fst hbv).symm
        · rw [(hok v hev).2.2, hq]; exact (congrArg Prod.snd hbv).symm
    exact hv _ (hKX ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..)
      (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..) hm) hcd
  · have hm : (chkdRun l bc).run t = some (B, tb) := by
      cases hev : Model.evaluateRust bc (B.bpoint l) with
      | none => exact absurd hc_1 (hno hev)
      | some v =>
        obtain ⟨-, h1, h2⟩ := hok v hev
        obtain ⟨e1, e2⟩ := or_xor_zero.1 hc
        refine chkd_pass G.h.model h.k.dot h.k.cl hev ?_
        have e : Model.limbs v = Model.limbs B.bv :=
          Prod.ext (h1.symm.trans (e1.trans (congrArg Prod.fst hbv)))
            (h2.symm.trans (e2.trans (congrArg Prod.snd hbv)))
        rw [← Model.ofLimbsW_limbs v, e, Model.ofLimbsW_limbs]
    exact hk _ (V.kb_chkd (G.rg ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (Tactic.rf_get_x21 ..)
      (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..)) hs14 hm (fun ⟨_, hf⟩ => h.eval hf)
      ((Tactic.rf_get_x26 ..).trans h.k.x20)) hcd
  · cases hev : Model.evaluateRust bc (B.bpoint l) with
    | some v => exact absurd (hok v hev).1 hc
    | none =>
      have hm := chk_err G.h.model G.h.pt_mem G.h.pt_bc G.h.mem_len (not_chkFail h.k.dot h.eval)
        (by rw [when_on hT]; exact body_eval h.k.dot h.k.cl hev)
      have hwd := h.err hev
      rw [e968] at hwd
      exact he _ (hKX ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..)
        (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..) hm)
        (by simp only [Tactic.rf_get_x11]; exact hwd) hcd

end Vx

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Vx.b28_res' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Vx.b28_res

end Rv64mc.ProofF.Bus.VerifyBusBalance
