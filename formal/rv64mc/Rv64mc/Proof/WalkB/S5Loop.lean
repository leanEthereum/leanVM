/-
  Rv64mc.Proof.WalkB.S5Loop

  The column claims' outer loop in `walk`'s part `S5X` with no abort (template labels 321 to 381), `WalkT.ol`
  re-run: by `Total.loop` on the rows left of six, the head (`hdB`), the reserve (`rsB`), the inner loop's setup
  (`piB`) and the inner loop (`ilB`), the next row (`nxB`), to label 382 (`I382B`). With the head (`s5aB`), `S5X`'s
  prefix from `I285X` to label 382 or the error exit (`s5bB`): the column claims, at most `157`, each fitting the
  Model layout, `NEXT` within a clone per claim and a reserve per row of the first state's.

  ## Main results

  * `olB`, `s5bB`
-/

import Rv64mc.Proof.WalkB.S5Inner

namespace Rv64mc.Proof.WalkB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.WalkT (Inv Goes Ctx H5 RowsS X192)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

/-- **The column claims' outer loop with no abort**, from its head with `k` rows done, to label 382. -/
theorem olB (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC needR : Nat} (hnC : 1264 + needC ≤ need) (hnR : 1264 + needR ≤ need)
    (hcl : HoldsT env p L.clone.idx needC (Runtime.CloneB.ClonePreB env 16)
      (fun regs m r' m' => Runtime.CloneT.ClonePostT env 16 regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Runtime.CloneB.cloneBudget 16 regs m) SretVecOut)
    (hdr : HoldsT env p L.doReserveAndHandleGlobal.idx needR (Runtime.GrowAmortizedB.GrowPreB env)
      (fun regs m r' m' => Runtime.DoReserveB.DoReservePostB env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Runtime.GrowAmortizedB.gaBudget regs m) GrowOut)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) {Ms : MachineState} {c0 q0 rq rn : Word}
    {La : Model.LayoutRust} {bc : Model.BytecodeRust} (hH : H5 env top regs m Ms c0 q0)
    (hRS : RowsS env Ms c0 q0 rq rn) (hSB : SB5 env top regs m Ms c0 q0 rq rn La bc)
    (gX : Goes env p i Q ret top rest regs m 764 (I382B Ms c0 q0 rq rn La)) :
    ∀ n R M, (∃ k, n = 6 - k ∧ OInvB Ms c0 q0 rq rn La k env ret top regs m R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 652, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  refine Total.loop (I := rvIsa) (fun n R M => ∃ k, n = 6 - k ∧ OInvB Ms c0 q0 rq rn La k env ret top regs m R M)
    fun n R M ⟨k, hn, hI⟩ ih => ?_
  have hk6 : k < 6 := hI.1.2.2.2.2.2.1
  have gN := nxB p i L hp hlim hal hW hC hH (k := k) (rq := rq) (rn := rn) (La := La)
    (fun R M h => ih (n - 1) R M (by omega) ⟨k + 1, by omega, h⟩) gX
  have gP := piB p i L hp hlim hal hW hC hH hRS hSB (k := k)
    fun c q l R M h => ilB p i L hp hL hnC hcl hstk hal hW hC hCB hH hRS hSB gN _ R M ⟨0, rfl, h⟩
  exact hdB p i L hp hlim hal hW hRS hSB gX (rsB p i L hp hL hnR hdr hstk hal hW hC hCB hH hSB gP) gP R M hI

/-- **`S5X` to label 382 with no abort**: from `I285X`, the head (`s5aB`) and the column claims' loop (`olB`), to
    the error exit or label 382, the first state's facts `SB5` given. -/
theorem s5bB (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC needR : Nat} (hn : 1264 ≤ need) (hnC : 1264 + needC ≤ need) (hnR : 1264 + needR ≤ need)
    (hcl : HoldsT env p L.clone.idx needC (Runtime.CloneB.ClonePreB env 16)
      (fun regs m r' m' => Runtime.CloneT.ClonePostT env 16 regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Runtime.CloneB.cloneBudget 16 regs m) SretVecOut)
    (hdr : HoldsT env p L.doReserveAndHandleGlobal.idx needR (Runtime.GrowAmortizedB.GrowPreB env)
      (fun regs m r' m' => Runtime.DoReserveB.DoReservePostB env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Runtime.GrowAmortizedB.gaBudget regs m) GrowOut)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (g192 : Goes env p i Q ret top rest regs m 384 X192)
    (gC : ∀ (c0 q0 rq rn : Word) (Ms : MachineState) (La : Model.LayoutRust) (bc : Model.BytecodeRust),
      H5 env top regs m Ms c0 q0 → RowsS env Ms c0 q0 rq rn → SB5 env top regs m Ms c0 q0 rq rn La bc →
      Goes env p i Q ret top rest regs m 764 (I382B Ms c0 q0 rq rn La)) :
    Goes env p i Q ret top rest regs m 570 I285X :=
  s5aB p i L hp hn hstk hal hW hC g192 fun c0 q0 rq rn Ms La bc hH hRS hSB R M h =>
    olB p i L hp hL hnC hnR hcl hdr hstk hal hW hC hCB hH hRS hSB (gC c0 q0 rq rn Ms La bc hH hRS hSB) _ R M
      ⟨0, rfl, h⟩

end Rv64mc.Proof.WalkB

/-- info: 'Rv64mc.Proof.WalkB.s5bB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.s5bB

/-- info: 'Rv64mc.Proof.WalkB.olB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.olB
