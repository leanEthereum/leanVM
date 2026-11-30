/-
  Rv64mc.Proof.WalkC.S5Loop

  The column claims' outer loop in `walk`'s combined part `S5C` (template labels 321 to 381), `WalkB.olB` re-run over
  the combined cuts, and `S5C`'s prefix from `I285C` to label 382 (`I382C`) or the error exit. The inner loop (labels
  347 to 371, `IInvC` to `N321C`) is a hypothesis (`ILC`): its combined proof is not done (the clone of an empty
  point is not known to point below `NEXT`, which `ColumnClaimAt` asks).

  ## Main definitions

  * `ILC`

  ## Main results

  * `olC`, `s5bC`
-/

import Rv64mc.Proof.WalkC.S5Row

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Rv64mc.Spec.Runtime
open Rv64mc.Proof.WalkT (Inv Goes Ctx H5 RowsS)
open Rv64mc.Proof.WalkB (CtxB SB5)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

/-- **The inner loop's combined statement** at row `k` of the loop from `Ms`: from its head with `t` values done to
    row `k` done (`N321C`). -/
def ILC (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame)
    (regs : Reg → Word) (m : MachineState) (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof)
    (Ms : MachineState) (c0 q0 rq rn : Word) (La : Model.LayoutRust) : Prop :=
  ∀ (k : Nat) (c q l0 vn vp : Word), Goes env p i Q ret top rest regs m 642 (N321C Ms c0 q0 rq rn La k bc pi pf) →
    ∀ n R M, (∃ t, n = vn.toNat - t ∧ IInvC Ms c0 q0 rq rn La k c q l0 vn vp t bc pi pf env ret top regs m R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 694, ret, top⟩ :: rest, R, M⟩

/-- **The column claims' outer loop**, from its head with `k` rows done, to label 382, the inner loop given. -/
theorem olC (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needR : Nat} (hnR : 1264 + needR ≤ need)
    (hdr : HoldsT env p L.doReserveAndHandleGlobal.idx needR (Runtime.GrowAmortizedB.GrowPreB env)
      (fun regs m r' m' => Runtime.DoReserveB.DoReservePostB env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Runtime.GrowAmortizedB.gaBudget regs m) GrowOut)
    (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) {Ms : MachineState} {c0 q0 rq rn : Word}
    {La : Model.LayoutRust} {bcL : Model.BytecodeRust} (hH : H5 env top regs m Ms c0 q0)
    (hRS : RowsS env Ms c0 q0 rq rn) (hSB : SB5 env top regs m Ms c0 q0 rq rn La bcL)
    (hIL : ILC env p i Q ret top rest regs m bc pi pf Ms c0 q0 rq rn La)
    (gX : Goes env p i Q ret top rest regs m 764 (I382C Ms c0 q0 rq rn La bc pi pf)) :
    ∀ n R M, (∃ k, n = 6 - k ∧ OInvC Ms c0 q0 rq rn La k bc pi pf env ret top regs m R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 652, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  refine Total.loop (I := rvIsa)
    (fun n R M => ∃ k, n = 6 - k ∧ OInvC Ms c0 q0 rq rn La k bc pi pf env ret top regs m R M)
    fun n R M ⟨k, hn, hI⟩ ih => ?_
  have hk6 : k < 6 := hI.1.1.2.2.2.2.2.1
  have gN := nxC p i L hp bc pi pf hlim hal hW hC hH (k := k) (rq := rq) (rn := rn) (La := La)
    (fun R M h => ih (n - 1) R M (by omega) ⟨k + 1, by omega, h⟩) gX
  have gP := piC p i L hp bc pi pf hlim hal hW hC hH hRS hSB (k := k)
    fun c q l R M h => hIL k c q l _ _ gN _ R M ⟨0, rfl, h⟩
  exact hdC p i L hp bc pi pf hlim hal hW hRS hSB gX
    (rsC p i L hp hL hnR hdr bc pi pf hstk hal hW hC hCB hH hSB gP) gP R M hI

/-- **`S5C` to label 382**: from `I285C`, the head (`s5aC`) and the column claims' loop (`olC`), to the error exit or
    label 382, the first state's facts `SB5` given, the inner loop given. -/
theorem s5bC (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needR : Nat} (hn : 1264 ≤ need) (hnR : 1264 + needR ≤ need)
    (hdr : HoldsT env p L.doReserveAndHandleGlobal.idx needR (Runtime.GrowAmortizedB.GrowPreB env)
      (fun regs m r' m' => Runtime.DoReserveB.DoReservePostB env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Runtime.GrowAmortizedB.gaBudget regs m) GrowOut)
    (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m)
    (hIL : ∀ (c0 q0 rq rn : Word) (Ms : MachineState) (La : Model.LayoutRust),
      ILC env p i Q ret top rest regs m bc pi pf Ms c0 q0 rq rn La)
    (g192 : Goes env p i Q ret top rest regs m 384 (X192C bc pi pf))
    (gC : ∀ (c0 q0 rq rn : Word) (Ms : MachineState) (La : Model.LayoutRust) (bcL : Model.BytecodeRust),
      H5 env top regs m Ms c0 q0 → RowsS env Ms c0 q0 rq rn → SB5 env top regs m Ms c0 q0 rq rn La bcL →
      Goes env p i Q ret top rest regs m 764 (I382C Ms c0 q0 rq rn La bc pi pf)) :
    Goes env p i Q ret top rest regs m 570 (I285C bc pi pf) :=
  s5aC p i L hp hn bc pi pf hstk hal hW hC g192 fun c0 q0 rq rn Ms La bcL hH hRS hSB R M h =>
    olC p i L hp hL hnR hdr bc pi pf hstk hal hW hC hCB hH hRS hSB (hIL c0 q0 rq rn Ms La)
      (gC c0 q0 rq rn Ms La bcL hH hRS hSB) _ R M ⟨0, rfl, h⟩

end Rv64mc.Proof.WalkC

/-- info: 'Rv64mc.Proof.WalkC.olC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.olC

/-- info: 'Rv64mc.Proof.WalkC.s5bC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.s5bC
