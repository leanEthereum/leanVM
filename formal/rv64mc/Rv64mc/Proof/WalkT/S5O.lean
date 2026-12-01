/-
  Rv64mc.Proof.WalkT.S5O

  The column claims' outer loop in `walk` (template labels 321 to 381), by `Total.loop` on the rows left of six: the
  head (`hd`), the reserve (`rs`), the inner loop's setup (`pi`) and the inner loop (`il`), the next row (`nx`), to
  label 382 (`I382`). With `s5a`, `walk`'s part `S5` from `I285s` to label 382 or the error exit (`s5ab`).

  ## Main results

  * `ol`, `s5ab`
-/

import Rv64mc.Proof.WalkT.S5R
import Rv64mc.Proof.WalkT.S5IL

namespace Rv64mc.Proof.WalkT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.CloneT (CloneSpecT)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

/-- **The column claims' outer loop**, from its head with `k` rows done, to label 382. -/
theorem ol (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC needR : Nat} (hnC : 1264 + needC ≤ need) (hnR : 1264 + needR ≤ need)
    (hcl : CloneSpecT env 16 p L.clone.idx needC)
    (hdr : Runtime.DoReserveT.DoReserveSpecT env p L.doReserveAndHandleGlobal.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) {Ms : MachineState} {c0 q0 rq rn : Word} (hH : H5 env top regs m Ms c0 q0)
    (hRS : RowsS env Ms c0 q0 rq rn) (gX : Goes env p i Q ret top rest regs m 764 (I382 Ms c0 q0 rq rn)) :
    ∀ n R M, (∃ k, n = 6 - k ∧ OInv Ms c0 q0 rq rn k env ret top regs m R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 652, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  refine Total.loop (I := rvIsa) (fun n R M => ∃ k, n = 6 - k ∧ OInv Ms c0 q0 rq rn k env ret top regs m R M)
    fun n R M ⟨k, hn, hI⟩ ih => ?_
  have hk6 : k < 6 := hI.2.2.2.2.2.1
  have gN := nx env p i L hp hlim hal hW hC hH (k := k)
    (fun R M h => ih (n - 1) R M (by omega) ⟨k + 1, by omega, h⟩) gX
  have gP := pi env p i L hp hlim hal hW hC hH hRS (k := k)
    fun c q l R M h => il env p i L hp hL hnC hcl hstop hstk hal hW hC hH hRS gN _ R M ⟨0, rfl, h⟩
  exact hd env p i L hp hlim hal hW hRS gX gN (rs env p i L hp hL hnR hdr hstop hstk hal hW hC hH gP) gP R M hI

/-- **`S5` to label 382**: from `I285s`, the head (`s5a`) and the column claims' loop (`ol`), to the error exit or
    label 382. -/
theorem s5ab (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC needR : Nat} (hn : 1264 ≤ need) (hnC : 1264 + needC ≤ need) (hnR : 1264 + needR ≤ need)
    (hcl : CloneSpecT env 16 p L.clone.idx needC)
    (hdr : Runtime.DoReserveT.DoReserveSpecT env p L.doReserveAndHandleGlobal.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (g192 : Goes env p i Q ret top rest regs m 384 X192)
    (gC : ∀ (c0 q0 rq rn : Word) (Ms : MachineState), H5 env top regs m Ms c0 q0 → RowsS env Ms c0 q0 rq rn →
      Goes env p i Q ret top rest regs m 764 (I382 Ms c0 q0 rq rn)) :
    Goes env p i Q ret top rest regs m 570 I285s :=
  s5a env p i L hp hn hstk hal hW hC g192 fun c0 q0 rq rn Ms hH hRS R M h =>
    ol env p i L hp hL hnC hnR hcl hdr hstop hstk hal hW hC hH hRS (gC c0 q0 rq rn Ms hH hRS) _ R M ⟨0, rfl, h⟩

end Rv64mc.Proof.WalkT

/-- info: 'Rv64mc.Proof.WalkT.s5ab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkT.s5ab
