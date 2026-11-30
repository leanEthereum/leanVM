/-
  Rv64mc.Proof.Layout.BuildLayoutF.TailC

  `build_layout` (function 45) from the outer loop's exit to its two tails (group C): `MSF` at pc 630 to `ErrSF` at
  pc 864 (the Model refusing) or `OkSF` at pc 914 (the Model's placements, `log_bytecode`, `stack_log` and Keccak's
  `log_steps`), through `TailMid.mid_okF`, `TailPlace.sh_okF` and the placements loop (`pl_loopF`: `nx_okF`,
  `ex_okF`, `st_okF`, by induction on the kappas left).

  Two hypotheses beyond the brief's: `next`'s contract with the residual kept (`NextR`: `PlacementNextF.SpecF`
  does not say that `next` leaves the residual alone when it does not err, and the loop's exit reads it), and, at the
  outer loop's exit, the heights' pointer below `NEXT` (`TailF'`: `XF` places it there only when there are heights,
  and `column_kappas` needs the heights apart from its result).

  ## Main definitions

  * `TailF'`

  ## Main results

  * `pl_loopF`, `c_ok`, `tailF_of`
-/

import Rv64mc.Proof.Layout.BuildLayoutF.TailPlace

namespace Rv64mc.Proof.Layout.BuildLayoutF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Model
open Rv64mc.Gen.Verifier.Layout.BuildLayout (Link tmpl)

variable {env : Env}

theorem PRF.le {top ret : Word} {regs : Reg → Word} {m : MachineState} {bc : BytecodeRust}
    {rows : List (BitVec 64)} {k : Nat} {R : Reg → Word} {M : MachineState}
    (h : PRF env top ret regs m bc rows k R M) : k ≤ (ksB bc regs rows).length := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := h
  exact h

set_option rv_sym.heap true in
/-- **The placements loop**, from its head with `k` kappas done (pc 822) to the residual's error (pc 864) or the
    `Layout`'s stores (pc 914). -/
theorem pl_loopF {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needN needD : Nat} (hnN : 544 + needN ≤ need) (hnD : 544 + needD ≤ need)
    (hnx : NextR env p L.next.idx needN)
    (hdr : Runtime.DoReserveT.DoReserveSpecT env p L.doReserveAndHandleGlobal.idx needD)
    {bc : BytecodeRust} {rows : List (BitVec 64)}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h914 : ∀ R M, OkSF env top ret regs m bc rows R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 914, ret, top⟩ :: rest, R, M⟩)
    (h864 : ∀ R M, ErrSF env top ret regs m bc rows R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 864, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, PRF env top ret regs m bc rows k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 822, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 544 ≤ top.toNat := by omega
  have key : ∀ d k, (ksB bc regs rows).length - k = d → ∀ R M, PRF env top ret regs m bc rows k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 822, ret, top⟩ :: rest, R, M⟩ := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro k hk R M hI
      exact nx_okF hp hL hnN hnx hstop hneed hW h16 k (ex_okF hp hL hnD hdr hstop hneed hW h16 k
        (st_okF hp hL hlim hW h16 k fun R' M' hI' => ih _ (by have := hI'.le; omega) (k + 1) rfl R' M' hI')
        h914 h864) R M hI
  exact fun k => key _ k rfl

/-- **`TailF` with the heights' pointer below `NEXT`** at the outer loop's exit. -/
def TailF' (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) (bc : BytecodeRust) (rows : List (BitVec 64)) :
    Prop :=
  ∀ (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame) (regs : Reg → Word) (m : MachineState),
    Ctx env p need bc rows Q top regs m →
    (∀ R M, ErrSF env top ret regs m bc rows R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 864, ret, top⟩ :: rest, R, M⟩) →
    (∀ R M, OkSF env top ret regs m bc rows R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 914, ret, top⟩ :: rest, R, M⟩) →
    ∀ R M, MSF env top ret regs m bc rows R M → (R .x19).toNat ≤ (env.next M).toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 630, ret, top⟩ :: rest, R, M⟩

/-- **From the outer loop's exit to the two tails**, with the heights' pointer below `NEXT` there. -/
theorem c_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needK needC needS needN needA needH needD : Nat} (hnK : 544 + needK ≤ need) (hnC : 544 + needC ≤ need)
    (hnS : 544 + needS ≤ need) (hnN : 544 + needN ≤ need) (hnA : 544 + needA ≤ need) (hnH : 544 + needH ≤ need)
    (hnD : 544 + needD ≤ need)
    (hks : KeccakShapeT.specT env p L.keccakShape.idx needK)
    (hck : ColumnKappasW.SpecF env p L.columnKappas.idx needC) (hsk : StackF.SpecF env p L.stack.idx needS)
    (hnx : NextR env p L.next.idx needN)
    (halloc : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop))
    (hhe : Runtime.Aborts env p L.handleError.idx needH)
    (hdr : Runtime.DoReserveT.DoReserveSpecT env p L.doReserveAndHandleGlobal.idx needD) (bc : BytecodeRust)
    (rows : List (BitVec 64)) : TailF' env p i need bc rows := by
  intro Q ret top rest regs m hc h864 h914
  obtain ⟨hstop, hneed, hW, h16, -, -⟩ := hc
  exact mid_okF hp hL hnK hnC hnS hks hck hsk hstop hneed hW h16
    (sh_okF hp hL hnN hnA hnH hnx halloc hhe hstop hneed hW h16
      (pl_loopF hp hL hnN hnD hnx hdr hstop hneed hW h16 h914 h864 1) h864)

/-- **`TailF`** from `TailF'`, where the heights' pointer lies below `NEXT` at the outer loop's exit. -/
theorem tailF_of {p : Lprog (Op Reg) Reg} {i need : Nat} {bc : BytecodeRust} {rows : List (BitVec 64)}
    (h : TailF' env p i need bc rows)
    (hq : ∀ top ret regs m R M, MSF env top ret regs m bc rows R M → (R .x19).toNat ≤ (env.next M).toNat) :
    TailF env p i need bc rows :=
  fun Q ret top rest regs m hc h864 h914 R M hM => h Q ret top rest regs m hc h864 h914 R M hM (hq _ _ _ _ _ _ hM)

end Rv64mc.Proof.Layout.BuildLayoutF

/-- info: 'Rv64mc.Proof.Layout.BuildLayoutF.c_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.BuildLayoutF.c_ok
