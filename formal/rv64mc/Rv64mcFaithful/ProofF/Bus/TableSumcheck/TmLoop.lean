/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.TmLoop

  **`table_sumcheck`'s terminal loop** (labels 1235 to 1369 and 1191 to 1234,
  `campaign/faithful/maps/table_sumcheck.md`, `TM k`): by induction from `TM k`, each table through `tm_pre`, `tm_vals` and `tm_fin`, to label 1408 with the
  terminal `tacc c z` (`z` the zip's length). The stops are the constraints', the values' allocation's, the forms'
  evaluation's and the values' `dot`'s.

  ## Main results

  * `tm_loop`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.TmFin

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Shared.Contracts (DotC ClmulC)
open Rv64mc.ProofF.Layout.TableConstraints (ConstraintsC constraintsP)
open Rv64mc.ProofF.Layout.FormEval (FormEvalC FormFail)
open Rv64mc.ProofF.Bytecode.Evaluate (At)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame}

/-- **The terminal loop**: from `TM k` with `n + 1` tables left, to label 1408 with the terminal `tacc c z`. -/
theorem tm_loop (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hDA7 : L.d_ALLOCATOR_7.addr = 0xa0002008#64) (hDA8 : L.d_ALLOCATOR_8.addr = 0xa0002008#64)
    (hDA9 : L.d_ALLOCATOR_9.addr = 0xa0002008#64) (hF : AffSpecT env p L.allocateFirstFit.idx)
    (hH : HaltH env p L.halt.idx) {nC nD nDe nE nCl : Nat} (hC : ConstraintsC env p L.constraints.idx nC)
    (hD : DotC env p L.dot.idx nD) (hDe : DeallocSpecTC env p L.deallocate.idx nDe)
    (hE : FormEvalC env p L.evaluate.idx nE) (hCl : ClmulC env p L.clmul.idx nCl)
    (hroomC : env.stackLimit.toNat + 0x240 + nC ≤ top.toNat) (hroomD : env.stackLimit.toNat + 0x240 + nD ≤ top.toNat)
    (hroomDe : env.stackLimit.toNat + 0x240 + nDe ≤ top.toNat)
    (hroomE : env.stackLimit.toNat + 0x240 + nE ≤ top.toNat) (hroomCl : env.stackLimit.toNat + 0x240 + nCl ≤ top.toNat)
    {Out : Word → Prop} {live : List Hole} {regs : Reg → Word} {m : MachineState} {c : Tf}
    (hc : TmH env top Out live c) (hx2 : regs .x2 = top)
    (hstopC : ∀ k (hk : k < c.X.length) r M fr st r' m', r' .x10 = 2 →
      (¬ Room env.alloc (ttau c k) (constraintsP c.X[k].1.1.1 r M) ∨
        (c.X[k].1.1.1.opcode = 4 ∧ c.X[k].1.1.2.2.length ≤ 13)) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstopA : ∀ k (hk : k < c.X.length) fr st r' m', r' .x10 = 2 ∧ 0 < c.X[k].1.2.length ∧ ¬ Room env.alloc
      (ttau c k + (if c.X[k].1.1.1.opcode = 4 then alignSize 32 else 0)) (alignSize (16 * c.X[k].1.2.length)) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstopE : ∀ k (hk : k < c.X.length) fr st r' m', r' .x10 = 2 →
      (∃ j, ∃ hj : j < c.X[k].1.2.length, FormFail c.X[k].1.2[j] c.X[k].1.1.2.2) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstopD : ∀ k (hk : k < c.X.length) fr st r' m', r' .x10 = 2 → Model.dotRust c.fps (vals c k hk) = none →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hdone : ∀ r' M', r' .x2 = top + 18446744073709551040#64 →
      r' .x16 = (Model.limbs (tacc c c.X.length).1).1 → r' .x15 = (Model.limbs (tacc c c.X.length).1).2 →
      r' .x21 = c.A30 → Mx env Out live c.lv0 (ttau c c.X.length) top ret regs m M' → Kt env top Out c M' →
      At p i Q ret top rest 2816 r' M') :
    ∀ n k, c.X.length = k + n + 1 → ∀ r M, TM env Out live top ret regs m c k r M → At p i Q ret top rest 2470 r M
  | n, k, hn, r, M, hT => by
    have hk : k < c.X.length := by omega
    refine tm_pre hp hL hae hDA7 hC hD hDe hroomC hroomD hroomDe hc hx2 hk hT (hstopC k hk r M)
      fun r1 M1 hA => ?_
    refine tm_vals hp hL hae hDA8 hF hH hD hE hroomD hroomE hc hx2 hk hA (hstopA k hk) (hstopE k hk)
      (hstopD k hk) fun r2 M2 v hv hV => ?_
    refine tm_fin hp hL hae hDA9 hDe hCl hroomDe hroomCl hc hx2 hk hv hV ?_ ?_
    · intro r3 M3 hk1 hT3
      match n, hn with
      | 0, hn => exact absurd hk1 (by omega)
      | n + 1, hn =>
        exact tm_loop hp hL hae hDA7 hDA8 hDA9 hF hH hC hD hDe hE hCl hroomC hroomD hroomDe hroomE hroomCl hc hx2
          hstopC hstopA hstopE hstopD hdone n (k + 1) (by omega) r3 M3 hT3
    · intro r3 M3 hk1
      have h := hdone r3 M3
      rw [← hk1] at h
      exact h

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.tm_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tm_loop

end Rv64mc.ProofF.Bus.TableSumcheck
