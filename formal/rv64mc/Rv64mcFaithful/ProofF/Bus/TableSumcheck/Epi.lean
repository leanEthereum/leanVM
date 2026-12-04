/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.Epi

  **`table_sumcheck`'s epilogue** (labels 1521 to 1535): the thirteen saves restored from `mem0`, the frame popped,
  and the return, to `ContractXTH`'s postcondition for any spec of the final live set.

  ## Main results

  * `epi`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.ScOk

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bytecode.Evaluate (At)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

/-- A write set with no owned blocks is inside the one with `own`. -/
theorem mayWrite_own {sl : Word} {ae : AllocEnv} {live own : List Hole} {top : Word} {out : Word → Prop} {a : Word}
    (h : MayWriteH sl ae live [] top out a) : MayWriteH sl ae live own top out a := by
  rcases h with h | h | h | ⟨h1, h2, h3⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr ⟨h1, h2, fun ⟨b, hb, _, hm⟩ => h3 ⟨b, hb, List.not_mem_nil, hm⟩⟩))

set_option linter.unusedVariables false in -- `hL`, read by the executor's `with`
set_option rv_sym.heap true in
/-- **Labels 1521 to 1535**: the saves restored and the frame popped; with `lv` the final live set, any `spec` of
the final memory at `lv` and the drift's `PostRel` give `HoldsTH.post` of `ContractXTH`'s heap postcondition. -/
theorem epi {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState} {live own lv : List Hole}
    {τ τ' D : Nat} {Out : (Reg → Word) → MachineState → Word → Prop}
    {spec : (Reg → Word) → MachineState → List Hole → Prop}
    (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat)
    (h16 : top.toNat % 16 = 0) (hx2 : regs .x2 = top)
    (hk : ∀ r' m', HoldsTH.post env (fun _ _ r' m' => HeapPost env.alloc live own τ D (spec r' m') m')
      (HeapW env live own Out) ret top regs m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    {r : Reg → Word} {M : MachineState} (h2 : r .x2 = top + 18446744073709551040#64)
    (hM : Mx env (Out regs m) live lv τ' top ret regs m M) (hrel : PostRel live own τ D lv)
    (hs : ∀ r', spec r' M lv) :
    At p i Q ret top rest 3042 r M := by
  obtain ⟨⟨g, hA, -⟩, hFr, hSv, hSt, hW, hcd⟩ := hM
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := hW.winFacts
  have hR := h2
  unfold At
  rv_introT hR
  rv_symTH hp with [hL]
  · rw [Tactic.rf_get_x1]
    exact (Bus.FromElemForms.mem0_read (by omega)).1
  · obtain ⟨-, r8, r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27⟩ :=
      Bus.FromElemForms.mem0_read (m := m) (ret := ret) (regs := regs) (top := top) (by omega)
    exact ⟨rfl, by rw [Tactic.rf_get_x8, r8], by rw [Tactic.rf_get_x9, r9], by rw [Tactic.rf_get_x18, r18],
      by rw [Tactic.rf_get_x19, r19], by rw [Tactic.rf_get_x20, r20], by rw [Tactic.rf_get_x21, r21],
      by rw [Tactic.rf_get_x22, r22], by rw [Tactic.rf_get_x23, r23], by rw [Tactic.rf_get_x24, r24],
      by rw [Tactic.rf_get_x25, r25], by rw [Tactic.rf_get_x26, r26], by rw [Tactic.rf_get_x27, r27]⟩
  · exact fun a ha => hFr a fun h => ha (mayWrite_own h)
  · exact ⟨g, lv, hA, hrel, hs _⟩

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.epi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms epi

end Rv64mc.ProofF.Bus.TableSumcheck
