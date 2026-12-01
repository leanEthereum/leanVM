/-
  Rv64mc.Proof.Bus.TableSumcheckB.Lower

  `table_sumcheck`'s no-abort precondition at a lower heap end (`preB_lower`), what `HoldsT.within` takes: every
  window `TableSumcheckT.Ctx` names lies below the entry's `NEXT` or on the stack (`Placed`), so it is a window of
  the lowered heap too. `sret` and the transcript lie above the stack top; the tables, the heights and the equality
  point below `NEXT` or on the stack by `Shape`; `bus_forms`, each of its vectors and their forms' terms below `NEXT`
  (`BusFormsT`, the buffers `Live`); the two powers' slices owned.

  ## Main results

  * `vec_block`, `elem_placed`, `formT_lower`, `formsT_lower`, `busFormsT_lower`, `esl_lower`, `ctx_lower`,
    `shape_lower`, `preB_lower`
-/

import Rv64mc.Proof.Bus.TableSumcheckB.Defs

namespace Rv64mc.Proof.Bus.TableSumcheckB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Layout.FormReprT (FormT FormsT TermsT)
open Rv64mc.Proof.Bus.TableSumcheckT (Ctx ESl BusFormsT tr)

variable {env : Env} {m : MachineState} {hE : Word}

/-- **A vector's elements lie in its buffer**, below `NEXT`. -/
theorem vec_block {a : Word} {s : Nat} (h : VecT env m a s) :
    (vecLen m a).toNat = 0 ∨ (vecPtr m a).toNat + s * (vecLen m a).toNat ≤ (env.next m).toNat := by
  obtain ⟨-, ⟨-, -, hb, -⟩, hl⟩ := h
  rw [Runtime.VecHdrT.vecCap_eq] at hl
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq] at hb
  rcases hb with h0 | ⟨-, hlv, -⟩
  · left; omega
  · right
    unfold Env.Live at hlv
    have : s * (vecLen m a).toNat ≤ (m.getMem a).toNat * s := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_right s hl
    rw [Runtime.VecHdrT.vecPtr_eq]
    omega

/-- The `k`-th element of a vector, `e ≤ s` of its bytes, below `NEXT`. -/
theorem elem_placed {a : Word} {s k e : Nat} (h : VecT env m a s) (hk : k < (vecLen m a).toNat) (he : e ≤ s) :
    Placed env m (vecPtr m a + BitVec.ofNat 64 (s * k)) e := by
  have hnx := (env.next m).isLt
  rcases vec_block h with h0 | hb
  · omega
  have : s * k + s ≤ s * (vecLen m a).toNat := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left s hk
  left
  rw [toNat_add_ofNat (by omega)]
  omega

/-- **A `Form` at a lower heap end**, its header `Placed`. -/
theorem formT_lower {a : Word} (h : FormT env m a) (hp : Placed env m a 24)
    (hn : (env.next m).toNat ≤ env.heapEnd.toNat) (hle : (env.next m).toNat ≤ hE.toNat) :
    FormT (env.lowerHeap hE) m a :=
  ⟨Runtime.WinB.VecT.lower h.1 hp hn hle, fun t ht =>
    Runtime.WinB.VecT.lower (h.2 t ht) (elem_placed h.1 ht (by decide)) hn hle⟩

/-- **`n` `Form`s at a lower heap end**, their block `Placed`. -/
theorem formsT_lower {q : Word} {n : Nat} (h : FormsT env m q n) (hp : n = 0 ∨ q.toNat + 24 * n ≤ (env.next m).toNat)
    (hq : n = 0 ∨ q.toNat + 24 * n < 2 ^ 64)
    (hn : (env.next m).toNat ≤ env.heapEnd.toNat) (hle : (env.next m).toNat ≤ hE.toNat) :
    FormsT (env.lowerHeap hE) m q n := fun i hi => by
  refine formT_lower (h i hi) (.inl ?_) hn hle
  rcases hp with h0 | hp
  · omega
  rcases hq with h0 | hq
  · omega
  rw [toNat_add_ofNat (by omega)]
  omega

/-- **`bus_forms` at a lower heap end.** -/
theorem busFormsT_lower {q : Word} {n : Nat} (h : BusFormsT env m q n)
    (hn : (env.next m).toNat ≤ env.heapEnd.toNat) (hle : (env.next m).toNat ≤ hE.toNat) :
    BusFormsT (env.lowerHeap hE) m q n := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1.imp id fun ⟨hw, ha, hb⟩ => ⟨Runtime.WinB.InWin.lower hw (.inl hb) hn hle, ha, hb⟩, fun i hi => ?_⟩
  rcases h1 with h0 | ⟨hw, -, hb⟩
  · omega
  have hlt := hw.lt
  have hhd : Placed env m (q + BitVec.ofNat 64 (24 * i)) 24 := by
    left
    rw [toNat_add_ofNat (by omega)]
    omega
  obtain ⟨hv, hf⟩ := h2 i hi
  have hnx := (env.next m).isLt
  have hb' := vec_block hv
  refine ⟨Runtime.WinB.VecT.lower hv hhd hn hle, formsT_lower hf (hb'.imp id fun h => by omega)
    (hb'.imp id fun h => by omega) hn hle⟩

/-- A slice owned by the caller, at a lower heap end. -/
theorem esl_lower {top q : Word} {n : Nat} (h : ESl env m top q n) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hn : (env.next m).toNat ≤ env.heapEnd.toNat) (hle : (env.next m).toNat ≤ hE.toNat) :
    ESl (env.lowerHeap hE) m top q n :=
  ⟨h.1, h.2.imp id fun ⟨hw, ha⟩ =>
    ⟨Runtime.WinB.InWin.lower hw (Multilinear.OwnSliceB.placed_of_owned h.1 hlim) hn hle, ha⟩⟩

/-- **`TableSumcheckT.Ctx` at a lower heap end**, with `Shape` and the stream `Placed`. -/
theorem ctx_lower {top : Word} {regs : Reg → Word} (hC : Ctx env top regs m) (hS : Shape env regs m)
    (hx2 : regs .x2 = top) (hsp : Transcript.TranscriptOkB.StreamPlaced env m (tr m top))
    (hlim : env.stackLimit.toNat ≤ top.toNat) (hn : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hle : (env.next m).toNat ≤ hE.toNat) : Ctx (env.lowerHeap hE) top regs m := by
  have hS1 := hC.hS
  refine ⟨Runtime.WinB.InWin.lower hC.wS (.inr (by omega)) hn hle, hC.aS, hC.hS,
    Transcript.TranscriptOkB.TranscriptAtT.lower hC.tT hC.tO hsp hlim hn hle, hC.tO, hC.hT, hC.apST, hC.apSP,
    ?_, ?_, busFormsT_lower hC.forms hn hle, esl_lower hC.cp hlim hn hle, esl_lower hC.fp hlim hn hle, ?_⟩
  · rcases hC.tab with h0 | ⟨hw, ha⟩
    · exact .inl h0
    rcases hS.tabLow with h | h
    · exact .inl (BitVec.eq_of_toNat_eq h)
    · exact .inr ⟨Runtime.WinB.InWin.lower hw (.inl h) hn hle, ha⟩
  · rcases hC.log with h0 | ⟨hw, ha⟩
    · exact .inl h0
    rcases hS.hLow with h | h
    · exact .inl (BitVec.eq_of_toNat_eq h)
    · exact .inr ⟨Runtime.WinB.InWin.lower hw (.inl h) hn hle, ha⟩
  · rcases hC.eq with h0 | ⟨hw, ha⟩
    · exact .inl h0
    have e := hS.eqP
    rw [eqN, hx2] at e
    rcases e with h | h
    · exact .inl (BitVec.eq_of_toNat_eq h)
    · exact .inr ⟨Runtime.WinB.InWin.lower hw h hn hle, ha⟩

/-- `Shape` reads `NEXT` and the stack's limit only, which lowering the heap's end keeps. -/
theorem shape_lower {regs : Reg → Word} (h : Shape env regs m) : Shape (env.lowerHeap hE) regs m :=
  ⟨h.tabLow, h.hLow, h.hT, h.hEq, h.op, h.nc, h.forms, h.eqP⟩

/-- **`PreB` at the heap end `NEXT + tsBudget`**: every window `Placed`, the shape and the tag unchanged. -/
theorem preB_lower {need : Nat} {ret top : Word} {regs : Reg → Word} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m)
    (hle : (env.next m).toNat + tsBudget regs m = hE.toNat) : PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨hC, hS, hg, hsp, hf⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  refine ⟨ctx_lower hC hS rfl hsp hlim hn hge, shape_lower hS, hg, hsp, ?_⟩
  unfold Fits
  rw [Env.lowerHeap_heapEnd hhE]
  exact Nat.le_of_eq hle

end Rv64mc.Proof.Bus.TableSumcheckB
