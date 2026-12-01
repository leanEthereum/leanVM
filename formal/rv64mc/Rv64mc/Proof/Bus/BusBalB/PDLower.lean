/-
  Rv64mc.Proof.Bus.BusBalB.PDLower

  `verify_bus_balance`'s no-abort precondition at a lower heap end (`preB_lower`), what `HoldsT.within` takes: every
  window `BusBalT.Ctx` names lies below the entry's `NEXT` or on the stack, so it is a window of the lowered heap
  too. The result and the transcript lie above the stack top; the `Layout` and its bytecode are owned by the caller;
  the tables, the bus blocks' and the bytecode's blocks' headers lie in their vectors' buffers, below `NEXT`
  (`TableSumcheckB.elem_placed`); every other fact reads `NEXT`, not the heap's end.

  ## Main results

  * `placed_off`, `blocksF_lower`, `layoutT_lower`, `ctx_lower`, `layoutAt_lower`, `preB_lower`
-/

import Rv64mc.Proof.Bus.BusBalB.Defs
import Rv64mc.Proof.Bus.TableSumcheckB.Lower

namespace Rv64mc.Proof.Bus.BusBalB.PD

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Bus.BusBalT (Ctx LayoutT BlocksF)
open Rv64mc.Proof.Bus.TableSumcheckB (vec_block elem_placed formsT_lower)

variable {env : Env} {m : MachineState} {top hE : Word}

/-- `j` bytes at `a + c` within an object of `n` bytes the caller owns are `Placed`. -/
theorem placed_off {a c : Word} {n j : Nat} (ho : env.Owned m top a n) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hc : c.toNat + j ≤ n) : Placed env m (a + c) j := by
  have h2 := ho.2
  have e : (a + c).toNat = a.toNat + c.toNat := by rw [BitVec.toNat_add]; omega
  unfold Placed
  rcases ho.1 with h | h <;> omega

/-- **A side's blocks at a lower heap end**, its header `Placed`. -/
theorem blocksF_lower {S : Word} (hV : VecT env m S 48) (hB : BlocksF env m (vecPtr m S) (vecLen m S).toNat)
    (hp : Placed env m S 24) (hn : (env.next m).toNat ≤ env.heapEnd.toNat) (hle : (env.next m).toNat ≤ hE.toNat) :
    VecT (env.lowerHeap hE) m S 48 ∧ BlocksF (env.lowerHeap hE) m (vecPtr m S) (vecLen m S).toNat := by
  refine ⟨Runtime.WinB.VecT.lower hV hp hn hle, fun j hj => ?_⟩
  obtain ⟨hv, hf⟩ := hB j hj
  have hnx := (env.next m).isLt
  have hb := vec_block hv
  exact ⟨Runtime.WinB.VecT.lower hv (elem_placed hV hj (by decide)) hn hle,
    formsT_lower hf (hb.imp id fun h => by omega) (hb.imp id fun h => by omega) hn hle⟩

/-- **The `Layout`'s `LayoutT` at a lower heap end**: the `Layout` and its bytecode owned, every element header in
    its vector's buffer. -/
theorem layoutT_lower {a : Word} (h : LayoutT env m top a) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hn : (env.next m).toNat ≤ env.heapEnd.toNat) (hle : (env.next m).toNat ≤ hE.toNat) :
    LayoutT (env.lowerHeap hE) m top a := by
  obtain ⟨hw, ha, ho, ⟨hV, hT⟩, ⟨hV1, hB1⟩, ⟨hV2, hB2⟩, ⟨hV3, hB3⟩, ⟨hbw, hba, hbo, hbV, hbB⟩⟩ := h
  have p0 : Placed env m a 24 := by
    have := placed_off (c := 0#64) (j := 24) ho hlim (by decide); rwa [BitVec.add_zero] at this
  refine ⟨Multilinear.OwnSliceB.inWin_lower hw ho hlim hn hle, ha, ho,
    ⟨Runtime.WinB.VecT.lower hV p0 hn hle, fun i hi =>
      Runtime.WinB.VecT.lower (hT i hi) (elem_placed hV hi (by decide)) hn hle⟩,
    blocksF_lower hV1 hB1 (placed_off ho hlim (by decide)) hn hle,
    blocksF_lower hV2 hB2 (placed_off ho hlim (by decide)) hn hle,
    blocksF_lower hV3 hB3 (placed_off ho hlim (by decide)) hn hle,
    ⟨Multilinear.OwnSliceB.inWin_lower hbw hbo hlim hn hle, hba, hbo, ?_, fun j hj => ?_⟩⟩
  · have := placed_off (c := 0#64) (j := 24) hbo hlim (by decide)
    rw [BitVec.add_zero] at this
    exact Runtime.WinB.VecT.lower hbV this hn hle
  · obtain ⟨hv, hm⟩ := hbB j hj
    exact ⟨Runtime.WinB.VecT.lower hv (elem_placed hbV hj (by decide)) hn hle, hm⟩

/-- **`BusBalT.Ctx` at a lower heap end**, with the proof's stream `Placed`. -/
theorem ctx_lower {regs : Reg → Word} (hC : Ctx env top regs m)
    (hsp : Transcript.TranscriptOkB.StreamPlaced env m (regs .x12)) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hn : (env.next m).toNat ≤ env.heapEnd.toNat) (hle : (env.next m).toNat ≤ hE.toNat) :
    Ctx (env.lowerHeap hE) top regs m :=
  ⟨Transcript.TranscriptOkB.TranscriptAtT.lower hC.tT hC.tO hsp hlim hn hle, hC.tO, hC.hT,
    Runtime.WinB.InWin.lower hC.wS (.inr (by have := hC.hS; omega)) hn hle, hC.aS, hC.hS, hC.apST, hC.apSP,
    hC.apSL, hC.apLT, layoutT_lower hC.lay hlim hn hle⟩

/-- **The `Layout`'s `LayoutAt` at any heap end**: it reads `NEXT` alone. -/
theorem layoutAt_lower {a : Word} {l : Model.LayoutRust} {bc : Model.BytecodeRust}
    (h : Spec.Bus.LayoutAt env m a l bc) : Spec.Bus.LayoutAt (env.lowerHeap hE) m a l bc :=
  ⟨h.logMemory, h.logMemory_lt, h.logBytecode, h.logBytecode_lt, h.tables, h.push, h.pull, h.count,
    ⟨h.bytecode.len, h.bytecode.iv, h.bytecode.blocks⟩⟩

/-- **`PreB` at the heap end `NEXT + bbB`**: `Ctx` by `ctx_lower`, `CtxB` reading `NEXT` alone but for its room. -/
theorem preB_lower {need : Nat} {ret : Word} {regs : Reg → Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m)
    (hle : (env.next m).toNat + bbB = hE.toNat) : PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨hC, hbc⟩, hCB⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by have := hCB.fit; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  refine ⟨⟨ctx_lower hC hCB.sp hlim hn hge, hbc⟩, ⟨hCB.bc, hCB.gr, hCB.sp,
    hCB.lay.imp fun _ => Exists.imp fun _ h => ⟨layoutAt_lower h.1, h.2⟩, hCB.pos, ?_⟩⟩
  show (env.next m).toNat + bbB ≤ (env.lowerHeap hE).heapEnd.toNat
  rw [Env.lowerHeap_heapEnd hhE]
  exact Nat.le_of_eq hle

end Rv64mc.Proof.Bus.BusBalB.PD
