/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BlkBase

  **The local cut where a side's two paths meet** (wave B2, parts B32 and B37): label 3320, reached from `BOut`
  (3313 to 3319, the partial total added to `known`) and from B32's skip edge 2869 (`n = 0`, no block, no `LoopAt`).
  Whatever takes over at 3320 starts from this state; its fields mirror the twin `cut_skip` of
  `contract-fuzz/contracts/bus_b2_cuts.py`: `BOut`'s, but the slots the block loop writes after 2869, with the table
  selectors' length in `x11` (from `sp + 0xc8` on the `BOut` path, from `sp + 0x500` on the skip edge) and the sum
  `known + pr` at `sp + 0x108`, `sp + 0x100`.

  ## Main definitions

  * `Sum`: the state at label 3320
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BlkModel

namespace Rv64mc.ProofF.Bus.VerifyBusBalance.Blk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Bus.VerifyBusBalance
open Rv64mc.ProofF.Layout.FormEval (FormFail)
open Rv64mc.ProofF.Bytecode.Evaluate (EvaluateFail)

variable (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (R0 : Reg → Word)
  (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState)

/-- **`Sum`, label 3320**: side `k`'s blocks done (`n` of them, the forms `fn`, the partial total `pr`), before the
selectors' sum: the frame, `x24 = k`, the table selectors' length in `x11`, `known + pr` at `sp + 0x108`,
`sp + 0x100`, both selectors within their capacities, `16 k` at `sp + 0x170`, record `k`'s buffer at `sp + 0xd8`,
`sp + 0xe0`; the records from `k + 1`, `Rest`, the forms, the totals, the heap without the totals' growth, the
transcript, the Model, and the checks so far. -/
structure Sum (bc : Model.BytecodeRust) (bL wb bp bm bk bb : List Hole) (bfs : List (List Hole)) (bfm bt : List Hole)
    (V : Bcv) (tb : Model.TState) (fp0 fp1 : List E) (k : Nat) (fs : List (List Form)) (ts : List E) (S : SideVals)
    (fn : List (List Form)) (pr : E) : Prop where
  fr : Fr env live0 R0 m0 regs m
  sd : SideHd env R0 m0 regs m l
  side : regs .x24 = BitVec.ofNat 64 k
  ntsel : regs .x11 = BitVec.ofNat 64 S.tsel.length
  fsel : m.getMem (spOf R0 + 0xe8#64) = BitVec.ofNat 64 S.fsel.length ∧
    (S.fsel = [] ∨ EsAt m (m.getMem (spOf R0 + 0xf8#64)) S.fsel)
  tsel : S.tsel = [] ∨ EsAt m (m.getMem (spOf R0 + 0x178#64)) S.tsel
  fsel_cap : S.fsel.length ≤ (m.getMem (spOf R0 + 0x4d8#64)).toNat
  tsel_cap : S.tsel.length ≤ (m.getMem (spOf R0 + 0x4f0#64)).toNat
  acc : (m.getMem (spOf R0 + 0x108#64), m.getMem (spOf R0 + 0x100#64)) = Model.limbs (S.known + pr)
  k16 : m.getMem (spOf R0 + 0x170#64) = BitVec.ofNat 64 (16 * k)
  fp : m.getMem (spOf R0 + 0xd8#64) = m.getMem (spOf R0 + BitVec.ofNat 64 (0x3d0 + 80 * k) + 8#64) ∧
    m.getMem (spOf R0 + 0xe0#64) = m.getMem (spOf R0 + BitVec.ofNat 64 (0x3d0 + 80 * k))
  records : RecordsAt env l R0 m0 m V.mid.w V.mid.b fp0 fp1 (k + 1) bfs
  layouts : LayoutsAt l (spOf R0) m bL
  rest : Rest l R0 live m wb bp bm bk bb V
  forms : FormsAt l R0 live m fn (fcAt l (k + 1)).2 bfm
  totals : TotalsAt R0 m ts bt
  heap : HeapAt env live0 τ0 live m (loopOwn bL wb bp bm bk bb bfs bfm bt k R0 m)
    (spentTo l bc (18 + k) - alignSize (4 * GenF.Layouts.E.byteSize))
  transcript : TranscriptAtH env m (R0 .x12) tb bs
  model : BlocksModel l bc t V tb fp0 fp1 k fs ts S (min S.tsel.length (sideBlocks l k).length) fn pr
  early : ¬ (V.mid.pt.length < l.logMemory ∨ V.mid.pt.length < l.logBytecode ∨ V.mid.mem.length < 2 ∨
    (tb.checked = true ∧ EvaluateFail bc (V.bpoint l)))
  sides_ok : ∀ s ∈ List.range k, ¬ ∃ f ts',
    sidesTo l V.mid.pt V.mid.tv V.mid.w V.mid.b fp0 fp1 s = some (f, ts') ∧
      sideFail l.tables V.mid.pt V.mid.tv f s (sideArgs l V.mid.w V.mid.b fp0 fp1 s).1
      (sideArgs l V.mid.w V.mid.b fp0 fp1 s).2.1 (sideArgs l V.mid.w V.mid.b fp0 fp1 s).2.2.1
      (sideArgs l V.mid.w V.mid.b fp0 fp1 s).2.2.2.1 (sideArgs l V.mid.w V.mid.b fp0 fp1 s).2.2.2.2
  blocks_ok : ∀ b' ∈ (sideBlocks l k).take (min S.tsel.length (sideBlocks l k).length),
    ¬ (fs.length ≤ b'.owner ∨ (fs.getD b'.owner []).length ≤ k ∨
    (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.1.length < b'.coordinates.length ∨ l.tables.length ≤ b'.owner ∨
    V.mid.pt.length < b'.logRows ∨ FormFail (Model.blockFormRust b' (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.1
      (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.2) (l.tables.getD b'.owner default).padding)

end Rv64mc.ProofF.Bus.VerifyBusBalance.Blk
