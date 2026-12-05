/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BfInBk

  **Part B33's local states** (wave B2, labels 2978 to 3013): side `k`'s block `j` (`b`) after its form's allocation
  and its first `n` coordinates' `add_scaled`s. The block's form at `sp + 0x520` is `partialForm b sw sb n` at
  capacity `partialCap b n`, owning `bfb`; the rest is the block loop's (`Core`), the top within the rest of the
  chain (`restP b n`), the target's `add_scaled` and the side's later blocks (`asFormP`).

  ## Main definitions

  * `asX`: `AsForm`'s budget past the block's form
  * `Bk`: the block's state after `n` coordinates, registers `x8`, `x9`, `x23` to `x25`
  * `Cd`: the coordinate loop's head (label 2995), `Bk` with the loop's registers
  * `Fe`: the loop's exit (label 3007), `Bk` after every coordinate, the weights' bound checked

  ## Main results

  * `core_binv`: `BInv` as `Core` with no block's form
  * `core_of_k`: `Core` from `CoreK`, the forms, the blocks in use, the allocator and the top
  * `Core.withRegs`, `Bk.withRegs`: with other registers
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BfInRead

namespace Rv64mc.ProofF.Bus.VerifyBusBalance.BfIn

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Bus.VerifyBusBalance Rv64mc.ProofF.Bus.VerifyBusBalance.Blk Rv64mc.ProofF.Bus.VerifyBusBalance.Bf
open Rv64mc.ProofF.Bytecode.Evaluate (EvaluateFail)
open Rv64mc.ProofF.Layout.FormEval (FormFail)

/-- **`AsForm`'s budget past the block's form**: the target's `add_scaled`, the side's later blocks, the totals'
growth. -/
abbrev asX (l : Model.LayoutRust) (k j : Nat) (b : BusBlock) : Nat :=
  asFormP k ((sideBlocks l k).take j |>.foldl (blockStep k) (fcAt l k)) b ((sideBlocks l k).drop (j + 1)) +
    alignSize (4 * GenF.Layouts.E.byteSize)

section

variable (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (R0 : Reg → Word)
  (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState)

/-- **Side `k`'s block `j` (`b`) after `n` coordinates**: `Core` at the forms `fj` and the top within the rest of the
chain and `asX`; the block at `x8`, the forms' row of its owner's buffer at `x9`, `k`, `j` at `x24`, `x23`, the
partial total at `sp + 0x198` and `x25`, the selector at `sp + 0x1a8`, `sp + 0x1a0`; the block's form; the Model
and the checks so far (the forms' bounds at 2937 and 2944). -/
structure Bk (bc : Model.BytecodeRust) (bL wb bp bm bk bb : List Hole) (bfs : List (List Hole))
    (bfm bt bfb : List Hole) (V : Bcv) (tb : Model.TState) (fp0 fp1 : List E) (k : Nat) (fs : List (List Form))
    (ts : List E) (S : SideVals) (j : Nat) (b : BusBlock) (fj : List (List Form)) (pr : E) (n : Nat) : Prop where
  core : Core env l bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt bfb V tb fp0 fp1 k ts S fj
    (capsTo l k j) (restP b n + asX l k j b)
  block : (sideBlocks l k)[j]? = some b
  bptr : regs .x8 = blkA R0 m0 k j
  side : regs .x24 = BitVec.ofNat 64 k
  blk : regs .x23 = BitVec.ofNat 64 j ∧ j < min S.tsel.length (sideBlocks l k).length
  part : (m.getMem (spOf R0 + 0x198#64), regs .x25) = Model.limbs pr
  sel : (m.getMem (spOf R0 + 0x1a8#64), m.getMem (spOf R0 + 0x1a0#64)) = Model.limbs (S.tsel.getD j 0)
  row : regs .x9 = m.getMem (m.getMem (spOf R0 + 0x3b0#64) + BitVec.ofNat 64 (24 * b.owner) + 8#64)
  form : FormAtH m (spOf R0 + 0x520#64) (partialForm b (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.1
      (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.2 n) bfb ∧
    m.getMem (spOf R0 + 0x520#64) = BitVec.ofNat 64 (partialCap b n) ∧ partialCap b n < 2 ^ 64
  coords : n ≤ b.coordinates.length
  model : BlocksModel l bc t V tb fp0 fp1 k fs ts S j fj pr
  early : ¬ (V.mid.pt.length < l.logMemory ∨ V.mid.pt.length < l.logBytecode ∨ V.mid.mem.length < 2 ∨
    (tb.checked = true ∧ EvaluateFail bc (V.bpoint l)))
  sides_ok : ∀ s ∈ List.range k, ¬ ∃ f ts',
    sidesTo l V.mid.pt V.mid.tv V.mid.w V.mid.b fp0 fp1 s = some (f, ts') ∧
      sideFail l.tables V.mid.pt V.mid.tv f s (sideArgs l V.mid.w V.mid.b fp0 fp1 s).1
      (sideArgs l V.mid.w V.mid.b fp0 fp1 s).2.1 (sideArgs l V.mid.w V.mid.b fp0 fp1 s).2.2.1
      (sideArgs l V.mid.w V.mid.b fp0 fp1 s).2.2.2.1 (sideArgs l V.mid.w V.mid.b fp0 fp1 s).2.2.2.2
  blocks_ok : ∀ b' ∈ (sideBlocks l k).take j, ¬ (fs.length ≤ b'.owner ∨ (fs.getD b'.owner []).length ≤ k ∨
    (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.1.length < b'.coordinates.length ∨ l.tables.length ≤ b'.owner ∨
    V.mid.pt.length < b'.logRows ∨ FormFail (Model.blockFormRust b' (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.1
      (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.2) (l.tables.getD b'.owner default).padding)
  blk_owner : ¬ fs.length ≤ b.owner
  blk_side : ¬ (fs.getD b.owner []).length ≤ k

/-- **`Cd`, label 2995**: the coordinate loop's head at coordinate `n` (below the coordinates' count and at most the
weights'): the weights' count less `n`, plus one, in `x19`; weight `n`'s second word's address in `x10`; coordinate
`n`'s header in `x11`; the end, one past coordinate `min |sw| (|coords| - 1)`, in `x18`. -/
structure Cd (bc : Model.BytecodeRust) (bL wb bp bm bk bb : List Hole) (bfs : List (List Hole))
    (bfm bt bfb : List Hole) (V : Bcv) (tb : Model.TState) (fp0 fp1 : List E) (k : Nat) (fs : List (List Form))
    (ts : List E) (S : SideVals) (j : Nat) (b : BusBlock) (fj : List (List Form)) (pr : E) (n : Nat) : Prop where
  bk : Bk env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt bfb V tb fp0 fp1 k fs ts S j b fj pr n
  lt : n < b.coordinates.length ∧ n ≤ (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.1.length
  x19 : regs .x19 = BitVec.ofNat 64 ((sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.1.length + 1 - n)
  x10 : regs .x10 = m.getMem (spOf R0 + 0x118#64) + BitVec.ofNat 64 (16 * n)
  x11 : regs .x11 = m0.getMem (blkA R0 m0 k j + 8#64) + BitVec.ofNat 64 (24 * n)
  x18 : regs .x18 = m0.getMem (blkA R0 m0 k j + 8#64) +
    BitVec.ofNat 64 (24 * min (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.1.length (b.coordinates.length - 1) + 24)

/-- **`Fe`, label 3007**: the block's form built, the weights' bound checked (2996). -/
structure Fe (bc : Model.BytecodeRust) (bL wb bp bm bk bb : List Hole) (bfs : List (List Hole))
    (bfm bt bfb : List Hole) (V : Bcv) (tb : Model.TState) (fp0 fp1 : List E) (k : Nat) (fs : List (List Form))
    (ts : List E) (S : SideVals) (j : Nat) (b : BusBlock) (fj : List (List Form)) (pr : E) : Prop where
  bk : Bk env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt bfb V tb fp0 fp1 k fs ts S j b fj pr
    b.coordinates.length
  blk_coords : ¬ (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.1.length < b.coordinates.length

end

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}

/-- **`BInv` as `Core`** with no block's form, the top within the rest of the side's blocks. -/
theorem core_binv {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm bt : List Hole} {B : Bcv}
    {tb : Model.TState} {fp0 fp1 : List E} {k : Nat} {fs : List (List Form)} {ts : List E} {S : SideVals} {j : Nat}
    {fj : List (List Form)} {pr : E}
    (h : BInv env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt B tb fp0 fp1 k fs ts S j fj pr) :
    Core env l bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt [] B tb fp0 fp1 k ts S fj (capsTo l k j)
      (blocksP k ((sideBlocks l k).take j |>.foldl (blockStep k) (fcAt l k)) ((sideBlocks l k).drop j) +
        alignSize (4 * GenF.Layouts.E.byteSize)) :=
  ⟨h.fr, h.sd, h.loop, h.records, h.layouts, h.rest, h.forms, h.totals, by simpa using h.perm, h.allocator, h.budget,
    h.transcript⟩

/-- **`Core` from the pieces a call keeps**, the forms, the blocks in use, the allocator and its top. -/
theorem core_of_k {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm bt bfb : List Hole} {B : Bcv}
    {tb : Model.TState} {fp0 fp1 : List E} {k : Nat} {ts : List E} {S : SideVals} {fj : List (List Form)}
    {caps : List (List Nat)} {X τ : Nat}
    (hK : CoreK env l bs live0 R0 m0 live regs m bL wb bp bm bk bb bfs bt B tb fp0 fp1 k ts S)
    (hF : FormsAt l R0 live m fj caps bfm) (hp : live.Perm (loopOwn bL wb bp bm bk bb bfs bfm bt k R0 m ++ bfb ++
        live0))
    (hpre : HeapPre env.alloc live [] τ m) (hX : τ + X ≤ τ0 + spentTo l bc (18 + k)) :
    Core env l bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt bfb B tb fp0 fp1 k ts S fj caps X :=
  ⟨hK.fr, hK.sd, hK.loop, hK.records, hK.layouts, hK.rest, hF, hK.totals, hp, ⟨τ, hpre⟩, ⟨τ, hpre, hX⟩,
    hK.transcript⟩

/-- **The rest of the side's blocks from block `j`** split into the block's form, its chain and `asX`. -/
theorem blocksP_split {k j : Nat} {b : BusBlock} (hb : (sideBlocks l k)[j]? = some b) :
    blocksP k ((sideBlocks l k).take j |>.foldl (blockStep k) (fcAt l k)) ((sideBlocks l k).drop j) +
        alignSize (4 * GenF.Layouts.E.byteSize) =
      alignSize GenF.Layouts.VecUsizeE.byteSize + (restP b 0 + asX l k j b) := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hb
  rw [List.drop_eq_getElem_cons hj, blocksP, restP_zero]
  simp only [asX, asFormP]
  omega

/-- **`Core` with other registers**, the stack pointer and the allocator's two kept. -/
theorem Core.withRegs {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm bt bfb : List Hole} {B : Bcv}
    {tb : Model.TState} {fp0 fp1 : List E} {k : Nat} {ts : List E} {S : SideVals} {fj : List (List Form)}
    {caps : List (List Nat)} {X : Nat}
    (h : Core env l bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt bfb B tb fp0 fp1 k ts S fj caps X)
    {regs' : Reg → Word} (r2 : regs' .x2 = regs .x2) (r26 : regs' .x26 = regs .x26) (r27 : regs' .x27 = regs .x27) :
    Core env l bs live0 R0 m0 τ0 live regs' m bc bL wb bp bm bk bb bfs bfm bt bfb B tb fp0 fp1 k ts S fj caps X :=
  { h with fr := { h.fr with sp := r2.trans h.fr.sp }, sd := { h.sd with alloc := ⟨r26.trans h.sd.alloc.1,
    r27.trans h.sd.alloc.2⟩ } }

/-- **`Bk` with other registers**, those it reads kept. -/
theorem Bk.withRegs {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm bt bfb : List Hole} {B : Bcv}
    {tb : Model.TState} {fp0 fp1 : List E} {k : Nat} {fs : List (List Form)} {ts : List E} {S : SideVals} {j : Nat}
    {b : BusBlock} {fj : List (List Form)} {pr : E} {n : Nat}
    (h : Bk env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt bfb B tb fp0 fp1 k fs ts S j b fj pr
        n)
    {regs' : Reg → Word} (r2 : regs' .x2 = regs .x2) (r8 : regs' .x8 = regs .x8) (r9 : regs' .x9 = regs .x9)
    (r23 : regs' .x23 = regs .x23) (r24 : regs' .x24 = regs .x24) (r25 : regs' .x25 = regs .x25)
    (r26 : regs' .x26 = regs .x26) (r27 : regs' .x27 = regs .x27) :
    Bk env l t bs live0 R0 m0 τ0 live regs' m bc bL wb bp bm bk bb bfs bfm bt bfb B tb fp0 fp1 k fs ts S j b fj pr n :=
  ⟨Core.withRegs h.core r2 r26 r27, h.block, r8.trans h.bptr, r24.trans h.side, ⟨r23.trans h.blk.1, h.blk.2⟩,
    by rw [r25]; exact h.part, h.sel, r9.trans h.row, h.form, h.coords, h.model, h.early, h.sides_ok, h.blocks_ok,
    h.blk_owner, h.blk_side⟩

end Rv64mc.ProofF.Bus.VerifyBusBalance.BfIn
