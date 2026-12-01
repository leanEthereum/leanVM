/-
  Rv64mc.Proof.Bytecode.EvaluateW.Mem

  The bytecode's blocks (`Spec.Walk.BytecodeAt.blocks`) across `evaluate`'s calls and stores, and what the blocks' sum
  reads of them: a memory with the words below `NEXT` (`Spec.Transcript.HeapKept`) keeps every block, member and
  positions' vector (`halvesAt_keep`, `memberAt_keep`, `blockAt_keep`, `blocksAt_keep`), and a block's header gives
  `ESumBlockW.BlockData` of its members at its pointer and their count at its length (`blockData_of`).

  ## Main definitions

  * `BlocksAt`

  ## Main results

  * `halvesAt_keep`, `memberAt_keep`, `blockAt_keep`, `blocksAt_keep`, `blockData_of`, `blocksData_of`
-/

import Rv64mc.Proof.Bytecode.EvaluateW.Model
import Rv64mc.Spec.Walk.Repr
import Rv64mc.Proof.Runtime.VecHdrT

namespace Rv64mc.Proof.Bytecode.EvaluateW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.Spec.Transcript (HeapKept LiveVecAt ArrayAt)
open Rv64mc.Spec.Walk (HalvesAt MemberAt BlockAt)
open Rv64mc.Proof.Field.ESumBlocksW (Block)
open Rv64mc.Proof.Field.ESumBlockW (BlockData)

/-- The bytecode's blocks: its `Vec<Vec<(K, Vec<u16>)>>` at `a`. -/
abbrev BlocksAt (env : Env) (m : MachineState) (a : Word) (blocks : List Block) : Prop :=
  LiveVecAt env Layouts.Vec.byteSize (ArrayAt Layouts.Vec.byteSize (BlockAt env)) m a blocks

variable {env : Env} {m m' : MachineState}

theorem halvesAt_keep (h : HeapKept env m m') {a : Word} {hs : List (BitVec 16)} (hh : HalvesAt m a hs)
    (hl : env.Live m a (2 * hs.length)) : HalvesAt m' a hs := by
  refine ⟨hh.1, fun k hk => ?_⟩
  unfold Env.Live at hl
  have e : ∀ c, c < 2 → (a + BitVec.ofNat 64 (2 * k + c)).toNat = a.toNat + (2 * k + c) := fun c hc =>
    toNat_add_ofNat (show a.toNat + (2 * k + c) < 2 ^ 64 by have := hh.1; omega)
  have kb : ∀ c, c < 2 → m'.getByte (a + BitVec.ofNat 64 (2 * k + c)) = m.getByte (a + BitVec.ofNat 64 (2 * k + c)) :=
    fun c hc => getByte_congr (h.2 _ (by rw [toNat_alignToDword, e c hc]; omega))
  rw [kb 1 (by omega), show 2 * k = 2 * k + 0 from rfl, kb 0 (by omega)]
  exact hh.2 k hk

theorem memberAt_keep (h : HeapKept env m m') {a : Word} {mw : BitVec 64 × List (BitVec 16)}
    (hm : MemberAt env m a mw) (hl : env.Live m a Layouts.KVecU16.byteSize) : MemberAt env m' a mw := by
  refine ⟨?_, hm.2.keep h (Spec.Transcript.live_sub hl (by decide)) fun _ hl' hh => halvesAt_keep h hh hl'⟩
  have e0 : a + BitVec.ofNat 64 Layouts.KVecU16.f0 = a := BitVec.add_zero a
  rw [h.2 _ (by rw [e0]; unfold Env.Live at hl; simp only [Layouts.KVecU16.byteSize] at hl; omega)]
  exact hm.1

theorem blockAt_keep (h : HeapKept env m m') {a : Word} {b : Block} (hb : BlockAt env m a b)
    (hl : env.Live m a Layouts.Vec.byteSize) : BlockAt env m' a b :=
  LiveVecAt.keep h hb hl fun _ hl' hA k hk => memberAt_keep h (hA k hk) (Spec.Transcript.ArrayAt.live_elem hl' hk)

/-- **The blocks kept** by a memory with the heap's words and the header's. -/
theorem blocksAt_keep (h : HeapKept env m m') {a : Word} {bs : List Block} (hb : BlocksAt env m a bs)
    (ha : a.toNat + Layouts.Vec.byteSize < 2 ^ 64) (hk : Keeps m m' a Layouts.Vec.byteSize) : BlocksAt env m' a bs :=
  LiveVecAt.keep' h hb ha hk fun _ hl' hA k hk => blockAt_keep h (hA k hk) (Spec.Transcript.ArrayAt.live_elem hl' hk)

theorem add8_8 (x : Word) : x + BitVec.ofNat 64 8 + 8#64 = x + 16#64 := by rw [BitVec.add_assoc]; rfl

theorem add8_16 (x : Word) : x + BitVec.ofNat 64 8 + 16#64 = x + 24#64 := by rw [BitVec.add_assoc]; rfl

/-- **A block's header gives `BlockData`** of its members at its pointer, and their count at its length. -/
theorem blockData_of {top a : Word} {b : Block} (hb : BlockAt env m a b) :
    BlockData env top m (m.getMem (a + 8#64)) b ∧ m.getMem (a + 16#64) = BitVec.ofNat 64 b.length := by
  obtain ⟨ptr, cap, hv, hl⟩ := hb
  have hn := (env.next m).isLt
  unfold Env.Live at hl
  simp only [Layouts.KVecU16.byteSize] at hl
  rw [← Runtime.VecHdrT.vecPtr_eq, hv.ptr_eq, ← Runtime.VecHdrT.vecLen_eq]
  refine ⟨⟨by omega, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩, hv.len_eq⟩
  · have := (hv.elems j hj).1
    rwa [Layouts.KVecU16.f0, BitVec.add_zero] at this
  all_goals obtain ⟨p2, c2, v2, l2⟩ := (hv.elems j hj).2
  · have := v2.ptr_eq
    simp only [Runtime.VecHdrT.vecPtr_eq, Layouts.KVecU16.f1, Layouts.KVecU16.byteSize, add8_8] at this
    rw [this]; exact v2.elems
  · have := v2.len_eq
    simpa only [Runtime.VecHdrT.vecLen_eq, Layouts.KVecU16.f1, Layouts.KVecU16.byteSize, add8_16] using this
  · have := v2.ptr_eq
    simp only [Runtime.VecHdrT.vecPtr_eq, Layouts.KVecU16.f1, Layouts.KVecU16.byteSize, add8_8] at this
    rw [this]
    unfold Env.Live at l2
    exact ⟨.inl l2, by omega⟩

/-- **The blocks' headers give `BlockData`** of each block, with its count, for any prefix of the blocks. -/
theorem blocksData_of {top a : Word} {bs : List Block} (hb : BlocksAt env m a bs) (n : Nat) :
    ∀ k (h : k < (bs.take n).length),
      BlockData env top m (m.getMem (m.getMem (a + 8#64) + BitVec.ofNat 64 (24 * k) + 8#64)) (bs.take n)[k] ∧
        m.getMem (m.getMem (a + 8#64) + BitVec.ofNat 64 (24 * k) + 16#64) =
          BitVec.ofNat 64 (bs.take n)[k].length := by
  intro k hk
  obtain ⟨ptr, cap, hv, -⟩ := hb
  rw [show m.getMem (a + 8#64) = ptr from hv.ptr_eq, List.getElem_take]
  exact blockData_of (hv.elems k (by simp at hk; omega))

end Rv64mc.Proof.Bytecode.EvaluateW
