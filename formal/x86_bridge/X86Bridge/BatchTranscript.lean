module

public import X86Bridge.HashAbsorb
public import LeanVM.FvEntry.Batch

/-!
# The batching's transcript up to its grind: the x86 model is `formal/`'s

`aggregate_deferred_claims` (`crates/aggregation/src/deferred.rs`) starts its transcript with
`FiatShamirState::from_label(RECURSION_AGG_LABEL)` and `observe`s the count's and the children's cells
(`FvEntry.Batch.aggregateDeferredClaims`: `(cellsBeforeChallenge children).foldl observe (fromLabel batchingLabel)`).
On the x86 side that is `fsFromLabel` then `fsAbsorbs` of the cells with the tag `DS_OBSERVE` (`absorb_spec` makes
each `absorb` call this step). `batch_prefix_rel`: the two are related (`FsRel`), so the grind and the challenge that
follow start from `formal/`'s sponge.
-/

@[expose] public section

namespace X86Bridge.Batch

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile
open X86.Pilot.SampleVecModel
open X86Bridge.Hash

/-- Cells `(c0, c1)` as absorbs with the tag `DS_OBSERVE`. -/
def observed (cells : List (BitVec 64 × BitVec 64)) : List (BitVec 64 × BitVec 64 × BitVec 64) :=
  cells.map fun c => (c.1, c.2, BitVec.ofNat 64 dsObserve)

/-- `observe` in order is the statement's absorbs with the tag `DS_OBSERVE`. -/
theorem foldl_observe : ∀ (cells : List (BitVec 64 × BitVec 64)) (sp : LeanVM.Protocol.Compile.Sponge),
    (cells.map fun c => eOf c.1 c.2).foldl LeanVM.FvEntry.Batch.observe sp = absorbs sp (observed cells)
  | [], _ => rfl
  | c :: cells, sp => by
    rw [List.map_cons, List.foldl_cons, foldl_observe cells]
    rfl

/-- **The batching's transcript before its grind**: `from_label(label)` then each cell observed holds `formal/`'s
sponge, at most four scalars waiting. -/
theorem prefix_rel (label : List UInt8) (cells : List (BitVec 64 × BitVec 64)) :
    FsRel (fsAbsorbs (fsFromLabel label) (observed cells))
        ((cells.map fun c => eOf c.1 c.2).foldl LeanVM.FvEntry.Batch.observe (LeanVM.FvEntry.Batch.fromLabel label)) ∧
      ((cells.map fun c => eOf c.1 c.2).foldl LeanVM.FvEntry.Batch.observe
        (LeanVM.FvEntry.Batch.fromLabel label)).pending.length ≤ 4 := by
  rw [foldl_observe]
  exact fs_absorbs_rel _ (fsFromLabel_rel label) (Nat.zero_le _)

/-- **At `aggregate_deferred_claims`' grind**: cells whose elements are `cellsBeforeChallenge children`, absorbed after
`from_label(RECURSION_AGG_LABEL)`, hold the sponge `formal/`'s `aggregateDeferredClaims` grinds on. -/
theorem batch_prefix_rel (children : List LeanVM.Node.ChildClaims) (cells : List (BitVec 64 × BitVec 64))
    (hc : cells.map (fun c => eOf c.1 c.2) = LeanVM.Guest.Batch.cellsBeforeChallenge children) :
    FsRel (fsAbsorbs (fsFromLabel LeanVM.Node.batchingLabel) (observed cells))
      ((LeanVM.Guest.Batch.cellsBeforeChallenge children).foldl LeanVM.FvEntry.Batch.observe
        (LeanVM.FvEntry.Batch.fromLabel LeanVM.Node.batchingLabel)) := by
  rw [← hc]
  exact (prefix_rel _ cells).1

end X86Bridge.Batch

end
