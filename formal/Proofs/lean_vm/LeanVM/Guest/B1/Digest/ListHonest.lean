/-
  LeanVM.Guest.B1.Digest.ListHonest

  The claim lists' frames and last claims at the honest words: the records hold the sponge's
  states, the digest is the list's.
-/

module

public import LeanVM.Guest.B1.Digest.CaLoopRef
public import LeanVM.Guest.B1.Digest.MonoLoopRef
public import LeanVM.Guest.B1.Digest.ClaimLastRef

/-!
# The claim lists, honest

Every `KECCAK` of a claim list's hash holds at the honest words: a frame of whole blocks continuing
the state after the bytes `pre` (`InitR`) writes the state after them and its cells
(`ChainR.honest_state`), the record after it holding that state (`RecState`); the last blocks write
the digest of `pre` and the cells (`ChainR.honest_cells`). These give the meanings of the frames
(`frameChain_honest`, `loopFrame_honest`) and of the last claims (`claimLast_honest`; `lastChain_honest` for
the last claims of every list).
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Ref
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

variable {rd : Reader}

/-- **The honest last blocks**: continuing the state after `pre`, the padded chain over the cells
writes the digest of `pre` and their bytes. -/
theorem ChainR.honest_cells {init : List E} {pre : List UInt8} {n : ℕ} (hpre : pre.length = rate * n)
    (h0 : InitR init (absorbChunks n zeroState pre)) (cells : List E) (hc : ∀ c ∈ cells, c.limb 2 = 0) :
    ChainR init (padCells cells (16 * cells.length)) (16 * cells.length / rate + 1) true
      (digestCells (keccak256 (pre ++ cellsBytes cells))) := by
  have := ChainR.honest_digest hpre h0 (cells := cells) (len := 16 * cells.length) hc le_rfl
    (getD_cellsBytes_of_le le_rfl) (m := 2) rfl
  rwa [List.take_of_length_le (show (cellsBytes cells).length ≤ 16 * cells.length by simp),
    List.take_of_length_le (by simp [digestCells])] at this

/-! ## Frames -/

/-- **A frame's hash, honest**: the `CLAIM_CELLS · G` cells of the claims in the slots from `blk` in `nb` whole blocks from the
state after `pre`, the record after `st` holding the state after them. -/
theorem frameChain_honest {G nb : ℕ} (hB : 16 * (claimCells * G) = rate * nb) (hnb : 0 < nb)
    {st blk : E} {init cells : List E} {pre : List UInt8} {n : ℕ} (hpre : pre.length = rate * n)
    (h0 : InitR init (absorbChunks n zeroState pre)) (hl : cells.length = claimCells * G)
    (hr : SlotsAt rd blk cells) (hc : ∀ c ∈ cells, c.limb 2 = 0)
    (hout : RecState rd (st * gen ^ keccakState) (absorbChunks (n + nb) zeroState (pre ++ cellsBytes cells))) :
    FrameChainM G nb rd st blk init :=
  ⟨cells, hl, hr, _, ChainR.honest_state hpre h0 hc (by rw [hl]; exact hB) hnb, hout⟩

/-- **Frame `x` of a claim-list loop, honest**: its record holds the state after `pre`, the next
the state after the frame's cells. -/
theorem loopFrame_honest {G nb : ℕ} (hB : 16 * (claimCells * G) = rate * nb) (hnb : 0 < nb)
    {chain ent x : E} {cells : List E} {pre : List UInt8} {n : ℕ} (hpre : pre.length = rate * n)
    (hin : RecState rd (chain * x ^ keccakState) (absorbChunks n zeroState pre))
    (hl : cells.length = claimCells * G) (hr : SlotsAt rd (ent * x ^ (slotCells * G)) cells)
    (hc : ∀ c ∈ cells, c.limb 2 = 0)
    (hout : RecState rd (chain * x ^ keccakState * gen ^ keccakState)
      (absorbChunks (n + nb) zeroState (pre ++ cellsBytes cells))) :
    LoopFrameM G nb rd chain ent x :=
  ⟨_, hin, frameChain_honest hB hnb hpre (InitR.stateCells _) hl hr hc hout⟩

/-! ## The last claims -/

/-- The honest last blocks over `claimCells · k` cells, as the last claims' meanings state them. -/
theorem lastChain_honest {k : ℕ} {init cells : List E} {pre : List UInt8} {n : ℕ}
    (hpre : pre.length = rate * n) (h0 : InitR init (absorbChunks n zeroState pre))
    (hl : cells.length = claimCells * k) (hc : ∀ c ∈ cells, c.limb 2 = 0) {d0 d1 : E}
    (hd : [d0, d1] = digestCells (keccak256 (pre ++ cellsBytes cells))) :
    ChainR init (padCells cells (16 * (claimCells * k))) (blocks (claimCells * k)) true [d0, d1] := by
  have := ChainR.honest_cells hpre h0 cells hc
  rw [hl, ← hd] at this
  exact this

/-- **`claim_list_last`, honest**: the `CLAIM_CELLS · k` cells of the claims in the slots from `blk`, hashed from the state after
`pre`, give the digest of `pre` and their bytes. -/
theorem claimLast_honest {k : ℕ} {st blk : E} {init cells : List E} {pre : List UInt8} {n : ℕ}
    (hpre : pre.length = rate * n) (hst : RecAt rd st init) (h0 : InitR init (absorbChunks n zeroState pre))
    (hl : cells.length = claimCells * k) (hr : SlotsAt rd blk cells) (hc : ∀ c ∈ cells, c.limb 2 = 0)
    {d0 d1 : E} (hd : [d0, d1] = digestCells (keccak256 (pre ++ cellsBytes cells))) :
    ClaimLastM k rd [st, blk] [d0, d1] :=
  ⟨init, hst, cells, hl, hr, lastChain_honest hpre h0 hl hc hd⟩

end
end LeanVM.Guest.B1.Digest
