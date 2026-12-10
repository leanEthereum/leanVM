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
(`frameChain_honest`, `loopFrame_honest`, `caFrame_honest`, `monoFrame_honest`) and of the last
claims (`claimLast_honest`, `childLast_honest`, `monoLast_honest`), and the state a last claims'
hash continues (`stOk_fresh`, `stOk_rec`).
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Ref
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

variable {rd : Reader}

/-- **The honest last blocks**: continuing the state after `pre`, the padded chain over the cells
writes the digest of `pre` and their bytes. -/
theorem ChainR.honest_cells {init : List E} {pre : List UInt8} {n : ℕ} (hpre : pre.length = rate * n)
    (h0 : InitR init (absorbChunks n zeroState pre)) (cells : List E) :
    ChainR init (padCells cells (16 * cells.length)) (16 * cells.length / rate + 1) true
      (digestCells (keccak256 (pre ++ cellsBytes cells))) := by
  have := ChainR.honest_digest hpre h0 (cells := cells) (len := 16 * cells.length) le_rfl
    (getD_cellsBytes_of_le le_rfl) (m := 2) (.inr rfl)
  rwa [List.take_of_length_le (show (cellsBytes cells).length ≤ 16 * cells.length by simp),
    List.take_of_length_le (by simp [digestCells])] at this

/-- A fresh hash continues nothing. -/
theorem stOk_fresh (p : E) : StOk rd 1 p [] := by simp [StOk]

/-- A continuing hash continues the state its record holds. -/
theorem stOk_rec {p : E} {S : KeccakState} (h : RecState rd p S) : StOk rd 0 p (stateCells S) := by
  unfold StOk
  rw [ite_eq_right (by decide)]
  exact h

/-! ## Frames -/

/-- **A frame's hash, honest**: the `CLAIM_CELLS · G` cells at `blk` in `nb` whole blocks from the
state after `pre`, the record after `st` holding the state after them. -/
theorem frameChain_honest {G nb : ℕ} (hB : 16 * (claimCells * G) = rate * nb) (hnb : 0 < nb)
    {st blk : E} {init cells : List E} {pre : List UInt8} {n : ℕ} (hpre : pre.length = rate * n)
    (h0 : InitR init (absorbChunks n zeroState pre)) (hl : cells.length = claimCells * G)
    (hr : ReadsAt rd blk cells)
    (hout : RecState rd (st * gen ^ keccakState) (absorbChunks (n + nb) zeroState (pre ++ cellsBytes cells))) :
    FrameChainM G nb rd st blk init :=
  ⟨cells, hl, hr, _, ChainR.honest_state hpre h0 (by rw [hl]; exact hB) hnb, hout⟩

/-- **Frame `x` of a claim-list loop, honest**: its record holds the state after `pre`, the next
the state after the frame's cells. -/
theorem loopFrame_honest {G nb : ℕ} (hB : 16 * (claimCells * G) = rate * nb) (hnb : 0 < nb)
    {chain ent x : E} {cells : List E} {pre : List UInt8} {n : ℕ} (hpre : pre.length = rate * n)
    (hin : RecState rd (chain * x ^ keccakState) (absorbChunks n zeroState pre))
    (hl : cells.length = claimCells * G) (hr : ReadsAt rd (ent * x ^ (claimCells * G)) cells)
    (hout : RecState rd (chain * x ^ keccakState * gen ^ keccakState)
      (absorbChunks (n + nb) zeroState (pre ++ cellsBytes cells))) :
    LoopFrameM G nb rd chain ent x :=
  ⟨_, hin, frameChain_honest hB hnb hpre (InitR.stateCells _) hl hr hout⟩

/-- **Frame `x` of a `child_claim_list_any` loop, honest.** -/
theorem caFrame_honest {G nb : ℕ} (hB : 16 * (claimCells * G) = rate * nb) (hnb : 0 < nb)
    {chain ent reg base lastg x : E} {offs cells : List E} {pre : List UInt8} {n : ℕ}
    (hpre : pre.length = rate * n) (hlo : offs.length = G) (hl : cells.length = claimCells * G)
    (hcl : ∀ j < G, ChildClaimAt rd ent reg (base * x ^ G) lastg j (offs.getD j 0) cells)
    (hin : RecState rd (chain * x ^ keccakState) (absorbChunks n zeroState pre))
    (hout : RecState rd (chain * x ^ keccakState * gen ^ keccakState)
      (absorbChunks (n + nb) zeroState (pre ++ cellsBytes cells))) :
    CaFrameM G nb rd chain ent reg base lastg x :=
  ⟨offs, cells, hlo, hl, hcl, _, hin, _,
    ChainR.honest_state hpre (InitR.stateCells _) (by rw [hl]; exact hB) hnb, hout⟩

/-- **Frame `x` of a gap walk's loop, honest.** -/
theorem monoFrame_honest {G nb : ℕ} (hB : 16 * (claimCells * G) = rate * nb) (hnb : 0 < nb)
    {cG cE chain mark x cov0 ent0 : E} {gaps cells : List E} {pre : List UInt8} {n : ℕ}
    (hpre : pre.length = rate * n)
    (hc0 : LoadHolds rd (chain * x ^ monoRec) keccakState cov0)
    (he0 : LoadHolds rd (chain * x ^ monoRec) (keccakState + 1) ent0)
    (hlg : gaps.length = G) (hl : cells.length = claimCells * G)
    (hcl : ∀ j < G, MonoClaimAt rd cov0 ent0 mark gaps j cells)
    (hcG : LoadHolds rd (chain * x ^ monoRec) (monoRec + keccakState) (covW cov0 gaps G * cG))
    (heE : LoadHolds rd (chain * x ^ monoRec) (monoRec + keccakState + 1) (entW ent0 gaps G * cE))
    (hin : RecState rd (chain * x ^ monoRec) (absorbChunks n zeroState pre))
    (hout : RecState rd (chain * x ^ monoRec * gen ^ monoRec)
      (absorbChunks (n + nb) zeroState (pre ++ cellsBytes cells))) :
    MonoFrameM G nb cG cE rd chain mark x :=
  ⟨cov0, ent0, _, hc0, he0, gaps, cells, hlg, hl, hcl, hcG, heE, hin, _,
    ChainR.honest_state hpre (InitR.stateCells _) (by rw [hl]; exact hB) hnb, hout⟩

/-! ## The last claims -/

/-- The honest last blocks over `claimCells · k` cells, as the last claims' meanings state them. -/
private theorem last_chain {k : ℕ} {init cells : List E} {pre : List UInt8} {n : ℕ}
    (hpre : pre.length = rate * n) (h0 : InitR init (absorbChunks n zeroState pre))
    (hl : cells.length = claimCells * k) {d0 d1 : E}
    (hd : [d0, d1] = digestCells (keccak256 (pre ++ cellsBytes cells))) :
    ChainR init (padCells cells (16 * (claimCells * k))) (blocks (claimCells * k)) true [d0, d1] := by
  have := ChainR.honest_cells hpre h0 cells
  rw [hl, ← hd] at this
  exact this

/-- **`claim_list_last`, honest**: the `CLAIM_CELLS · k` cells at `blk`, hashed from the state after
`pre`, give the digest of `pre` and their bytes. -/
theorem claimLast_honest {k f : ℕ} {st blk : E} {init cells : List E} {pre : List UInt8} {n : ℕ}
    (hpre : pre.length = rate * n) (hst : StOk rd f st init) (h0 : InitR init (absorbChunks n zeroState pre))
    (hl : cells.length = claimCells * k) (hr : ReadsAt rd blk cells) {d0 d1 : E}
    (hd : [d0, d1] = digestCells (keccak256 (pre ++ cellsBytes cells))) :
    ClaimLastM k f rd [st, blk] [d0, d1] :=
  ⟨init, hst, cells, hl, hr, last_chain hpre h0 hl hd⟩

/-- **`child_claim_list_last`, honest.** -/
theorem childLast_honest {k f : ℕ} {st ent reg marks lastg : E} {init offs cells : List E}
    {pre : List UInt8} {n : ℕ} (hpre : pre.length = rate * n) (hst : StOk rd f st init)
    (h0 : InitR init (absorbChunks n zeroState pre)) (hlo : offs.length = k)
    (hl : cells.length = claimCells * k)
    (hcl : ∀ j < k, ChildClaimAt rd ent reg marks lastg j (offs.getD j 0) cells) {d0 d1 : E}
    (hd : [d0, d1] = digestCells (keccak256 (pre ++ cellsBytes cells))) :
    ChildLastM k f rd [st, ent, reg, marks, lastg] [d0, d1] :=
  ⟨init, hst, offs, cells, hlo, hl, hcl, last_chain hpre h0 hl hd⟩

/-- **`child_claim_list_mono_last` with claims, honest.** -/
theorem monoLast_honest {k f : ℕ} (hk : k ≠ 0) {rec cov0 ent0 reg mark limit : E}
    {init gaps cells : List E} {pre : List UInt8} {n : ℕ} (hpre : pre.length = rate * n)
    (hst : StOk rd f rec init) (h0 : InitR init (absorbChunks n zeroState pre))
    (hlg : gaps.length = k) (hl : cells.length = claimCells * k)
    (hcl : ∀ j < k, MonoClaimAt rd cov0 ent0 mark gaps j cells) {d0 d1 : E}
    (hd : [d0, d1] = digestCells (keccak256 (pre ++ cellsBytes cells))) {q : E}
    (hq : covW cov0 gaps k * word (2 ^ k) 0 = q * reg) (hrc : RangeChecked rd q limit) :
    MonoLastM k f rd [rec, cov0, ent0, reg, mark, limit] [d0, d1] := by
  refine ⟨init, hst, ?_⟩
  rw [ite_eq_right hk]
  exact ⟨gaps, cells, hlg, hl, hcl, last_chain hpre h0 hl hd, q, hq, hrc⟩

/-- **`child_claim_list_mono_last` without claims, honest**: the padding block from the state after
`pre` gives the digest of `pre`. -/
theorem monoLast_honest0 {f : ℕ} {rec cov0 ent0 reg mark limit : E} {init : List E}
    {pre : List UInt8} {n : ℕ} (hpre : pre.length = rate * n) (hst : StOk rd f rec init)
    (h0 : InitR init (absorbChunks n zeroState pre)) {d0 d1 : E}
    (hd : [d0, d1] = digestCells (keccak256 pre)) {q : E} (hq : cov0 = q * reg)
    (hrc : RangeChecked rd q limit) :
    MonoLastM 0 f rd [rec, cov0, ent0, reg, mark, limit] [d0, d1] := by
  refine ⟨init, hst, ?_⟩
  rw [ite_eq_left rfl]
  refine ⟨last_chain (k := 0) (cells := []) hpre h0 rfl (by rw [hd]; simp [cellsBytes]), q, hq, hrc⟩

end
end LeanVM.Guest.B1.Digest
