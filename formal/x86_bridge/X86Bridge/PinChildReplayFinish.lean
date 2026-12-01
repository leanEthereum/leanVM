module

public import X86Bridge.PinChildReplayRel
public import X86Bridge.PinChild
public import X86.Model.Aggregation.NodeChildRead

/-!
# C8: `finish` and the fresh point

`verifier::replay` ends with `finish`: nothing of the stream or the openings is left. In `NewCall0CModel.tail` that is
the last check (`x.2.1 = z.L ∧ x.2.2 = oc`, `finX`); `finish_agr`: on related states with `oc` the phases' count,
both checks agree.

The summary's `bytecode_point` is the fresh claim's point: `childOf` returning a child ran the replay to a summary
whose point is the child's fresh point (`childOf_replay`), and a replay that returns, on a proof whose point has the
table's variables and that fits the guest's caps, makes `childOf` return (`childOf_of_replay`). The model's point
elements `(c0, c1)` read as `formal/`'s are `ptE`, and the slot's cells `c1 ++ c0` read by `vE` are the same
(`vE_cells`).
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.FvEntry
open LeanVM.FvEntry.Replay LeanVM.Node
open X86Bridge.Hash (toSponge eOf)

/-! ## `finish` -/

/-- The model's `finish`: the stream offset at the stream's end, the opening offset at the phases' count. -/
def finX (z : X86.Pilot.RVKc.Strm) (oc : Nat) (x : WS) : Option WS :=
  if x.2.1 = z.L ∧ x.2.2 = oc then some x else none

theorem finish_run (t : Transcript) : finish.run t =
    if t.stream.isEmpty then (if t.openings.isEmpty then .ok ((), t) else .error .merkleNotConsumed)
    else .error .streamNotConsumed := by
  simp only [finish, StateT.run_bind, StateT.run_get, require_run, pure_bind]
  cases t.stream.isEmpty <;> cases t.openings.isEmpty <;> rfl

/-- **C8: `finish` agrees**, `oc` the proof's phases. -/
theorem finish_agr {z : X86.Pilot.RVKc.Strm} {S : List E} {O : List (List Opening)} {x : WS} {t : Transcript}
    (hz : ZRel z S) {oc : Nat} (hO : oc = O.length) (h : RRel S O x t) :
    Agr (fun y q => RRel S O y q.2 ∧ y = x) (finX z oc x) (finish.run t) := by
  have hs : t.stream.isEmpty = decide (x.2.1 = z.L) := by
    rw [h.stream, hz.len, Bool.eq_iff_iff, List.isEmpty_iff, List.drop_eq_nil_iff, decide_eq_true_iff]
    have := h.le
    omega
  have ho : t.openings.isEmpty = decide (x.2.2 = oc) := by
    rw [h.openings, hO, Bool.eq_iff_iff, List.isEmpty_iff, List.drop_eq_nil_iff, decide_eq_true_iff]
    have := h.ole
    omega
  rw [finX, finish_run, hs, ho]
  by_cases h1 : x.2.1 = z.L
  · by_cases h2 : x.2.2 = oc
    · simp only [h1, h2, decide_true, and_self, ↓reduceIte]
      exact ⟨h, rfl⟩
    · simp only [h1, h2, decide_true, decide_false, and_false, ↓reduceIte, Bool.false_eq_true]
      trivial
  · simp only [h1, decide_false, false_and, ↓reduceIte, Bool.false_eq_true]
    trivial

/-! ## The fresh point -/

/-- The model's point elements `(c0, c1)` as `formal/`'s. -/
def ptE (pt : List (BitVec 64 × BitVec 64)) : List E := pt.map fun e => eOf e.1 e.2

/-- **The slot's cells `c1 ++ c0` are the elements `ptE` reads.** -/
theorem vE_cells (pt : List (BitVec 64 × BitVec 64)) :
    (pt.map fun e => e.2 ++ e.1).map X86Bridge.BatchAD.vE = ptE pt := by
  rw [List.map_map, ptE]
  refine List.map_congr_left fun e _ => ?_
  show eOf (X86.Pilot.FieldPowers.lo (e.2 ++ e.1)) (X86.Pilot.FieldPowers.hi (e.2 ++ e.1)) = _
  rw [X86.Model.Aggregation.Node.lo_app, X86.Model.Aggregation.Node.hi_app]

/-- **`childOf` returning a child ran the replay**, under the child's statement digest, to a summary whose point is
the child's fresh point. -/
theorem childOf_replay {bytecode : List K} {table : Array K} {seed : Digest} {cl : AggregateClaims}
    {proof : AggregateProof} {x : Child × Array E × Array E} (h : childOf bytecode table seed (cl, proof) = .ok x) :
    x.1.statement = X86Bridge.Wit.childStmt table (cl, proof) ∧
      ∃ su, replayUnchecked bytecode.length seed (statementDigest seed (X86Bridge.Wit.childStmt table (cl, proof)))
        proof.proof = .ok su ∧ x.1.freshClaim.bytecodePoint = su.bytecodePoint := by
  unfold childOf at h
  dsimp only [] at h
  simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at h
  repeat' (first | (exact absurd h (by simp only [reduceCtorEq, not_false_eq_true])) | (split at h))
  rename_i su hr _
  simp only [Except.ok.injEq] at h
  subst h
  exact ⟨rfl, su, hr, rfl⟩

/-- **A replay that returns makes `childOf` return**, on a proof whose point has the table's variables and that fits
the guest's caps. -/
theorem childOf_of_replay {bytecode : List K} {table : Array K} {seed : Digest} {cl : AggregateClaims}
    {proof : AggregateProof} (hlen : proof.bytecodePoint.length = Nat.log2 table.size) {su : Replay.Summary}
    (hr : replayUnchecked bytecode.length seed (statementDigest seed (X86Bridge.Wit.childStmt table (cl, proof)))
      proof.proof = .ok su) (hc : fitsGuestCaps bytecode proof.proof = true) :
    ∃ x, childOf bytecode table seed (cl, proof) = .ok x := by
  unfold childOf
  dsimp only []
  simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure]
  simp only [hlen, ↓reduceIte]
  rw [show (⟨⟨cl.leanXmss, cl.leanSphincs, daDigest cl.daCommitment⟩, Batch.claimFromSums proof.bytecodePoint
    (Batch.bytecodeSums table proof.bytecodePoint)⟩ : NodeStatement) = X86Bridge.Wit.childStmt table (cl, proof)
    from rfl, hr]
  simp only [hc, ↓reduceIte]
  exact ⟨_, rfl⟩

end X86Bridge.Pin

end
