module

public import X86Bridge.WitNode

/-!
# The node's whole hint stream: the head, the children, then the tail

`allHints` is the stream `NodeAggModel.run` hands to `prove`: `childHints` after `headHints`, then a leaf's
`leaf_defer` or the batching's streams (`Hints::extend`), then `da_pick`. Read as `E` (`allHints_eq`) it is `group`'s
streams of one push list, `headPs ++ childrenPs ++ tailPs`, when the signers', the children's and the batching's
streams are those of pushes (`strmE_hExt_pushStrm`).
-/

@[expose] public section

namespace X86Bridge.Wit

open X86 LeanVM.Guest.Prover
open X86.Pilot.NewCall0XModel (nm)
open X86.Pilot.ADCallees (Strm hPush)
open X86.Pilot.NodeAggModel (Fns In Region Defer headHints childHints leafOf hExt)
open X86Bridge.BatchAD (vE)

/-- **The node's hints as `run` hands them to `prove`**: the head's and the children's, then a leaf's `leaf_defer` or
the batching's streams `bh`, then `da_pick`. -/
def allHints (F : Fns) (I : In) (rx rs : Region) (sigs : List (List Strm)) (carried : List Defer)
    (das : List (List UInt8)) (verified : List (List Strm)) (bh : List Strm) (pick : ℕ) : List Strm :=
  hPush (if I.children.length = 0 then
      hPush (childHints F I rx rs carried das verified (headHints F I rx rs sigs))
        (X86.Pilot.NodeAggModel.nm "leaf_defer") [(leafOf I).2]
    else hExt (childHints F I rx rs carried das verified (headHints F I rx rs sigs)) bh)
    (X86.Pilot.NodeAggModel.nm "da_pick") [F.count pick]

/-- The tail's pushes, the batching's as `bps`. -/
def tailPs (F : Fns) (I : In) (bps : List (String × Entry)) (pick : ℕ) : List (String × Entry) :=
  (if I.children.length = 0 then [("leaf_defer", [vE (leafOf I).2])] else bps) ++
    [("da_pick", [vE (F.count pick)])]

/-- **The node's whole hint stream read as `E`** is `group`'s streams of the head's, the children's and the tail's
pushes, when the signers', the children's and the batching's streams are those of `sigPs`, `vps` and `bps`. -/
theorem allHints_eq (F : Fns) (I : In) (rx rs : Region) (sigs : List (List Strm))
    (sigPs : List (List (String × Entry))) (hsig : sigs.map strmE = sigPs.map pushStrm) (carried : List Defer)
    (das : List (List UInt8)) (verified : List (List Strm)) (vps : List (List (String × Entry)))
    (hv : ∀ i, strmE (verified.getD i []) = pushStrm (vps.getD i [])) (bh : List Strm)
    (bps : List (String × Entry)) (hb : strmE bh = pushStrm bps) (pick : ℕ) :
    strmE (allHints F I rx rs sigs carried das verified bh pick) =
      (group (headPs F I rx rs sigPs ++ childrenPs F I rx rs carried das vps ++ tailPs F I bps pick)).map
        fun p => (nm p.1, p.2) := by
  rw [← pushStrm_group]
  have hc := childHints_eq F I rx rs carried das verified vps hv (headHints F I rx rs sigs)
  rw [headHints_eq _ _ _ _ _ _ hsig] at hc
  unfold allHints tailPs pushStrm
  rw [strmE_hPush, List.append_assoc, pushFrom_append, pushFrom_append, pushFrom_append, ← hc]
  by_cases h0 : I.children.length = 0
  · simp only [h0, ↓reduceIte, strmE_hPush, pushFrom, List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil,
      nm_node']
  · simp only [h0, ↓reduceIte, strmE_hExt_pushStrm _ _ _ hb, pushFrom, List.foldl_cons, List.foldl_nil,
      List.map_cons, List.map_nil, nm_node']

end X86Bridge.Wit

end
