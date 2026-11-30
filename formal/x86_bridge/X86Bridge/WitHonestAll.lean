module

public import X86Bridge.WitHonestEq

/-!
# The children's pushes, and the node's whole stream as `guestStreams`

`children_eq`: `childrenPs` is `honestPushes`' per-child pushes (`childF` over the children zipped with their slots).
`pushes_eq`: the node's push list is `honestPushes`. **`allHints_honest`**: `allHints` read as `E` is `guestStreams`,
under `Match` and the streams' hypotheses (its docstring: conditional, and not yet tied to `run` or the end theorem).
-/

@[expose] public section

namespace X86Bridge.Wit

open X86 LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Node LeanVM.Guest.Prover
open LeanVM.Guest.Prover
open X86.Pilot.NewCall0XModel (nm)
open X86.Pilot.ADCallees (Strm)
open X86.Pilot.NodeAggModel (Fns In Region Defer ChildV cells h2s split leafOf)
open X86Bridge.BatchAD (vE)

/-- **A child's slots in a region** are `childSlotPushes` of `coveragePlan`'s. -/
theorem slotsAt {α : Type} [BEq α] {F : Fns} (hc : CountLt F) {D raw : List α} {ch : List (List α)} {r : Region}
    (hs : r.slots = (coveragePlan D raw ch).directSlots ++ (coveragePlan D raw ch).childSlots.flatten)
    (hraw : r.rawOrder.length = raw.length) (hb : D.length + (coveragePlan D raw ch).duplicates.length < 2 ^ 32)
    {lens : List ℕ} (hl : lens = ch.map List.length) {i : ℕ} (hi : i < ch.length) {len : ℕ}
    (hlen : len = lens.getD i 0) (hlt : len < 2 ^ 32) :
    slotPs F ((r.slots.drop (r.rawOrder.length + (lens.take i).sum)).take len) =
      childSlotPushes ((coveragePlan D raw ch).childSlots[i]'(by rw [childSlots_len]; exact hi)) := by
  have e := childSlots_at hs hl hi hlen
  rw [hraw, e]
  refine slotPs_lt hc _ ?_ fun o ho => ?_
  · rw [← e, List.length_take]
    omega
  · have := slot_lt D raw ch o (List.mem_append_right _ (List.mem_flatten.mpr ⟨_, List.getElem_mem _, ho⟩))
    omega

section
variable {F : Fns} {I : In} {rx rs : Region} {sigPs : List (List (String × Entry))} {carried : List Defer}
  {das : List (List UInt8)} {vps : List (List (String × Entry))} {bps : List (String × Entry)} {pick : ℕ}
  {bytecode : List K} {seed : Digest} {s : NodeStatement} {w : NodeWitness}
  (h : Match F I rx rs sigPs carried das vps bps pick bytecode seed s w)
include h

theorem len_at {f : ChildV → ℕ} {g : Child → ℕ} (hfg : I.children.map f = w.children.map g) {i : ℕ}
    (hi : i < w.children.length) :
    f (I.children.getD i ⟨[], [], none, []⟩) = g w.children[i] ∧
      f (I.children.getD i ⟨[], [], none, []⟩) = (I.children.map f).getD i 0 := by
  have hI : i < I.children.length := by rw [n_eq h]; exact hi
  rw [getD_lt _ _ hI, getD_lt _ _ (by simpa using hI), List.getElem_map]
  refine ⟨?_, rfl⟩
  have e := List.getElem_of_eq hfg (i := i) (by simpa using hI)
  simpa using e

/-- **The children's pushes** are `honestPushes`'. -/
theorem children_eq : childrenPs F I rx rs carried das vps =
    ((w.children.zip (xPlan s w).childSlots).zip (sPlan s w).childSlots).flatMap (childF bytecode seed) := by
  unfold childrenPs
  rw [children_foldl, List.nil_append, n_eq h]
  dsimp only
  refine flatMap_range' _ _ _ (by simp [childSlots_len]) fun i hi => ?_
  have hi' : i < w.children.length := by simpa [childSlots_len] using hi
  have ex := len_at h h.xLens hi'
  have es := len_at h h.sLens hi'
  have bx := h.small.childX _ (List.getElem_mem hi')
  have bs := h.small.childS _ (List.getElem_mem hi')
  simp only [List.getElem_zip]
  unfold childPs childF
  rw [List.map_take, List.map_take]
  rw [slotsAt h.count h.xSlots (by rw [List.length_map, h.xRaw]) h.small.xs
      (by rw [h.xLens, List.map_map]; rfl) (by simpa using hi') ex.2 (by rw [ex.1]; exact bx),
    slotsAt h.count h.sSlots (by rw [List.length_map, h.sRaw]) h.small.ss
      (by rw [h.sLens, List.map_map]; rfl) (by simpa using hi') es.2 (by rw [es.1]; exact bs),
    h.defer i hi', h.da i hi', h.child i hi', ex.1, es.1]
  simp only [eV, List.map_cons, List.map_nil, h.count _ bx, h.count _ bs, List.nil_append, List.cons_append,
    List.append_assoc]

/-- **The node's push list is `honestPushes`.** -/
theorem pushes_eq : headPs F I rx rs sigPs ++ childrenPs F I rx rs carried das vps ++ tailPs F I bps pick =
    honestPushes bytecode seed s w := by
  have l1 : rx.signers.length < 2 ^ 32 := by
    have := h.small.xs
    have e : rx.signers.length = s.claims.xmss.length := by simpa using congrArg List.length h.xSigners
    omega
  have l2 : rs.signers.length < 2 ^ 32 := by
    have := h.small.ss
    have e : rs.signers.length = s.claims.sphincs.length := by simpa using congrArg List.length h.sSigners
    omega
  rw [honest_split]
  unfold headPs
  rw [meta_eq h, h.iv, regionPs_lt h.count rx l1, regionPs_lt h.count rs l2, h.xSigners, h.sSigners, dups_eq' h,
    rawX_eq h, rawS_eq h, children_eq h, tail_eq h]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

end

/-- **The node's hint stream is `formal/`'s witness streams, conditionally**: `allHints` read as `E` is `guestStreams`
on the statement and the witness the x86 values match (`Match`), when the raw signers' streams are those of `sigPs`
(`hsig`), each child's verification streams those of `vps` (`hv`), and the batching's those of `bps` (`hb`).

What ties it to the binary, and what is missing:
* `allHints` restates how `NodeAggModel.run` builds the stream it hands to `F.prove` (`headHints`, `childHints`, then
  `leaf_defer` or `hExt` of the batching's, then `da_pick`). That `run` uses `allHints` holds by inspection only: no
  theorem states it.
* `Match` is not built from `aggregate`'s statement and witness. Its fields `count` (`countLt_of`), `iv` (`iv_of`),
  the region fields (`region_of`, under `PlanOk`), `defer` (`dcells_of`, under `DcellsPin`), `da` (`das_of`, under
  `DaPin`) and `leaf` (`leaf_of`) have lemmas; `small`, `xLens`/`sLens`, `sigs`, `child`, `batch` and `pick` have
  none (`daPick_of` needs `hnz`: no child root's DA digest is the zero digest, a Keccak non-preimage assumption).
* `hv` and `hb` have no lemma; `hsig` has only the per-signer `sigX_of`/`sigS_of`, under `WitPin` and `hex`.
* Neither `EndModel.NodeRel` nor the end theorems use it. -/
theorem allHints_honest {F : Fns} {I : In} {rx rs : Region} {sigs : List (List Strm)}
    {sigPs : List (List (String × Entry))} {carried : List Defer} {das : List (List UInt8)}
    {verified : List (List Strm)} {vps : List (List (String × Entry))} {bh : List Strm} {bps : List (String × Entry)}
    {pick : ℕ} {bytecode : List K} {seed : Digest} {s : NodeStatement} {w : NodeWitness}
    (h : Match F I rx rs sigPs carried das vps bps pick bytecode seed s w)
    (hsig : sigs.map strmE = sigPs.map pushStrm) (hv : ∀ i, strmE (verified.getD i []) = pushStrm (vps.getD i []))
    (hb : strmE bh = pushStrm bps) :
    strmE (allHints F I rx rs sigs carried das verified bh pick) =
      (LeanVM.Guest.guestStreams bytecode seed s w).map fun p => (nm p.1, p.2) := by
  rw [allHints_eq F I rx rs sigs sigPs hsig carried das verified vps hv bh bps hb pick, pushes_eq h]
  rfl

end X86Bridge.Wit

end
