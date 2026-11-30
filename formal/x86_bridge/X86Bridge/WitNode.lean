module

public import X86Bridge.WitGroup

/-!
# The node's hints up to the batching: the x86 model pushes in `honestPushes`' order

`NodeAggModel.headHints` (`meta`, `fs_seed`, the claim lists, the duplicates, each raw signature's slot and streams) and
`childHints` (per child: `child_meta`, its slots in each region, `child_defer`, `child_da`, its verification's
streams) read as `E` (`strmE`) are pushes made in order (`pushFrom`): the bridge's push lists `headPs` and
`childrenPs`, the signers' and children's streams entering as the pushes they are the streams of
(`strmE_hExt_pushStrm`), given as hypotheses (`hsig`, `hv`). So `nodeHints_eq`: the hints before the batching are
`pushStrm` of one push list, which `pushStrm_group` turns into `group`'s streams. That this list is `honestPushes`'
is `WitHonestAll.pushes_eq`, under `WitHonest.Match`.

The pieces in `formal/`'s terms, given `count`'s model is `count` (`hc`): a region's claim pushes are `listPushes`
(`regionPs_eq`), a child's slot pushes `childSlotPushes` (`slotPs_eq`).
-/

@[expose] public section

namespace X86Bridge.Wit

open X86 LeanVM.Guest.Prover
open X86.Pilot.NewCall0XModel (nm)
open X86.Pilot.ADCallees (Strm hPush)
open X86.Pilot.NodeAggModel (Fns In Region ChildV Claim Defer headHints childHints childPushes slotPushes cells h2s
  split hExt)
open X86Bridge.BatchAD (vE)

/-- Registers as an entry over `E`. -/
abbrev eV (l : List X86.Model.V) : Entry := l.map vE

/-! ## The push lists -/

/-- A region's claim list: its split, if any, then each claim's cells. -/
def regionPs (F : Fns) (r : Region) : List (String × Entry) :=
  (if r.signers = [] then [] else [("signers_split", eV (split F r.signers.length))]) ++
    r.signers.map fun c => ("claims", eV (cells c))

/-- A region's duplicates. -/
def dupPs (r : Region) : List (String × Entry) := r.dups.map fun c => ("dup_claims", eV (cells c))

/-- Raw signatures' slots and pushes. -/
def rawPs (F : Fns) (name : String) (os : List ℕ) (pss : List (List (String × Entry))) : List (String × Entry) :=
  (os.zip pss).flatMap fun p => (name, [vE (F.count p.1)]) :: p.2

/-- `headHints`' pushes, the raw signatures' as `sigPs`. -/
def headPs (F : Fns) (I : In) (rx rs : Region) (sigPs : List (List (String × Entry))) : List (String × Entry) :=
  [("meta", eV ([rx.signers.length, rx.dups.length, rx.rawOrder.length, rs.signers.length, rs.dups.length,
      rs.rawOrder.length, I.children.length, 0].map F.count)), ("fs_seed", eV (h2s I.iv))] ++
    regionPs F rx ++ regionPs F rs ++ (dupPs rx ++ dupPs rs) ++
    rawPs F "raw_index" (rx.slots.take rx.rawOrder.length) (sigPs.take rx.rawOrder.length) ++
    rawPs F "sp_raw_index" (rs.slots.take rs.rawOrder.length) (sigPs.drop rx.rawOrder.length)

/-- A child's slots in a region: the split, the monotonicity flag, the gaps or the indices. -/
def slotPs (F : Fns) (offs : List ℕ) : List (String × Entry) :=
  if offs = [] then [] else
    ("signers_split", eV (split F offs.length)) ::
      if increasing offs then
        ("child_mono", [vE (F.count 1)]) :: (slotGaps 0 offs).map fun g => ("child_claim_gap", [vE (F.count g)])
      else ("child_mono", [vE (F.count 0)]) :: offs.map fun o => ("child_claim_index", [vE (F.count o)])

/-- A child's pushes, its verification's as `vps`. -/
def childPs (F : Fns) (rx rs : Region) (c : ChildV) (carried : Defer) (daD : List UInt8)
    (vps : List (String × Entry)) (atX atS : ℕ) : List (String × Entry) :=
  [("child_meta", eV [F.count c.xmss.length, F.count c.sphincs.length])] ++
    slotPs F ((rx.slots.drop atX).take c.xmss.length) ++ slotPs F ((rs.slots.drop atS).take c.sphincs.length) ++
    [("child_defer", eV (F.dcells carried)), ("child_da", eV (h2s daD))] ++ vps

/-- One child's step over pushes, as `childHints`' fold. -/
def childStep (F : Fns) (I : In) (rx rs : Region) (carried : List Defer) (das : List (List UInt8))
    (vps : List (List (String × Entry))) (acc : List (String × Entry) × ℕ × ℕ) (i : ℕ) :
    List (String × Entry) × ℕ × ℕ :=
  let c := I.children.getD i ⟨[], [], none, []⟩
  (acc.1 ++ childPs F rx rs c (carried.getD i ([], 0)) (das.getD i []) (vps.getD i []) acc.2.1 acc.2.2,
    acc.2.1 + c.xmss.length, acc.2.2 + c.sphincs.length)

/-- `childHints`' pushes. -/
def childrenPs (F : Fns) (I : In) (rx rs : Region) (carried : List Defer) (das : List (List UInt8))
    (vps : List (List (String × Entry))) : List (String × Entry) :=
  ((List.range I.children.length).foldl (childStep F I rx rs carried das vps)
    ([], rx.rawOrder.length, rs.rawOrder.length)).1

/-! ## The head -/

theorem strmE_nil0 : strmE [] = [] := rfl

theorem nm_node' (s : String) : X86.Pilot.NodeAggModel.nm s = nm s := rfl

theorem region_eq (F : Fns) (r : Region) (hs : List Strm) :
    strmE (r.signers.foldl (fun hs c => hPush hs (X86.Pilot.NodeAggModel.nm "claims") (cells c))
      (if r.signers.isEmpty then hs else
        hPush hs (X86.Pilot.NodeAggModel.nm "signers_split") (split F r.signers.length)))
      = pushFrom (strmE hs) (regionPs F r) := by
  unfold regionPs
  rw [pushFrom_append, pushFrom_map, strmE_foldl]
  by_cases h : r.signers = []
  · simp only [h, List.isEmpty_nil, ↓reduceIte, pushFrom, List.foldl_nil, nm_node']
  · have h' : r.signers.isEmpty = false := by simpa using h
    simp only [h', h, Bool.false_eq_true, ↓reduceIte, strmE_hPush, pushFrom, List.foldl_cons, List.foldl_nil,
      nm_node']

theorem dups_eq (r : Region) (hs : List Strm) :
    strmE (r.dups.foldl (fun hs c => hPush hs (X86.Pilot.NodeAggModel.nm "dup_claims") (cells c)) hs) =
      pushFrom (strmE hs) (dupPs r) := by
  unfold dupPs
  rw [pushFrom_map, strmE_foldl]
  simp only [nm_node']

theorem fold_raw (F : Fns) (name : String) :
    ∀ (os : List ℕ) (ss : List (List Strm)) (pss : List (List (String × Entry))), ss.map strmE = pss.map pushStrm →
      ∀ hs, strmE ((os.zip ss).foldl (fun hs (x : ℕ × List Strm) =>
        hExt (hPush hs (X86.Pilot.NodeAggModel.nm name) [F.count x.1]) x.2) hs) =
        pushFrom (strmE hs) (rawPs F name os pss)
  | [], _, _, _, _ => by simp [rawPs, pushFrom]
  | _ :: _, [], pss, h, _ => by
    cases pss with
    | nil => simp [rawPs, pushFrom]
    | cons _ _ => simp at h
  | o :: os, s :: ss, pss, h, hs => by
    cases pss with
    | nil => simp at h
    | cons ps pss =>
      simp only [List.map_cons, List.cons.injEq] at h
      simp only [List.zip_cons_cons, List.foldl_cons]
      rw [fold_raw F name os ss pss h.2, strmE_hExt_pushStrm _ _ ps h.1, strmE_hPush]
      simp only [rawPs, List.zip_cons_cons, List.flatMap_cons, pushFrom_append, List.map_cons, List.map_nil,
        nm_node']
      rfl

/-- **`headHints` read as `E`** is `headPs` pushed in order, when each raw signature's streams are those of its
pushes `sigPs`. -/
theorem headHints_eq (F : Fns) (I : In) (rx rs : Region) (sigs : List (List Strm))
    (sigPs : List (List (String × Entry))) (hsig : sigs.map strmE = sigPs.map pushStrm) :
    strmE (headHints F I rx rs sigs) = pushFrom [] (headPs F I rx rs sigPs) := by
  have ht : (sigs.take rx.rawOrder.length).map strmE = (sigPs.take rx.rawOrder.length).map pushStrm := by
    rw [List.map_take, List.map_take, hsig]
  have hd : (sigs.drop rx.rawOrder.length).map strmE = (sigPs.drop rx.rawOrder.length).map pushStrm := by
    rw [List.map_drop, List.map_drop, hsig]
  unfold headHints headPs
  simp only [List.foldl_cons, List.foldl_nil]
  rw [fold_raw F "sp_raw_index" _ _ _ hd, fold_raw F "raw_index" _ _ _ ht, dups_eq, dups_eq, region_eq, region_eq,
    strmE_hPush, strmE_hPush]
  simp only [pushFrom_append, nm_node', strmE_nil0]
  rfl

/-! ## The children -/

theorem increasing_eq : ∀ offs : List ℕ, (offs.zip offs.tail).all (fun (a, b) => decide (a < b)) = increasing offs
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    simp only [List.tail_cons, List.zip_cons_cons, List.all_cons, increasing]
    rw [← increasing_eq (b :: l)]
    rfl

theorem gaps_fold (F : Fns) : ∀ (offs : List ℕ) (hs : List Strm) (next : ℕ),
    strmE (offs.foldl (fun (acc : List Strm × ℕ) o =>
      (hPush acc.1 (X86.Pilot.NodeAggModel.nm "child_claim_gap") [F.count (o - acc.2)], o + 1)) (hs, next)).1 =
      pushFrom (strmE hs) ((slotGaps next offs).map fun g => ("child_claim_gap", [vE (F.count g)]))
  | [], _, _ => rfl
  | o :: offs, hs, next => by
    simp only [List.foldl_cons, slotGaps, List.map_cons]
    rw [gaps_fold F offs, strmE_hPush]
    simp only [pushFrom, List.foldl_cons, List.map_cons, List.map_nil, nm_node']

theorem index_fold (F : Fns) : ∀ (offs : List ℕ) (hs : List Strm) (next : ℕ),
    strmE (offs.foldl (fun (acc : List Strm × ℕ) o =>
      (hPush acc.1 (X86.Pilot.NodeAggModel.nm "child_claim_index") [F.count o], acc.2)) (hs, next)).1 =
      pushFrom (strmE hs) (offs.map fun o => ("child_claim_index", [vE (F.count o)]))
  | [], _, _ => rfl
  | o :: offs, hs, next => by
    simp only [List.foldl_cons, List.map_cons]
    rw [index_fold F offs, strmE_hPush]
    simp only [pushFrom, List.foldl_cons, List.map_cons, List.map_nil, nm_node']

theorem slotPushes_eq (F : Fns) (r : Region) (at_ len : ℕ) (hs : List Strm) :
    strmE (slotPushes F r at_ len hs) = pushFrom (strmE hs) (slotPs F ((r.slots.drop at_).take len)) := by
  unfold slotPushes slotPs
  generalize (r.slots.drop at_).take len = offs
  by_cases h : offs = []
  · subst h
    rfl
  · have h' : offs.isEmpty = false := by simpa using h
    simp only [h', h, Bool.false_eq_true, ↓reduceIte, increasing_eq]
    by_cases hm : increasing offs = true
    · simp only [hm, ↓reduceIte]
      rw [gaps_fold, strmE_hPush, strmE_hPush]
      simp only [pushFrom, List.foldl_cons, List.map_cons, List.map_nil, nm_node']
    · have hm' : increasing offs = false := by simpa using hm
      simp only [hm', Bool.false_eq_true, ↓reduceIte]
      rw [index_fold, strmE_hPush, strmE_hPush]
      simp only [pushFrom, List.foldl_cons, List.map_cons, List.map_nil, nm_node']

theorem childPushes_eq (F : Fns) (rx rs : Region) (c : ChildV) (carried : Defer) (daD : List UInt8)
    (verified : List Strm) (vps : List (String × Entry)) (hv : strmE verified = pushStrm vps) (atX atS : ℕ)
    (hs : List Strm) :
    strmE (childPushes F rx rs c carried daD verified atX atS hs) =
      pushFrom (strmE hs) (childPs F rx rs c carried daD vps atX atS) := by
  unfold childPushes childPs
  rw [strmE_hExt_pushStrm _ _ _ hv, strmE_hPush, strmE_hPush, slotPushes_eq, slotPushes_eq, strmE_hPush]
  simp only [pushFrom_append, nm_node']
  rfl

theorem children_fold (F : Fns) (I : In) (rx rs : Region) (carried : List Defer) (das : List (List UInt8))
    (verified : List (List Strm)) (vps : List (List (String × Entry)))
    (hv : ∀ i, strmE (verified.getD i []) = pushStrm (vps.getD i [])) (H : List StrmE) :
    ∀ (L : List ℕ) (hs : List Strm) (P : List (String × Entry)) (a b : ℕ), strmE hs = pushFrom H P →
      strmE (L.foldl (fun (acc : List Strm × ℕ × ℕ) i =>
        let c := I.children.getD i ⟨[], [], none, []⟩
        (childPushes F rx rs c (carried.getD i ([], 0)) (das.getD i []) (verified.getD i []) acc.2.1 acc.2.2 acc.1,
          acc.2.1 + c.xmss.length, acc.2.2 + c.sphincs.length)) (hs, a, b)).1 =
        pushFrom H (L.foldl (childStep F I rx rs carried das vps) (P, a, b)).1
  | [], _, _, _, _, h => h
  | i :: L, hs, P, a, b, h => by
    simp only [List.foldl_cons]
    refine children_fold F I rx rs carried das verified vps hv H L _ _ _ _ ?_
    rw [childPushes_eq _ _ _ _ _ _ _ _ (hv i), h, ← pushFrom_append]

/-- **`childHints` read as `E`** is `childrenPs` pushed in order, when each child's verification streams are those
of its pushes `vps`. -/
theorem childHints_eq (F : Fns) (I : In) (rx rs : Region) (carried : List Defer) (das : List (List UInt8))
    (verified : List (List Strm)) (vps : List (List (String × Entry)))
    (hv : ∀ i, strmE (verified.getD i []) = pushStrm (vps.getD i [])) (hs : List Strm) :
    strmE (childHints F I rx rs carried das verified hs) =
      pushFrom (strmE hs) (childrenPs F I rx rs carried das vps) :=
  children_fold F I rx rs carried das verified vps hv (strmE hs) _ hs [] _ _ rfl

/-- **The node's hints before the batching** are the streams of one push list, `group`'s. -/
theorem nodeHints_eq (F : Fns) (I : In) (rx rs : Region) (sigs : List (List Strm))
    (sigPs : List (List (String × Entry))) (hsig : sigs.map strmE = sigPs.map pushStrm) (carried : List Defer)
    (das : List (List UInt8)) (verified : List (List Strm)) (vps : List (List (String × Entry)))
    (hv : ∀ i, strmE (verified.getD i []) = pushStrm (vps.getD i [])) :
    strmE (childHints F I rx rs carried das verified (headHints F I rx rs sigs)) =
      (group (headPs F I rx rs sigPs ++ childrenPs F I rx rs carried das vps)).map fun p => (nm p.1, p.2) := by
  rw [childHints_eq _ _ _ _ _ _ _ _ hv, headHints_eq _ _ _ _ _ _ hsig, ← pushFrom_append]
  exact pushStrm_group _

/-! ## The pieces in `formal/`'s terms -/

section
variable {F : Fns} (hc : ∀ n, vE (F.count n) = count n)
include hc

theorem split_eq (n : ℕ) : eV (split F n) = listSplit n := by
  simp only [split, List.map_cons, List.map_nil, hc, listSplit]
  rw [show claimBig = 136 from rfl, show claimGroup = 17 from rfl, Nat.mod_mod_of_dvd n (by decide : 17 ∣ 136)]

/-- **A region's claim pushes are `listPushes`.** -/
theorem regionPs_eq (r : Region) : regionPs F r = listPushes "claims" (r.signers.map fun c => eV (cells c)) := by
  unfold regionPs listPushes
  rw [List.map_map]
  by_cases h : r.signers = []
  · simp [h]
  · simp only [h, ↓reduceIte, List.map_eq_nil_iff, List.length_map, split_eq hc]
    rfl

/-- **A child's slot pushes are `childSlotPushes`.** -/
theorem slotPs_eq (offs : List ℕ) : slotPs F offs = childSlotPushes offs := by
  unfold slotPs childSlotPushes
  by_cases h : offs = []
  · simp [h]
  · simp only [h, ↓reduceIte, split_eq hc, hc]

end

end X86Bridge.Wit

end
