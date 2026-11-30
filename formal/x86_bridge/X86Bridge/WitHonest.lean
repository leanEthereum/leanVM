module

public import X86Bridge.WitTail
public import X86Bridge.WitCover

/-!
# The node's hint stream is `formal/`'s `guestStreams`

`allHints` (the stream `NodeAggModel.run` hands to `prove`) read as `E` is `group (honestPushes bytecode seed s w)`,
`formal/`'s witness streams `guestStreams`, the names as their bytes (`allHints_honest`), given `Match`: the x86 model's
values are the statement's and the witness's, piece by piece:

* `count` is `formal/`'s below `2 ^ 32` (`CountLt`), and the node's counts are `u32`s (`Small`);
* the seed's cells, each region's declared claims, duplicates, raw count and slots (`coveragePlan`'s);
* the children's claim counts, carried claims' cells, DA digests and verification pushes (`childHints`);
* the raw signatures' pushes (`xmssHints`, `sphincsHints`), the leaf's value or the batching's pushes, no DA matrix,
  the picked DA slot.

`pushes_eq` is the push list: `headPs ++ childrenPs ++ tailPs = honestPushes`.

The batching enters only through its value at the node's own call (`batch`, and `allHints_honest`'s `hb` on the streams
`bh` it returned), where the inputs have the batching's shape; nothing here asks `Fns.batch` to be `formal/`'s off that
shape, where the Rust still returns (`BatchShape` restricts the model, not the binary).
-/

@[expose] public section

namespace X86Bridge.Wit

open X86 LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Node LeanVM.Guest.Prover
open LeanVM.Guest.Prover
open X86.Pilot.NewCall0XModel (nm)
open X86.Pilot.ADCallees (Strm)
open X86.Pilot.NodeAggModel (Fns In Region Defer ChildV cells h2s split leafOf)
open X86Bridge.BatchAD (vE)

/-! ## `formal/`'s pieces -/

/-- `honestPushes`' leanXMSS region. -/
abbrev xPlan (s : NodeStatement) (w : NodeWitness) : CoverageRegion LeanXmssClaim :=
  coveragePlan s.claims.xmss (w.xmssSignatures.map (·.1)) (w.children.map (·.statement.claims.xmss))

/-- `honestPushes`' leanSPHINCS region. -/
abbrev sPlan (s : NodeStatement) (w : NodeWitness) : CoverageRegion LeanSphincsClaim :=
  coveragePlan s.claims.sphincs (w.sphincsSignatures.map (·.1)) (w.children.map (·.statement.claims.sphincs))

/-- A leanXMSS claim's cells. -/
def xCellsF (c : LeanXmssClaim) : Entry := cellsOfBytes (claimBytes xmssPublicKeyBytes c)

/-- A leanSPHINCS claim's cells. -/
def sCellsF (c : LeanSphincsClaim) : Entry := cellsOfBytes (claimBytes Sphincs.PublicKey.toBytes c)

/-- A child's pushes in `honestPushes`. -/
def childF (bytecode : List K) (seed : Digest) (p : (Child × List ℕ) × List ℕ) : List (String × Entry) :=
  ("child_meta", [count p.1.1.statement.claims.xmss.length, count p.1.1.statement.claims.sphincs.length]) ::
    childSlotPushes p.1.2 ++ childSlotPushes p.2 ++
    [("child_defer", p.1.1.statement.deferredClaim.cells),
      ("child_da", digestCells p.1.1.statement.claims.daDigest)] ++ childHints bytecode seed p.1.1

theorem honest_split (bytecode : List K) (seed : Digest) (s : NodeStatement) (w : NodeWitness) :
    honestPushes bytecode seed s w =
      [("meta", [count s.claims.xmss.length, count (xPlan s w).duplicates.length, count w.xmssSignatures.length,
          count s.claims.sphincs.length, count (sPlan s w).duplicates.length, count w.sphincsSignatures.length,
          count w.children.length, count ((w.daMatrix.map fun _ ↦ 1).getD 0)]),
        ("fs_seed", digestCells seed)] ++
      listPushes "claims" (s.claims.xmss.map xCellsF) ++
      listPushes "claims" (s.claims.sphincs.map sCellsF) ++
      ((xPlan s w).duplicates.map xCellsF ++ (sPlan s w).duplicates.map sCellsF).map ("dup_claims", ·) ++
      (w.xmssSignatures.zip (xPlan s w).directSlots).flatMap (fun (c, slot) ↦
        ("raw_index", [count slot]) :: xmssHints c.1.1 c.1.2 c.2) ++
      (w.sphincsSignatures.zip (sPlan s w).directSlots).flatMap (fun (c, slot) ↦
        ("sp_raw_index", [count slot]) :: sphincsHints c.1.1 c.1.2 c.2) ++
      ((w.children.zip (xPlan s w).childSlots).zip (sPlan s w).childSlots).flatMap (childF bytecode seed) ++
      (if w.children = [] then [("leaf_defer", [s.deferredClaim.bytecodeValue])]
        else batchPushes w.batchingHints) ++
      (w.daMatrix.map (fun c ↦ daHints c.1 c.2)).getD [] ++
      [("da_pick", [count (daPick s w)])] :=
  rfl

/-! ## The hypotheses -/

/-- The x86 model's `count` is `formal/`'s on every `u32`. -/
abbrev CountLt (F : Fns) : Prop := ∀ n < 2 ^ 32, vE (F.count n) = count n

/-- **The node's counts are `u32`s**: each region's declared claims and duplicates, the raw signatures, each child's
lists, the children. -/
structure Small (s : NodeStatement) (w : NodeWitness) : Prop where
  xs : s.claims.xmss.length + (xPlan s w).duplicates.length < 2 ^ 32
  ss : s.claims.sphincs.length + (sPlan s w).duplicates.length < 2 ^ 32
  rawX : w.xmssSignatures.length < 2 ^ 32
  rawS : w.sphincsSignatures.length < 2 ^ 32
  childX : ∀ c ∈ w.children, c.statement.claims.xmss.length < 2 ^ 32
  childS : ∀ c ∈ w.children, c.statement.claims.sphincs.length < 2 ^ 32
  n : w.children.length < 2 ^ 32

/-- **The x86 node's values are `formal/`'s statement's and witness's.** -/
structure Match (F : Fns) (I : In) (rx rs : Region) (sigPs : List (List (String × Entry))) (carried : List Defer)
    (das : List (List UInt8)) (vps : List (List (String × Entry))) (bps : List (String × Entry)) (pick : ℕ)
    (bytecode : List K) (seed : Digest) (s : NodeStatement) (w : NodeWitness) : Prop where
  count : CountLt F
  small : Small s w
  iv : eV (h2s I.iv) = digestCells seed
  xSigners : rx.signers.map (fun c => eV (cells c)) = s.claims.xmss.map xCellsF
  sSigners : rs.signers.map (fun c => eV (cells c)) = s.claims.sphincs.map sCellsF
  xDups : rx.dups.map (fun c => eV (cells c)) = (xPlan s w).duplicates.map xCellsF
  sDups : rs.dups.map (fun c => eV (cells c)) = (sPlan s w).duplicates.map sCellsF
  xRaw : rx.rawOrder.length = w.xmssSignatures.length
  sRaw : rs.rawOrder.length = w.sphincsSignatures.length
  xSlots : rx.slots = (xPlan s w).directSlots ++ (xPlan s w).childSlots.flatten
  sSlots : rs.slots = (sPlan s w).directSlots ++ (sPlan s w).childSlots.flatten
  xLens : I.children.map (·.xmss.length) = w.children.map (·.statement.claims.xmss.length)
  sLens : I.children.map (·.sphincs.length) = w.children.map (·.statement.claims.sphincs.length)
  sigs : sigPs = w.xmssSignatures.map (fun c => xmssHints c.1.1 c.1.2 c.2) ++
    w.sphincsSignatures.map (fun c => sphincsHints c.1.1 c.1.2 c.2)
  defer : ∀ i (hi : i < w.children.length),
    eV (F.dcells (carried.getD i ([], 0))) = w.children[i].statement.deferredClaim.cells
  da : ∀ i (hi : i < w.children.length), eV (h2s (das.getD i [])) = digestCells w.children[i].statement.claims.daDigest
  child : ∀ i (hi : i < w.children.length), vps.getD i [] = childHints bytecode seed w.children[i]
  noMatrix : w.daMatrix = none
  leaf : w.children = [] → vE (leafOf I).2 = s.deferredClaim.bytecodeValue
  batch : w.children ≠ [] → bps = batchPushes w.batchingHints
  pick : pick = daPick s w

/-! ## Counts -/

theorem slotGaps_le : ∀ (next : ℕ) (offs : List ℕ), ∀ g ∈ slotGaps next offs, ∃ o ∈ offs, g ≤ o
  | _, [], g, hg => by simp [slotGaps] at hg
  | next, o :: offs, g, hg => by
    simp only [slotGaps, List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact ⟨o, List.mem_cons_self .., Nat.sub_le o next⟩
    · obtain ⟨o', ho', hle⟩ := slotGaps_le (o + 1) offs g hg
      exact ⟨o', List.mem_cons_of_mem _ ho', hle⟩

section
variable {F : Fns} (hc : CountLt F)
include hc

theorem split_lt {n : ℕ} (hn : n < 2 ^ 32) : eV (split F n) = listSplit n := by
  simp only [split, eV, List.map_cons, List.map_nil, listSplit]
  rw [hc (n / 136) (by omega), hc (n % 136 / 17) (by omega), hc (n % 17) (by omega), show claimBig = 136 from rfl,
    show claimGroup = 17 from rfl, Nat.mod_mod_of_dvd n (by decide : 17 ∣ 136)]

theorem regionPs_lt (r : Region) (hn : r.signers.length < 2 ^ 32) :
    regionPs F r = listPushes "claims" (r.signers.map fun c => eV (cells c)) := by
  unfold regionPs listPushes
  rw [List.map_map]
  by_cases h : r.signers = []
  · simp [h]
  · simp only [h, ↓reduceIte, List.map_eq_nil_iff, List.length_map, split_lt hc hn]
    rfl

theorem slotPs_lt (offs : List ℕ) (hl : offs.length < 2 ^ 32) (ho : ∀ o ∈ offs, o < 2 ^ 32) :
    slotPs F offs = childSlotPushes offs := by
  unfold slotPs childSlotPushes
  by_cases h : offs = []
  · simp [h]
  · simp only [h, ↓reduceIte, split_lt hc hl, hc 1 (by omega), hc 0 (by omega)]
    congr 1
    by_cases hm : increasing offs = true
    · simp only [hm, ↓reduceIte]
      congr 1
      refine List.map_congr_left fun g hg => ?_
      obtain ⟨o, hmo, hle⟩ := slotGaps_le 0 offs g hg
      rw [hc g (Nat.lt_of_le_of_lt hle (ho o hmo))]
    · simp only [hm, Bool.false_eq_true, ↓reduceIte]
      congr 1
      refine List.map_congr_left fun o hmo => ?_
      rw [hc o (ho o hmo)]

theorem rawPs_lt {β : Type} (name : String) (f : β → List (String × Entry)) :
    ∀ (l : List β) (os : List ℕ), os.length = l.length → (∀ o ∈ os, o < 2 ^ 32) →
      rawPs F name os (l.map f) = (l.zip os).flatMap fun p => (name, [count p.2]) :: f p.1
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => absurd h (by simp)
  | _ :: _, [], h, _ => absurd h (by simp)
  | b :: l, o :: os, h, ho => by
    have ih := rawPs_lt name f l os (by simpa using h) fun o' h' => ho o' (List.mem_cons_of_mem _ h')
    unfold rawPs at ih ⊢
    simp only [List.map_cons, List.zip_cons_cons, List.flatMap_cons, ih, hc o (ho o List.mem_cons_self ..)]

end

/-! ## The children -/

theorem take_succ_sum {α : Type} (l : List α) (f : α → ℕ) (d : α) (hd : f d = 0) (i : ℕ) :
    ((l.take (i + 1)).map f).sum = ((l.take i).map f).sum + f (l.getD i d) := by
  rw [List.take_add_one, List.map_append, List.sum_append]
  cases h : l[i]? with
  | none => simp [List.getD_eq_getElem?_getD, h, hd]
  | some x => simp [List.getD_eq_getElem?_getD, h]

theorem children_foldl (F : Fns) (I : In) (rx rs : Region) (carried : List Defer) (das : List (List UInt8))
    (vps : List (List (String × Entry))) (P : List (String × Entry)) (a b : ℕ) : ∀ k,
    (List.range k).foldl (childStep F I rx rs carried das vps) (P, a, b) =
      (P ++ (List.range k).flatMap (fun i => childPs F rx rs (I.children.getD i ⟨[], [], none, []⟩)
          (carried.getD i ([], 0)) (das.getD i []) (vps.getD i []) (a + ((I.children.take i).map (·.xmss.length)).sum)
          (b + ((I.children.take i).map (·.sphincs.length)).sum)),
        a + ((I.children.take k).map (·.xmss.length)).sum, b + ((I.children.take k).map (·.sphincs.length)).sum)
  | 0 => by simp
  | k + 1 => by
    rw [List.range_succ, List.foldl_append, children_foldl F I rx rs carried das vps P a b k, List.foldl_cons,
      List.foldl_nil, List.flatMap_append, take_succ_sum _ _ ⟨[], [], none, []⟩ rfl,
      take_succ_sum _ _ ⟨[], [], none, []⟩ rfl]
    simp only [childStep, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, Nat.add_assoc]

/-- A region's slots of child `i`: after the raw ones and the earlier children's. -/
theorem childSlots_at {α : Type} [BEq α] {D raw : List α} {ch : List (List α)} {slots : List ℕ}
    (hs : slots = (coveragePlan D raw ch).directSlots ++ (coveragePlan D raw ch).childSlots.flatten)
    {lens : List ℕ} (hl : lens = ch.map List.length) {i : ℕ} (hi : i < ch.length) {len : ℕ}
    (hlen : len = lens.getD i 0) :
    (slots.drop (raw.length + (lens.take i).sum)).take len =
      (coveragePlan D raw ch).childSlots[i]'(by
        have := congrArg List.length (childSlots_lengths D raw ch)
        simp only [List.length_map] at this
        omega) := by
  have hL := childSlots_lengths D raw ch
  have hlen' : lens = (coveragePlan D raw ch).childSlots.map List.length := by rw [hL, hl]
  have hi' : i < (coveragePlan D raw ch).childSlots.length := by
    have := congrArg List.length hL
    simp only [List.length_map] at this
    omega
  rw [hs, ← directSlots_length D raw ch, List.drop_length_add_append, hlen, hlen', ← List.map_take,
    getD_lt _ _ (by simpa using hi'), List.getElem_map]
  exact flatten_drop_take _ i hi'

end X86Bridge.Wit

end
