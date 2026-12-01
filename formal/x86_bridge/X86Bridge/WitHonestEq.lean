module

public import X86Bridge.WitHonest

/-!
# `allHints_honest`: the node's hint stream is `guestStreams`

Under `Match`, the push list `headPs ++ childrenPs ++ tailPs` is `honestPushes` (`pushes_eq`), piece by piece in
`honest_split`'s order, so `allHints` read as `E` is `guestStreams` (`allHints_honest`), when the signers', the
children's and the batching's streams are those of their pushes.
-/

@[expose] public section

namespace X86Bridge.Wit

open X86 LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Node LeanVM.Guest.Prover
open LeanVM.Guest.Prover
open X86.Pilot.NewCall0XModel (nm)
open X86.Pilot.ADCallees (Strm)
open X86.Pilot.NodeAggModel (Fns In Region Defer ChildV cells h2s split leafOf)
open X86Bridge.BatchAD (vE)

theorem take_app {α : Type} {l1 l2 : List α} {n : ℕ} (h : l1.length = n) : (l1 ++ l2).take n = l1 := by
  subst h
  simp

theorem drop_app {α : Type} {l1 l2 : List α} {n : ℕ} (h : l1.length = n) : (l1 ++ l2).drop n = l2 := by
  subst h
  simp

theorem findIdx_le {α : Type} (l : List α) (p : α → Bool) : (l.findIdx? p).getD l.length ≤ l.length := by
  cases h : l.findIdx? p with
  | none => simp
  | some i => simpa using (List.findIdx?_eq_some_iff_findIdx_eq.mp h).1.le

theorem daPick_le (s : NodeStatement) (w : NodeWitness) : daPick s w ≤ w.children.length := by
  unfold daPick
  dsimp only
  split
  · exact Nat.le_refl _
  · split
    · next i hi => exact (List.findIdx?_eq_some_iff_findIdx_eq.mp (Option.filter_eq_some_iff.mp hi).1).1.le
    · split
      · exact Nat.le_refl _
      · exact findIdx_le _ _

theorem flatMap_range' {β γ : Type} (f : ℕ → List γ) (g : β → List γ) (l : List β) {n : ℕ} (hl : l.length = n)
    (h : ∀ i (hi : i < l.length), f i = g l[i]) : (List.range n).flatMap f = l.flatMap g := by
  subst hl
  exact flatMap_range f g l h

section
variable {F : Fns} {I : In} {rx rs : Region} {sigPs : List (List (String × Entry))} {carried : List Defer}
  {das : List (List UInt8)} {vps : List (List (String × Entry))} {bps : List (String × Entry)} {pick : ℕ}
  {bytecode : List K} {seed : Digest} {s : NodeStatement} {w : NodeWitness}
  (h : Match F I rx rs sigPs carried das vps bps pick bytecode seed s w)
include h

theorem n_eq : I.children.length = w.children.length := by simpa using congrArg List.length h.xLens

theorem xBound : ∀ o ∈ rx.slots, o < 2 ^ 32 := fun o ho => by
  rw [h.xSlots] at ho
  have h1 := slot_lt _ _ _ o ho
  have h2 := h.small.xs
  dsimp only [xPlan] at h1 h2
  omega

theorem sBound : ∀ o ∈ rs.slots, o < 2 ^ 32 := fun o ho => by
  rw [h.sSlots] at ho
  have h1 := slot_lt _ _ _ o ho
  have h2 := h.small.ss
  dsimp only [sPlan] at h1 h2
  omega

theorem meta_eq : eV ([rx.signers.length, rx.dups.length, rx.rawOrder.length, rs.signers.length, rs.dups.length,
      rs.rawOrder.length, I.children.length, 0].map F.count) =
    [count s.claims.xmss.length, count (xPlan s w).duplicates.length, count w.xmssSignatures.length,
      count s.claims.sphincs.length, count (sPlan s w).duplicates.length, count w.sphincsSignatures.length,
      count w.children.length, count ((w.daMatrix.map fun _ ↦ 1).getD 0)] := by
  have l1 : rx.signers.length = s.claims.xmss.length := by simpa using congrArg List.length h.xSigners
  have l2 : rx.dups.length = (xPlan s w).duplicates.length := by simpa using congrArg List.length h.xDups
  have l4 : rs.signers.length = s.claims.sphincs.length := by simpa using congrArg List.length h.sSigners
  have l5 : rs.dups.length = (sPlan s w).duplicates.length := by simpa using congrArg List.length h.sDups
  have hS := h.small
  have b1 := hS.xs
  have b2 := hS.ss
  rw [l1, l2, h.xRaw, l4, l5, h.sRaw, n_eq h, h.noMatrix]
  simp only [eV, List.map_cons, List.map_nil, Option.map_none, Option.getD_none]
  rw [h.count s.claims.xmss.length (by omega), h.count (xPlan s w).duplicates.length (by omega),
    h.count _ hS.rawX, h.count s.claims.sphincs.length (by omega), h.count (sPlan s w).duplicates.length (by omega),
    h.count _ hS.rawS, h.count _ hS.n, h.count 0 (by omega)]

theorem dups_eq' : dupPs rx ++ dupPs rs =
    ((xPlan s w).duplicates.map xCellsF ++ (sPlan s w).duplicates.map sCellsF).map ("dup_claims", ·) := by
  unfold dupPs
  rw [List.map_append, ← h.xDups, ← h.sDups, List.map_map, List.map_map]
  rfl

theorem rawX_eq : rawPs F "raw_index" (rx.slots.take rx.rawOrder.length) (sigPs.take rx.rawOrder.length) =
    (w.xmssSignatures.zip (xPlan s w).directSlots).flatMap (fun p ↦
      ("raw_index", [count p.2]) :: xmssHints p.1.1.1 p.1.1.2 p.1.2) := by
  have hdl : (xPlan s w).directSlots.length = w.xmssSignatures.length := by
    rw [directSlots_length, List.length_map]
  have ht : rx.slots.take rx.rawOrder.length = (xPlan s w).directSlots := by
    rw [h.xSlots, h.xRaw, take_app hdl]
  rw [ht, h.sigs, h.xRaw, take_app (List.length_map ..)]
  have hb : ∀ o ∈ (xPlan s w).directSlots, o < 2 ^ 32 := fun o ho =>
    xBound h o (by rw [h.xSlots]; exact List.mem_append_left _ ho)
  rw [rawPs_lt h.count "raw_index" (fun c => xmssHints c.1.1 c.1.2 c.2) _ _ hdl hb]

theorem rawS_eq : rawPs F "sp_raw_index" (rs.slots.take rs.rawOrder.length) (sigPs.drop rx.rawOrder.length) =
    (w.sphincsSignatures.zip (sPlan s w).directSlots).flatMap (fun p ↦
      ("sp_raw_index", [count p.2]) :: sphincsHints p.1.1.1 p.1.1.2 p.1.2) := by
  have hdl : (sPlan s w).directSlots.length = w.sphincsSignatures.length := by
    rw [directSlots_length, List.length_map]
  have ht : rs.slots.take rs.rawOrder.length = (sPlan s w).directSlots := by
    rw [h.sSlots, h.sRaw, take_app hdl]
  rw [ht, h.sigs, h.xRaw, drop_app (List.length_map ..)]
  have hb : ∀ o ∈ (sPlan s w).directSlots, o < 2 ^ 32 := fun o ho =>
    sBound h o (by rw [h.sSlots]; exact List.mem_append_left _ ho)
  rw [rawPs_lt h.count "sp_raw_index" (fun c => sphincsHints c.1.1 c.1.2 c.2) _ _ hdl hb]

theorem tail_eq : tailPs F I bps pick =
    (if w.children = [] then [("leaf_defer", [s.deferredClaim.bytecodeValue])] else batchPushes w.batchingHints) ++
      ((w.daMatrix.map (fun c ↦ daHints c.1 c.2)).getD [] ++ [("da_pick", [count (daPick s w)])]) := by
  unfold tailPs
  have hp : pick < 2 ^ 32 := by
    have := daPick_le s w
    have := h.small.n
    rw [h.pick]
    omega
  rw [h.noMatrix, Option.map_none, Option.getD_none, List.nil_append, h.count _ hp, h.pick]
  by_cases h0 : w.children = []
  · have : I.children.length = 0 := by rw [n_eq h, h0, List.length_nil]
    simp [this, h0, h.leaf h0]
  · have : I.children.length ≠ 0 := by rw [n_eq h]; simpa using h0
    simp [this, h0, h.batch h0]

end

end X86Bridge.Wit

end
