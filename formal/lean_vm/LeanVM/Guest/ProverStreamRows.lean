module

public import Batteries.Data.List.Basic
public import Statement.LeanVmGuestProver
import LeanVM.Guest.ProverGuest
import LeanVM.Guest.B1.Common.Bytes
import LeanVM.Guest.B1.VerifySub.Segments

/-!
# Scalar advice for recursive children

An admitted node's `stream` entry carries its children's read scalars in witness order.

Each row adds `streamCap - read.scalars.length` zero elements using natural subtraction.

The proof uses the accepted child's verifier run and the published prover's own stream grouping.
-/

namespace LeanVM.Guest.ProverGuest

open LeanVM LeanVM.Node LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash LeanVM.Semantics
open LeanVM.Guest.Prover LeanVM.Guest.B1 LeanVM.Guest.B1.VerifySub

public section

private theorem acceptedChildRead {words : List K} {iv : Digest256} {child : Child}
    (h : verifyDeferred words iv (statementDigest iv child.statement) child.freshClaim
      child.proof = true) : (childRead words iv child).isSome = true := by
  rw [childRead_eq]
  exact childRead_isSome h

private def streamRows (pushes : List (String × Entry)) : List Entry :=
  (pushes.filter fun entry => entry.1 == "stream").map Prod.snd

private theorem streamRows_append (xs ys : List (String × Entry)) :
    streamRows (xs ++ ys) = streamRows xs ++ streamRows ys := by
  simp [streamRows]

private theorem streamRows_of_fixed_name {α : Type} (values : List α) (label : String)
    (toEntry : α → Entry) (h : label ≠ "stream") :
    streamRows (values.map fun value => (label, toEntry value)) = [] := by
  simp [streamRows, List.filter_map, Function.comp_def, h]

private theorem streamRows_flatMap {α : Type} (xs : List α)
    (f : α → List (String × Entry)) :
    streamRows (xs.flatMap f) = xs.flatMap (fun x => streamRows (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, streamRows_append, ih]

private theorem streamRows_levelHints (first : Bool) (zeros : Nat) (openings : List Opening) :
    streamRows (levelHints first zeros openings) = [] := by
  unfold levelHints
  simp only [streamRows_append]
  simp [streamRows]
  grind [List.mem_of_mem_take]

private theorem streamRows_merkleHints (first : Bool) (zeros : Nat)
    (levels : List (List Opening)) : streamRows (merkleHints first zeros levels) = [] := by
  induction levels generalizing first zeros with
  | nil => rfl
  | cons openings rest ih =>
    change streamRows (levelHints first zeros openings ++ merkleHints false 0 rest) = []
    rw [streamRows_append, streamRows_levelHints, ih]
    rfl

/-- If the layout and rate are announced and the deferring verifier accepts, the child's `stream`
row is its scalar read followed by `streamCap - read.scalars.length` zeros. -/
theorem acceptedChildHint_stream_exact {words : List K} {iv : Digest256} {child : Child}
    {layout : Layout} {rate : Nat}
    (hLayout : announcedLayoutAndRate words child.proof = some (layout, rate))
    (hAccept : verifyDeferred words iv (statementDigest iv child.statement) child.freshClaim
      child.proof = true) :
    ∃ read, childRead words iv child = some read ∧
      ((childHints words iv child).filter (fun entry => entry.1 == "stream")).map Prod.snd =
        [read.scalars ++ List.replicate (streamCap - read.scalars.length) 0] := by
  have hRead := acceptedChildRead hAccept
  obtain ⟨read, hr⟩ := Option.isSome_iff_exists.mp hRead
  refine ⟨read, hr, ?_⟩
  change streamRows (childHints words iv child) = _
  rw [childHints, hLayout, hr]
  rw [streamRows_append, streamRows_merkleHints]
  rfl

private theorem streamRows_listPushes (name : String) (entries : List Entry)
    (h : name ≠ "stream") : streamRows (listPushes name entries) = [] := by
  unfold listPushes
  rw [streamRows_append, streamRows_of_fixed_name _ _ _ h]
  split <;> rfl

private theorem streamRows_childSlotPushes (slots : List Nat) :
    streamRows (childSlotPushes slots) = [] := by
  unfold childSlotPushes
  split
  · rfl
  · split <;> simp [streamRows, List.filter_map, Function.comp_def]

private theorem streamRows_xmssHints (pk : LeanXmss.PublicKeyFields) (message : HashSig.Message)
    (sig : LeanXmss.SignatureFields) : streamRows (xmssHints pk message sig) = [] := by
  simp [xmssHints, streamRows, List.filter_map, Function.comp_def]

private theorem streamRows_sphincsLayer (seed : HashSig.PublicParameter) (index : Sphincs.Index)
    (sig : Sphincs.SignatureFields) (layer : Sphincs.Layer) (signed : HashSig.Digest) :
    streamRows (sphincsLayer seed index sig layer signed).1 = [] := by
  simp [sphincsLayer, digitGroups, streamRows, List.filter_map, Function.comp_def]

private theorem streamRows_sphincsHints (pk : Sphincs.PublicKeyFields) (message : HashSig.Message)
    (sig : Sphincs.SignatureFields) : streamRows (sphincsHints pk message sig) = [] := by
  unfold sphincsHints
  simp only [streamRows_append, streamRows_sphincsLayer]
  simp [streamRows, sphincsForsNodes, List.filter_map, Function.comp_def]
  grind

private theorem streamRows_daHints (matrix : Option (DaClaim × LeanVM.Da.MatrixWitness)) :
    streamRows ((matrix.map fun c => daHints c.1 c.2).getD []) = [] := by
  cases matrix with
  | none => rfl
  | some matrix =>
    simp [daHints, streamRows]
    grind

private theorem takeSlotsAll_childCount {α : Type} [BEq α] (declared : List α)
    (children : List (List α)) (start : List Bool × List α) :
    (takeSlotsAll declared start children).1.length = children.length := by
  induction children generalizing start with
  | nil => rfl
  | cons child rest ih =>
    change ((takeSlotsAll declared (takeSlots declared start child).2 rest).1.length + 1) =
      rest.length + 1
    rw [ih]

private theorem coverage_childCount {α : Type} [BEq α] (declared raw : List α)
    (children : List (List α)) : (coveragePlan declared raw children).childSlots.length =
      children.length := by
  simp [coveragePlan, takeSlotsAll_childCount]

private theorem flatMap_zip_zip_of_length {α β γ δ : Type}
    {as : List α} {bs : List β} {cs : List γ}
    (hb : bs.length = as.length) (hc : cs.length = as.length) (f : α → List δ) :
    ((as.zip bs).zip cs).flatMap (fun entry => f entry.1.1) = as.flatMap f := by
  induction as generalizing bs cs with
  | nil => rfl
  | cons a rest ih =>
    cases bs with
    | nil => simp at hb
    | cons b bs =>
      cases cs with
      | nil => simp at hc
      | cons c cs =>
        simp only [List.length_cons, Nat.succ.injEq] at hb hc
        simp [ih hb hc]

private theorem streamRows_skip (name : String) (entry : Entry) (rest : List (String × Entry))
    (h : name ≠ "stream") :
    streamRows ((name, entry) :: rest) = streamRows rest := by
  simp [streamRows, h]

private theorem flatMap_empty {α β : Type} (xs : List α) :
    xs.flatMap (fun _ => ([] : List β)) = [] :=
  List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)

private theorem streamRows_batch_or_leaf (children : List Child) (claim : BytecodeClaim)
    (hints : BatchingHints) :
    streamRows (if children = [] then [("leaf_defer", [claim.bytecodeValue])]
      else batchPushes hints) = [] := by
  split <;> rfl

private theorem honestPushes_streamRows (words : List K) (iv : Digest256)
    (statement : NodeStatement) (witness : NodeWitness) :
    streamRows (honestPushes words iv statement witness) =
      witness.children.flatMap (fun child => streamRows (childHints words iv child)) := by
  unfold honestPushes
  simp only [streamRows_append, streamRows_flatMap, streamRows_daHints,
    streamRows_listPushes "claims" _ (by decide), streamRows_of_fixed_name _ "dup_claims" _ (by decide)]
  simp only [streamRows_skip _ _ _ (by decide : "meta" ≠ "stream"),
    streamRows_skip _ _ _ (by decide : "fiat_shamir_iv" ≠ "stream"),
    streamRows_skip _ _ _ (by decide : "raw_index" ≠ "stream"),
    streamRows_skip _ _ _ (by decide : "sp_raw_index" ≠ "stream"),
    streamRows_skip _ _ _ (by decide : "child_meta" ≠ "stream"),
    streamRows_skip _ _ _ (by decide : "child_defer" ≠ "stream"),
    streamRows_skip _ _ _ (by decide : "child_da" ≠ "stream"),
    streamRows_skip _ _ _ (by decide : "da_pick" ≠ "stream"),
    streamRows_xmssHints, streamRows_sphincsHints, streamRows_childSlotPushes,
    streamRows_batch_or_leaf, flatMap_empty, List.nil_append, List.append_nil]
  simp only [show streamRows [] = [] from rfl, List.nil_append, List.append_nil]
  refine flatMap_zip_zip_of_length ?_ ?_ (fun child => streamRows (childHints words iv child)) <;>
    simp [coverage_childCount]

private theorem group_streamRows (pushes : List (String × Entry)) (rows : List Entry) :
    ("stream", rows) ∈ group pushes ↔ streamRows pushes ≠ [] ∧ rows = streamRows pushes := by
  have names (seen : List String) : "stream" ∈
      pushes.foldl (fun ns p => if ns.contains p.1 then ns else ns ++ [p.1]) seen ↔
      "stream" ∈ seen ∨ ∃ e ∈ pushes, e.1 = "stream" := by
    induction pushes generalizing seen with
    | nil => simp
    | cons entry rest ih =>
      rw [List.foldl_cons, ih]
      by_cases h : entry.1 ∈ seen
      · simp only [List.contains_iff_mem.mpr h, ↓reduceIte]
        grind
      · have hb : seen.contains entry.1 = false := by simpa using h
        simp only [hb, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_singleton]
        grind
  unfold group
  rw [List.mem_map]
  have present : (∃ e ∈ pushes, e.1 = "stream") ↔ streamRows pushes ≠ [] := by
    simp [streamRows, List.filter_eq_nil_iff]
  constructor
  · rintro ⟨name, hn, h⟩
    obtain ⟨rfl, hr⟩ := Prod.mk.inj h
    exact ⟨present.mp (((names []).mp hn).resolve_left List.not_mem_nil), hr.symm⟩
  · rintro ⟨hn, rfl⟩
    exact ⟨"stream", (names []).mpr (.inr (present.mpr hn)), rfl⟩

private theorem announcement_of_childAccept {words : List K} {iv : Digest256} {child : Child}
    (h : verifyDeferred words iv (statementDigest iv child.statement) child.freshClaim
      child.proof = true) :
    ∃ (layout : Layout) (rate : Nat), announcedLayoutAndRate words child.proof =
      some (layout, rate) := by
  obtain ⟨s, -, hRun, -, hRead, -⟩ := child_accepts h
  rw [deferred_pre] at hRun
  unfold flatPre at hRun
  rw [VerifierProgram.bind_assoc, Compile.runWithHash_bind] at hRun
  obtain ⟨⟨⟨layout, rate⟩, s₁⟩, hSizes, hRest⟩ := Option.bind_eq_some_iff.mp hRun
  obtain ⟨xs₁, os₁, h₁₁, h₁₂, hTyped⟩ := runTyped_of_run keccak256 keccakF1600 _ _ _ hSizes
  obtain ⟨xs₂, os₂, h₂₁, h₂₂, -⟩ := runTyped_of_run keccak256 keccakF1600 _ _ _ hRest
  have hScalars : s.read.scalars = xs₁ ++ xs₂ := h₂₁.trans (congrArg (· ++ xs₂) h₁₁)
  have hOpenings : s.read.openings = os₁ ++ os₂ := h₂₂.trans (congrArg (· ++ os₂) h₁₂)
  refine ⟨layout, rate, child_announced h (st1 := ⟨s₁.sponge, xs₂, os₂, s₁.roots⟩) ?_⟩
  rw [Coverage.childVerifierStart_of_read hRead, hScalars, hOpenings]
  exact hTyped xs₂ os₂

/-- The node's `stream` advice is exactly one padded scalar row per accepted child, in witness
order. The entry is present precisely when the node has children. -/
theorem nodeGuest_stream_rows_exact {words : List K} {iv : Digest256}
    {statement : NodeStatement} {witness : NodeWitness}
    (hNode : NodeRelation words iv statement witness) :
    ∃ (reads : List Read),
      reads.length = witness.children.length ∧
      List.Forall₂ (fun child read => childRead words iv child = some read) witness.children reads ∧
      ∀ rows, ("stream", rows) ∈ LeanVM.Guest.guestStreams words iv statement witness ↔
        witness.children ≠ [] ∧ rows = reads.map (fun read =>
          read.scalars ++ List.replicate (streamCap - read.scalars.length) 0) := by
  have read_all (children : List Child)
      (hAccept : ∀ child ∈ children, verifyDeferred words iv
        (statementDigest iv child.statement) child.freshClaim child.proof = true)
      (hLayout : ∀ child ∈ children, ∃ (layout : Layout) (rate : Nat),
        announcedLayoutAndRate words child.proof = some (layout, rate)) :
      ∃ reads : List Read, reads.length = children.length ∧
        List.Forall₂ (fun child read => childRead words iv child = some read) children reads ∧
        children.flatMap (fun child => streamRows (childHints words iv child)) =
          reads.map (fun read => read.scalars ++
            List.replicate (streamCap - read.scalars.length) 0) := by
    induction children with
    | nil => exact ⟨[], rfl, .nil, rfl⟩
    | cons child rest ih =>
      obtain ⟨layout, rate, hLay⟩ := hLayout child (by simp)
      obtain ⟨read, hr, hRow⟩ := acceptedChildHint_stream_exact hLay (hAccept child (by simp))
      change streamRows (childHints words iv child) = _ at hRow
      obtain ⟨reads, hlen, hRead, hRows⟩ := ih
        (fun c hc => hAccept c (List.mem_cons_of_mem _ hc))
        (fun c hc => hLayout c (List.mem_cons_of_mem _ hc))
      exact ⟨read :: reads, by simp [hlen], .cons hr hRead,
        by simp only [List.flatMap_cons, hRow, hRows, List.singleton_append, List.map_cons]⟩
  have hAnnounced child (hChild : child ∈ witness.children) :
      ∃ layout rate, announcedLayoutAndRate words child.proof = some (layout, rate) := by
    exact announcement_of_childAccept (hNode.2.2.1 child hChild)
  obtain ⟨reads, hLen, hRead, hRows⟩ := read_all witness.children hNode.2.2.1 hAnnounced
  refine ⟨reads, hLen, hRead, ?_⟩
  intro rows
  rw [LeanVM.Guest.guestStreams, group_streamRows, honestPushes_streamRows, hRows]
  simp [← List.length_eq_zero_iff, hLen]


end
end LeanVM.Guest.ProverGuest
