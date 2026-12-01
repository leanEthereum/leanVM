module

public import X86Bridge.WitBatch
public import X86Bridge.BatchSumsLoop
public import LeanVM.FvEntry.Node

/-!
# The node's batching dimensions

`batch_dims`: `Wit.BatchDims` of the node's batching call (the claims and sums `run` builds, fresh then carried, child
by child) from pointwise facts: the table's size, the children's count, each point's length, each sums' length.
`childOf_facts`: the sums `childOf` returns have `block` entries and its carried point the table's variables.
`batch_dims_chs`: the same from the facts `shape_core` has, in `Wit.batch_shape`'s form.
-/

@[expose] public section

namespace X86Bridge.Pin

open X86 X86.Model LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.FvEntry LeanVM.Node
open X86.Pilot.NodeAggModel (Defer)
open X86Bridge.BatchAD (vE)
open X86Bridge.Wit (BatchDims TableDims)

theorem length_flatMap_const {α β : Type} (f : α → List β) (c : Nat) :
    ∀ (l : List α), (∀ a ∈ l, (f a).length = c) → (l.flatMap f).length = c * l.length
  | [], _ => by simp
  | a :: l, h => by
    rw [List.flatMap_cons, List.length_append, h a (by simp),
      length_flatMap_const f c l fun b hb => h b (by simp [hb]), List.length_cons]
    ring

theorem mem_zip_idx {α β : Type} {l1 : List α} {l2 : List β} {p : α × β} (h : p ∈ l1.zip l2) :
    ∃ k, ∃ (h1 : k < l1.length) (h2 : k < l2.length), p = (l1[k], l2[k]) := by
  obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.mp h
  simp only [List.length_zip] at hk
  refine ⟨k, by omega, by omega, ?_⟩
  rw [← e, List.getElem_zip]

/-- **`BatchDims` of the node's batching call**, from pointwise facts about the children. -/
theorem batch_dims {table : Array K} {n : Nat} {fresh carried : List Defer} {fsums csums : List (List V)}
    (hT : table.size = 2 ^ Nat.log2 table.size) (hlo : 17 ≤ Nat.log2 table.size) (hhi : Nat.log2 table.size ≤ 40)
    (hn0 : 0 < n) (hn : n ≤ 16)
    (hfl : fresh.length = n) (hcl : carried.length = n) (hfsl : fsums.length = n) (hcsl : csums.length = n)
    (hfp : ∀ k < n, (fresh.getD k ([], 0)).1.length = Nat.log2 table.size)
    (hcp : ∀ k < n, (carried.getD k ([], 0)).1.length = Nat.log2 table.size)
    (hfs : ∀ k < n, (fsums.getD k []).length = 1024) (hcs : ∀ k < n, (csums.getD k []).length = 1024) :
    BatchDims table ((fresh.zip carried).flatMap fun (f, c) => [f, c])
      ((fsums.zip csums).flatMap fun (f, c) => f ++ c) := by
  have hcl2 : ((fresh.zip carried).flatMap fun (f, c) => [f, c]).length = 2 * n := by
    rw [length_flatMap_const _ 2 _ fun _ _ => rfl, List.length_zip, hfl, hcl, Nat.min_self]
  refine ⟨hT, hlo, hhi, by omega, by omega, fun d hd => ?_, ?_⟩
  · obtain ⟨p, hp, hdp⟩ := List.mem_flatMap.mp hd
    obtain ⟨k, h1, h2, rfl⟩ := mem_zip_idx hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hdp
    rcases hdp with rfl | rfl
    · have := hfp k (by omega)
      rwa [List.getD_eq_getElem _ _ h1] at this
    · have := hcp k (by omega)
      rwa [List.getD_eq_getElem _ _ h2] at this
  · rw [hcl2, length_flatMap_const _ 2048 _ fun p hp => ?_, List.length_zip, hfsl, hcsl, Nat.min_self]
    · ring
    · obtain ⟨k, h1, h2, rfl⟩ := mem_zip_idx hp
      have a := hfs k (by omega)
      have b := hcs k (by omega)
      rw [List.getD_eq_getElem _ _ h1] at a
      rw [List.getD_eq_getElem _ _ h2] at b
      simp only [List.length_append, a, b]

/-- A list's length from its `vE` image. -/
theorem len_of_map {l : List V} {a : Array E} (h : l.map vE = a.toList) : l.length = a.size := by
  rw [← List.length_map (f := vE), h, Array.length_toList]

/-- **What `childOf` returns**: sums of `block` entries, a carried point of the table's variables. -/
theorem childOf_facts {bytecode : List K} {table : Array K} {seed : Digest}
    {ch : AggregateClaims × AggregateProof} {x : Child × Array E × Array E}
    (h : childOf bytecode table seed ch = .ok x) (hb : LeanVM.FvEntry.Batch.block ≤ table.size) :
    x.2.1.size = LeanVM.FvEntry.Batch.block ∧ x.2.2.size = LeanVM.FvEntry.Batch.block ∧
      x.1.statement.deferredClaim.bytecodePoint.length = Nat.log2 table.size := by
  obtain ⟨cl, pf⟩ := ch
  unfold childOf at h
  by_cases h1 : pf.bytecodePoint.length = Nat.log2 table.size
  · simp only [h1] at h
    generalize Replay.replayUnchecked _ _ _ _ = r at h
    cases r with
    | error e => simp at h
    | ok sm =>
      by_cases h2 : fitsGuestCaps bytecode pf.proof = true
      · simp [h2] at h
        rw [← h]
        exact ⟨BatchSums.bytecodeSums_size _ _ hb, BatchSums.bytecodeSums_size _ _ hb, h1⟩
      · simp only [h2] at h
        cases h
  · simp only [h1] at h
    cases h

/-- **`BatchDims` of the node's batching call** from the children `childOf` accepted (`chs`), the model's fresh and
carried claims and sums read as theirs. -/
theorem batch_dims_chs {table : Array K} {seed : Digest} {chs : List (Child × Array E × Array E)}
    {fresh carried : List Defer} {fsums csums : List (List V)} (hD : TableDims table)
    (hne : chs ≠ []) (h16 : chs.length ≤ 16)
    (hco : ∀ k (hk : k < chs.length), ∃ a, childOf table.toList table seed a = .ok chs[k])
    (hfl : fresh.length = chs.length) (hcl : carried.length = chs.length)
    (hfsl : fsums.length = chs.length) (hcsl : csums.length = chs.length)
    (hfw : ∀ k (hk : k < chs.length), ∃ l : List V, l.map vE = chs[k].1.freshClaim.bytecodePoint ∧
      l.length = Nat.log2 table.size)
    (hf : ∀ k (hk : k < chs.length), (fresh.getD k ([], 0)).1.map vE = chs[k].1.freshClaim.bytecodePoint)
    (hc : ∀ k (hk : k < chs.length), (carried.getD k ([], 0)).1.map vE =
      chs[k].1.statement.deferredClaim.bytecodePoint)
    (hfs : ∀ k (hk : k < chs.length), (fsums.getD k []).map vE = chs[k].2.1.toList)
    (hcs : ∀ k (hk : k < chs.length), (csums.getD k []).map vE = chs[k].2.2.toList) :
    BatchDims table ((fresh.zip carried).flatMap fun (f, c) => [f, c])
      ((fsums.zip csums).flatMap fun (f, c) => f ++ c) := by
  obtain ⟨hT, hlo, hhi⟩ := hD
  have hb : LeanVM.FvEntry.Batch.block ≤ table.size := by
    have : 2 ^ 10 ≤ 2 ^ Nat.log2 table.size := Nat.pow_le_pow_right (by decide) (by omega)
    show 2 ^ 10 ≤ table.size
    omega
  have hx : ∀ k (hk : k < chs.length), chs[k].2.1.size = 1024 ∧ chs[k].2.2.size = 1024 ∧
      chs[k].1.statement.deferredClaim.bytecodePoint.length = Nat.log2 table.size := fun k hk => by
    obtain ⟨a, ha⟩ := hco k hk
    exact childOf_facts ha hb
  have hn0 : 0 < chs.length := List.length_pos_iff.mpr hne
  refine batch_dims hT hlo hhi hn0 h16 hfl hcl hfsl hcsl (fun k hk => ?_) (fun k hk => ?_) (fun k hk => ?_)
    (fun k hk => ?_)
  · obtain ⟨l, hl1, hl2⟩ := hfw k hk
    rw [← List.length_map (f := vE), hf k hk, ← hl1, List.length_map, hl2]
  · rw [← List.length_map (f := vE), hc k hk, (hx k hk).2.2]
  · rw [len_of_map (hfs k hk), (hx k hk).1]
  · rw [len_of_map (hcs k hk), (hx k hk).2.1]

end X86Bridge.Pin

end
