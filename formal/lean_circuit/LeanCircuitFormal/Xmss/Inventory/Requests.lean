module

public import LeanCircuitFormal.Xmss.Vocab
public import LeanCircuitFormal.Bus

/-!
# The leaf circuit's channels and Keccak requests

Fresh channel `n` is `g^(2^40 + n)`, so small channels are distinct. The tables' pulls on the
first Keccak input channel carry the requests `g^e` of disjoint exponent blocks, so they are
distinct.
-/

@[expose] public section

namespace LeanCircuitFormal.Xmss

open LeanCircuit LeanCircuit.Ir LeanCircuit.Compile LeanCircuit.Circuits.Common
open LeanCircuit.Circuits.Xmss
open scoped List

/-! ### Channel words -/

theorem word_chanId {n : UInt64} (hn : n.toNat < 2 ^ 40) :
    word (chanId n) = gp (2 ^ 40 + n.toNat) := by
  have h := Nat.two_pow_add_eq_or_of_lt hn 1
  rw [Nat.mul_one] at h
  rw [chanId, word_gpowWord, UInt64.toNat_or, show ((1 : UInt64) <<< 40).toNat = 2 ^ 40 from rfl,
    ← h, Nat.mod_eq_of_lt (by omega)]

theorem word_chanId_inj {a b : UInt64} (ha : a.toNat < 2 ^ 40) (hb : b.toNat < 2 ^ 40) :
    word (chanId a) = word (chanId b) ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  rw [word_chanId ha, word_chanId hb] at h
  have := gpow_inj (by omega) (by omega) h
  exact UInt64.toNat_inj.1 (by omega)

/-- Fresh channels `0, 1` and `7, 8, ...` are not the Keccak component's. -/
theorem chanId_not_mem_kch {n : UInt64} (hn : n.toNat < 2 ^ 40) (h : n.toNat < 2 ∨ 6 < n.toNat) :
    word (chanId n) ∉ keccakChannelWords kch := by
  intro hm
  simp only [keccakChannelWords, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with hm | hm | hm | hm | hm <;>
    have := congrArg UInt64.toNat ((word_chanId_inj hn (by decide)).1 hm) <;>
    simp only [UInt64.reduceToNat] at this <;> omega

theorem kch_nodup : (keccakChannelWords kch).Nodup := by
  simp (disch := decide) only [keccakChannelWords, kch, word_chanId_inj, List.nodup_cons,
    List.mem_cons, List.not_mem_nil, List.nodup_nil]
  decide

/-! ### The tables' pushes avoid the Keccak channels -/

theorem chainsPushes_chan {z : Nat} {r : Row} {u : Tuple} (hu : u ∈ chainsPushes z r) :
    u 0 ∉ keccakChannelWords kch := by
  simp only [chainsPushes, gated, List.mem_append, List.mem_singleton] at hu
  rcases hu with rfl | hu
  · exact chanId_not_mem_kch (n := 10) (by decide) (by decide)
  · split at hu
    · rw [List.mem_singleton.1 hu]
      exact chanId_not_mem_kch (n := 11) (by decide) (by decide)
    · exact absurd hu List.not_mem_nil

theorem sigPushes_chan {z : Nat} {r : Row} {u : Tuple} (hu : u ∈ sigPushes z r) :
    u 0 ∉ keccakChannelWords kch := by
  simp only [sigPushes, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hu
  obtain ⟨θ, -, rfl | rfl | rfl⟩ := hu
  · exact chanId_not_mem_kch (n := 10) (by decide) (by decide)
  · exact chanId_not_mem_kch (n := 12) (by decide) (by decide)
  · exact chanId_not_mem_kch (n := 8) (by decide) (by decide)

theorem pathPushes_chan {z : Nat} {r : Row} {u : Tuple} (hu : u ∈ pathPushes z r) :
    u 0 ∉ keccakChannelWords kch := by
  rw [List.mem_singleton.1 hu]
  exact chanId_not_mem_kch (n := 9) (by decide) (by decide)

theorem claimsPushes_chan {z : Nat} {r : Row} {u : Tuple} (hu : u ∈ claimsPushes z r) :
    u 0 ∉ keccakChannelWords kch := by
  simp only [claimsPushes, gated, List.mem_append, List.mem_map] at hu
  rcases hu with hu | ⟨w, -, rfl⟩
  · split at hu
    · rw [List.mem_singleton.1 hu]
      exact chanId_not_mem_kch (n := 13) (by decide) (by decide)
    · exact absurd hu List.not_mem_nil
  · exact chanId_not_mem_kch (n := 7) (by decide) (by decide)

/-! ### Six tables -/

theorem rowOk_of_getElem? {c : Circuit} {pi : LeanVM.Protocol.Digest256} {w : Witness}
    (hs : Satisfied c pi w) {t : Nat} {tbl : Table} (ht : c.tables[t]? = some tbl) {z : Nat}
    (hz : z < 2 ^ tbl.logHeight) : RowOk tbl z (w.cell t z) := by
  obtain ⟨ht', rfl⟩ := Array.getElem?_eq_some_iff.1 ht
  exact ⟨hs.structureCols t ht' z hz, hs.constraints t ht' z hz⟩

theorem tableFlushes_six {c : Circuit} {w : Witness} {t0 t1 t2 t3 t4 t5 : Table}
    (hT : c.tables = #[t0, t1, t2, t3, t4, t5]) (dir : Direction) :
    tableFlushes dir c w =
      (List.range t0.rows.toNat).flatMap (fun z ↦ rowFlushes dir t0 (w.cell 0 z)) ++
      ((List.range t1.rows.toNat).flatMap (fun z ↦ rowFlushes dir t1 (w.cell 1 z)) ++
      ((List.range t2.rows.toNat).flatMap (fun z ↦ rowFlushes dir t2 (w.cell 2 z)) ++
      ((List.range t3.rows.toNat).flatMap (fun z ↦ rowFlushes dir t3 (w.cell 3 z)) ++
      ((List.range t4.rows.toNat).flatMap (fun z ↦ rowFlushes dir t4 (w.cell 4 z)) ++
      (List.range t5.rows.toNat).flatMap (fun z ↦ rowFlushes dir t5 (w.cell 5 z)))))) := by
  simp [tableFlushes, hT, List.range_succ]

theorem flatMap_rows {dir : Direction} {tbl : Table} {n : Nat} (hn : tbl.rows.toNat = n)
    {cell : Nat → Row} {f : Nat → List Tuple} (h : ∀ z < n, rowFlushes dir tbl (cell z) = f z) :
    (List.range tbl.rows.toNat).flatMap (fun z ↦ rowFlushes dir tbl (cell z)) =
      (List.range n).flatMap f := by
  subst hn
  exact List.flatMap_congr fun z hz ↦ h z (List.mem_range.1 hz)

/-! ### Requests on the first input channel -/

/-- The requests of a list's tuples on the first Keccak input channel. -/
def reqs (l : List Tuple) : List K := (l.filter fun u ↦ u 0 = word kch.in0).map fun u ↦ u 1

@[simp] theorem reqs_nil : reqs [] = [] := rfl

theorem reqs_cons (u : Tuple) (l : List Tuple) :
    reqs (u :: l) = if u 0 = word kch.in0 then u 1 :: reqs l else reqs l := by
  unfold reqs
  by_cases h : u 0 = word kch.in0 <;> simp [h]

theorem reqs_append (l l' : List Tuple) : reqs (l ++ l') = reqs l ++ reqs l' := by
  simp [reqs, List.filter_append]

theorem reqs_flatMap {α : Type} (l : List α) (f : α → List Tuple) :
    reqs (l.flatMap f) = l.flatMap fun a ↦ reqs (f a) := by
  simp [reqs, List.filter_flatMap, List.map_flatMap]

theorem reqs_eq_nil {l : List Tuple} (h : ∀ u ∈ l, u 0 ≠ word kch.in0) : reqs l = [] := by
  simpa [reqs, List.filter_eq_nil_iff] using h

theorem reqs_gated (g : K) (l : List Tuple) : reqs (gated g l) <+ reqs l := by
  unfold gated
  split <;> simp

theorem chanId_ne_in0 {n : UInt64} (hn : n.toNat < 2 ^ 40) (h2 : n ≠ 2) :
    word (chanId n) ≠ word kch.in0 := by
  rw [show kch.in0 = chanId 2 from rfl, Ne, word_chanId_inj hn (by decide)]
  exact h2

theorem reqs_chan {n : UInt64} (hn : n.toNat < 2 ^ 40) (h2 : n ≠ 2) (l : List K)
    (rest : List Tuple) : reqs (tupleOf (word (chanId n) :: l) :: rest) = reqs rest := by
  simp only [reqs_cons, tupleOf_cons_zero, chanId_ne_in0 hn h2, ↓reduceIte]

theorem reqs_kin (req : K) (I : Nat → K) : reqs (kin req I) = [req] := by
  have h3 : word kch.in1 ≠ word kch.in0 := chanId_ne_in0 (n := 3) (by decide) (by decide)
  simp only [kin, reqs_cons, tupleOf_cons_zero, tupleOf_cons_one, h3, ↓reduceIte, reqs_nil]

theorem reqs_kout0 (req : K) (O : Nat → K) (rest : List Tuple) :
    reqs (kout0 req O :: rest) = reqs rest := reqs_chan (n := 4) (by decide) (by decide) _ _

theorem reqs_kout1 (req : K) (O : Nat → K) (rest : List Tuple) :
    reqs (kout1 req O :: rest) = reqs rest := reqs_chan (n := 5) (by decide) (by decide) _ _

theorem reqs_kout2 (req : K) (O : Nat → K) (rest : List Tuple) :
    reqs (kout2 req O :: rest) = reqs rest := reqs_chan (n := 6) (by decide) (by decide) _ _

/-! ### Exponent blocks -/

theorem flatMap_sublist_flatMap {α β : Type} {l : List α} {f g : α → List β}
    (h : ∀ a ∈ l, f a <+ g a) : l.flatMap f <+ l.flatMap g := by
  induction l with
  | nil => exact List.Sublist.refl _
  | cons a l ih =>
    simp only [List.flatMap_cons]
    exact (h a List.mem_cons_self).append (ih fun b hb ↦ h b (List.mem_cons_of_mem a hb))

theorem flatMap_range_block (a k n : Nat) :
    (List.range n).flatMap (fun z ↦ (List.range k).map fun s ↦ a + k * z + s) =
      List.range' a (n * k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, ← List.range'_eq_map_range, Nat.mul_comm k n, List.range'_append_1,
      Nat.succ_mul]

/-- Row `z`'s requests among `g^(a + k z + s)`, `s < k`: the rows' requests are among
`g^e`, `a ≤ e < a + n k`. -/
theorem block_sublist (a k n : Nat) (f : Nat → List K)
    (hf : ∀ z < n, f z <+ (List.range k).map fun s ↦ gp (a + k * z + s)) :
    (List.range n).flatMap f <+ (List.range' a (n * k)).map gp := by
  rw [← flatMap_range_block, List.map_flatMap]
  refine flatMap_sublist_flatMap fun z hz ↦ ?_
  rw [List.map_map]
  exact hf z (List.mem_range.1 hz)

/-! ### Each table's requests -/

theorem reqs_chainsPulls (z : Nat) (r : Row) :
    reqs (chainsPulls z r) <+ (List.range 3).map fun s ↦ gp (545 + 3 * z + s) := by
  rw [chainsPulls, List.singleton_append, reqs_chan (n := 10) (by decide) (by decide), reqs_flatMap,
    List.map_eq_flatMap]
  refine flatMap_sublist_flatMap fun s _ ↦ (reqs_gated _ _).trans ?_
  rw [reqs_append, reqs_kin, reqs_kout0, reqs_nil, List.append_nil, Nat.add_right_comm]

theorem reqs_leafPulls (z : Nat) (r : Row) :
    reqs (leafPulls z r) = (List.range 2).map fun s ↦ gp (6689 + 2 * z + s) := by
  have hg : ∀ g l, reqs l = [] → reqs (gated g l) = [] := fun g l h ↦
    List.eq_nil_of_sublist_nil (h ▸ reqs_gated g l)
  rw [leafPulls, reqs_append, reqs_append, reqs_append, reqs_append, reqs_append,
    hg _ _ (reqs_chan (n := 12) (by decide) (by decide) _ _),
    reqs_eq_nil (l := List.flatMap _ (List.range 17)), reqs_kin, reqs_kin,
    reqs_kout0, reqs_kout1, reqs_kout2, reqs_nil,
    hg _ _ (by rw [reqs_kout0, reqs_kout1, reqs_kout2, reqs_nil])]
  · simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
      List.append_nil, List.cons_append, Nat.add_zero]
    rw [show 6690 + 2 * z = 6689 + 2 * z + 1 by omega]
  · intro u hu
    obtain ⟨k, -, hk⟩ := List.mem_flatMap.1 hu
    split at hk
    · rw [List.mem_singleton.1 hk]
      exact chanId_ne_in0 (n := 11) (by decide) (by decide)
    · exact absurd hk List.not_mem_nil

theorem reqs_sigPulls (z : Nat) (r : Row) :
    reqs (sigPulls z r) = (List.range 2).map fun s ↦ gp (1 + 2 * z + s) := by
  rw [sigPulls, List.singleton_append, reqs_chan (n := 7) (by decide) (by decide), reqs_flatMap,
    List.map_eq_flatMap]
  refine List.flatMap_congr fun θ _ ↦ ?_
  rw [reqs_append, reqs_kin, reqs_kout0, reqs_chan (n := 10) (by decide) (by decide),
    reqs_chan (n := 9) (by decide) (by decide), reqs_nil, List.append_nil, Nat.add_right_comm]

theorem reqs_pathPulls (z : Nat) (r : Row) :
    reqs (pathPulls z r) = (List.range 1).map fun s ↦ gp (33 + 1 * z + s) := by
  have hg : ∀ g l, reqs l = [] → reqs (gated g l) = [] := fun g l h ↦
    List.eq_nil_of_sublist_nil (h ▸ reqs_gated g l)
  rw [pathPulls, reqs_append, reqs_append, reqs_append, reqs_append, reqs_kin, reqs_kout0, reqs_nil,
    hg _ _ (reqs_chan (n := 8) (by decide) (by decide) _ _), hg _ _ (reqs_kout0 _ _ _),
    hg _ _ (reqs_chan (n := 9) (by decide) (by decide) _ _)]
  simp

theorem reqs_claimsPulls (z : Nat) (r : Row) :
    reqs (claimsPulls z r) = (List.range 1).map fun s ↦ gp (6945 + 1 * z + s) := by
  have hg : ∀ g l, reqs l = [] → reqs (gated g l) = [] := fun g l h ↦
    List.eq_nil_of_sublist_nil (h ▸ reqs_gated g l)
  rw [claimsPulls, reqs_append, reqs_append, hg _ _ (reqs_chan (n := 13) (by decide) (by decide) _ _),
    reqs_kin, hg _ _ (by rw [reqs_kout0, reqs_kout1, reqs_kout2, reqs_nil])]
  simp

theorem reqs_stmtPulls (r : Row) :
    reqs (stmtPulls r) = (List.range 1).map fun s ↦ gp (6953 + 1 * 0 + s) := by
  rw [stmtPulls, reqs_append, reqs_append, reqs_chan (n := 1) (by decide) (by decide), reqs_kout0,
    reqs_kout1, reqs_kin, reqs_kout0, reqs_kout1]
  simp

/-- **The tables' requests are distinct.** -/
theorem reqs_nodup (cell : Nat → Nat → Row) :
    (reqs ((List.range 2048).flatMap (fun z ↦ chainsPulls z (cell 0 z)) ++
      ((List.range 128).flatMap (fun z ↦ leafPulls z (cell 1 z)) ++
      ((List.range 16).flatMap (fun z ↦ sigPulls z (cell 2 z)) ++
      ((List.range 512).flatMap (fun z ↦ pathPulls z (cell 3 z)) ++
      ((List.range 8).flatMap (fun z ↦ claimsPulls z (cell 4 z)) ++
      (List.range 1).flatMap (fun z ↦ stmtPulls (cell 5 z)))))))).Nodup := by
  simp only [reqs_append, reqs_flatMap]
  have hsub := (block_sublist 545 3 2048 _ fun z _ ↦ reqs_chainsPulls z (cell 0 z)).append <|
    (block_sublist 6689 2 128 (fun z ↦ reqs (leafPulls z (cell 1 z))) fun z _ ↦ by simp [reqs_leafPulls]).append <|
    (block_sublist 1 2 16 (fun z ↦ reqs (sigPulls z (cell 2 z))) fun z _ ↦ by simp [reqs_sigPulls]).append <|
    (block_sublist 33 1 512 (fun z ↦ reqs (pathPulls z (cell 3 z))) fun z _ ↦ by simp [reqs_pathPulls]).append <|
    (block_sublist 6945 1 8 (fun z ↦ reqs (claimsPulls z (cell 4 z))) fun z _ ↦ by simp [reqs_claimsPulls]).append <|
    block_sublist 6953 1 1 (fun z ↦ reqs (stmtPulls (cell 5 z))) fun z hz ↦ by
      obtain rfl : z = 0 := by omega
      simp [reqs_stmtPulls]
  refine List.Nodup.sublist hsub ?_
  simp only [← List.map_append]
  refine List.Nodup.map_on (fun x hx y hy hxy ↦ gpow_inj ?_ ?_ hxy) ?_
  · simp only [List.mem_append, List.mem_range'_1] at hx
    omega
  · simp only [List.mem_append, List.mem_range'_1] at hy
    omega
  · simp only [List.nodup_append, List.mem_append, List.mem_range'_1]
    split_ands <;> first | exact List.nodup_range' | (intro a ha b hb; omega)

end LeanCircuitFormal.Xmss

end
