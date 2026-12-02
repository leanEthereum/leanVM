module

public import LeanCircuitFormal.Spec.Circuit
public import LeanCircuitFormal.Field

/-!
# The bus as lookups

A balanced bus makes every pulled tuple a pushed one (`pull_mem_pushes`). On a channel whose
pushed tuples have distinct keys (the coordinate after the channel), a pull is the push with its
key (`pull_eq_push`): wires, functions and ledgers rest on this.

The Keccak component is a function channel (`keccak_out`): under its discipline (its channels
distinct, no table pushing on them, the input calls' requests distinct), a call's output tuple is
Keccak-f[1600] of the state its two input tuples carry, under the same request.
-/

@[expose] public section

namespace LeanCircuitFormal

open LeanCircuit LeanCircuit.Ir
open LeanVM.Semantics (KeccakState keccakF1600)

/-! ### Tuples and lanes -/

theorem tupleOf_apply (l : List K) (i : Fin busWidth) : tupleOf l i = l.getD i.val 0 := rfl

@[simp] theorem tupleOf_cons_zero (a : K) (l : List K) : tupleOf (a :: l) 0 = a := rfl

@[simp] theorem tupleOf_cons_one (a b : K) (l : List K) : tupleOf (a :: b :: l) 1 = b := rfl

/-- Lists of one length, at most `16`, are their tuples. -/
theorem tupleOf_inj {l l' : List K} (hlen : l.length = l'.length) (h16 : l.length ≤ busWidth) :
    tupleOf l = tupleOf l' ↔ l = l' := by
  refine ⟨fun h ↦ List.ext_getElem hlen fun i hi hi' ↦ ?_, fun h ↦ h ▸ rfl⟩
  have := congrFun h ⟨i, by omega⟩
  simpa [tupleOf, List.getD_eq_getElem?_getD, hi, hi'] using this

@[simp] theorem length_lanes (s : KeccakState) (lo hi : Nat) : (lanes s lo hi).length = hi - lo := by
  simp [lanes]

theorem getElem_lanes (s : KeccakState) (lo hi i : Nat) (h : i < (lanes s lo hi).length) :
    (lanes s lo hi)[i] = word (LeanVM.Semantics.Keccak.lane s (lo + i)) := by
  simp [lanes]

/-- Two states' lanes `lo` to `hi - 1` agree as elements of `K` exactly when they agree. -/
theorem lanes_inj {s s' : KeccakState} {lo hi : Nat} :
    lanes s lo hi = lanes s' lo hi ↔
      ∀ l, lo ≤ l → l < hi → LeanVM.Semantics.Keccak.lane s l = LeanVM.Semantics.Keccak.lane s' l := by
  constructor
  · intro h l hl hh
    have hlt : l - lo < (lanes s lo hi).length := by simp; omega
    have := List.getElem_of_eq h hlt
    rw [getElem_lanes, getElem_lanes, Nat.add_sub_cancel' hl] at this
    exact word_injective this
  · intro h
    refine List.map_congr_left fun l hl ↦ ?_
    rw [List.mem_range'_1] at hl
    rw [h l (by omega) (by omega)]

/-- A state is its lanes `0..14` and `14..25`. -/
theorem state_eq_of_lanes {s s' : KeccakState} (h0 : lanes s 0 14 = lanes s' 0 14)
    (h1 : lanes s 14 25 = lanes s' 14 25) : s = s' := by
  have h0 := lanes_inj.1 h0
  have h1 := lanes_inj.1 h1
  ext i hi
  have hl : ∀ t : KeccakState, LeanVM.Semantics.Keccak.lane t i = t[i] := fun t ↦ by
    simp [LeanVM.Semantics.Keccak.lane, Array.getD_eq_getD_getElem?, hi]
  rw [← hl, ← hl]
  by_cases h : i < 14
  · exact h0 i (by omega) h
  · exact h1 i (by omega) hi

/-! ### Flushes -/

theorem mem_rowFlushes {dir : Direction} {t : Table} {row : Row} {u : Tuple} :
    u ∈ rowFlushes dir t row ↔ ∃ f ∈ t.flushes, f.direction = dir ∧ (∀ g ∈ f.gate, row g = 1) ∧
      u = tupleOf (f.coords.toList.map fun e ↦ exprEval e row) := by
  simp only [rowFlushes, List.mem_filterMap, List.mem_filter, Array.mem_toList_iff,
    decide_eq_true_eq, Option.ite_none_right_eq_some, Option.some.injEq, Option.all_eq_true]
  constructor
  · rintro ⟨f, ⟨hf, hd⟩, hg, rfl⟩
    exact ⟨f, hf, hd, hg, rfl⟩
  · rintro ⟨f, hf, hd, hg, rfl⟩
    exact ⟨f, ⟨hf, hd⟩, hg, rfl⟩

theorem mem_tableFlushes {dir : Direction} {c : Circuit} {w : Witness} {u : Tuple} :
    u ∈ tableFlushes dir c w ↔ ∃ t < c.tables.size, ∃ z < (c.tables[t]!).rows.toNat,
      u ∈ rowFlushes dir c.tables[t]! (w.cell t z) := by
  simp only [tableFlushes, List.mem_flatMap, List.mem_range]

theorem mem_keccakRowFlushes {ch : KeccakChannels} {r : KeccakRow} {u : Tuple} :
    u ∈ keccakRowFlushes ch r ↔
      u = tupleOf (word ch.in0 :: r.req :: lanes r.input 0 14) ∨
      u = tupleOf (word ch.in1 :: r.req :: lanes r.input 14 25) ∨
      u = tupleOf (word ch.out0 :: r.req :: lanes (keccakF1600 r.input) 0 2) ∨
      (r.wide = 1 ∧ u = tupleOf (word ch.out1 :: r.req :: lanes (keccakF1600 r.input) 2 16)) ∨
      (r.full = 1 ∧ u = tupleOf (word ch.out2 :: r.req :: lanes (keccakF1600 r.input) 16 25)) := by
  unfold keccakRowFlushes
  split_ifs <;> simp [*]

theorem mem_keccakFlushes {c : Circuit} {w : Witness} {u : Tuple} :
    u ∈ keccakFlushes c w ↔ ∃ z < c.keccakRows.toNat, u ∈ keccakRowFlushes c.keccakChannels (w.keccak z) := by
  simp only [keccakFlushes, List.mem_flatMap, List.mem_range]

theorem mem_pushes {c : Circuit} {pi : LeanVM.Protocol.Digest256} {w : Witness} {u : Tuple} :
    u ∈ pushes c pi w ↔
      u = publicTuple c pi ∨ u ∈ tableFlushes .push c w ∨ u ∈ keccakFlushes c w := by
  simp only [pushes, Multiset.mem_coe, List.mem_append, List.mem_cons, or_assoc]

theorem mem_pulls {c : Circuit} {w : Witness} {u : Tuple} :
    u ∈ pulls c w ↔ u ∈ tableFlushes .pull c w :=
  Multiset.mem_coe

/-! ### Lookups -/

/-- A tuple is pulled as often as it is pushed. -/
theorem count_pulls {c : Circuit} {pi : LeanVM.Protocol.Digest256} {w : Witness}
    (h : Satisfied c pi w) (u : Tuple) : (pulls c w).count u = (pushes c pi w).count u := by
  rw [h.balanced]

theorem pull_mem_pushes {c : Circuit} {pi : LeanVM.Protocol.Digest256} {w : Witness}
    (h : Satisfied c pi w) {u : Tuple} (hu : u ∈ pulls c w) : u ∈ pushes c pi w := by
  rwa [h.balanced]

/-- **A lookup**: on a channel whose pushes have distinct keys, a pull is the push with its key. -/
theorem pull_eq_push {c : Circuit} {pi : LeanVM.Protocol.Digest256} {w : Witness}
    (h : Satisfied c pi w) {ch : K}
    (hkeys : ∀ p ∈ pushes c pi w, ∀ q ∈ pushes c pi w, p 0 = ch → q 0 = ch → p 1 = q 1 → p = q)
    {u p : Tuple} (hu : u ∈ pulls c w) (hp : p ∈ pushes c pi w) (hu0 : u 0 = ch) (hp0 : p 0 = ch)
    (h1 : u 1 = p 1) : u = p :=
  hkeys u (pull_mem_pushes h hu) p hp hu0 hp0 h1

/-! ### The Keccak component -/

/-- The output channel of output part `k` and its lanes. -/
def outPart (ch : KeccakChannels) : Fin 3 → UInt64 × Nat × Nat
  | 0 => (ch.out0, 0, 2)
  | 1 => (ch.out1, 2, 16)
  | 2 => (ch.out2, 16, 25)

/-- The channel words of the Keccak component. -/
def keccakChannelWords (ch : KeccakChannels) : List K :=
  [word ch.in0, word ch.in1, word ch.out0, word ch.out1, word ch.out2]

/-- **The Keccak component's discipline**: its five channels are distinct, the public channel and
every table push are on none of them, and no two pulls on its first input channel share a
request. -/
structure KeccakDiscipline (c : Circuit) (w : Witness) : Prop where
  channels : (keccakChannelWords c.keccakChannels).Nodup
  publicChannel : word c.publicChannel ∉ keccakChannelWords c.keccakChannels
  tablePushes : ∀ u ∈ tableFlushes .push c w, u 0 ∉ keccakChannelWords c.keccakChannels
  requests : (((tableFlushes .pull c w).filter fun u ↦ u 0 = word c.keccakChannels.in0).map
    fun u ↦ u 1).Nodup

theorem outPart_mem_keccakChannelWords (ch : KeccakChannels) (k : Fin 3) :
    word (outPart ch k).1 ∈ keccakChannelWords ch := by
  fin_cases k <;> simp [outPart, keccakChannelWords]

/-- The ten distinctions of five distinct channels. -/
theorem keccakChannels_ne {ch : KeccakChannels} (hn : (keccakChannelWords ch).Nodup) :
    word ch.in0 ≠ word ch.in1 ∧ word ch.in0 ≠ word ch.out0 ∧ word ch.in0 ≠ word ch.out1 ∧
      word ch.in0 ≠ word ch.out2 ∧ word ch.in1 ≠ word ch.out0 ∧ word ch.in1 ≠ word ch.out1 ∧
      word ch.in1 ≠ word ch.out2 ∧ word ch.out0 ≠ word ch.out1 ∧ word ch.out0 ≠ word ch.out2 ∧
      word ch.out1 ≠ word ch.out2 := by
  simp only [keccakChannelWords, List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or,
    List.nodup_nil] at hn
  tauto

/-- Every tuple a row of the Keccak component pushes carries its request. -/
theorem req_of_mem_keccakRowFlushes {ch : KeccakChannels} {r : KeccakRow} {v : Tuple}
    (hv : v ∈ keccakRowFlushes ch r) : v 1 = r.req := by
  rcases mem_keccakRowFlushes.1 hv with rfl | rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl

/-- A row's only tuple on the first input channel. -/
theorem eq_in0_of_mem_keccakRowFlushes {ch : KeccakChannels} (hn : (keccakChannelWords ch).Nodup)
    {r : KeccakRow} {v : Tuple} (hv : v ∈ keccakRowFlushes ch r) (h0 : v 0 = word ch.in0) :
    v = tupleOf (word ch.in0 :: r.req :: lanes r.input 0 14) := by
  have := keccakChannels_ne hn
  rcases mem_keccakRowFlushes.1 hv with rfl | rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    simp only [tupleOf_cons_zero] at h0 <;> first | rfl | exact absurd h0.symm (by tauto)

/-- A row's only tuple on the second input channel. -/
theorem eq_in1_of_mem_keccakRowFlushes {ch : KeccakChannels} (hn : (keccakChannelWords ch).Nodup)
    {r : KeccakRow} {v : Tuple} (hv : v ∈ keccakRowFlushes ch r) (h0 : v 0 = word ch.in1) :
    v = tupleOf (word ch.in1 :: r.req :: lanes r.input 14 25) := by
  have := keccakChannels_ne hn
  rcases mem_keccakRowFlushes.1 hv with rfl | rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    simp only [tupleOf_cons_zero] at h0 <;> first | rfl | exact absurd h0 (by tauto)

/-- A row's tuples on the first input channel: its request's. -/
theorem keccakRowFlushes_filter_in0 {ch : KeccakChannels} (hn : (keccakChannelWords ch).Nodup)
    (r : KeccakRow) :
    (keccakRowFlushes ch r).filter (fun u ↦ u 0 = word ch.in0) =
      [tupleOf (word ch.in0 :: r.req :: lanes r.input 0 14)] := by
  obtain ⟨h01, h02, h03, h04, -⟩ := keccakChannels_ne hn
  unfold keccakRowFlushes
  split_ifs <;> simp [h01.symm, h02.symm, h03.symm, h04.symm]

theorem keccakRow_mem_pushes {c : Circuit} {pi : LeanVM.Protocol.Digest256} {w : Witness} {z : Nat}
    (hz : z < c.keccakRows.toNat) {v : Tuple}
    (hv : v ∈ keccakRowFlushes c.keccakChannels (w.keccak z)) : v ∈ pushes c pi w :=
  mem_pushes.2 (Or.inr (Or.inr (mem_keccakFlushes.2 ⟨z, hz, hv⟩)))

/-- Every tuple an active row of the Keccak component pushes is pulled. -/
theorem keccakRow_mem_pulls {c : Circuit} {pi : LeanVM.Protocol.Digest256} {w : Witness}
    (h : Satisfied c pi w) {z : Nat} (hz : z < c.keccakRows.toNat) {v : Tuple}
    (hv : v ∈ keccakRowFlushes c.keccakChannels (w.keccak z)) : v ∈ pulls c w := by
  rw [← h.balanced]
  exact keccakRow_mem_pushes hz hv

/-- A push on a channel of the Keccak component is an active row's. -/
theorem keccakRow_of_mem_pushes {c : Circuit} {pi : LeanVM.Protocol.Digest256} {w : Witness}
    (hd : KeccakDiscipline c w) {u : Tuple} (hu : u ∈ pushes c pi w)
    (hch : u 0 ∈ keccakChannelWords c.keccakChannels) :
    ∃ z < c.keccakRows.toNat, u ∈ keccakRowFlushes c.keccakChannels (w.keccak z) := by
  rcases mem_pushes.1 hu with rfl | hu | hu
  · exact absurd hch hd.publicChannel
  · exact absurd hch (hd.tablePushes u hu)
  · exact mem_keccakFlushes.1 hu

/-- The active rows of the Keccak component have distinct requests: their first input tuples are
pushed once each and pulled with distinct requests. -/
theorem keccak_req_injective {c : Circuit} {pi : LeanVM.Protocol.Digest256} {w : Witness}
    (h : Satisfied c pi w) (hd : KeccakDiscipline c w) {z z' : Nat} (hz : z < c.keccakRows.toNat)
    (hz' : z' < c.keccakRows.toNat) (hreq : (w.keccak z).req = (w.keccak z').req) : z = z' := by
  have key : ((((publicTuple c pi :: tableFlushes .push c w) ++ keccakFlushes c w).filter
      fun u ↦ u 0 = word c.keccakChannels.in0).map fun u ↦ u 1) =
      (List.range c.keccakRows.toNat).map fun z ↦ (w.keccak z).req := by
    have hpub : publicTuple c pi 0 ≠ word c.keccakChannels.in0 := fun he ↦
      hd.publicChannel (by rw [show publicTuple c pi 0 = word c.publicChannel from rfl] at he
                           simp [keccakChannelWords, he])
    have htab : (tableFlushes .push c w).filter (fun u ↦ u 0 = word c.keccakChannels.in0) = [] :=
      List.filter_eq_nil_iff.2 fun u hu he ↦
        hd.tablePushes u hu (by simp only [decide_eq_true_eq] at he; simp [keccakChannelWords, he])
    rw [List.filter_append, List.filter_cons_of_neg (by simpa using hpub), htab, List.nil_append,
      keccakFlushes, List.filter_flatMap, List.map_flatMap]
    simp only [keccakRowFlushes_filter_in0 hd.channels, List.map_cons, List.map_nil,
      tupleOf_cons_one]
    exact List.map_eq_flatMap.symm
  have hperm := Multiset.coe_eq_coe.1 (by
    simpa only [pushes, pulls, Multiset.filter_coe, Multiset.map_coe] using
      congrArg (fun m ↦ (m.filter fun u ↦ u 0 = word c.keccakChannels.in0).map fun u ↦ u 1)
        h.balanced)
  have hnd := hperm.nodup_iff.2 hd.requests
  rw [key] at hnd
  exact (List.nodup_map_iff_inj_on List.nodup_range).1 hnd z (List.mem_range.2 hz) z'
    (List.mem_range.2 hz') hreq

/-- **The Keccak component is Keccak-f[1600]**: a pulled output tuple is the permutation of the
state the two input tuples of its request carry, which are pulled too. -/
theorem keccak_out {c : Circuit} {pi : LeanVM.Protocol.Digest256} {w : Witness}
    (h : Satisfied c pi w) (hd : KeccakDiscipline c w) {u : Tuple} (hu : u ∈ pulls c w) (k : Fin 3)
    (hk : u 0 = word (outPart c.keccakChannels k).1) :
    ∃ s : KeccakState,
      tupleOf (word c.keccakChannels.in0 :: u 1 :: lanes s 0 14) ∈ pulls c w ∧
      tupleOf (word c.keccakChannels.in1 :: u 1 :: lanes s 14 25) ∈ pulls c w ∧
      u = tupleOf (word (outPart c.keccakChannels k).1 :: u 1 ::
        lanes (keccakF1600 s) (outPart c.keccakChannels k).2.1 (outPart c.keccakChannels k).2.2) := by
  have hn := keccakChannels_ne hd.channels
  obtain ⟨z, hz, hrow⟩ := keccakRow_of_mem_pushes hd (pull_mem_pushes h hu)
    (by rw [hk]; exact outPart_mem_keccakChannelWords _ k)
  rw [req_of_mem_keccakRowFlushes hrow]
  refine ⟨(w.keccak z).input, keccakRow_mem_pulls h hz (mem_keccakRowFlushes.2 (Or.inl rfl)),
    keccakRow_mem_pulls h hz (mem_keccakRowFlushes.2 (Or.inr (Or.inl rfl))), ?_⟩
  rcases mem_keccakRowFlushes.1 hrow with rfl | rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    fin_cases k <;> simp only [outPart, tupleOf_cons_zero] at hk ⊢ <;>
    exact absurd hk (by tauto)

/-- Two pulls on the first input channel with one request are one tuple; likewise on the second. -/
theorem keccak_in_unique {c : Circuit} {pi : LeanVM.Protocol.Digest256} {w : Witness}
    (h : Satisfied c pi w) (hd : KeccakDiscipline c w) {u v : Tuple} (hu : u ∈ pulls c w)
    (hv : v ∈ pulls c w) (hch : u 0 = v 0)
    (hin : u 0 = word c.keccakChannels.in0 ∨ u 0 = word c.keccakChannels.in1) (h1 : u 1 = v 1) :
    u = v := by
  have hmem : u 0 ∈ keccakChannelWords c.keccakChannels := by
    rcases hin with he | he <;> simp [keccakChannelWords, he]
  obtain ⟨z, hz, hu'⟩ := keccakRow_of_mem_pushes hd (pull_mem_pushes h hu) hmem
  obtain ⟨z', hz', hv'⟩ := keccakRow_of_mem_pushes hd (pull_mem_pushes h hv) (hch ▸ hmem)
  obtain rfl : z = z' := keccak_req_injective h hd hz hz'
    (by rw [← req_of_mem_keccakRowFlushes hu', ← req_of_mem_keccakRowFlushes hv', h1])
  rcases hin with he | he
  · rw [eq_in0_of_mem_keccakRowFlushes hd.channels hu' he,
      eq_in0_of_mem_keccakRowFlushes hd.channels hv' (hch ▸ he)]
  · rw [eq_in1_of_mem_keccakRowFlushes hd.channels hu' he,
      eq_in1_of_mem_keccakRowFlushes hd.channels hv' (hch ▸ he)]

end LeanCircuitFormal

end
