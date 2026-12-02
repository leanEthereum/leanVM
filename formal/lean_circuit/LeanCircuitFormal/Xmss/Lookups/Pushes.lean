module

public import LeanCircuitFormal.Xmss.Lookups.Basic

/-!
# The pushes on each table channel, and their distinct keys

Every push on one of the channels `7..13` is a table row's; on each, the pushes' keys (their
coordinate after the channel) are distinct (`Keys`), so a pull is the push with its key.
-/

@[expose] public section

namespace LeanCircuitFormal.Xmss

open LeanCircuit LeanCircuit.Ir LeanCircuit.Compile LeanCircuit.Circuits.Common
open LeanCircuit.Circuits.Xmss

variable {c : Circuit} {pi : LeanVM.Protocol.Digest256} {w : Witness}

/-! ### The tables' pushes -/

theorem mem_chainsPushes {z : Nat} {r : Row} {u : Tuple} : u ∈ chainsPushes z r ↔
    u = tupleOf [word (chanId 10), gp (z + z / 64 + 1), r 14 * gDigitK (r 3) (r 4) (r 5),
      accLowK z r, accHighK z r, r 0, r 1, r 2] ∨
    (chainActive z ∧ u = tupleOf [word (chanId 11), gp z, r 12, r 13]) := by
  simp only [chainsPushes, List.mem_append, List.mem_singleton, mem_gated, ind_eq_one]

theorem mem_sigPushes {z : Nat} {r : Row} {u : Tuple} : u ∈ sigPushes z r ↔ ∃ θ < 2,
    u = tupleOf [word (chanId 10), gp (65 * θ + 130 * z), 1, 0, 0, r 2, r 3, sigChainKey θ r] ∨
    u = tupleOf [word (chanId 12), gp (θ + 2 * z), r 2, r 3,
      r (8 + θ) + word (address TWEAK_LEAF 0 (layerHi θ) 0)] ∨
    u = tupleOf [word (chanId 8), gp (θ + 2 * z), r (8 + θ), r 2, r 3] := by
  simp only [sigPushes, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]

theorem mem_pathPushes {z : Nat} {r : Row} {u : Tuple} : u ∈ pathPushes z r ↔
    u = tupleOf [word (chanId 9), gp (z + 1), r 1, r 6, r 7, r 8, r 9] := by
  simp only [pathPushes, List.mem_singleton]

theorem mem_claimsOfRow {z v : Nat} :
    v ∈ claimsOfRow z ↔ v < 16 ∧ 17 * z ≤ 8 * v ∧ 8 * v ≤ 17 * z + 16 := by
  simp only [claimsOfRow, List.mem_filter, List.mem_range, decide_eq_true_eq]

theorem mem_claimsPushes {z : Nat} {r : Row} {u : Tuple} : u ∈ claimsPushes z r ↔
    (z < 7 ∧ u = tupleOf (word (chanId 13) :: gp (z + 1) :: (List.range 7).map fun i ↦ r (17 + i))) ∨
    ∃ v ∈ claimsOfRow z,
      u = tupleOf (word (chanId 7) :: gp v :: (List.range 8).map fun i ↦ r (8 * v - 17 * z + i)) := by
  simp only [claimsPushes, List.mem_append, List.mem_singleton, mem_gated, ind_eq_one, List.mem_map]
  simp only [eq_comm]

/-! ### Channels of the pushes -/

theorem BusFacts.keccak_chan (h : BusFacts c pi w) {u : Tuple} (hu : u ∈ keccakFlushes c w) :
    ∃ m : UInt64, 2 ≤ m.toNat ∧ m.toNat ≤ 6 ∧ u 0 = word (chanId m) := by
  obtain ⟨z, -, hz⟩ := mem_keccakFlushes.1 hu
  rw [h.keccakChannels] at hz
  rcases mem_keccakRowFlushes.1 hz with rfl | rfl | rfl | ⟨-, rfl⟩ | ⟨-, rfl⟩
  exacts [⟨2, by decide, by decide, rfl⟩, ⟨3, by decide, by decide, rfl⟩,
    ⟨4, by decide, by decide, rfl⟩, ⟨5, by decide, by decide, rfl⟩, ⟨6, by decide, by decide, rfl⟩]

/-- A push on a table channel is a table row's. -/
theorem BusFacts.push_table (h : BusFacts c pi w) {u : Tuple} (hu : u ∈ pushes c pi w) {n : UInt64}
    (h0 : u 0 = word (chanId n)) (h7 : 7 ≤ n.toNat) (h16 : n.toNat < 16) :
    (∃ z < 2048, u ∈ chainsPushes z (w.cell 0 z)) ∨ (∃ z < 16, u ∈ sigPushes z (w.cell 2 z)) ∨
      (∃ z < 512, u ∈ pathPushes z (w.cell 3 z)) ∨ (∃ z < 8, u ∈ claimsPushes z (w.cell 4 z)) := by
  rcases h.mem_pushes.1 hu with rfl | hu | hu | hu | hu | hu
  · refine absurd h0 ?_
    change word c.publicChannel ≠ _
    rw [h.publicChannel]
    exact chanId_ne (by decide) h16 (by simp; omega)
  · exact Or.inl hu
  · exact Or.inr (Or.inl hu)
  · exact Or.inr (Or.inr (Or.inl hu))
  · exact Or.inr (Or.inr (Or.inr hu))
  · obtain ⟨m, hm2, hm6, hm⟩ := h.keccak_chan hu
    exact absurd (hm.symm.trans h0) (chanId_ne (by omega) h16 (by omega))

/-- The pushes of channel `ch` have distinct keys. -/
def Keys (c : Circuit) (pi : LeanVM.Protocol.Digest256) (w : Witness) (ch : K) : Prop :=
  ∀ p ∈ pushes c pi w, ∀ q ∈ pushes c pi w, p 0 = ch → q 0 = ch → p 1 = q 1 → p = q

/-- **A lookup** on a channel with distinct keys. -/
theorem BusFacts.wire (h : BusFacts c pi w) {ch : K} (hk : Keys c pi w ch) {u p : Tuple}
    (hu : u ∈ pulls c w) (hp : p ∈ pushes c pi w) (hu0 : u 0 = ch) (hp0 : p 0 = ch)
    (h1 : u 1 = p 1) : u = p :=
  pull_eq_push h.sat hk hu hp hu0 hp0 h1

set_option hygiene false in
/-- Close a goal whose hypothesis `h0` puts a tuple of one channel on another. -/
local macro "chan_absurd" : tactic => `(tactic|
  (simp only [tupleOf_cons_zero] at h0
   exact absurd h0 (chanId_ne (by decide) (by decide) (by decide))))

/-- The only push on the public channel is the public tuple. -/
theorem BusFacts.push1 (h : BusFacts c pi w) {u : Tuple} (hu : u ∈ pushes c pi w)
    (h0 : u 0 = word (chanId 1)) : u = publicTuple c pi := by
  rcases h.mem_pushes.1 hu with rfl | ⟨z, -, hu⟩ | ⟨z, -, hu⟩ | ⟨z, -, hu⟩ | ⟨z, -, hu⟩ | hu
  · rfl
  · rcases mem_chainsPushes.1 hu with rfl | ⟨-, rfl⟩ <;> chan_absurd
  · rcases mem_sigPushes.1 hu with ⟨θ, -, rfl | rfl | rfl⟩ <;> chan_absurd
  · rcases mem_pathPushes.1 hu with rfl
    chan_absurd
  · rcases mem_claimsPushes.1 hu with ⟨-, rfl⟩ | ⟨v, -, rfl⟩ <;> chan_absurd
  · obtain ⟨m, hm2, hm6, hm⟩ := h.keccak_chan hu
    exact absurd (hm.symm.trans h0) (chanId_ne (by omega) (by decide) (by simp; omega))

/-! ### Channel `10`: the chain wire -/

theorem BusFacts.push10 (h : BusFacts c pi w) {u : Tuple} (hu : u ∈ pushes c pi w)
    (h0 : u 0 = word (chanId 10)) :
    (∃ z < 2048, u = tupleOf [word (chanId 10), gp (z + z / 64 + 1),
      w.cell 0 z 14 * gDigitK (w.cell 0 z 3) (w.cell 0 z 4) (w.cell 0 z 5), accLowK z (w.cell 0 z),
      accHighK z (w.cell 0 z), w.cell 0 z 0, w.cell 0 z 1, w.cell 0 z 2]) ∨
    ∃ j < 16, ∃ θ < 2, u = tupleOf [word (chanId 10), gp (65 * θ + 130 * j), 1, 0, 0, w.cell 2 j 2,
      w.cell 2 j 3, sigChainKey θ (w.cell 2 j)] := by
  rcases h.push_table hu h0 (by decide) (by decide) with
    ⟨z, hz, hu⟩ | ⟨z, hz, hu⟩ | ⟨z, hz, hu⟩ | ⟨z, hz, hu⟩
  · rcases mem_chainsPushes.1 hu with rfl | ⟨-, rfl⟩
    · exact Or.inl ⟨z, hz, rfl⟩
    · chan_absurd
  · rcases mem_sigPushes.1 hu with ⟨θ, hθ, rfl | rfl | rfl⟩
    · exact Or.inr ⟨z, hz, θ, hθ, rfl⟩
    · chan_absurd
    · chan_absurd
  · rcases mem_pathPushes.1 hu with rfl
    chan_absurd
  · rcases mem_claimsPushes.1 hu with ⟨-, rfl⟩ | ⟨v, -, rfl⟩ <;> chan_absurd

theorem BusFacts.keys10 (h : BusFacts c pi w) : Keys c pi w (word (chanId 10)) := by
  intro p hp q hq hp0 hq0 h1
  rcases h.push10 hp hp0 with ⟨z, hz, rfl⟩ | ⟨j, hj, θ, hθ, rfl⟩ <;>
    rcases h.push10 hq hq0 with ⟨z', hz', rfl⟩ | ⟨j', hj', θ', hθ', rfl⟩ <;>
    simp only [tupleOf_cons_one] at h1 <;> have := gp_inj (by omega) (by omega) h1
  · obtain rfl : z = z' := by omega
    rfl
  · omega
  · omega
  · obtain ⟨rfl, rfl⟩ : j = j' ∧ θ = θ' := by omega
    rfl

/-! ### Channel `11`: the chain tips -/

theorem BusFacts.push11 (h : BusFacts c pi w) {u : Tuple} (hu : u ∈ pushes c pi w)
    (h0 : u 0 = word (chanId 11)) :
    ∃ z < 2048, u = tupleOf [word (chanId 11), gp z, w.cell 0 z 12, w.cell 0 z 13] := by
  rcases h.push_table hu h0 (by decide) (by decide) with
    ⟨z, hz, hu⟩ | ⟨z, hz, hu⟩ | ⟨z, hz, hu⟩ | ⟨z, hz, hu⟩
  · rcases mem_chainsPushes.1 hu with rfl | ⟨-, rfl⟩
    · chan_absurd
    · exact ⟨z, hz, rfl⟩
  · rcases mem_sigPushes.1 hu with ⟨θ, hθ, rfl | rfl | rfl⟩ <;> chan_absurd
  · rcases mem_pathPushes.1 hu with rfl
    chan_absurd
  · rcases mem_claimsPushes.1 hu with ⟨-, rfl⟩ | ⟨v, -, rfl⟩ <;> chan_absurd

theorem BusFacts.keys11 (h : BusFacts c pi w) : Keys c pi w (word (chanId 11)) := by
  intro p hp q hq hp0 hq0 h1
  obtain ⟨z, hz, rfl⟩ := h.push11 hp hp0
  obtain ⟨z', hz', rfl⟩ := h.push11 hq hq0
  simp only [tupleOf_cons_one] at h1
  obtain rfl := gp_inj (by omega) (by omega) h1
  rfl

/-! ### Channels `12` and `8`: the leaf headers and the path starts -/

theorem BusFacts.push12 (h : BusFacts c pi w) {u : Tuple} (hu : u ∈ pushes c pi w)
    (h0 : u 0 = word (chanId 12)) :
    ∃ j < 16, ∃ θ < 2, u = tupleOf [word (chanId 12), gp (θ + 2 * j), w.cell 2 j 2, w.cell 2 j 3,
      w.cell 2 j (8 + θ) + word (address TWEAK_LEAF 0 (layerHi θ) 0)] := by
  rcases h.push_table hu h0 (by decide) (by decide) with
    ⟨z, hz, hu⟩ | ⟨z, hz, hu⟩ | ⟨z, hz, hu⟩ | ⟨z, hz, hu⟩
  · rcases mem_chainsPushes.1 hu with rfl | ⟨-, rfl⟩ <;> chan_absurd
  · rcases mem_sigPushes.1 hu with ⟨θ, hθ, rfl | rfl | rfl⟩
    · chan_absurd
    · exact ⟨z, hz, θ, hθ, rfl⟩
    · chan_absurd
  · rcases mem_pathPushes.1 hu with rfl
    chan_absurd
  · rcases mem_claimsPushes.1 hu with ⟨-, rfl⟩ | ⟨v, -, rfl⟩ <;> chan_absurd

theorem BusFacts.keys12 (h : BusFacts c pi w) : Keys c pi w (word (chanId 12)) := by
  intro p hp q hq hp0 hq0 h1
  obtain ⟨j, hj, θ, hθ, rfl⟩ := h.push12 hp hp0
  obtain ⟨j', hj', θ', hθ', rfl⟩ := h.push12 hq hq0
  simp only [tupleOf_cons_one] at h1
  have := gp_inj (by omega) (by omega) h1
  obtain ⟨rfl, rfl⟩ : j = j' ∧ θ = θ' := by omega
  rfl

theorem BusFacts.push8 (h : BusFacts c pi w) {u : Tuple} (hu : u ∈ pushes c pi w)
    (h0 : u 0 = word (chanId 8)) :
    ∃ j < 16, ∃ θ < 2,
      u = tupleOf [word (chanId 8), gp (θ + 2 * j), w.cell 2 j (8 + θ), w.cell 2 j 2, w.cell 2 j 3] := by
  rcases h.push_table hu h0 (by decide) (by decide) with
    ⟨z, hz, hu⟩ | ⟨z, hz, hu⟩ | ⟨z, hz, hu⟩ | ⟨z, hz, hu⟩
  · rcases mem_chainsPushes.1 hu with rfl | ⟨-, rfl⟩ <;> chan_absurd
  · rcases mem_sigPushes.1 hu with ⟨θ, hθ, rfl | rfl | rfl⟩
    · chan_absurd
    · chan_absurd
    · exact ⟨z, hz, θ, hθ, rfl⟩
  · rcases mem_pathPushes.1 hu with rfl
    chan_absurd
  · rcases mem_claimsPushes.1 hu with ⟨-, rfl⟩ | ⟨v, -, rfl⟩ <;> chan_absurd

theorem BusFacts.keys8 (h : BusFacts c pi w) : Keys c pi w (word (chanId 8)) := by
  intro p hp q hq hp0 hq0 h1
  obtain ⟨j, hj, θ, hθ, rfl⟩ := h.push8 hp hp0
  obtain ⟨j', hj', θ', hθ', rfl⟩ := h.push8 hq hq0
  simp only [tupleOf_cons_one] at h1
  have := gp_inj (by omega) (by omega) h1
  obtain ⟨rfl, rfl⟩ : j = j' ∧ θ = θ' := by omega
  rfl

/-! ### Channel `9`: the path wire -/

theorem BusFacts.push9 (h : BusFacts c pi w) {u : Tuple} (hu : u ∈ pushes c pi w)
    (h0 : u 0 = word (chanId 9)) :
    ∃ z < 512, u = tupleOf [word (chanId 9), gp (z + 1), w.cell 3 z 1, w.cell 3 z 6, w.cell 3 z 7,
      w.cell 3 z 8, w.cell 3 z 9] := by
  rcases h.push_table hu h0 (by decide) (by decide) with
    ⟨z, hz, hu⟩ | ⟨z, hz, hu⟩ | ⟨z, hz, hu⟩ | ⟨z, hz, hu⟩
  · rcases mem_chainsPushes.1 hu with rfl | ⟨-, rfl⟩ <;> chan_absurd
  · rcases mem_sigPushes.1 hu with ⟨θ, hθ, rfl | rfl | rfl⟩ <;> chan_absurd
  · exact ⟨z, hz, mem_pathPushes.1 hu⟩
  · rcases mem_claimsPushes.1 hu with ⟨-, rfl⟩ | ⟨v, -, rfl⟩ <;> chan_absurd

theorem BusFacts.keys9 (h : BusFacts c pi w) : Keys c pi w (word (chanId 9)) := by
  intro p hp q hq hp0 hq0 h1
  obtain ⟨z, hz, rfl⟩ := h.push9 hp hp0
  obtain ⟨z', hz', rfl⟩ := h.push9 hq hq0
  simp only [tupleOf_cons_one] at h1
  obtain rfl : z = z' := by have := gp_inj (by omega) (by omega) h1; omega
  rfl

/-! ### Channels `13` and `7`: the claims wire and the claims -/

theorem BusFacts.push13 (h : BusFacts c pi w) {u : Tuple} (hu : u ∈ pushes c pi w)
    (h0 : u 0 = word (chanId 13)) :
    ∃ z < 7, u = tupleOf (word (chanId 13) :: gp (z + 1) ::
      (List.range 7).map fun i ↦ w.cell 4 z (17 + i)) := by
  rcases h.push_table hu h0 (by decide) (by decide) with
    ⟨z, hz, hu⟩ | ⟨z, hz, hu⟩ | ⟨z, hz, hu⟩ | ⟨z, hz, hu⟩
  · rcases mem_chainsPushes.1 hu with rfl | ⟨-, rfl⟩ <;> chan_absurd
  · rcases mem_sigPushes.1 hu with ⟨θ, hθ, rfl | rfl | rfl⟩ <;> chan_absurd
  · rcases mem_pathPushes.1 hu with rfl
    chan_absurd
  · rcases mem_claimsPushes.1 hu with ⟨hz7, rfl⟩ | ⟨v, -, rfl⟩
    · exact ⟨z, hz7, rfl⟩
    · chan_absurd

theorem BusFacts.keys13 (h : BusFacts c pi w) : Keys c pi w (word (chanId 13)) := by
  intro p hp q hq hp0 hq0 h1
  obtain ⟨z, hz, rfl⟩ := h.push13 hp hp0
  obtain ⟨z', hz', rfl⟩ := h.push13 hq hq0
  simp only [tupleOf_cons_one] at h1
  obtain rfl : z = z' := by have := gp_inj (by omega) (by omega) h1; omega
  rfl

theorem BusFacts.push7 (h : BusFacts c pi w) {u : Tuple} (hu : u ∈ pushes c pi w)
    (h0 : u 0 = word (chanId 7)) :
    ∃ z < 8, ∃ v ∈ claimsOfRow z, u = tupleOf (word (chanId 7) :: gp v ::
      (List.range 8).map fun i ↦ w.cell 4 z (8 * v - 17 * z + i)) := by
  rcases h.push_table hu h0 (by decide) (by decide) with
    ⟨z, hz, hu⟩ | ⟨z, hz, hu⟩ | ⟨z, hz, hu⟩ | ⟨z, hz, hu⟩
  · rcases mem_chainsPushes.1 hu with rfl | ⟨-, rfl⟩ <;> chan_absurd
  · rcases mem_sigPushes.1 hu with ⟨θ, hθ, rfl | rfl | rfl⟩ <;> chan_absurd
  · rcases mem_pathPushes.1 hu with rfl
    chan_absurd
  · rcases mem_claimsPushes.1 hu with ⟨-, rfl⟩ | ⟨v, hv, rfl⟩
    · chan_absurd
    · exact ⟨z, hz, v, hv, rfl⟩

theorem BusFacts.keys7 (h : BusFacts c pi w) : Keys c pi w (word (chanId 7)) := by
  intro p hp q hq hp0 hq0 h1
  obtain ⟨z, hz, v, hv, rfl⟩ := h.push7 hp hp0
  obtain ⟨z', hz', v', hv', rfl⟩ := h.push7 hq hq0
  rw [mem_claimsOfRow] at hv hv'
  simp only [tupleOf_cons_one] at h1
  obtain rfl : v = v' := gp_inj (by omega) (by omega) h1
  obtain rfl : z = z' := by omega
  rfl

end LeanCircuitFormal.Xmss

end
