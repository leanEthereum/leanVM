module

public import LeanCircuitFormal.Xmss.Links
public import LeanCircuitFormal.Bus

/-!
# The bus facts the links rest on, and the generic lookup tools

`BusFacts c pi w`: what `Ctx` gives (`Xmss/Inventory.lean`), as hypotheses. Channels, keys and
Keccak calls from it.
-/

@[expose] public section

namespace LeanCircuitFormal.Xmss

open LeanCircuit LeanCircuit.Ir LeanCircuit.Compile LeanCircuit.Circuits.Common
open LeanCircuit.Circuits.Xmss
open LeanVM.Semantics (KeccakState keccakF1600)

/-- The facts of a satisfying witness of the leaf circuit the links rest on. -/
structure BusFacts (c : Circuit) (pi : LeanVM.Protocol.Digest256) (w : Witness) : Prop where
  sat : Satisfied c pi w
  keccakChannels : c.keccakChannels = kch
  publicChannel : c.publicChannel = chanId 1
  mem_pushes : ∀ {u : Tuple}, u ∈ pushes c pi w ↔ u = publicTuple c pi ∨
    (∃ z < 2048, u ∈ chainsPushes z (w.cell 0 z)) ∨ (∃ z < 16, u ∈ sigPushes z (w.cell 2 z)) ∨
    (∃ z < 512, u ∈ pathPushes z (w.cell 3 z)) ∨ (∃ z < 8, u ∈ claimsPushes z (w.cell 4 z)) ∨
    u ∈ keccakFlushes c w
  pull_chains : ∀ {z}, z < 2048 → ∀ {u}, u ∈ chainsPulls z (w.cell 0 z) → u ∈ pulls c w
  pull_leaf : ∀ {z}, z < 128 → ∀ {u}, u ∈ leafPulls z (w.cell 1 z) → u ∈ pulls c w
  pull_sig : ∀ {z}, z < 16 → ∀ {u}, u ∈ sigPulls z (w.cell 2 z) → u ∈ pulls c w
  pull_path : ∀ {z}, z < 512 → ∀ {u}, u ∈ pathPulls z (w.cell 3 z) → u ∈ pulls c w
  pull_claims : ∀ {z}, z < 8 → ∀ {u}, u ∈ claimsPulls z (w.cell 4 z) → u ∈ pulls c w
  pull_stmt : ∀ {u}, u ∈ stmtPulls (w.cell 5 0) → u ∈ pulls c w
  chainsRow : ∀ {z}, z < 2048 → ChainsRow z (w.cell 0 z)
  leafRow : ∀ {z}, z < 128 → LeafRow z (w.cell 1 z)
  pathRow : ∀ {z}, z < 512 → PathRow (w.cell 3 z)
  claimsRow : ∀ {z}, z < 8 → ClaimsRow z (w.cell 4 z)
  discipline : KeccakDiscipline c w

variable {c : Circuit} {pi : LeanVM.Protocol.Digest256} {w : Witness}

/-! ### Channels and keys -/

theorem word_chanId {a : UInt64} (ha : a.toNat < 2 ^ 40) : word (chanId a) = gp (2 ^ 40 + a.toNat) := by
  have hor : (((1 : UInt64) <<< 40) ||| a).toNat = 2 ^ 40 + a.toNat := by
    rw [UInt64.toNat_or, show ((1 : UInt64) <<< 40).toNat = 2 ^ 40 from rfl, Nat.or_comm,
      Nat.or_two_pow_eq_add_of_lt ha, Nat.add_comm]
  rw [chanId, word_gpowWord, hor, Nat.mod_eq_of_lt (by omega)]

/-- Distinct small channels have distinct words. -/
theorem chanId_ne {a b : UInt64} (ha : a.toNat < 16) (hb : b.toNat < 16) (hab : a.toNat ≠ b.toNat) :
    word (chanId a) ≠ word (chanId b) := by
  rw [word_chanId (by omega), word_chanId (by omega)]
  intro he
  exact hab (by have := gpow_inj (by omega) (by omega) he; omega)

theorem gp_inj {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h : gp a = gp b) : a = b :=
  gpow_inj (by omega) (by omega) h

theorem gp_congr {a b : Nat} (h : a = b) : gp a = gp b := h ▸ rfl

theorem mem_gated {g : K} {l : List Tuple} {u : Tuple} : u ∈ gated g l ↔ g = 1 ∧ u ∈ l := by
  unfold gated; split_ifs with h <;> simp [h]

theorem ind_eq_one {p : Prop} [Decidable p] : ind p = 1 ↔ p := by
  unfold ind; split_ifs with h <;> simp [h]

/-- Equal tuples of equal-length lists, at most `16`, are equal lists. -/
theorem list_eq_of_tupleOf {l l' : List K} (h : tupleOf l = tupleOf l')
    (hlen : l.length = l'.length) (h16 : l.length ≤ 16) : l = l' :=
  (tupleOf_inj hlen h16).1 h

/-- Coordinate `k + 2` of a tuple whose coordinates from `2` on are `f 0, f 1, ...`. -/
theorem tupleOf_map_apply {a b : K} {f : Nat → K} {n k : Nat} (hk : k < n) (h16 : k + 2 < 16) :
    tupleOf (a :: b :: (List.range n).map f) ⟨k + 2, h16⟩ = f k := by
  simp [tupleOf_apply, List.getD_eq_getElem?_getD, hk]

/-! ### Keccak calls -/

theorem lanes_eq_map (s : KeccakState) (lo hi : Nat) :
    lanes s lo hi = (List.range (hi - lo)).map fun i ↦ word (LeanVM.Semantics.Keccak.lane s (lo + i)) := by
  rw [lanes, List.range'_eq_map_range, List.map_map]
  rfl

/-- The two input tuples of request `req` carry state `s` and are pulled. -/
def InPulled (c : Circuit) (w : Witness) (req : K) (s : KeccakState) : Prop :=
  tupleOf (word kch.in0 :: req :: lanes s 0 14) ∈ pulls c w ∧
    tupleOf (word kch.in1 :: req :: lanes s 14 25) ∈ pulls c w

theorem BusFacts.out_state (h : BusFacts c pi w) {u : Tuple} (hu : u ∈ pulls c w) (k : Fin 3)
    (hk : u 0 = word (outPart kch k).1) :
    ∃ s, InPulled c w (u 1) s ∧ u = tupleOf (word (outPart kch k).1 :: u 1 ::
      lanes (keccakF1600 s) (outPart kch k).2.1 (outPart kch k).2.2) := by
  obtain ⟨s, h0, h1, he⟩ := keccak_out h.sat h.discipline hu k (by rw [h.keccakChannels]; exact hk)
  rw [h.keccakChannels] at h0 h1 he
  exact ⟨s, ⟨h0, h1⟩, he⟩

theorem BusFacts.in_lanes (h : BusFacts c pi w) {req : K} {I : Nat → K} {s : KeccakState}
    (hI : ∀ u ∈ kin req I, u ∈ pulls c w) (hs : InPulled c w req s) :
    ∀ l < 25, I l = word (LeanVM.Semantics.Keccak.lane s l) := by
  have e0 := keccak_in_unique h.sat h.discipline (hI _ List.mem_cons_self) hs.1 rfl
    (Or.inl (by rw [h.keccakChannels]; rfl)) rfl
  have e1 := keccak_in_unique h.sat h.discipline
    (hI _ (List.mem_cons_of_mem _ List.mem_cons_self)) hs.2 rfl
    (Or.inr (by rw [h.keccakChannels]; rfl)) rfl
  have l0 := list_eq_of_tupleOf e0 (by simp) (by simp)
  have l1 := list_eq_of_tupleOf e1 (by simp) (by simp)
  simp only [List.cons.injEq, true_and, lanes_eq_map, List.map_inj_left, List.mem_range,
    Nat.zero_add] at l0 l1
  intro l hl
  by_cases hl14 : l < 14
  · exact l0 l hl14
  · have := l1 (l - 14) (by omega)
    rwa [Nat.add_sub_cancel' (by omega)] at this

theorem BusFacts.state_eq (h : BusFacts c pi w) {req : K} {s s' : KeccakState}
    (hs : InPulled c w req s) (hs' : InPulled c w req s') : s = s' := by
  have e0 := keccak_in_unique h.sat h.discipline hs.1 hs'.1 rfl
    (Or.inl (by rw [h.keccakChannels]; rfl)) rfl
  have e1 := keccak_in_unique h.sat h.discipline hs.2 hs'.2 rfl
    (Or.inr (by rw [h.keccakChannels]; rfl)) rfl
  have l0 := list_eq_of_tupleOf e0 (by simp) (by simp)
  have l1 := list_eq_of_tupleOf e1 (by simp) (by simp)
  simp only [List.cons.injEq, true_and] at l0 l1
  exact state_eq_of_lanes l0 l1

theorem out_lanes {a req : K} {g : Nat → K} {t : KeccakState} {lo n : Nat} (hn : n ≤ 14)
    (e : tupleOf (a :: req :: (List.range n).map g) = tupleOf (a :: req :: lanes t lo (lo + n))) :
    ∀ i < n, g i = word (LeanVM.Semantics.Keccak.lane t (lo + i)) := by
  have l := list_eq_of_tupleOf e (by simp) (by simp; omega)
  simp only [List.cons.injEq, true_and, lanes_eq_map, Nat.add_sub_cancel_left, List.map_inj_left,
    List.mem_range] at l
  exact l

/-- **A Keccak call**: its input tuples and its output tuples of request `req` are pulled. -/
theorem BusFacts.kcall (h : BusFacts c pi w) {req : K} {I O : Nat → K} {n : Nat} (hn : n ≤ 25)
    (hI : ∀ u ∈ kin req I, u ∈ pulls c w) (h0 : kout0 req O ∈ pulls c w)
    (h1 : 2 < n → kout1 req O ∈ pulls c w) (h2 : 16 < n → kout2 req O ∈ pulls c w) :
    KCall I O n := by
  obtain ⟨s, hs, e⟩ := h.out_state h0 0 rfl
  refine ⟨s, h.in_lanes hI hs, fun l hl ↦ ?_⟩
  by_cases hl2 : l < 2
  · have := out_lanes (lo := 0) (n := 2) (by omega) e l hl2
    rwa [Nat.zero_add] at this
  by_cases hl16 : l < 16
  · obtain ⟨s', hs', e'⟩ := h.out_state (h1 (by omega)) 1 rfl
    obtain rfl := h.state_eq hs hs'
    have := out_lanes (lo := 2) (n := 14) (g := fun i ↦ O (2 + i)) (by omega) e' (l - 2) (by omega)
    rwa [Nat.add_sub_cancel' (by omega)] at this
  · obtain ⟨s', hs', e'⟩ := h.out_state (h2 (by omega)) 2 rfl
    obtain rfl := h.state_eq hs hs'
    have := out_lanes (lo := 16) (n := 9) (g := fun i ↦ O (16 + i)) (by omega) e' (l - 16) (by omega)
    rwa [Nat.add_sub_cancel' (by omega)] at this

end LeanCircuitFormal.Xmss

end
