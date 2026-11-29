module

public import LeanVM.Ram.Dict
public import Statement.LeanVm

/-!
# The transcript's dictionary: tables and keys

The extractor's transcript tables share one dictionary (`Ram.Dict`): the key of `k` in table
`t < 256` is `k <<< 8 ||| t` (`tagKey`, injective: `tagKey_inj`). A table read only through its
tag starts `Fresh` and is left alone by a function that `Keeps` it. The keys are numbers:

* a state, its `25` lanes packed little-endian (`packState`, read back by `unpackState`:
  `unpackState_packState`);
* a capacity, lanes `17 … 24`: the packed state shifted (`capKey`, `capKey_inj`);
* a digest and a length (`digestKey`, `digestKey_inj`).
-/

namespace LeanVM.Extraction.AS.Direct

open LeanVM.Semantics LeanVM.Protocol LeanVM.Ram

@[expose] public section

/-! ## Tables -/

/-- The key of `k` in table `t < 256`. -/
def tagKey (t k : ℕ) : ℕ := k <<< 8 ||| t

/-- The first forward answers (`Forward.lean`). -/
abbrev tagFwd : ℕ := 0
/-- The replay's edge inputs (`Replay.lean`). -/
abbrev tagIn : ℕ := 1
/-- The replay's edge outputs. -/
abbrev tagOut : ℕ := 2
/-- The replay's newest path of each capacity. -/
abbrev tagCap : ℕ := 3
/-- The preimage index (`Preimage.lean`). -/
abbrev tagPre : ℕ := 4

theorem tagKey_eq {t : ℕ} (ht : t < 256) (k : ℕ) : tagKey t k = k * 256 + t := by
  rw [tagKey, ← Nat.shiftLeft_add_eq_or_of_lt (by simpa using ht), Nat.shiftLeft_eq]

theorem tagKey_inj {t t' k k' : ℕ} (ht : t < 256) (ht' : t' < 256) :
    tagKey t k = tagKey t' k' ↔ t = t' ∧ k = k' := by
  rw [tagKey_eq ht, tagKey_eq ht']
  omega

theorem get_set_tagKey (d : Dict) {t t' : ℕ} (ht : t < 256) (ht' : t' < 256) (k k' v : ℕ) :
    (d.set (tagKey t k) v).get (tagKey t' k') =
      if t' = t ∧ k' = k then v else d.get (tagKey t' k') := by
  rw [Dict.get_set]
  exact if_congr (tagKey_inj ht' ht) rfl rfl

theorem get_set_ne_tag (d : Dict) {t t' : ℕ} (ht : t < 256) (ht' : t' < 256) (h : t' ≠ t)
    (k k' v : ℕ) : (d.set (tagKey t k) v).get (tagKey t' k') = d.get (tagKey t' k') := by
  rw [get_set_tagKey d ht ht']
  exact ite_eq_right_iff.2 fun h' ↦ absurd h'.1 h

/-- Table `t` of `d` is empty. -/
def Fresh (d : Dict) (t : ℕ) : Prop := ∀ k, d.get (tagKey t k) = 0

/-- `d'` holds what `d` holds in every table but those of `ts`. -/
def Keeps (ts : List ℕ) (d d' : Dict) : Prop :=
  ∀ t < 256, t ∉ ts → ∀ k, d'.get (tagKey t k) = d.get (tagKey t k)

theorem Keeps.refl (ts : List ℕ) (d : Dict) : Keeps ts d d := fun _ _ _ _ ↦ rfl

theorem Keeps.trans {ts : List ℕ} {d d' d'' : Dict} (h : Keeps ts d d') (h' : Keeps ts d' d'') :
    Keeps ts d d'' := fun t ht hn k ↦ (h' t ht hn k).trans (h t ht hn k)

theorem Keeps.mono {ts ts' : List ℕ} {d d' : Dict} (h : Keeps ts d d') (hs : ts ⊆ ts') :
    Keeps ts' d d' := fun t ht hn ↦ h t ht fun hm ↦ hn (hs hm)

theorem Keeps.set {ts : List ℕ} {t : ℕ} (ht : t < 256) (hm : t ∈ ts) (d : Dict) (k v : ℕ) :
    Keeps ts d (d.set (tagKey t k) v) := fun t' ht' hn k' ↦ by
  rw [get_set_tagKey d ht ht']
  exact ite_eq_right_iff.2 fun h ↦ absurd (h.1 ▸ hm) hn

theorem Keeps.fresh {ts : List ℕ} {d d' : Dict} (h : Keeps ts d d') {t : ℕ} (ht : t < 256)
    (hn : t ∉ ts) (hf : Fresh d t) : Fresh d' t := fun k ↦ (h t ht hn k).trans (hf k)

/-! ## Packed lanes -/

/-- Lanes as one number, the first lowest: `Σ lᵢ·2^(64 i)`. -/
def packLanes : List UInt64 → ℕ
  | [] => 0
  | a :: l => a.toNat + 2 ^ 64 * packLanes l

theorem packLanes_lt : ∀ l : List UInt64, packLanes l < 2 ^ (64 * l.length)
  | [] => Nat.one_pos
  | a :: l => by
    have h := packLanes_lt l
    have ha := a.toNat_lt
    rw [packLanes, List.length_cons, Nat.mul_succ, Nat.pow_add]
    calc a.toNat + 2 ^ 64 * packLanes l < 2 ^ 64 + 2 ^ 64 * packLanes l := by omega
      _ = 2 ^ 64 * (packLanes l + 1) := by ring
      _ ≤ 2 ^ 64 * 2 ^ (64 * l.length) := Nat.mul_le_mul_left _ h
      _ = _ := Nat.mul_comm _ _

theorem packLanes_append : ∀ l l' : List UInt64,
    packLanes (l ++ l') = packLanes l + 2 ^ (64 * l.length) * packLanes l'
  | [], l' => by simp [packLanes]
  | a :: l, l' => by
    rw [List.cons_append, packLanes, packLanes, packLanes_append l l', List.length_cons,
      Nat.mul_succ, Nat.pow_add]
    ring

theorem packLanes_append_shiftRight (l l' : List UInt64) :
    packLanes (l ++ l') >>> (64 * l.length) = packLanes l' := by
  rw [packLanes_append, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt (packLanes_lt l), Nat.zero_add]

/-- Lane `i` of a packed number. -/
def laneOf (n i : ℕ) : UInt64 := UInt64.ofNat (n >>> (64 * i))

theorem laneOf_packLanes : ∀ (l : List UInt64) (i : ℕ) (hi : i < l.length),
    laneOf (packLanes l) i = l[i]
  | a :: l, 0, _ => by
    apply UInt64.toNat_inj.mp
    rw [laneOf, UInt64.toNat_ofNat', Nat.mul_zero, Nat.shiftRight_zero, packLanes,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.toNat_lt]
    rfl
  | a :: l, i + 1, hi => by
    have h := laneOf_packLanes l i (by simpa using hi)
    rw [laneOf, Nat.shiftRight_eq_div_pow] at h ⊢
    rw [packLanes, Nat.mul_succ, Nat.add_comm (64 * i), Nat.pow_add, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt a.toNat_lt, Nat.zero_add]
    exact h

theorem packLanes_inj {l l' : List UInt64} (hl : l.length = l'.length)
    (h : packLanes l = packLanes l') : l = l' :=
  List.ext_getElem hl fun i hi hi' ↦ by
    rw [← laneOf_packLanes l i hi, ← laneOf_packLanes l' i hi', h]

/-! ## States, capacities, digests -/

/-- A state as one number, its `25` lanes little-endian. -/
def packState (s : KeccakState) : ℕ := packLanes s.toList

/-- The state of a packed number's `25` low lanes. -/
def unpackState (n : ℕ) : KeccakState := Vector.ofFn fun i : Fin 25 ↦ laneOf n i

/-- **A state is read back from its number.** -/
theorem unpackState_packState (s : KeccakState) : unpackState (packState s) = s := by
  ext i hi
  rw [unpackState, Vector.getElem_ofFn, packState, laneOf_packLanes _ _ (by simpa using hi),
    Vector.getElem_toList]

theorem packState_inj {s s' : KeccakState} : packState s = packState s' ↔ s = s' :=
  ⟨fun h ↦ by rw [← unpackState_packState s, h, unpackState_packState], congrArg _⟩

/-- A state's capacity, lanes `17 … 24`, as one number. -/
def capKey (s : KeccakState) : ℕ := packState s >>> (64 * 17)

theorem capKey_eq (s : KeccakState) : capKey s = packLanes (s.toList.drop 17) := by
  have h := packLanes_append_shiftRight (s.toList.take 17) (s.toList.drop 17)
  rwa [List.take_append_drop, List.length_take_of_le (by simp)] at h

theorem capKey_inj {s s' : KeccakState} :
    capKey s = capKey s' ↔ s.toList.drop 17 = s'.toList.drop 17 := by
  rw [capKey_eq, capKey_eq]
  exact ⟨packLanes_inj (by simp), congrArg _⟩

/-- A digest and a length as one number, the length above the digest's `256` bits. -/
def digestKey (d : Digest256) (len : ℕ) : ℕ := len <<< (64 * 4) ||| packLanes d.toList

theorem digestKey_eq (d : Digest256) (len : ℕ) :
    digestKey d len = len * 2 ^ (64 * 4) + packLanes d.toList := by
  have h := packLanes_lt d.toList
  rw [Vector.length_toList] at h
  rw [digestKey, ← Nat.shiftLeft_add_eq_or_of_lt h, Nat.shiftLeft_eq]

theorem digestKey_inj {d d' : Digest256} {len len' : ℕ} :
    digestKey d len = digestKey d' len' ↔ d = d' ∧ len = len' := by
  refine ⟨fun h ↦ ?_, fun ⟨hd, hl⟩ ↦ by rw [hd, hl]⟩
  have hd := packLanes_lt d.toList
  have hd' := packLanes_lt d'.toList
  rw [Vector.length_toList] at hd hd'
  rw [digestKey_eq, digestKey_eq] at h
  have hM : 0 < 2 ^ (64 * 4) := by positivity
  have hl : len = len' := by
    have := congrArg (· / 2 ^ (64 * 4)) h
    simp only [Nat.add_comm (_ * _), Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt hd,
      Nat.div_eq_of_lt hd', Nat.zero_add] at this
    exact this
  subst hl
  exact ⟨Vector.toList_inj.mp (packLanes_inj (by simp) (Nat.add_left_cancel h)), rfl⟩

end

end LeanVM.Extraction.AS.Direct
