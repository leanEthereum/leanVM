module

public import LeanVM.Guest.Located.ReplayFast

/-!
# The fast decoder's tables, in one dictionary

The fast decoder (`DecodeR/Decode.lean`) keeps its tables in one dictionary from numbers to
numbers, `0` where unset (`DictLike`), each table the keys of one tag (`tagKey`). Everything here
is proved from the dictionary's two laws (`get_empty`, `get_set`), so an implementation (the RAM's
memory) need only prove those.

* **The lane table** (tag `0`): `fillLanes` stores `i + 1` at the lane of `g^i`, `i < N`
  (`LanesOK d N`, `lanesOK_fillLanes`). Through it, `indexR d n` is `addressIndex? n` for
  `2^n ≤ N` (`indexR_eq`): the memory read `rdR` is `L.read` (`rdR_eq`), the fetch `fetchR` is
  `prog.fetch` (`fetchR_eq`), and the logarithm `dlR` (the table's index, else a fallback) is a
  `DiscreteLogSpec` (`dlR_spec`).
* **The entry map** (tag `1`): from a call's key (`CallKey`) to a frame, written by `emSet`, read
  by `emGet`, the key packed into one number (`callAddr`: its lanes as digits in base
  `2^64 + 1`, `2^64` separating arguments from returns; injective on `KeyOk` keys).
  `emGet_fileIf`: filed into only where it holds nothing, it is a map inserted into if absent.
  Its writes keep the lane table (`LanesOK.emSet`), and the lane table's fill leaves it empty
  (`emGet_fillLanes`). A trie of the key's limbs could replace `emGet` and `emSet`, reproving
  these and `emGet_emSet`.
-/

namespace LeanVM.Guest.DecodeR

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Located

@[expose] public section

/-! ## The dictionary -/

/-- **A dictionary** from numbers to numbers, `0` where unset, threaded linearly. -/
class DictLike (D : Type) where
  /-- The dictionary with nothing set. -/
  empty : D
  /-- The value at a key, `0` if unset. -/
  get : D → ℕ → ℕ
  /-- The dictionary with one key's value replaced. -/
  set : D → ℕ → ℕ → D
  get_empty (k : ℕ) : get empty k = 0
  get_set (d : D) (k v k' : ℕ) : get (set d k v) k' = if k = k' then v else get d k'

/-- The model: a function, updated pointwise. -/
instance : DictLike (ℕ → ℕ) where
  empty := fun _ ↦ 0
  get d := d
  set d k v := Function.update d k v
  get_empty _ := rfl
  get_set d k v k' := by simp only [Function.update_apply, eq_comm]

/-- Key `k` of the table tagged `t < 8`. -/
def tagKey (t k : ℕ) : ℕ := 8 * k + t

theorem tagKey_inj {t t' k k' : ℕ} (ht : t < 8) (ht' : t' < 8) :
    tagKey t k = tagKey t' k' ↔ t = t' ∧ k = k' := by
  unfold tagKey
  omega

open DictLike

variable {D : Type} [DictLike D]

/-! ## The lane table -/

/-- The lane table's key of `x`: its lane, tag `0`. -/
def laneKey (x : K) : ℕ := tagKey 0 (laneCode x)

theorem laneKey_inj {x y : K} : laneKey x = laneKey y ↔ x = y := by
  rw [laneKey, laneKey, tagKey_inj (by omega) (by omega)]
  exact ⟨fun h ↦ laneCode_injective h.2, fun h ↦ ⟨rfl, h ▸ rfl⟩⟩

/-- **The lane table holds the first `N` powers of `g`**: `i + 1` at the lane of `g^i`, `i < N`,
`0` at every other lane. -/
def LanesOK (d : D) (N : ℕ) : Prop :=
  ∀ x c, get d (laneKey x) = c + 1 ↔ c < N ∧ addressOfIndex c = x

/-- `i + 1, …, i + n` at the lanes of `x, g·x, …`: from `x = g^i`, the powers below `g^(i+n)`. -/
def fillLanes : ℕ → D → K → ℕ → D
  | 0, d, _, _ => d
  | n + 1, d, x, i => fillLanes n (set d (laneKey x) (i + 1)) (g * x) (i + 1)

theorem lanesOK_empty : LanesOK (empty : D) 0 := fun x c ↦ by
  rw [get_empty]
  omega

theorem LanesOK.set {d : D} {i : ℕ} (hd : LanesOK d i) (hi : i < 2 ^ 64 - 1) :
    LanesOK (set d (laneKey (addressOfIndex i)) (i + 1)) (i + 1) := by
  intro x c
  rw [get_set]
  by_cases hx : addressOfIndex i = x
  · subst hx
    rw [ite_eq_left rfl]
    refine ⟨fun h ↦ ⟨by omega, by rw [show c = i by omega]⟩, fun ⟨hc, h⟩ ↦ ?_⟩
    rw [gpow_injOn (show c < 2 ^ 64 - 1 by omega) hi h]
  · rw [ite_eq_right (mt laneKey_inj.mp hx), hd]
    exact ⟨fun ⟨hc, h⟩ ↦ ⟨by omega, h⟩,
      fun ⟨hc, h⟩ ↦ ⟨Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hc) fun hci ↦ hx (hci ▸ h), h⟩⟩

/-- **The fill holds the first `i + n` powers.** -/
theorem lanesOK_fillLanes : ∀ (n : ℕ) {d : D} {i : ℕ}, LanesOK d i → i + n ≤ 2 ^ 64 - 1 →
    LanesOK (fillLanes n d (addressOfIndex i) i) (i + n)
  | 0, _, _, hd, _ => hd
  | n + 1, _, i, hd, hn => by
    rw [fillLanes, ← gpow_succ, show i + (n + 1) = i + 1 + n by omega]
    exact lanesOK_fillLanes n (hd.set (by omega)) (by omega)

/-- The fill leaves every other table. -/
theorem get_fillLanes {t : ℕ} (ht : 0 < t) (ht8 : t < 8) (k : ℕ) :
    ∀ (n : ℕ) (d : D) (x : K) (i : ℕ), get (fillLanes n d x i) (tagKey t k) = get d (tagKey t k)
  | 0, _, _, _ => rfl
  | n + 1, d, x, i => by
    rw [fillLanes, get_fillLanes ht ht8 k n, get_set]
    exact ite_eq_right fun h ↦ by rw [laneKey, tagKey_inj (by omega) ht8] at h; omega

section Index

variable {d : D} {N : ℕ}

theorem lt_64_of_pow_le {n : ℕ} (h : 2 ^ n ≤ N) (hN : N ≤ 2 ^ 64 - 1) : n < 64 := by
  by_contra hn
  have := Nat.pow_le_pow_right (show 0 < 2 by omega) (show 64 ≤ n by omega)
  omega

/-- The index of the address `a` below `2^n`, off the lane table (`addressIndex? n`). -/
def indexR (d : D) (n : ℕ) (a : K) : Option (Fin (2 ^ n)) :=
  match get d (laneKey a) with
  | 0 => none
  | c + 1 => if h : c < 2 ^ n then some ⟨c, h⟩ else none

/-- **Off a lane table of the first `N ≥ 2^n` powers, the index is `addressIndex? n`.** -/
theorem indexR_eq (hd : LanesOK d N) (hN : N ≤ 2 ^ 64 - 1) {n : ℕ} (hn : 2 ^ n ≤ N) :
    indexR d n = addressIndex? n := by
  funext a
  unfold indexR
  rcases hg : get d (laneKey a) with _ | c
  · refine (gLog?_eq_none_iff.mpr fun i hi ↦ ?_).symm
    have := (hd a i).mpr ⟨by omega, hi.symm⟩
    omega
  · obtain ⟨hc, rfl⟩ := (hd a c).mp hg
    dsimp only
    by_cases hcn : c < 2 ^ n
    · rw [dite_eq_left hcn]
      exact ((gLog?_spec (lt_64_of_pow_le hn hN)).mpr rfl).symm
    · rw [dite_eq_right hcn]
      exact (gLog?_gpow_eq_none (by omega) (by omega)).symm

/-- The word at address `a`, its index off the lane table (`L.read`). -/
def rdR (d : D) {κ : ℕ} (L : MemoryImage κ) (a : K) : Option E := (indexR d κ a).map L

/-- The instruction at `pc`, its index off the lane table (`prog.fetch`). -/
def fetchR (d : D) (prog : LeanIsaProgram) (pc : K) : Option LeanIsaInstruction :=
  (indexR d prog.logSize pc).map prog.instructions

theorem rdR_eq (hd : LanesOK d N) (hN : N ≤ 2 ^ 64 - 1) {κ : ℕ} (hκ : 2 ^ κ ≤ N)
    (L : MemoryImage κ) : rdR d L = L.read := by
  funext a
  rw [rdR, indexR_eq hd hN hκ]
  rfl

theorem fetchR_eq (hd : LanesOK d N) (hN : N ≤ 2 ^ 64 - 1) {prog : LeanIsaProgram}
    (hp : 2 ^ prog.logSize ≤ N) : fetchR d prog = prog.fetch := by
  funext pc
  rw [fetchR, indexR_eq hd hN hp]
  rfl

/-- **The logarithm**: the lane table's index, else the fallback `dl₀`. -/
def dlR (d : D) (dl₀ : K → Option ℕ) (x : K) : Option ℕ :=
  match get d (laneKey x) with
  | 0 => dl₀ x
  | c + 1 => some c

/-- **The table's logarithm, else a logarithm, is a logarithm.** -/
theorem dlR_spec (hd : LanesOK d N) (hN : N ≤ 2 ^ 64 - 1) {dl₀ : K → Option ℕ}
    (hdl : DiscreteLogSpec dl₀) : DiscreteLogSpec (dlR d dl₀) := by
  intro x n
  unfold dlR
  rcases hg : get d (laneKey x) with _ | c
  · exact hdl x n
  · obtain ⟨hc, rfl⟩ := (hd x c).mp hg
    refine ⟨fun h ↦ ?_, fun ⟨h, hn⟩ ↦ ?_⟩
    · obtain rfl := Option.some.inj h
      exact ⟨rfl, by omega⟩
    · rw [gpow_injOn (show c < 2 ^ 64 - 1 by omega) hn h.symm]

end Index

/-! ## The entry map -/

/-- The digits of word codes: each code's two lanes. -/
def codeDigits : List (ℕ × ℕ) → List ℕ
  | [] => []
  | p :: ps => p.1 :: p.2 :: codeDigits ps

/-- The separator of a key's argument and return digits, above every lane. -/
def keySep : ℕ := 2 ^ 64

/-- The digits of a call key: the callee's index, the arguments' lanes, `keySep`, the returns'. -/
def keyDigits (k : CallKey) : List ℕ := k.1 :: (codeDigits k.2.1 ++ keySep :: codeDigits k.2.2)

/-- Digits below `B` as one number in base `B`, a top digit `1` closing them. -/
def packDigits (B : ℕ) : List ℕ → ℕ
  | [] => 1
  | x :: xs => x + B * packDigits B xs

/-- The entry map's key of a call: its digits packed in base `2^64 + 1`, tag `1`. -/
def callAddr (k : CallKey) : ℕ := tagKey 1 (packDigits (2 ^ 64 + 1) (keyDigits k))

/-- A key the entry map tells apart from the others: its callee's index and codes below `2^64`. -/
def KeyOk (k : CallKey) : Prop := k.1 < 2 ^ 64 ∧ ∀ p ∈ k.2.1 ++ k.2.2, p.1 < 2 ^ 64 ∧ p.2 < 2 ^ 64

theorem packDigits_pos {B : ℕ} (hB : 0 < B) : ∀ xs, 0 < packDigits B xs
  | [] => Nat.one_pos
  | x :: xs => by
    have := Nat.mul_pos hB (packDigits_pos hB xs)
    rw [packDigits]
    omega

/-- **Packing is injective** on digits below `B`. -/
theorem packDigits_inj {B : ℕ} (hB : 1 < B) : ∀ {xs ys : List ℕ}, (∀ x ∈ xs, x < B) →
    (∀ y ∈ ys, y < B) → packDigits B xs = packDigits B ys → xs = ys
  | [], [], _, _, _ => rfl
  | [], y :: ys, _, _, h => by
    have := Nat.le_mul_of_pos_right B (packDigits_pos (Nat.zero_lt_of_lt hB) ys)
    simp only [packDigits] at h
    omega
  | x :: xs, [], _, _, h => by
    have := Nat.le_mul_of_pos_right B (packDigits_pos (Nat.zero_lt_of_lt hB) xs)
    simp only [packDigits] at h
    omega
  | x :: xs, y :: ys, hx, hy, h => by
    rw [packDigits, packDigits] at h
    have hx0 := hx x List.mem_cons_self
    have hy0 := hy y List.mem_cons_self
    have hm := congrArg (· % B) h
    have hd := congrArg (· / B) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx0, Nat.mod_eq_of_lt hy0] at hm
    simp only [Nat.add_mul_div_left _ _ (by omega : 0 < B), Nat.div_eq_of_lt hx0,
      Nat.div_eq_of_lt hy0, Nat.zero_add] at hd
    rw [hm, packDigits_inj hB (fun z hz ↦ hx z (List.mem_cons_of_mem _ hz))
      (fun z hz ↦ hy z (List.mem_cons_of_mem _ hz)) hd]

theorem lt_of_mem_codeDigits {M : ℕ} : ∀ {ps : List (ℕ × ℕ)}, (∀ p ∈ ps, p.1 < M ∧ p.2 < M) →
    ∀ x ∈ codeDigits ps, x < M
  | [], _, _, h => nomatch h
  | p :: ps, hps, x, hx => by
    have hp := hps p List.mem_cons_self
    rw [codeDigits, List.mem_cons, List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    exacts [hp.1, hp.2, lt_of_mem_codeDigits (fun q hq ↦ hps q (List.mem_cons_of_mem _ hq)) x hx]

theorem codeDigits_inj : ∀ {ps qs : List (ℕ × ℕ)}, codeDigits ps = codeDigits qs → ps = qs
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | p :: ps, q :: qs, h => by
    simp only [codeDigits, List.cons.injEq] at h
    rw [Prod.ext h.1 h.2.1, codeDigits_inj h.2.2]

/-- Lists split at a separator neither holds are split alike. -/
theorem append_sep_inj {s : ℕ} : ∀ {xs xs' ys ys' : List ℕ}, s ∉ xs → s ∉ xs' →
    xs ++ s :: ys = xs' ++ s :: ys' → xs = xs' ∧ ys = ys'
  | [], [], _, _, _, _, h => ⟨rfl, (List.cons.inj h).2⟩
  | [], x :: _, _, _, _, h', h => absurd (List.cons.inj h).1 fun hx ↦ h' (hx ▸ List.mem_cons_self)
  | x :: _, [], _, _, h', _, h => absurd (List.cons.inj h).1.symm fun hx ↦
      h' (hx ▸ List.mem_cons_self)
  | x :: xs, x' :: xs', _, _, h1, h2, h => by
    obtain ⟨rfl, h'⟩ := List.cons.inj h
    obtain ⟨rfl, rfl⟩ := append_sep_inj (fun hs ↦ h1 (List.mem_cons_of_mem _ hs))
      (fun hs ↦ h2 (List.mem_cons_of_mem _ hs)) h'
    exact ⟨rfl, rfl⟩

/-- **Keys the map tells apart are told apart.** -/
theorem callAddr_inj {k k' : CallKey} (hk : KeyOk k) (hk' : KeyOk k') :
    callAddr k = callAddr k' ↔ k = k' := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hdig : ∀ {k : CallKey}, KeyOk k → ∀ x ∈ keyDigits k, x < 2 ^ 64 + 1 := by
    intro k hk x hx
    rw [keyDigits, List.mem_cons, List.mem_append, List.mem_cons] at hx
    have hl := lt_of_mem_codeDigits (M := 2 ^ 64) (ps := k.2.1)
      fun p hp ↦ hk.2 p (List.mem_append_left _ hp)
    have hr := lt_of_mem_codeDigits (M := 2 ^ 64) (ps := k.2.2)
      fun p hp ↦ hk.2 p (List.mem_append_right _ hp)
    rcases hx with rfl | hx | rfl | hx
    · exact hk.1.trans (by omega)
    · exact (hl x hx).trans (by omega)
    · exact Nat.lt_succ_self _
    · exact (hr x hx).trans (by omega)
  have hsep : ∀ {ps : List (ℕ × ℕ)}, (∀ p ∈ ps, p.1 < 2 ^ 64 ∧ p.2 < 2 ^ 64) →
      keySep ∉ codeDigits ps := fun hps hs ↦ by
    have := lt_of_mem_codeDigits hps _ hs
    rw [keySep] at this
    omega
  rw [callAddr, callAddr, tagKey_inj (by omega) (by omega)] at h
  have h := packDigits_inj (by omega) (hdig hk) (hdig hk') h.2
  rw [keyDigits, keyDigits, List.cons.injEq] at h
  obtain ⟨h1, h⟩ := h
  obtain ⟨h2, h3⟩ := append_sep_inj (hsep fun p hp ↦ hk.2 p (List.mem_append_left _ hp))
    (hsep fun p hp ↦ hk'.2 p (List.mem_append_left _ hp)) h
  obtain ⟨j, a, r⟩ := k
  obtain ⟨j', a', r'⟩ := k'
  dsimp only at h1 h2 h3
  rw [h1, codeDigits_inj h2, codeDigits_inj h3]

/-- The frame the entry map holds at key `k`, if any (stored as its lane, plus one). -/
def emGet (d : D) (k : CallKey) : Option K :=
  match get d (callAddr k) with
  | 0 => none
  | c + 1 => some (K.ofLane (UInt64.ofNat c))

/-- The entry map with the frame `fp` at key `k`. -/
def emSet (d : D) (k : CallKey) (fp : K) : D := set d (callAddr k) (laneCode fp + 1)

theorem emGet_emSet (d : D) {k k' : CallKey} (hk : KeyOk k) (hk' : KeyOk k') (fp : K) :
    emGet (emSet d k fp) k' = if k = k' then some fp else emGet d k' := by
  rw [emSet, emGet, get_set]
  by_cases hkk : k = k'
  · rw [ite_eq_left ((callAddr_inj hk hk').mpr hkk), ite_eq_left hkk]
    simp [laneCode]
  · rw [ite_eq_right (mt (callAddr_inj hk hk').mp hkk), ite_eq_right hkk, emGet]

/-- **The law of a map filed into if absent**: `fp` at `k₀` if the map holds nothing there and
`b` holds (`b` tested only then). -/
theorem emGet_fileIf (d : D) {k₀ k : CallKey} (hk₀ : KeyOk k₀) (hk : KeyOk k) (b : Bool)
    (fp : K) :
    emGet (if (emGet d k₀).isSome then d else if b then emSet d k₀ fp else d) k =
      (emGet d k).or (if (b && decide (k₀ = k)) = true then some fp else none) := by
  by_cases he : k₀ = k
  · subst he
    by_cases hs : (emGet d k₀).isSome
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
      rw [ite_eq_left hs, hv]
      rfl
    · have hn := Option.not_isSome_iff_eq_none.mp hs
      rw [ite_eq_right hs]
      cases b <;> simp [hn, emGet_emSet d hk₀ hk₀]
  · simp only [he, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Option.or_none]
    split
    · rfl
    · split
      · rw [emGet_emSet d hk₀ hk, ite_eq_right he]
      · rfl

theorem emGet_empty (k : CallKey) : emGet (empty : D) k = none := by
  rw [emGet, get_empty]

/-- The lane table's fill leaves the entry map empty. -/
theorem emGet_fillLanes (n : ℕ) (x : K) (i : ℕ) (k : CallKey) :
    emGet (fillLanes n (empty : D) x i) k = none := by
  rw [emGet, callAddr, get_fillLanes (by omega) (by omega), get_empty]

/-- The entry map's writes keep the lane table. -/
theorem LanesOK.emSet {d : D} {N : ℕ} (hd : LanesOK d N) (k : CallKey) (fp : K) :
    LanesOK (emSet d k fp) N := by
  intro x c
  rw [DecodeR.emSet, get_set, ite_eq_right (by
    rw [callAddr, laneKey, tagKey_inj (by omega) (by omega)]; omega)]
  exact hd x c

theorem LanesOK.fileIf {d : D} {N : ℕ} (hd : LanesOK d N) (k : CallKey) (b : Bool) (fp : K) :
    LanesOK (if (emGet d k).isSome then d else if b then DecodeR.emSet d k fp else d) N := by
  split
  · exact hd
  · split
    · exact hd.emSet _ _
    · exact hd

/-- A call's key is one the map tells apart, its callee's index below `2^64`. -/
theorem keyOk_callKey {j : ℕ} (hj : j < 2 ^ 64) (args rets : List E) :
    KeyOk (callKey j args rets) := by
  refine ⟨hj, fun p hp ↦ ?_⟩
  simp only [callKey, List.mem_append, List.mem_map] at hp
  obtain ⟨w, -, rfl⟩ | ⟨w, -, rfl⟩ := hp <;>
    exact ⟨UInt64.toNat_lt_size _, UInt64.toNat_lt_size _⟩

end

end LeanVM.Guest.DecodeR
