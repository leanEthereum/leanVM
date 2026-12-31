module

public import Spec.LeanIsa
public import LeanVM.Protocol.Keccak.Bits
public import LeanVM.Protocol.Extraction.AS.Fast.Keys
import LeanVM.Semantics.KeccakBytes
import LeanVM.Facts.KeccakWords
import LeanVM.ToMathlib.Array
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Keccak-f and a `KECCAK` step's words, without array updates

The statement writes ρπ and ι as updates of a vector, and reads and writes a `KECCAK`'s words
through their bytes (`keccakInput`, `keccakWritten`). Here:

* each round step is one `Vector.ofFn`: ρπ reads lane `j`'s source and rotation from two arrays
  (`piTable`, `rhoTable`), ι is folded into χ; `keccakFD piTable rhoTable keccakRC = keccakF1600`
  (`keccakFD_eq`; the constant tables are arguments, built once by the caller);
* bytes are one number (`bytesNum`), whose runs are shifts and remainders: the message words are
  packed into the rate's number, a limb at a time (`rateNumD`), of which the input's lanes are read
  (`keccakInputD_eq`), and the words written are runs of the output's number (`writtenD_eq`).
-/

namespace LeanVM.Extraction.AS.Direct

open LeanVM.Parameters LeanVM.Semantics LeanVM.Semantics.Keccak
open LeanVM.Protocol.KeccakGkr (piInv)
open LeanVM.Protocol.KeccakHash (wordBytes littleEndianLane)

@[expose] public section

theorem lane_eq_getElem (a : KeccakState) {i : ℕ} (hi : i < 25) : Keccak.lane a i = a[i] := by
  simp [Keccak.lane, Array.getD, hi]

/-- θ. -/
def thetaD (a : KeccakState) : KeccakState :=
  let c : Vector UInt64 5 := Vector.ofFn fun x ↦
    lane a x ^^^ lane a (x + 5) ^^^ lane a (x + 10) ^^^ lane a (x + 15) ^^^ lane a (x + 20)
  Vector.ofFn fun i ↦
    lane a i ^^^ c.toArray.getD ((i.val + 4) % 5) 0 ^^^ rot (c.toArray.getD ((i.val + 1) % 5) 0) 1

/-- Lane `j`'s source under π, `piInv j`. -/
def piTable : Array ℕ := Array.ofFn (n := 25) fun j ↦ piInv j

/-- Lane `j`'s rotation, its source's (`keccakRho`). -/
def rhoTable : Array ℕ := Array.ofFn (n := 25) fun j ↦ keccakRho.getD (piInv j) 0

/-- ρ and π: lane `j` is lane `pi[j]` rotated by `rho[j]` (`piTable`, `rhoTable`). -/
def rhoPiD (pi rho : Array ℕ) (t : KeccakState) : KeccakState :=
  Vector.ofFn fun j ↦ rot (lane t (pi.getD j 0)) (rho.getD j 0)

/-- χ, then ι on lane `0`. -/
def chiIotaD (b : KeccakState) (rc : UInt64) : KeccakState :=
  Vector.ofFn fun i ↦
    lane b i ^^^ (~~~ lane b (i.val - i.val % 5 + (i.val + 1) % 5) &&&
      lane b (i.val - i.val % 5 + (i.val + 2) % 5)) ^^^ (if i.val = 0 then rc else 0)

/-- `Keccak.round`, each step one `Vector.ofFn`. -/
def keccakRoundD (pi rho : Array ℕ) (a : KeccakState) (rc : UInt64) : KeccakState :=
  chiIotaD (rhoPiD pi rho (thetaD a)) rc

/-- Keccak-f[1600] by `keccakRoundD`, the round constants `rcs` (`keccakRC`) given. -/
def keccakFD (pi rho : Array ℕ) : List UInt64 → KeccakState → KeccakState
  | [], a => a
  | rc :: rcs, a => keccakFD pi rho rcs (keccakRoundD pi rho a rc)

/-- Entry `j` after writes `f i` at `σ i`, for `i` of `l` in turn: the last write there. -/
private theorem getElem_foldl_set {n : ℕ} (σ : ℕ → ℕ) (f : ℕ → UInt64) : ∀ (l : List ℕ)
    (b : Vector UInt64 n) (j : ℕ) (hj : j < n),
    (l.foldl (fun b i ↦ b.setIfInBounds (σ i) (f i)) b)[j] =
      ((l.reverse.find? fun i ↦ σ i = j).map f).getD b[j]
  | [], b, j, hj => rfl
  | i :: l, b, j, hj => by
    rw [List.foldl_cons, getElem_foldl_set σ f l _ j hj, List.reverse_cons, List.find?_append,
      Vector.getElem_setIfInBounds]
    cases l.reverse.find? (fun i ↦ σ i = j) with
    | some _ => rfl
    | none => by_cases h : σ i = j <;> simp [h]

private theorem find_keccakPi : ∀ j < 25,
    ((List.range 25).reverse.find? fun i ↦ keccakPi i = j) = some (piInv j) := by
  decide

theorem rhoPiD_eq (t : KeccakState) : rhoPiD piTable rhoTable t =
    (List.range 25).foldl (fun b i ↦ b.setIfInBounds (keccakPi i)
      (rot (lane t i) (keccakRho.getD i 0))) (Vector.replicate 25 0) := by
  ext j hj
  rw [getElem_foldl_set (fun i ↦ keccakPi i) (fun i ↦ rot (lane t i) (keccakRho.getD i 0)) _ _ j hj,
    find_keccakPi j hj, rhoPiD, Vector.getElem_ofFn, piTable, rhoTable, Array.getD_ofFn _ hj,
    Array.getD_ofFn _ hj]
  rfl

theorem chiIotaD_eq (b : KeccakState) (rc : UInt64) : chiIotaD b rc =
    let a : KeccakState := Vector.ofFn fun i ↦
      lane b i ^^^ (~~~ lane b (i.val - i.val % 5 + (i.val + 1) % 5) &&&
        lane b (i.val - i.val % 5 + (i.val + 2) % 5))
    a.setIfInBounds 0 (lane a 0 ^^^ rc) := by
  ext i hi
  rw [chiIotaD, Vector.getElem_ofFn, Vector.getElem_setIfInBounds]
  by_cases h : i = 0
  · subst h
    simp [lane_eq_getElem _ (show 0 < 25 by decide)]
  · simp [h, Ne.symm h]

theorem keccakRoundD_eq (a : KeccakState) (rc : UInt64) :
    keccakRoundD piTable rhoTable a rc = Keccak.round a rc := by
  rw [keccakRoundD, chiIotaD_eq, rhoPiD_eq]
  rfl

theorem keccakFD_foldl : ∀ (rcs : List UInt64) (a : KeccakState),
    keccakFD piTable rhoTable rcs a = rcs.foldl Keccak.round a
  | [], a => by rw [keccakFD, List.foldl_nil]
  | rc :: rcs, a => by rw [keccakFD, List.foldl_cons, keccakRoundD_eq, keccakFD_foldl]

theorem keccakFD_eq (a : KeccakState) : keccakFD piTable rhoTable keccakRC a = keccakF1600 a := by
  rw [keccakFD_foldl, keccakF1600]

/-! ## Bytes as a number -/

/-- Bytes as one number, the first lowest: `Σ bᵢ·2^(8 i)`. -/
def bytesNum : List UInt8 → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 ^ 8 * bytesNum bs

theorem bytesNum_lt : ∀ l : List UInt8, bytesNum l < 2 ^ (8 * l.length)
  | [] => Nat.one_pos
  | b :: l => by
    have h := bytesNum_lt l
    have hb := b.toNat_lt
    rw [bytesNum, List.length_cons, Nat.mul_succ, Nat.pow_add]
    omega

theorem bytesNum_append : ∀ l l' : List UInt8,
    bytesNum (l ++ l') = bytesNum l + 2 ^ (8 * l.length) * bytesNum l'
  | [], l' => by simp [bytesNum]
  | b :: l, l' => by
    rw [List.cons_append, bytesNum, bytesNum, bytesNum_append l l', List.length_cons,
      Nat.mul_succ, Nat.pow_add]
    ring

theorem bytesNum_drop (l : List UInt8) (n : ℕ) :
    bytesNum (l.drop n) = bytesNum l >>> (8 * n) := by
  rcases Nat.lt_or_ge l.length n with h | h
  · rw [List.drop_eq_nil_of_le h.le, bytesNum, Nat.shiftRight_eq_div_pow,
      Nat.div_eq_of_lt ((bytesNum_lt l).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]
  · conv_rhs => rw [← List.take_append_drop n l, bytesNum_append, List.length_take_of_le h]
    have ht := bytesNum_lt (l.take n)
    rw [List.length_take_of_le h] at ht
    rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt ht, Nat.zero_add]

theorem bytesNum_take (l : List UInt8) (n : ℕ) :
    bytesNum (l.take n) = bytesNum l % 2 ^ (8 * n) := by
  rcases Nat.lt_or_ge l.length n with h | h
  · rw [List.take_of_length_le h.le,
      Nat.mod_eq_of_lt ((bytesNum_lt l).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]
  · conv_rhs => rw [← List.take_append_drop n l, bytesNum_append, List.length_take_of_le h]
    have ht := bytesNum_lt (l.take n)
    rw [List.length_take_of_le h] at ht
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]

/-- Bytes are zero exactly when their number is. -/
theorem bytesNum_eq_zero : ∀ l : List UInt8, l.all (· == 0) = true ↔ bytesNum l = 0
  | [] => by simp [bytesNum]
  | b :: l => by
    rw [List.all_cons, Bool.and_eq_true, bytesNum_eq_zero l, beq_iff_eq, bytesNum,
      ← UInt8.toNat_inj, UInt8.toNat_zero]
    omega

/-- Byte `k`, off the number. -/
theorem bytesNum_getD (l : List UInt8) (k : ℕ) :
    bytesNum l >>> (8 * k) % 256 = (l.getD k 0).toNat := by
  rw [← bytesNum_drop, List.getD_eq_getElem?_getD, ← List.head?_drop]
  cases l.drop k with
  | nil => rfl
  | cons b l =>
    have := b.toNat_lt
    simp only [bytesNum, List.head?_cons, Option.getD_some]
    omega

theorem bytesNum_wordBytes (w : UInt64) : bytesNum (wordBytes w) = w.toNat := by
  have hw := w.toNat_lt
  have h (k : ℕ) (hk : k < 8) := byteOf_toNat w k hk
  rw [wordBytes_eq_map]
  simp only [List.range, List.range.loop, List.map_cons, List.map_nil, bytesNum,
    h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num),
    h 4 (by norm_num), h 5 (by norm_num), h 6 (by norm_num), h 7 (by norm_num)]
  omega

/-- Words' bytes are the packed words. -/
theorem bytesNum_flatMap_wordBytes : ∀ ws : List UInt64,
    bytesNum (ws.flatMap wordBytes) = packLanes ws
  | [] => rfl
  | w :: ws => by
    rw [List.flatMap_cons, bytesNum_append, bytesNum_wordBytes, bytesNum_flatMap_wordBytes ws,
      packLanes, show (wordBytes w).length = 8 from rfl]

/-- **A lane read from bytes**, off their number. -/
theorem littleEndianLane_eq_laneOf (bs : List UInt8) (i : ℕ) :
    littleEndianLane bs i = laneOf (bytesNum bs) i := by
  have h0 : littleEndianLane bs i = littleEndianLane (bs.drop (8 * i)) 0 := by
    simp only [littleEndianLane, List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.mul_zero,
      Nat.zero_add]
  rw [h0]
  refine eq_of_bytes fun k hk ↦ UInt8.toNat_inj.mp ?_
  rw [byteOf_littleEndianLane _ hk, ← bytesNum_getD, bytesNum_drop, byteOf_toNat _ _ hk, laneOf,
    UInt64.toNat_ofNat', ← Nat.mul_assoc, Nat.shiftRight_eq_div_pow]
  generalize bytesNum bs >>> (8 * 8 * i) = n
  interval_cases k <;> omega

/-- A state's bytes, as a number, are the packed state. -/
theorem bytesNum_stateBytes (s : KeccakState) : bytesNum (stateBytes s) = packState s := by
  have h : s.toList = (List.range 25).map (Keccak.lane s) :=
    List.ext_getElem (by simp) fun i h1 h2 ↦ by
      rw [Vector.getElem_toList, List.getElem_map, List.getElem_range,
        lane_eq_getElem s (by simpa using h2)]
  rw [packState, h, ← bytesNum_flatMap_wordBytes, List.flatMap_map]
  rfl

/-! ## A layout's limbs -/

/-- Limb `i` of a word that holds `[a, b)`. -/
def cutD (a b i : ℕ) : Option (ℕ × ℕ) := some (min (a + 8 * i) b, min (a + 8 * i + 8) b)

/-- `KeccakLayout.limb`, a layout at a time. -/
def limbRangeD (l : KeccakLayout) (c i : ℕ) : Option (ℕ × ℕ) :=
  match l with
  | .even => if c = 8 then if i = 1 then none else cutD 128 136 i else cutD (16 * c) (16 * c + 16) i
  | .odd =>
    if c = 0 then if i = 0 then none else if i = 1 then some (0, 8) else some (8, 8)
    else cutD (16 * c - 8) (16 * c + 8) i
  | .head =>
    if c = 0 then cutD 0 16 i else if c = 1 then cutD 16 34 i else if c = 2 then cutD 34 42 i
    else cutD (min (42 + 20 * (c - 3)) 136) (min (62 + 20 * (c - 3)) 136) i
  | .packed p =>
    let s := 2 + 4 * p.val
    if c = 0 then cutD 0 s i else cutD (min (s + 20 * (c - 1)) 136) (min (s + 20 * c) 136) i

theorem limbRangeD_eq (l : KeccakLayout) (c : Fin 9) (i : Fin 3) :
    limbRangeD l c i = l.limb c i := by
  revert c i
  cases l with
  | packed p => revert p; decide
  | _ => decide

/-- A limb holds at most eight bytes. -/
theorem limb_len_le (l : KeccakLayout) (c : Fin 9) (i : Fin 3) :
    ∀ r ∈ l.limb c i, r.2 - r.1 ≤ 8 := by
  revert c i
  cases l with
  | packed p => revert p; decide
  | _ => decide

/-! ## The input -/

/-- The number `n` of the bytes after a limb `x` that holds the bytes `r`, then the limb's bytes
before them: `none` if the limb is not zero beyond, a fill limb (`r = none`) adding none. -/
def pushLimbD (r : Option (ℕ × ℕ)) (x : K) (n : Option ℕ) : Option ℕ :=
  match n with
  | none => none
  | some n =>
    match r with
    | none => some n
    | some r =>
      if x.lane.toNat < 2 ^ (8 * (r.2 - r.1)) then some (x.lane.toNat + 2 ^ (8 * (r.2 - r.1)) * n)
      else none

/-- The number of the bytes of the rate that the message words `cs` hold in a layout, `none` if a
word is not as the layout says. -/
def rateNumD (l : KeccakLayout) (cells : Fin 13 → E) : List (Fin 9) → Option ℕ
  | [] => some 0
  | c :: cs =>
    let w := cells (c.castLE (by decide))
    pushLimbD (limbRangeD l c.val 0) (w.limb 0) (pushLimbD (limbRangeD l c.val 1) (w.limb 1)
      (pushLimbD (limbRangeD l c.val 2) (w.limb 2) (rateNumD l cells cs)))

/-- The cell and the limb holding lane `17 ≤ l`. -/
def capCellD (l : Fin 25) : Fin 13 := ⟨9 + (l.val - 17) / 2, by omega⟩

def capLimbD (l : Fin 25) : Fin 3 := ⟨if l.val % 2 = 1 then 0 else 1, by split <;> omega⟩

/-- **`keccakInput`, off the rate's number**: the message words `cs`, every one, packed
(`rateNumD`), the capacity words' limbs `2` zero; then a lane of the rate is the number's
(`laneOf`), one of the capacity its cell's limb. -/
def keccakInputD (l : KeccakLayout) (cells : Fin 13 → E) (cs : List (Fin 9)) :
    Option KeccakState :=
  match rateNumD l cells cs with
  | some n =>
    if (cells 9).limb 2 = 0 ∧ (cells 10).limb 2 = 0 ∧ (cells 11).limb 2 = 0 ∧
        (cells 12).limb 2 = 0 then
      some (Vector.ofFn fun l : Fin 25 ↦
        if l.val < 17 then laneOf n l.val else ((cells (capCellD l)).limb (capLimbD l)).lane)
    else none
  | none => none

/-- A guard, then `x`: `x` if the guard holds. -/
theorem guard_bind {p : Prop} [Decidable p] {α : Type} (x : Option α) :
    ((guard p : Option Unit).bind fun _ ↦ x) = if p then x else none := by
  unfold guard
  split <;> rfl

/-- Whether a limb is zero beyond the bytes `r` that it holds (`KeccakLayout.holds`). -/
def limbHolds (r : Option (ℕ × ℕ)) (x : K) : Bool :=
  match r with
  | some (a, b) => ((K.toBytes x).drop (b - a)).all (· == 0)
  | none => true

/-- The bytes `r` a limb holds (`KeccakLayout.rate`). -/
def limbBytes (r : Option (ℕ × ℕ)) (x : K) : List UInt8 :=
  match r with
  | some (a, b) => (K.toBytes x).take (b - a)
  | none => []

private theorem pushLimbD_none (r : Option (ℕ × ℕ)) (x : K) : pushLimbD r x none = none := rfl

private theorem pushLimbD_some {r : Option (ℕ × ℕ)} (hr : ∀ r' ∈ r, r'.2 - r'.1 ≤ 8) (x : K)
    (bs : List UInt8) : pushLimbD r x (some (bytesNum bs)) =
      if limbHolds r x then some (bytesNum (limbBytes r x ++ bs)) else none := by
  rcases r with _ | ⟨a, b⟩
  · rfl
  have hn : b - a ≤ 8 := hr (a, b) rfl
  have hx : bytesNum (K.toBytes x) = x.lane.toNat := bytesNum_wordBytes _
  have hl : (K.toBytes x).length = 8 := rfl
  have hc : limbHolds (some (a, b)) x = true ↔ x.lane.toNat < 2 ^ (8 * (b - a)) := by
    rw [limbHolds, bytesNum_eq_zero, bytesNum_drop, hx, Nat.shiftRight_eq_div_pow,
      Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)]
  simp only [pushLimbD]
  by_cases h : x.lane.toNat < 2 ^ (8 * (b - a))
  · rw [ite_eq_left h, ite_eq_left (hc.mpr h), limbBytes, bytesNum_append, bytesNum_take, hx,
      Nat.mod_eq_of_lt h, List.length_take_of_le (by omega)]
  · rw [ite_eq_right h, ite_eq_right (mt hc.mp h)]

/-- **The message words, packed**: the number of the bytes they hold, if each is as its layout
says. -/
theorem rateNumD_eq (l : KeccakLayout) (cells : Fin 13 → E) : ∀ cs : List (Fin 9),
    rateNumD l cells cs =
      if cs.all fun c : Fin 9 ↦ (List.finRange 3).all fun i : Fin 3 ↦
          limbHolds (l.limb c i) ((cells (c.castLE (by decide))).limb i) then
        some (bytesNum (cs.flatMap fun c : Fin 9 ↦ (List.finRange 3).flatMap fun i : Fin 3 ↦
          limbBytes (l.limb c i) ((cells (c.castLE (by decide))).limb i)))
      else none
  | [] => rfl
  | c :: cs => by
    have h3 : List.finRange 3 = [0, 1, 2] := rfl
    have e0 : limbRangeD l c 0 = l.limb c ((0 : Fin 3) : ℕ) := limbRangeD_eq l c 0
    have e1 : limbRangeD l c 1 = l.limb c ((1 : Fin 3) : ℕ) := limbRangeD_eq l c 1
    have e2 : limbRangeD l c 2 = l.limb c ((2 : Fin 3) : ℕ) := limbRangeD_eq l c 2
    have p0 := @pushLimbD_some (l.limb c ((0 : Fin 3) : ℕ)) (limb_len_le l c 0)
    have p1 := @pushLimbD_some (l.limb c ((1 : Fin 3) : ℕ)) (limb_len_le l c 1)
    have p2 := @pushLimbD_some (l.limb c ((2 : Fin 3) : ℕ)) (limb_len_le l c 2)
    rw [rateNumD, rateNumD_eq l cells cs]
    simp only [e0, e1, e2, List.all_cons, List.flatMap_cons, h3, List.all_nil, Bool.and_true,
      List.flatMap_nil, List.append_nil, List.append_assoc]
    generalize (cs.all _) = q
    cases q
    · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, pushLimbD_none]
    by_cases h0 : limbHolds (l.limb c ((0 : Fin 3) : ℕ)) ((cells (c.castLE (by decide))).limb 0) = true <;>
      by_cases h1 : limbHolds (l.limb c ((1 : Fin 3) : ℕ)) ((cells (c.castLE (by decide))).limb 1) = true <;>
      by_cases h2 : limbHolds (l.limb c ((2 : Fin 3) : ℕ)) ((cells (c.castLE (by decide))).limb 2) = true <;>
      simp only [h0, h1, h2, p0, p1, p2, pushLimbD_none, Bool.and_true, Bool.and_false,
        Bool.and_self, Bool.false_eq_true, ↓reduceIte]

/-- **`keccakInputD` is `keccakInput`.** -/
theorem keccakInputD_eq (l : KeccakLayout) (cells : Fin 13 → E) :
    keccakInputD l cells (List.finRange 9) = keccakInput l cells := by
  have hcap : (∀ k : Fin 4, (cells (Fin.natAdd 9 k)).limb 2 = 0) ↔
      (cells 9).limb 2 = 0 ∧ (cells 10).limb 2 = 0 ∧ (cells 11).limb 2 = 0 ∧
        (cells 12).limb 2 = 0 :=
    ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun h k ↦ match k with
      | 0 => h.1 | 1 => h.2.1 | 2 => h.2.2.1 | 3 => h.2.2.2⟩
  rw [keccakInputD, rateNumD_eq]
  simp only [keccakInput, Option.bind_eq_bind, guard_bind, Option.pure_def, hcap]
  change (match (if l.holds (fun c ↦ cells (c.castLE (by decide))) = true then
      some (bytesNum (l.rate fun c ↦ cells (c.castLE (by decide)))) else none) with
    | some n => _
    | none => none) = _
  by_cases hh : l.holds (fun c ↦ cells (c.castLE (by decide))) = true
  swap
  · simp only [hh, Bool.false_eq_true, false_and, ↓reduceIte]
  simp only [hh, true_and, ↓reduceIte]
  refine ite_congr rfl (fun _ ↦ congrArg some ?_) fun _ ↦ rfl
  refine congrArg Vector.ofFn (funext fun i ↦ ?_)
  by_cases hi : i.val < 17
  · simp only [hi, ↓reduceIte, littleEndianLane_eq_laneOf]
  · simp only [hi, ↓reduceIte]
    rw [show capCellD i = Fin.natAdd 9 (Fin.ofNat 4 ((i.val - 17) / 2)) from Fin.ext (by
        simp only [capCellD, Fin.natAdd, Fin.ofNat]; omega),
      show capLimbD i = if i.val % 2 = 1 then 0 else 1 by
        unfold capLimbD; split_ifs <;> rfl]

/-! ## The output -/

/-- Bytes `[a, b)` of the number `n` in a limb, at most eight. -/
def limbNumD (n a b : ℕ) : K := K.ofLane (UInt64.ofNat ((n >>> (8 * a)) % 2 ^ (8 * (b - a))))

theorem limbNumD_eq (bytes : List UInt8) (a b : ℕ) :
    limbNumD (bytesNum bytes) a b = limbOfBytes bytes a b := by
  rw [limbNumD, limbOfBytes, littleEndianLane_eq_laneOf, List.drop_take, bytesNum_take,
    bytesNum_drop, laneOf, Nat.mul_zero, Nat.shiftRight_zero]

/-- `wordOfBytes`, off the bytes' number. -/
def wordNumD (n a b : ℕ) : E := E.ofLimbs (limbNumD n a b) (limbNumD n (a + 8) b) (limbNumD n (a + 16) b)

/-- A limb holding the bytes `r`, off the bytes' number; a fill limb is zero. -/
def holdNumD (n : ℕ) (r : Option (ℕ × ℕ)) : K :=
  match r with
  | some r => limbNumD n r.1 r.2
  | none => 0

/-- Word `k` that a write mode writes (`keccakWritten`) of the output `s`, `n` its number
(`packState`). -/
def writtenD (write : KeccakWrite) (s : KeccakState) (n k : ℕ) : E :=
  match write with
  | .state out =>
    if k < 9 then
      E.ofLimbs (holdNumD n (limbRangeD out.layout k 0)) (holdNumD n (limbRangeD out.layout k 1))
        (holdNumD n (limbRangeD out.layout k 2))
    else capacityWord s (k - 9)
  | .two => wordNumD n (16 * k) (16 * k + 16)
  | .value => wordNumD n 0 keccakValueBytes
  | .cut p => if k = 0 then wordNumD n 0 (packOffset p) else wordNumD n (packOffset p) keccakValueBytes

/-- **`writtenD` is `keccakWritten`**, word by word. -/
theorem writtenD_eq (write : KeccakWrite) (s : KeccakState) {k : ℕ} (hk : k < write.words) :
    writtenD write s (packState s) k = (keccakWritten write s).getD k 0 := by
  have hw : ∀ a b, wordNumD (packState s) a b = wordOfBytes (stateBytes s) a b := fun a b ↦ by
    simp only [wordNumD, wordOfBytes, ← bytesNum_stateBytes, limbNumD_eq]
  cases write with
  | state out =>
    have hk13 : k < 13 := hk
    have hlen : ((List.range 9).map (out.layout.word (stateBytes s))).length = 9 := by simp
    simp only [writtenD, keccakWritten]
    split_ifs with h9
    · have hh : ∀ i : Fin 3, holdNumD (packState s) (limbRangeD out.layout k i) =
          match out.layout.limb k i with
          | some (a, b) => limbOfBytes (stateBytes s) a b
          | none => 0 := fun i ↦ by
        rw [show limbRangeD out.layout k i = out.layout.limb k i from
          limbRangeD_eq out.layout ⟨k, h9⟩ i]
        rcases out.layout.limb k i with _ | ⟨a, b⟩
        · rfl
        · rw [holdNumD, ← bytesNum_stateBytes, limbNumD_eq]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), List.getElem?_map,
        List.getElem?_range h9]
      exact congr (congr (congrArg E.ofLimbs (hh 0)) (hh 1)) (hh 2)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen,
        List.getElem?_map, List.getElem?_range (by omega)]
      rfl
  | two =>
    have hk2 : k < 2 := hk
    interval_cases k <;> exact hw _ _
  | value =>
    have hk1 : k < 1 := hk
    interval_cases k
    exact hw _ _
  | cut p =>
    have hk2 : k < 2 := hk
    interval_cases k <;> exact hw _ _

end

end LeanVM.Extraction.AS.Direct
