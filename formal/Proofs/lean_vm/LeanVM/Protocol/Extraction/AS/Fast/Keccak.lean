module

public import Spec.LeanIsa
public import LeanVM.Protocol.Keccak.Bits
public import LeanVM.Protocol.Extraction.AS.Fast.Keys
import LeanVM.Semantics.KeccakBytes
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
* bytes are one number (`bytesNum`), whose runs are shifts and remainders: the words read are packed
  into the input's (`packWordsD`), of which its lanes are read (`keccakInputD_eq`), and the words
  written are runs of the output's (`keccakWritten_eq`).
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

/-! ## Words as numbers -/

/-- A word as a number, its limb `0` lowest: that of its bytes (`bytesNum_toBytes`). -/
def wordNumD (x : E) : ℕ :=
  (x.limb 0).lane.toNat + 2 ^ 64 * ((x.limb 1).lane.toNat + 2 ^ 64 * (x.limb 2).lane.toNat)

theorem bytesNum_toBytes (x : E) : bytesNum x.toBytes = wordNumD x := by
  have h8 : ∀ a : K, (K.toBytes a).length = 8 := fun _ ↦ rfl
  simp only [E.toBytes, bytesNum_append, List.length_append, h8, K.toBytes, bytesNum_wordBytes,
    wordNumD]
  ring

/-- The word that holds the bytes `r = [a, b)` of the number `n`. -/
def rangeWordD (n : ℕ) (r : ℕ × ℕ) : E :=
  let x := (n >>> (8 * r.1)) % 2 ^ (8 * (r.2 - r.1))
  E.ofLimbs (K.ofLane (laneOf x 0)) (K.ofLane (laneOf x 1)) (K.ofLane (laneOf x 2))

theorem rangeWordD_eq (bytes : List UInt8) (r : ℕ × ℕ) :
    rangeWordD (bytesNum bytes) r = wordOfBytes bytes r.1 r.2 := by
  simp only [rangeWordD, wordOfBytes, littleEndianLane_eq_laneOf, List.drop_take, bytesNum_take,
    bytesNum_drop]

/-! ## The input -/

/-- The number of the bytes that the words `cs` hold in a layout, one word after the other: `none`
if a word is not zero beyond the bytes it holds. -/
def packWordsD (read : KeccakLayout) (cells : Fin 13 → E) : List (Fin 13) → Option ℕ
  | [] => some 0
  | c :: cs =>
    match packWordsD read cells cs with
    | some n =>
      let r := read.range c.val
      let w := 2 ^ (8 * (r.2 - r.1))
      let x := wordNumD (cells c)
      if x < w then some (x + w * n) else none
    | none => none

/-- **`keccakInput`, off the words' number**: the words `cs`, every one, packed (`packWordsD`),
then the number's lanes. -/
def keccakInputD (read : KeccakLayout) (cells : Fin 13 → E) (cs : List (Fin 13)) :
    Option KeccakState :=
  match packWordsD read cells cs with
  | some n => some (unpackState n)
  | none => none

/-- A guard, then `x`: `x` if the guard holds. -/
theorem guard_bind {p : Prop} [Decidable p] {α : Type} (x : Option α) :
    ((guard p : Option Unit).bind fun _ ↦ x) = if p then x else none := by
  unfold guard
  split <;> rfl

/-- A word holds at most its `24` bytes. -/
theorem range_len_le (l : KeccakLayout) (c : Fin 13) : (l.range c).2 - (l.range c).1 ≤ 24 := by
  revert c
  cases l with
  | packed p => revert p; decide
  | _ => decide

/-- **The words, packed**: the number of the bytes they hold, if each is zero beyond them. -/
theorem packWordsD_eq (read : KeccakLayout) (cells : Fin 13 → E) : ∀ cs : List (Fin 13),
    packWordsD read cells cs =
      if ∀ c ∈ cs, ((cells c).toBytes.drop ((read.range c).2 - (read.range c).1)).all (· == 0) =
          true then
        some (bytesNum (cs.flatMap fun c ↦
          (cells c).toBytes.take ((read.range c).2 - (read.range c).1)))
      else none
  | [] => by simp [packWordsD, bytesNum]
  | c :: cs => by
    have hn := range_len_le read c
    have hl : (cells c).toBytes.length = 24 := rfl
    rw [packWordsD, packWordsD_eq read cells cs]
    generalize (read.range c).2 - (read.range c).1 = n at *
    have hc : ((cells c).toBytes.drop n).all (· == 0) = true ↔
        wordNumD (cells c) < 2 ^ (8 * n) := by
      rw [bytesNum_eq_zero, bytesNum_drop, bytesNum_toBytes, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)]
    rw [List.forall_mem_cons, hc]
    by_cases hcs : ∀ c ∈ cs, ((cells c).toBytes.drop
        ((read.range c).2 - (read.range c).1)).all (· == 0) = true
    · rw [ite_eq_left hcs]
      by_cases hx : wordNumD (cells c) < 2 ^ (8 * n)
      · simp only [hx, hcs, true_and, ↓reduceIte, implies_true, List.flatMap_cons, bytesNum_append,
          bytesNum_take, bytesNum_toBytes, Nat.mod_eq_of_lt hx, List.length_take_of_le (hl ▸ hn)]
      · simp only [hx, false_and, ↓reduceIte]
    · rw [ite_eq_right hcs, ite_eq_right fun h ↦ hcs h.2]

/-- **`keccakInputD` is `keccakInput`.** -/
theorem keccakInputD_eq (read : KeccakLayout) (cells : Fin 13 → E) :
    keccakInputD read cells (List.finRange 13) = keccakInput read cells := by
  simp only [keccakInputD, packWordsD_eq, List.mem_finRange, true_implies, keccakInput,
    Option.bind_eq_bind, guard_bind, Option.pure_def, unpackState, littleEndianLane_eq_laneOf]
  split_ifs <;> rfl

/-! ## The output -/

/-- Word `k` written of the output `s` holds the bytes `ranges[k]` of its number. -/
theorem keccakWritten_eq (write : KeccakWrite) (s : KeccakState) :
    keccakWritten write s = write.ranges.map (rangeWordD (packState s)) := by
  refine List.map_congr_left fun r _ ↦ ?_
  rw [← bytesNum_stateBytes, rangeWordD_eq]

/-- A write mode writes at most thirteen words. -/
theorem length_ranges_le (write : KeccakWrite) : write.ranges.length ≤ 13 := by
  cases write <;> simp [KeccakWrite.ranges]

end

end LeanVM.Extraction.AS.Direct
