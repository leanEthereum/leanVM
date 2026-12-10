module

public import Statement.LeanIsa
public import LeanVM.Protocol.Keccak.Bits
import LeanVM.KernelRfl
import LeanVM.ToMathlib.Array
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs

/-!
# Keccak-f and a `KECCAK` step's input, without array updates

The statement writes ρπ, ι and the cells' state (`stateOfCells`) as updates of a vector, and a
`KECCAK` step's input (`keccakInput`) in `do` notation. Here:

* each round step is one `Vector.ofFn`: ρπ reads lane `j`'s source and rotation from two arrays
  (`piTable`, `rhoTable`), ι is folded into χ; `keccakFD piTable rhoTable keccakRC = keccakF1600`
  (`keccakFD_eq`; the constant tables are arguments, built once by the caller);
* a cell state's lane `l` reads limb `laneLimbD odd l` of cell `laneCellD odd l`
  (`stateOfCellsD_eq`);
* the input is the cells' state, then one stage per flag, each a function of the state
  (`keccakInputD_eq`).
-/

namespace LeanVM.Extraction.AS.Direct

open LeanVM.Parameters LeanVM.Semantics LeanVM.Semantics.Keccak
open LeanVM.Protocol.KeccakGkr (piInv)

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

/-! ## The cells' state -/

/-- The cell holding lane `l` in the layout `odd` (`cellLanes`): lanes `2c − 1`, `2c` in cell `c`
in the odd layout and past lane `16`, lanes `2c`, `2c + 1` otherwise. -/
def laneCellD (odd : Bool) (l : Fin 25) : Fin 13 :=
  ⟨if odd || 16 < l.val then (l.val + 1) / 2 else l.val / 2, by split <;> omega⟩

/-- The limb of `laneCellD odd l` holding lane `l`. -/
def laneLimbD (odd : Bool) (l : Fin 25) : Fin 2 :=
  ⟨if odd || 16 < l.val then (l.val + 1) % 2 else l.val % 2, by split <;> omega⟩

/-- `stateOfCells`, lane `l` read from limb `laneLimbD odd l` of cell `laneCellD odd l`. -/
def stateOfCellsD (cells : Fin 13 → E) (odd : Bool) : KeccakState :=
  Vector.ofFn fun l ↦ ((cells (laneCellD odd l)).limb (laneLimbD odd l)).lane

private theorem lane_stateOfCells_nat (cells : Fin 13 → E) (odd : Bool) (l : ℕ) (hl : l < 25) :
    Keccak.lane (stateOfCells cells odd) l =
      ((cells (laneCellD odd ⟨l, hl⟩)).limb (laneLimbD odd ⟨l, hl⟩)).lane := by
  cases odd <;> interval_cases l <;> kernel_rfl

theorem stateOfCellsD_eq (cells : Fin 13 → E) (odd : Bool) :
    stateOfCellsD cells odd = stateOfCells cells odd := by
  ext l hl
  rw [stateOfCellsD, Vector.getElem_ofFn, ← lane_eq_getElem _ hl,
    lane_stateOfCells_nat cells odd l hl]

/-! ## The input -/

/-- `valueWindow v s` at `s ≥ 0`, after `z` zero bytes, for a value `v` of at most `18` bytes:
the little-endian word of `z` zeros, then `v` from byte `s`, zero past it. -/
def valueWindowD (v : List UInt8) (s z : ℕ) : UInt64 :=
  Protocol.KeccakHash.littleEndianLane (List.replicate z 0 ++ v.drop s) 0

private theorem foldl_bytes_congr {a b : List UInt8} (h : ∀ k < 8, a.getD k 0 = b.getD k 0) :
    ∀ (l : List ℕ), (∀ k ∈ l, k < 8) → ∀ acc : UInt64,
      l.foldl (fun acc k ↦ acc ||| ((a.getD (8 * 0 + k) 0).toUInt64 <<< (8 * k).toUInt64)) acc =
        l.foldl (fun acc k ↦ acc ||| ((b.getD (8 * 0 + k) 0).toUInt64 <<< (8 * k).toUInt64)) acc
  | [], _, _ => rfl
  | k :: l, hl, acc => by
    rw [List.foldl_cons, List.foldl_cons, Nat.mul_zero, Nat.zero_add,
      h k (hl k List.mem_cons_self)]
    exact foldl_bytes_congr h l (fun j hj ↦ hl j (List.mem_cons_of_mem k hj)) _

/-- Two byte strings with the same first eight bytes have the same first word. -/
theorem littleEndianLane_congr {a b : List UInt8} (h : ∀ k < 8, a.getD k 0 = b.getD k 0) :
    Protocol.KeccakHash.littleEndianLane a 0 = Protocol.KeccakHash.littleEndianLane b 0 :=
  foldl_bytes_congr h _ (fun _ hk ↦ List.mem_range.mp hk) 0

theorem valueWindowD_zero {v : List UInt8} (hv : v.length ≤ 18) (s : ℕ) :
    valueWindowD v s 0 = valueWindow v s := by
  refine littleEndianLane_congr fun k hk ↦ ?_
  simp only [List.replicate_zero, List.nil_append, List.getD_eq_getElem?_getD,
    List.getElem?_drop, List.getElem?_map, List.getElem?_range hk, Option.map_some,
    Option.getD_some]
  split_ifs with h
  · rw [show ((s : ℤ) + k).toNat = s + k by omega]
  · rw [List.getElem?_eq_none (by omega)]
    rfl

theorem valueWindowD_two (v : List UInt8) :
    valueWindowD v 0 2 = valueWindow v (-2) := by
  refine littleEndianLane_congr fun k hk ↦ ?_
  simp only [List.drop_zero, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hk, Option.map_some, Option.getD_some]
  interval_cases k <;> simp

/-- Under `kp`, lane `3` the key pair word: cell `2`'s low limb read big endian. -/
def keccakInKp (f : KeccakFlags) (cells : Fin 13 → E) (s : KeccakState) : KeccakState :=
  if f.kp then s.set 3 (byteSwap ((cells 2).limb 0).lane) else s

/-- Under `shift` (`sh`), lane `4` the word `w` read big endian where cell `2`'s high limb is
`imm + x^(8 − sh) · w`. -/
def keccakInShift (f : KeccakFlags) (cells : Fin 13 → E) (imm : K) (s : KeccakState) :
    KeccakState :=
  match f.shift with
  | some sh => s.set 4 (byteSwap (((cells 2).limb 1 + imm) * K.inv (g ^ (8 - sh.val))).lane)
  | none => s

/-- Under `start`, the hinted value `v` at byte `40`, lane `7`'s low `16` bits zero. -/
def keccakInStart (f : KeccakFlags) (v : List UInt8) (s : KeccakState) : Option KeccakState :=
  if f.start then
    if Keccak.lane s 7 &&& 0xFFFF = 0 then
      some (((s.set 5 (valueWindowD v 0 0)).set 6 (valueWindowD v 8 0)).set 7
        (Keccak.lane s 7 ||| valueWindowD v 16 0))
    else none
  else some s

/-- Under `chain`, the padding byte at lane `7`'s bit `16`. -/
def keccakInChain (f : KeccakFlags) (s : KeccakState) : KeccakState :=
  if f.chain then s.set 7 (Keccak.lane s 7 ^^^ (1 : UInt64) <<< 16) else s

/-- Under `enc`, the padding byte at lane `7`'s bit `48` and the counter, `v`'s first four bytes,
at bits `16` to `47`, those bits zero. -/
def keccakInEnc (f : KeccakFlags) (v : List UInt8) (s : KeccakState) : Option KeccakState :=
  if f.enc then
    if (Keccak.lane s 7 ^^^ (1 : UInt64) <<< 48) &&& 0x0000FFFFFFFF0000 = 0 then
      some (s.set 7 ((Keccak.lane s 7 ^^^ (1 : UInt64) <<< 48) |||
        (valueWindowD v 0 0 &&& 0xFFFFFFFF) <<< 16))
    else none
  else some s

/-- Under `nodeL` or `nodeR`, lane `8` and lane `9`'s low `32` bits zero. -/
def keccakInNode (f : KeccakFlags) (s : KeccakState) : Option KeccakState :=
  if f.nodeL || f.nodeR then
    if Keccak.lane s 8 = 0 ∧ Keccak.lane s 9 &&& 0xFFFFFFFF = 0 then some s else none
  else some s

/-- Under `nodeL`, the sibling `v` at byte `58`, lane `7`'s bits from `16` zero. -/
def keccakInNodeL (f : KeccakFlags) (v : List UInt8) (s : KeccakState) : Option KeccakState :=
  if f.nodeL then
    if Keccak.lane s 7 >>> 16 = 0 then
      some (((s.set 7 (Keccak.lane s 7 ||| valueWindowD v 0 2)).set 8 (valueWindowD v 6 0)).set
        9 (Keccak.lane s 9 ||| valueWindowD v 14 0))
    else none
  else some s

/-- Under `nodeR`, `v` at byte `40` and the child, lanes `5` to `7`, at byte `58`, lane `7`'s bits
from `16` zero. -/
def keccakInNodeR (f : KeccakFlags) (v : List UInt8) (s : KeccakState) : Option KeccakState :=
  if f.nodeR then
    if Keccak.lane s 7 >>> 16 = 0 then
      some (((((s.set 5 (valueWindowD v 0 0)).set 6 (valueWindowD v 8 0)).set 7
        (Keccak.lane s 5 <<< 16 ||| valueWindowD v 16 0)).set 8
          (Keccak.lane s 5 >>> 48 ||| Keccak.lane s 6 <<< 16)).set 9
            (Keccak.lane s 9 ||| Keccak.lane s 6 >>> 48 ||| Keccak.lane s 7 <<< 16))
    else none
  else some s

/-- Under `dig`, `v` at byte `0`, lane `2`'s low `16` bits zero. -/
def keccakInDig (f : KeccakFlags) (v : List UInt8) (s : KeccakState) : Option KeccakState :=
  if f.dig then
    if Keccak.lane s 2 &&& 0xFFFF = 0 then
      some (((s.set 0 (valueWindowD v 0 0)).set 1 (valueWindowD v 8 0)).set 2
        (Keccak.lane s 2 ||| valueWindowD v 16 0))
    else none
  else some s

/-- **`keccakInput`, stage by stage**: under a stream write cell `0`'s low limb zero, then the
cells' state with `imm` (`stateOfCellsD`), then the flags' stages in `keccakInput`'s order. -/
def keccakInputD (f : KeccakFlags) (cells : Fin 13 → E) (imm : K) (v : List UInt8) :
    Option KeccakState :=
  if f.sw.isSome && !decide ((cells 0).limb 0 = 0) then none
  else
    match keccakInStart f v (keccakInShift f cells imm (keccakInKp f cells
        (stateOfCellsD (withImmediate cells imm) f.odd))) with
    | none => none
    | some s =>
      match keccakInEnc f v (keccakInChain f s) with
      | none => none
      | some s =>
        match keccakInNode f s with
        | none => none
        | some s =>
          match keccakInNodeL f v s with
          | none => none
          | some s =>
            match keccakInNodeR f v s with
            | none => none
            | some s => keccakInDig f v s

/-- A guard, then `x`: `x` if the guard holds. -/
theorem guard_bind {p : Prop} [Decidable p] {α : Type} (x : Option α) :
    ((guard p : Option Unit).bind fun _ ↦ x) = if p then x else none := by
  unfold guard
  split <;> rfl

/-- **`keccakInputD` is `keccakInput`**: each join point of `keccakInput`'s `do` block is the
stages from its flag on. -/
theorem keccakInputD_eq (f : KeccakFlags) (cells : Fin 13 → E) (imm : K) {v : List UInt8}
    (hv : v.length ≤ 18) : keccakInputD f cells imm v = keccakInput f cells imm v := by
  symm
  unfold keccakInput
  lift_lets
  extract_lets lane freeW s0 j8 j7 j6 j5 j4 j3 j2 j1 s1 j0
  have h7 : ∀ s, j7 () s = keccakInDig f v s := fun s ↦ by
    simp only [j7, j8, keccakInDig, lane, freeW, valueWindowD_zero hv]
    split <;> simp [guard_bind, Option.bind_eq_bind]
  have h6 : ∀ s, j6 () s =
      match keccakInNodeR f v s with | none => none | some s => keccakInDig f v s := fun s ↦ by
    simp only [j6, h7, keccakInNodeR, lane, freeW, valueWindowD_zero hv]
    split <;> simp [guard_bind, Option.bind_eq_bind]
    split <;> rfl
  have h5 : ∀ s, j5 () s =
      match keccakInNode f s with
      | none => none
      | some s =>
        match keccakInNodeL f v s with
        | none => none
        | some s => match keccakInNodeR f v s with | none => none | some s => keccakInDig f v s :=
      fun s ↦ by
    simp only [j5, h6, keccakInNode, keccakInNodeL, lane, freeW, valueWindowD_zero hv,
      valueWindowD_two]
    cases f.nodeL <;> cases f.nodeR <;> simp only [Bool.or_true, Bool.or_false, ite_true,
      ite_false, Bool.false_eq_true, guard_bind, Option.bind_eq_bind] <;> split_ifs <;> simp_all
  have h4 : ∀ s, j4 () s = match keccakInEnc f v s with | none => none | some s => j5 () s :=
    fun s ↦ by
      simp only [j4, keccakInEnc, lane, freeW, valueWindowD_zero hv]
      split <;> simp only [guard_bind, Option.bind_eq_bind]
      split_ifs <;> rfl
  have h3 : ∀ s, j3 () s = j4 () (keccakInChain f s) := fun s ↦ by
    simp only [j3, keccakInChain, lane]
    split <;> rfl
  have h2 : ∀ s, j2 () s = match keccakInStart f v s with | none => none | some s => j3 () s :=
    fun s ↦ by
      simp only [j2, keccakInStart, lane, freeW, valueWindowD_zero hv]
      split <;> simp only [guard_bind, Option.bind_eq_bind]
      split_ifs <;> rfl
  have h1 : ∀ s, j1 () s = j2 () (keccakInShift f cells imm s) := fun s ↦ by
    simp only [j1, keccakInShift]
    cases f.shift <;> rfl
  have h0 : j0 () = j1 () (keccakInKp f cells s0) := by
    simp only [j0, s1, keccakInKp]
    split <;> rfl
  simp only [keccakInputD, stateOfCellsD_eq, guard_bind, Option.bind_eq_bind, h0, h1, h2, h3, h4,
    h5]
  cases f.sw.isSome
  · rfl
  · by_cases hc : (cells 0).limb 0 = 0 <;> simp [hc, s0]

end

end LeanVM.Extraction.AS.Direct
