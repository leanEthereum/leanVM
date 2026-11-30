module

public import X86Bridge.BatchRows
public import X86Bridge.FieldLanes
public import X86.Pilot.ADModel

/-!
# `aggregate_deferred_claims`' arithmetic: the x86 model's is `formal/`'s

`ADModel` computes over 128-bit registers (`V`, the low limb first), multiplying by `mulF128 gS` (`G_SPILL`). `vE`
reads a register as `E`; with the table's bytes (`FieldLanes.GSpill`), XOR is `+` and `mulF128 gS` is `*`
(`vE_xor`, `vE_mul`). Over `vE` the model's pieces are `formal/`'s (`FvEntry.Batch`, `Verifier.Multilinear`):

* `eqT_map`: `eq_table_serial` is `eqKernel`; `powF_vE`, `powers_eq`: the powers;
* `roundMessage_eq`, `foldTable_eq`: a round's message and fold, on arrays related to the model's lists (`ARel`);
* `dotV_vE`: `dot_rows`' entry is `Σ_j w_j · ofK(row_j)`.
-/

@[expose] public section

namespace X86Bridge.BatchAD

open LeanVM.Parameters LeanVM.Protocol.Verifier
open X86.Model (V mulF128 pair)
open X86.Pilot.ADModel (lo hi ofW eqT roundMsg foldT dotV dotC limb)
open X86.Pilot.ReduceMap (red64)

/-- `G_SPILL`'s value (`ADCallees.gS`). -/
local notation "gS" => X86Bridge.Field.gSpill

theorem pair_lo (h l : BitVec 64) : lo (pair h l) = l := BitVec.extractLsb'_append_eq_right

theorem pair_hi (h l : BitVec 64) : hi (pair h l) = h := BitVec.extractLsb'_append_eq_left

/-- A register as an element of `E`: its low limb, then its high one. -/
def vE (x : V) : E := X86Bridge.Hash.eOf (lo x) (hi x)

/-! ## The field operations -/

theorem lo_xor (a b : V) : lo (a ^^^ b) = lo a ^^^ lo b := BitVec.extractLsb'_xor

theorem hi_xor (a b : V) : hi (a ^^^ b) = hi a ^^^ hi b := BitVec.extractLsb'_xor

theorem ofLimbs_add (a b c d : K) : E.ofLimbs a b + E.ofLimbs c d = E.ofLimbs (a + c) (b + d) := by
  simp only [ofLimbs_eq, ofK_add]
  ring

/-- **XOR is `+`.** -/
theorem vE_xor (a b : V) : vE (a ^^^ b) = vE a + vE b := by
  unfold vE X86Bridge.Hash.eOf
  rw [lo_xor, hi_xor, X86Bridge.Batch.kOf_xor, X86Bridge.Batch.kOf_xor, ofLimbs_add]

theorem vE_zero : vE 0 = 0 := X86Bridge.Field.ofLimbs_zero

theorem vE_one : vE (pair 0 1) = 1 := by
  show E.ofLimbs (BF64.ofBitVec 1) (BF64.ofBitVec 0) = 1
  exact X86Bridge.Field.ofLimbs_one

theorem vE_ofW (c : BitVec 64) : vE (ofW c) = X86Bridge.Hash.eOf c 0 := by
  unfold vE ofW
  rw [pair_lo, pair_hi]

/-- **`lanes::mul` by `G_SPILL` is `*`.** -/
theorem vE_mul (a b : V) : vE (mulF128 gS a b) = vE a * vE b :=
  X86Bridge.Field.mulF128_toE gS a b X86Bridge.Field.gSpill_ok

theorem vE_pair (c0 c1 : BitVec 64) : vE (pair c1 c0) = X86Bridge.Hash.eOf c0 c1 := by
  unfold vE
  rw [pair_lo, pair_hi]

/-! ## Reading lists and arrays -/

theorem getD_map_vE (L : List V) (i : Nat) : (L.map vE).getD i 0 = vE (L.getD i 0) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases L[i]? with
  | none => exact vE_zero.symm
  | some x => rfl

/-- An array of `E` holding a list of registers. -/
def ARel (a : Array E) (L : List V) : Prop := a.toList = L.map vE

theorem ARel.size {a : Array E} {L : List V} (h : ARel a L) : a.size = L.length := by
  rw [← Array.length_toList, h, List.length_map]

theorem ARel.getD {a : Array E} {L : List V} (h : ARel a L) (i : Nat) : a.getD i 0 = vE (L.getD i 0) := by
  rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, h, ← List.getD_eq_getElem?_getD, getD_map_vE]

/-! ## `eq` tables and powers -/

/-- **`eq_table_serial` is `eqKernel`.** -/
theorem eqT_map (r : List V) : (eqT gS r).map vE = eqKernel (r.map vE) := by
  unfold eqT eqKernel
  suffices h : ∀ t : List V, (r.foldl (fun t rk => t.map (fun l => l ^^^ mulF128 gS l rk) ++
      t.map (fun l => mulF128 gS l rk)) t).map vE =
      (r.map vE).foldl (fun out x => out.map (· * (1 + x)) ++ out.map (· * x)) (t.map vE) by
    rw [h]
    simp only [List.map_cons, List.map_nil, vE_one]
  induction r with
  | nil => intro t; rfl
  | cons x r ih =>
    intro t
    rw [List.foldl_cons, ih, List.map_cons, List.foldl_cons]
    refine congrArg (fun z => List.foldl _ z (List.map vE r)) ?_
    rw [List.map_append, List.map_map, List.map_map, List.map_map, List.map_map]
    refine congrArg₂ (· ++ ·) (List.map_congr_left fun l _ => ?_) (List.map_congr_left fun l _ => ?_)
    · simp only [Function.comp, vE_xor, vE_mul]
      ring
    · simp only [Function.comp, vE_mul]

theorem eqT_length (r : List V) : (eqT gS r).length = 2 ^ r.length := by
  unfold eqT
  suffices h : ∀ t : List V, (r.foldl (fun t rk => t.map (fun l => l ^^^ mulF128 gS l rk) ++
      t.map (fun l => mulF128 gS l rk)) t).length = t.length * 2 ^ r.length by
    rw [h]
    simp
  induction r with
  | nil => intro t; simp
  | cons x r ih =>
    intro t
    rw [List.foldl_cons, ih, List.length_append, List.length_map, List.length_map, List.length_cons, pow_succ]
    ring

theorem eqKernel_length (r : List E) : (eqKernel r).length = 2 ^ r.length := by
  unfold eqKernel
  suffices h : ∀ t : List E, (r.foldl (fun out x => out.map (· * (1 + x)) ++ out.map (· * x)) t).length =
      t.length * 2 ^ r.length by
    rw [h]
    simp
  induction r with
  | nil => intro t; simp
  | cons x r ih =>
    intro t
    rw [List.foldl_cons, ih, List.length_append, List.length_map, List.length_map, List.length_cons, pow_succ]
    ring

/-- `powers`' power `t`. -/
theorem powF_vE (x : V) : ∀ t, vE (X86.Pilot.FieldPowers.powF gS x t) = vE x ^ t
  | 0 => vE_one
  | t + 1 => by rw [X86.Pilot.FieldPowers.powF, vE_mul, powF_vE x t, pow_succ]

theorem powersFrom_eq (b : E) : ∀ (n : Nat) (a : E), powersFrom a b n = (List.range n).map fun i => a * b ^ i
  | 0, _ => rfl
  | n + 1, a => by
    show a :: powersFrom (a * b) b n = _
    rw [powersFrom_eq b n (a * b), List.range_succ_eq_map, List.map_cons, List.map_map]
    refine congrArg₂ List.cons (by rw [pow_zero, mul_one]) (List.map_congr_left fun i _ => ?_)
    simp only [Function.comp, pow_succ', mul_assoc]

/-- **`powers(b, n)`** is `b^i` for `i < n`. -/
theorem powers_eq (b : E) (n : Nat) : powers b n = (List.range n).map (b ^ ·) := by
  rw [powers, powersFrom_eq]
  exact List.map_congr_left fun i _ => one_mul _

/-! ## A round -/

/-- **A round's message** is `formal/`'s, on related tables. -/
theorem roundMessage_eq {u m : Array E} {U M : List V} (hu : ARel u U) (hm : ARel m M) :
    LeanVM.FvEntry.Batch.roundMessage u m = (vE (roundMsg gS U M).1, vE (roundMsg gS U M).2) := by
  unfold LeanVM.FvEntry.Batch.roundMessage roundMsg
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [List.forIn_pure_yield_eq_foldl, Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
    ← List.range_eq_range', hu.size]
  have h := List.foldl_hom (l := List.range (U.length / 2)) (init := ((0 : V), (0 : V)))
    (fun p : V × V => (vE p.1, vE p.2))
    (g₁ := fun (acc : V × V) i =>
      (acc.1 ^^^ mulF128 gS (U.getD (2 * i + 1) 0) (M.getD (2 * i + 1) 0),
        acc.2 ^^^ mulF128 gS (U.getD (2 * i) 0 ^^^ U.getD (2 * i + 1) 0) (M.getD (2 * i) 0 ^^^ M.getD (2 * i + 1) 0)))
    (g₂ := fun (acc : E × E) i =>
      (acc.1 + u.getD (2 * i + 1) 0 * m.getD (2 * i + 1) 0,
        acc.2 + (u.getD (2 * i) 0 + u.getD (2 * i + 1) 0) * (m.getD (2 * i) 0 + m.getD (2 * i + 1) 0)))
    (fun x i => by simp only [hu.getD, hm.getD, vE_xor, vE_mul])
  simp only [vE_zero] at h
  exact h

/-- **A fold** is `formal/`'s, on a related table. -/
theorem foldTable_eq {t : Array E} {T : List V} (ht : ARel t T) (c : V) :
    ARel (LeanVM.FvEntry.Batch.foldTable t (vE c)) (foldT gS T c) := by
  unfold ARel LeanVM.FvEntry.Batch.foldTable foldT
  rw [Array.toList_map, Array.toList_range, ht.size, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp, ht.getD, vE_xor, vE_mul]

theorem foldT_length (T : List V) (c : V) : (foldT gS T c).length = T.length / 2 := by
  unfold foldT
  rw [List.length_map, List.length_range]

/-! ## `dot_rows` -/

theorem dotC_eq (w : Nat → V) (row : Nat → BitVec 64) (c : Nat) : ∀ n,
    dotC w row c n = (X86.Pilot.NC15Model.xs n fun k => (BitVec.clmul (limb (w k) c) (row k)).extractLsb' 0 64,
      X86.Pilot.NC15Model.xs n fun k => (BitVec.clmul (limb (w k) c) (row k)).extractLsb' 64 64)
  | 0 => rfl
  | n + 1 => by rw [dotC, dotC_eq w row c n]; rfl

/-- **`dot_rows`' entry** is `Σ_j w_j · ofK(row_j)` in `E`. -/
theorem dotV_vE (w : Nat → V) (row : Nat → BitVec 64) (n : Nat) :
    vE (dotV w row n) = ((List.range n).map fun j => vE (w j) * ofK (BF64.ofBitVec (row j))).sum := by
  unfold dotV
  rw [vE_pair, X86Bridge.Hash.eOf, dotC_eq, dotC_eq, X86Bridge.Batch.kOf_xs, X86Bridge.Batch.kOf_xs]
  exact X86Bridge.Batch.ofLimbs_sum _ _ _ n

end X86Bridge.BatchAD

end
