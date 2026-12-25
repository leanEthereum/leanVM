/-
  LeanVM.Guest.B1.Pcs.StatementRef

  `pcs_pack`, its loop and `pcs_statement`: their reference functions and what they mean.
-/

module

public import LeanVM.Guest.B1.Pcs.StatementBytes
public import LeanVM.Guest.Ref.Link
import LeanVM.Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts
import LeanVM.Core.Value.Tower
import LeanVM.Core.Value.Bits
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# A statement's hash, from its source

`pcs_statement(hl, slot, ksel)` (`LeanVM/Guest/Program/`) reads `k` claim hashes' lanes at `hl`,
`ksel = g^(k - 1)`: it range checks `ksel`, sets the shape of `k` by a `match`
(`pcs_statement_shape`), writes the tag's two cells to a heap buffer `msg`, packs the lanes two a
cell after them (`pcs_pack`), writes the cell after the whole cells (the last lane when `k` is odd,
else zero), hashes the cells (`pcs_keccak`), and writes the first hash's two cells and the low limb
of the second's first to `slot`.

* `pkRef`, `ppRef`: `pcs_pack`'s loop and `pcs_pack`; `PackWordAt`, `PackM`: their meanings
  (`pkRef_semC`, `ppRef_sem`); `packAt_iff`: on lanes that are words of `K`, an iteration writes
  `pairCell`.
* `snRef`: `pcs_statement`, its callees' relations a parameter; `StatementAt`: its meaning at a
  count `k` and a buffer `msg` (`snRef_sem`).
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Guest.Ref LeanVM.Guest.Memory
open LeanVM.Guest.B1.Digest LeanVM.Core.Value
open LeanVM.Core.Value.Keccak LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile (Bytes)
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

variable {rd : Reader}

/-- `PCS_STMT_CELLS`: the most whole cells of a statement's claim hashes. -/
abbrev pcsStmtCells : ℕ := guest_const% PCS_STMT_CELLS

/-! ## `pcs_pack` -/

/-- The names of `pcs_pack`'s loop. -/
inductive PkName where
  | x | n | cells | lanes | lo | hi
  deriving DecidableEq

instance : Coded PkName where
  code
    | .x => 0
    | .n => 1
    | .cells => 2
    | .lanes => 3
    | .lo => 4
    | .hi => 5

/-- The next counter, `x · g`. -/
def pkNext : Tm PkName := .mul (.v .x) (.const (word 2 0))

/-- The lanes of iteration `x`, at `lanes · x²`. -/
def pkAt : Tm PkName := .mul (.v .lanes) (.mul (.v .x) (.v .x))

/-- **`pcs_pack`'s loop body**: the two lanes at `lanes · x²` as one cell at `cells · x`, then
itself (`self`, relation `R`) at `x · g`. -/
def pkRef (self : FnId) (R : Reader → List E → List E → Prop) : Func PkName where
  params := [.x, .n, .cells, .lanes]
  body := [.load (.v .lo) pkAt 0, .load (.v .hi) pkAt 1,
    .load (.add (.v .lo) (.mul (.const (word 0 1)) (.v .hi))) (.mul (.v .cells) (.v .x)) 0,
    .ifNz (.add pkNext (.v .n)) [] [.call self R [pkNext, .v .n, .v .cells, .v .lanes] []]]
  rets := []

/-- **An iteration of `pcs_pack`** at `x`: the two lanes at `lanes · x²`, as one cell at
`cells · x`. -/
def PackWordAt (rd : Reader) (lanes cells x : E) : Prop :=
  ∃ lo hi, LoadHolds rd (lanes * (x * x)) 0 lo ∧ LoadHolds rd (lanes * (x * x)) 1 hi ∧
    LoadHolds rd (cells * x) 0 (lo + y * hi)

/-- **The loop's body, its call under `C`**: the iteration at `x`, then the call at `x · g` unless
`x · g = n`. -/
theorem pkRef_semC {C : CallRel} (self : FnId) (R : Reader → List E → List E → Prop)
    (x n cells lanes : E) :
    (pkRef self R).SemC C rd [x, n, cells, lanes] [] ↔
      PackWordAt rd lanes cells x ∧ IsInK (x * gen + n) ∧
        (x * gen + n ≠ 0 → C self [x * gen, n, cells, lanes] []) := by
  have hn : ∀ ρ : PkName → E, pkNext.eval ρ = ρ .x * gen := fun ρ => by
    rw [pkNext, Tm.eval, Tm.eval, Tm.eval, word_gen]
  constructor
  · rintro ⟨ρ, hp, hb, -⟩
    simp only [pkRef, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hp
    simp only [pkRef, pkAt, Cmd.satListC_cons, Cmd.satListC_nil, and_true, Cmd.SatC, List.map_cons,
      List.map_nil, Tm.eval, hn, word_y] at hb
    exact ⟨⟨_, _, hb.1, hb.2.1, hb.2.2.1⟩, hb.2.2.2.1, hb.2.2.2.2.2⟩
  · rintro ⟨⟨lo, hi, h0, h1, h2⟩, hK, hcall⟩
    let ρ : PkName → E := fun
      | .x => x | .n => n | .cells => cells | .lanes => lanes | .lo => lo | .hi => hi
    refine ⟨ρ, rfl, ?_, rfl⟩
    simp only [pkRef, pkAt, Cmd.satListC_cons, Cmd.satListC_nil, and_true, Cmd.SatC, List.map_cons,
      List.map_nil, Tm.eval, hn, word_y]
    exact ⟨h0, h1, h2, hK, fun _ => trivial, hcall⟩

/-- The names of `pcs_pack`. -/
inductive PpName where
  | lanes | cells | n
  deriving DecidableEq

instance : Coded PpName where
  code
    | .lanes => 0
    | .cells => 1
    | .n => 2

/-- **`pcs_pack(lanes, cells, n_g)`**: its loop (`loop`, relation `R`) from `1` unless
`n_g = 1`. -/
def ppRef (loop : FnId) (R : Reader → List E → List E → Prop) : Func PpName where
  params := [.lanes, .cells, .n]
  body := [.ifNz (.add (.const (word 1 0)) (.v .n)) []
    [.call loop R [.const (word 1 0), .v .n, .v .cells, .v .lanes] []]]
  rets := []

/-- **`ppRef`'s relation**: it returns nothing, and the loop runs from `1` unless `n_g = 1`. -/
theorem ppRef_sem (loop : FnId) (R : Reader → List E → List E → Prop) (lanes cells n : E)
    (rets : List E) :
    (ppRef loop R).Sem rd [lanes, cells, n] rets ↔
      rets = [] ∧ IsInK (1 + n) ∧ (1 + n ≠ 0 → R rd [1, n, cells, lanes] []) := by
  constructor
  · rintro ⟨ρ, hp, hb, rfl⟩
    simp only [ppRef, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
    obtain ⟨rfl, rfl, rfl⟩ := hp
    simp only [ppRef, Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, List.map_cons,
      List.map_nil, Tm.eval, word_one] at hb
    exact ⟨rfl, hb.1, hb.2.2⟩
  · rintro ⟨rfl, hK, hcall⟩
    let ρ : PpName → E := fun
      | .lanes => lanes | .cells => cells | .n => n
    refine ⟨ρ, rfl, ?_, rfl⟩
    simp only [ppRef, Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, List.map_cons,
      List.map_nil, Tm.eval, word_one]
    exact ⟨hK, fun _ => trivial, hcall⟩

/-- **`pcs_pack(lanes, cells, n_g)`'s meaning**: it returns nothing, `n_g = g^m`, and every
iteration `j < m` holds. -/
def PackM (rd : Reader) : List E → List E → Prop
  | [lanes, cells, ng], rets => rets = [] ∧ ∃ m < ordG, ng = gen ^ m ∧
      ∀ j < m, PackWordAt rd lanes cells (gen ^ j)
  | _, _ => False

/-- **An iteration over lanes that are words of `K`** writes their pair's cell. -/
theorem packAt_iff {lanes cells : E} {ls : List UInt64}
    (hrd : ReadsAt rd lanes (ls.map fun w => ofK (K.ofLane w))) {j : ℕ}
    (hj : 2 * j + 1 < ls.length) :
    PackWordAt rd lanes cells (gen ^ j) ↔ LoadHolds rd cells j (pairCell ls j) := by
  have h0 : LoadHolds rd lanes (2 * j) (ofK (K.ofLane (ls.getD (2 * j) 0))) := by
    have := hrd (2 * j) (by rw [List.length_map]; omega)
    rwa [List.getElem_map, ← List.getD_eq_getElem _ 0] at this
  have h1 : LoadHolds rd lanes (2 * j + 1) (ofK (K.ofLane (ls.getD (2 * j + 1) 0))) := by
    have := hrd (2 * j + 1) (by rw [List.length_map]; omega)
    rwa [List.getElem_map, ← List.getD_eq_getElem _ 0] at this
  have e : gen ^ j * gen ^ j = gen ^ (2 * j) := by rw [← pow_add, two_mul]
  have hc : ofK (K.ofLane (ls.getD (2 * j) 0)) + y * ofK (K.ofLane (ls.getD (2 * j + 1) 0)) =
      pairCell ls j := ofK_add_y_mul_ofK _ _
  simp only [PackWordAt, e, loadHolds_mul_gen_pow, Nat.add_zero]
  constructor
  · rintro ⟨lo, hi, hl, hh, hw⟩
    rwa [loadHolds_unique hl h0, loadHolds_unique hh h1, hc] at hw
  · intro hw
    exact ⟨_, _, h0, h1, by rw [hc]; exact hw⟩

/-! ## `pcs_statement` -/

/-- The names of `pcs_statement`. -/
inductive SnName where
  | hl | slot | ksel | y | t1 | t2 | odd | pad0 | pad1 | half | lane | pairs | sel | msg
  | y' | t1' | t2' | last | d0 | d1 | d2 | lo
  deriving DecidableEq

instance : Coded SnName where
  code
    | .hl => 0
    | .slot => 1
    | .ksel => 2
    | .y => 3
    | .t1 => 4
    | .t2 => 5
    | .odd => 6
    | .pad0 => 7
    | .pad1 => 8
    | .half => 9
    | .lane => 10
    | .pairs => 11
    | .sel => 12
    | .msg => 13
    | .y' => 14
    | .t1' => 15
    | .t2' => 16
    | .last => 17
    | .d0 => 18
    | .d1 => 19
    | .d2 => 20
    | .lo => 21

/-- **The arm of `k` claims**: the shape's words set, in the order the arm sets them. -/
def snArm (k : ℕ) : List (Cmd SnName) :=
  [.eq (.v .odd) (.const ((statementShape k).getD 1 0)),
    .eq (.v .pad0) (.const ((statementShape k).getD 5 0)),
    .eq (.v .pad1) (.const ((statementShape k).getD 6 0)),
    .eq (.v .half) (.const ((statementShape k).getD 0 0)),
    .eq (.v .lane) (.const ((statementShape k).getD 2 0)),
    .eq (.v .pairs) (.const ((statementShape k).getD 3 0)),
    .eq (.v .sel) (.const ((statementShape k).getD 4 0))]

/-- The cell after the whole cells, at `msg · half_g`. -/
def snTail : Tm SnName := .mul (.v .msg) (.v .half)

/-- **`pcs_statement(hl, slot, ksel)`**, `pcs_pack` (`pack`) of relation `Rp` and `pcs_keccak`
(`keccak`) of relation `Rk`. -/
def snRef (pack keccak : FnId) (Rp Rk : Reader → List E → List E → Prop) : Func SnName where
  params := [.hl, .slot, .ksel]
  body := [.range (.v .ksel) (.v .y) (.v .t1) (.v .t2) (.const (word (2 ^ (pcsMaxClaims - 1)) 0)),
    .match_ (.v .ksel) ((List.range pcsMaxClaims).map fun i => snArm (i + 1)),
    .load (.const (statementTagCells.getD 0 0)) (.v .msg) 0,
    .load (.const (statementTagCells.getD 1 0)) (.v .msg) 1,
    .range (.v .half) (.v .y') (.v .t1') (.v .t2') (.const (word (2 ^ pcsStmtCells) 0)),
    .call pack Rp [.v .hl, .mul (.v .msg) (.const (word 4 0)), .v .half] [],
    .ifNz (.add (.v .odd) (.const (word 1 0)))
      [.load (.v .last) (.mul (.v .hl) (.v .lane)) 0, .load (.v .last) snTail 2]
      [.load (.const 0) snTail 2],
    .call keccak Rk [.v .msg, .v .pairs, .v .sel, .v .pad0, .v .pad1] [.v .d0, .v .d1, .v .d2],
    .inK (.v .lo) (.mul (.add (.v .d2) (.v .lo)) (.const (word 1 0 1))),
    .load (.v .d0) (.v .slot) 0, .load (.v .d1) (.v .slot) 1, .load (.v .lo) (.v .slot) 2]
  rets := []

/-- The words the range check of `ksel` reads. -/
def KselRange (rd : Reader) (ksel : E) : Prop :=
  ∃ y t1 t2, LoadHolds rd ksel 0 t1 ∧ word (2 ^ (pcsMaxClaims - 1)) 0 = ksel * y ∧
    LoadHolds rd y 0 t2

/-- The words the range check of `half_g` reads. -/
def HalfRange (rd : Reader) (half : E) : Prop :=
  ∃ y t1 t2, LoadHolds rd half 0 t1 ∧ word (2 ^ pcsStmtCells) 0 = half * y ∧ LoadHolds rd y 0 t2

/-- **`pcs_statement` at `k` claims and the message buffer `msg`**, its callees' relations `Rp` and
`Rk`: the tag's cells at `msg`, the lanes packed after them, the cell after the whole cells (the
last lane when `k` is odd, else zero), the hash of the cells at the shape of `k`, and at `slot` its
first two words and the low limb of the third, whose top limb is zero. -/
def StatementAt (Rp Rk : List E → List E → Prop) (rd : Reader) (hl slot : E) (k : ℕ) (msg : E) :
    Prop :=
  ReadsAt rd msg statementTagCells ∧ HalfRange rd (gen ^ statementHalf k) ∧
    Rp [hl, msg * gen ^ 2, gen ^ statementHalf k] [] ∧
    (if k % 2 = 1 then
      ∃ last, LoadHolds rd (hl * gen ^ (5 * k - 1)) 0 last ∧
        LoadHolds rd (msg * gen ^ statementHalf k) 2 last
    else LoadHolds rd (msg * gen ^ statementHalf k) 2 0) ∧
    ∃ d0 d1 d2, Rk [msg, gen ^ (statementWhole k / 2), gen ^ statementSel k,
        counterPad (32 + 40 * k) 0, counterPad (32 + 40 * k) 1] [d0, d1, d2] ∧
      d2.limb 2 = 0 ∧ ReadsAt rd slot [d0, d1, ofK (d2.limb 0)]

/-- **A statement's shape, as its hash reads it**: for `1 ≤ k ≤ 16` claims, the seven words are
`g` to the whole cells, the parity, `g` to the last lane, `g` to the pairs and to the tail, and the
two counter pads after the tag and the hashes. -/
theorem statementShape_words {k : ℕ} (h1 : 1 ≤ k) (h16 : k ≤ 16) :
    statementShape k = [gen ^ statementHalf k, word (k % 2) 0, gen ^ (5 * k - 1),
      gen ^ (statementWhole k / 2), gen ^ statementSel k, counterPad (32 + 40 * k) 0,
      counterPad (32 + 40 * k) 1] := by
  obtain ⟨hK, -, hoff, hov, hsel, hhalf⟩ := statementShape_ok h1 h16
  have ho : statementOff k = 0 ∨ statementOff k = 2 ∨ statementOff k = 8 ∨ statementOff k = 10 := by
    rcases hov with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
  obtain ⟨p0, p1, -⟩ := pads_eq (D := 32 + 40 * k) hoff ho
  rw [statementShape, word_two_pow hhalf, word_gpowM (by omega),
    word_two_pow (lt_of_lt_of_le hK.2.1 le_rfl), word_two_pow hsel, p0, p1, counterPad, counterPad]

/-- The arm of `k` claims at a valuation. -/
theorem snArm_iff (ρ : SnName → E) {k : ℕ} (h1 : 1 ≤ k) (h16 : k ≤ 16) :
    Cmd.SatList rd ρ (snArm k) ↔
      ρ .odd = word (k % 2) 0 ∧ ρ .pad0 = counterPad (32 + 40 * k) 0 ∧
        ρ .pad1 = counterPad (32 + 40 * k) 1 ∧ ρ .half = gen ^ statementHalf k ∧
        ρ .lane = gen ^ (5 * k - 1) ∧ ρ .pairs = gen ^ (statementWhole k / 2) ∧
        ρ .sel = gen ^ statementSel k := by
  simp only [snArm, statementShape_words h1 h16, Cmd.satList_cons, Cmd.satList_nil, and_true,
    Cmd.Sat, Tm.eval, List.getD_cons_succ, List.getD_cons_zero]

/-- The honest valuation of `pcs_statement`'s names. -/
def snVal
    (hl slot ksel y t1 t2 odd pad0 pad1 half lane pairs sel msg y' t1' t2' last d0 d1 d2 : E) :
    SnName → E
  | .hl => hl
  | .slot => slot
  | .ksel => ksel
  | .y => y
  | .t1 => t1
  | .t2 => t2
  | .odd => odd
  | .pad0 => pad0
  | .pad1 => pad1
  | .half => half
  | .lane => lane
  | .pairs => pairs
  | .sel => sel
  | .msg => msg
  | .y' => y'
  | .t1' => t1'
  | .t2' => t2'
  | .last => last
  | .d0 => d0
  | .d1 => d1
  | .d2 => d2
  | .lo => ofK (d2.limb 0)

/-- The parity word plus one is zero exactly at an odd count. -/
theorem odd_word (k : ℕ) : word (k % 2) 0 + word 1 0 = 0 ↔ k % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · rw [h, word_zero, word_one, zero_add]
    exact ⟨fun h1 => absurd h1 one_ne_zero, fun h1 => absurd h1 (by decide)⟩
  · rw [h, word_one]
    exact ⟨fun _ => rfl, fun _ => e_add_self 1⟩

/-- `snRef`'s commands at a valuation, past the `match`. -/
private theorem snRef_body_iff (pack keccak : FnId) (Rp Rk : Reader → List E → List E → Prop)
    (ρ : SnName → E) :
    Cmd.SatList rd ρ (snRef pack keccak Rp Rk).body ↔
      (LoadHolds rd (ρ .ksel) 0 (ρ .t1) ∧ word (2 ^ (pcsMaxClaims - 1)) 0 = ρ .ksel * ρ .y ∧
          LoadHolds rd (ρ .y) 0 (ρ .t2)) ∧
        Cmd.SatArms rd ρ (ρ .ksel) 0 ((List.range pcsMaxClaims).map fun i => snArm (i + 1)) ∧
        LoadHolds rd (ρ .msg) 0 (statementTagCells.getD 0 0) ∧
        LoadHolds rd (ρ .msg) 1 (statementTagCells.getD 1 0) ∧
        (LoadHolds rd (ρ .half) 0 (ρ .t1') ∧ word (2 ^ pcsStmtCells) 0 = ρ .half * ρ .y' ∧
          LoadHolds rd (ρ .y') 0 (ρ .t2')) ∧
        Rp rd [ρ .hl, ρ .msg * word 4 0, ρ .half] [] ∧
        (IsInK (ρ .odd + word 1 0) ∧
          (ρ .odd + word 1 0 = 0 → LoadHolds rd (ρ .hl * ρ .lane) 0 (ρ .last) ∧
            LoadHolds rd (ρ .msg * ρ .half) 2 (ρ .last)) ∧
          (ρ .odd + word 1 0 ≠ 0 → LoadHolds rd (ρ .msg * ρ .half) 2 0)) ∧
        Rk rd [ρ .msg, ρ .pairs, ρ .sel, ρ .pad0, ρ .pad1] [ρ .d0, ρ .d1, ρ .d2] ∧
        (IsInK (ρ .lo) ∧ IsInK ((ρ .d2 + ρ .lo) * word 1 0 1)) ∧
        LoadHolds rd (ρ .slot) 0 (ρ .d0) ∧ LoadHolds rd (ρ .slot) 1 (ρ .d1) ∧
        LoadHolds rd (ρ .slot) 2 (ρ .lo) := by
  simp only [snRef, snTail, Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, List.map_cons,
    List.map_nil, Tm.eval]

/-- The `match` on `ksel`: the arm of `k` claims, `ksel = g^(k - 1)`. -/
private theorem snArms_iff (ρ : SnName → E) :
    Cmd.SatArms rd ρ (ρ .ksel) 0 ((List.range pcsMaxClaims).map fun i => snArm (i + 1)) ↔
      ∃ k, 1 ≤ k ∧ k ≤ pcsMaxClaims ∧ ρ .ksel = gen ^ (k - 1) ∧ Cmd.SatList rd ρ (snArm k) := by
  rw [Cmd.satArms_iff]
  simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range, Nat.zero_add,
    ← gen_pow_eq_ofK]
  constructor
  · rintro ⟨i, hi, hsel, harm⟩
    exact ⟨i + 1, by omega, hi, hsel, harm⟩
  · rintro ⟨k, h1, h16, hsel, harm⟩
    obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    exact ⟨i, h16, hsel, harm⟩

/-- The three cells at `slot`. -/
private theorem slot_reads {slot d0 d1 lo : E} :
    (LoadHolds rd slot 0 d0 ∧ LoadHolds rd slot 1 d1 ∧ LoadHolds rd slot 2 lo) ↔
      ReadsAt rd slot [d0, d1, lo] := by
  constructor
  · rintro ⟨h0, h1, h2⟩ i hi
    have hi' : i < 3 := hi
    interval_cases i
    · exact h0
    · exact h1
    · exact h2
  · intro h
    exact ⟨h 0 (by simp), h 1 (by simp), h 2 (by simp)⟩

/-- The two tag cells at `msg`. -/
private theorem tag_reads {msg : E} :
    (LoadHolds rd msg 0 (statementTagCells.getD 0 0) ∧
        LoadHolds rd msg 1 (statementTagCells.getD 1 0)) ↔ ReadsAt rd msg statementTagCells := by
  constructor
  · rintro ⟨h0, h1⟩ i hi
    have hi' : i < 2 := hi
    interval_cases i
    · exact h0
    · exact h1
  · intro h
    exact ⟨h 0 (by simp [statementTagCells]), h 1 (by simp [statementTagCells])⟩

/-- **The honest valuation satisfies `snRef`'s commands**: at `k` claims, on the reads of the two
range checks, the tag's cells at `msg`, `pcs_pack`'s relation, the cell after the whole cells
(the last lane `last` at an odd count, else zero), `pcs_keccak`'s relation and the three cells at
`slot`. -/
theorem snRef_sat (pack keccak : FnId) (Rp Rk : Reader → List E → List E → Prop)
    {hl slot y t1 t2 msg y' t1' t2' last d0 d1 d2 : E} {k : ℕ} (h1 : 1 ≤ k)
    (h16 : k ≤ pcsMaxClaims)
    (hr : LoadHolds rd (gen ^ (k - 1)) 0 t1 ∧
      word (2 ^ (pcsMaxClaims - 1)) 0 = gen ^ (k - 1) * y ∧ LoadHolds rd y 0 t2)
    (htag : ReadsAt rd msg statementTagCells)
    (hr2 : LoadHolds rd (gen ^ statementHalf k) 0 t1' ∧
      word (2 ^ pcsStmtCells) 0 = gen ^ statementHalf k * y' ∧ LoadHolds rd y' 0 t2')
    (hpk : Rp rd [hl, msg * gen ^ 2, gen ^ statementHalf k] [])
    (hite : if k % 2 = 1 then LoadHolds rd (hl * gen ^ (5 * k - 1)) 0 last ∧
        LoadHolds rd (msg * gen ^ statementHalf k) 2 last
      else LoadHolds rd (msg * gen ^ statementHalf k) 2 0)
    (hk : Rk rd [msg, gen ^ (statementWhole k / 2), gen ^ statementSel k,
      counterPad (32 + 40 * k) 0, counterPad (32 + 40 * k) 1] [d0, d1, d2])
    (hd2 : d2.limb 2 = 0) (hslot : ReadsAt rd slot [d0, d1, ofK (d2.limb 0)]) :
    Cmd.SatList rd (snVal hl slot (gen ^ (k - 1)) y t1 t2 (word (k % 2) 0)
      (counterPad (32 + 40 * k) 0) (counterPad (32 + 40 * k) 1) (gen ^ statementHalf k)
      (gen ^ (5 * k - 1)) (gen ^ (statementWhole k / 2)) (gen ^ statementSel k) msg y' t1' t2' last
      d0 d1 d2) (snRef pack keccak Rp Rk).body := by
  obtain ⟨ht0, ht1⟩ := tag_reads.mpr htag
  obtain ⟨hs0, hs1, hs2⟩ := slot_reads.mpr hslot
  have hK : IsInK (word (k % 2) 0 + word 1 0) := by
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;> rw [h] <;> decide
  refine (snRef_body_iff pack keccak Rp Rk _).mpr ⟨hr, (snArms_iff _).mpr ⟨k, h1, h16, rfl,
    (snArm_iff _ h1 h16).mpr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩, ht0, ht1, hr2, ?_,
    ⟨hK, fun h => ?_, fun h => ?_⟩, hk, ?_, hs0, hs1, hs2⟩
  · show Rp rd [hl, msg * word 4 0, gen ^ statementHalf k] []
    rwa [show (word 4 0 : E) = gen ^ 2 from word_two_pow (a := 2) (by decide)]
  · rwa [ite_pos' ((odd_word k).mp h)] at hite
  · rwa [ite_neg' fun e => h ((odd_word k).mpr e)] at hite
  · have hsplit := split_iff d2 (ofK (d2.limb 0))
    rw [← word_y_inv] at hsplit
    exact hsplit.mpr ⟨hd2, rfl⟩

/-- **`snRef`'s relation**: it returns nothing, the range check of `ksel` reads its words, and at
some count `k` of `1` to `PCS_MAX_CLAIMS` with `ksel = g^(k - 1)` and some buffer `msg`,
`StatementAt` holds. -/
theorem snRef_sem (pack keccak : FnId) (Rp Rk : Reader → List E → List E → Prop)
    (hl slot ksel : E) (rets : List E) :
    (snRef pack keccak Rp Rk).Sem rd [hl, slot, ksel] rets ↔
      rets = [] ∧ KselRange rd ksel ∧ ∃ k, 1 ≤ k ∧ k ≤ pcsMaxClaims ∧ ksel = gen ^ (k - 1) ∧
        ∃ msg, StatementAt (Rp rd) (Rk rd) rd hl slot k msg := by
  have hsplit : ∀ d lo : E, d.limb 2 = 0 →
      ((IsInK lo ∧ IsInK ((d + lo) * word 1 0 1)) ↔ lo = ofK (d.limb 0)) := fun d lo hd => by
    rw [word_y_inv, split_iff]
    exact and_iff_right hd
  constructor
  · rintro ⟨ρ, hp, hb, rfl⟩
    simp only [snRef, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
    obtain ⟨rfl, rfl, rfl⟩ := hp
    obtain ⟨hr, harms, ht0, ht1, hr2, hpk, hite, hk, hinK, hs0, hs1, hs2⟩ :=
      (snRef_body_iff pack keccak Rp Rk ρ).mp hb
    obtain ⟨k, h1, h16, hsel, harm⟩ := (snArms_iff ρ).mp harms
    obtain ⟨eodd, ep0, ep1, ehalf, elane, epairs, esel⟩ := (snArm_iff ρ h1 h16).mp harm
    rw [ehalf] at hr2 hpk hite
    rw [eodd, elane] at hite
    rw [epairs, esel, ep0, ep1] at hk
    have hd2 : (ρ .d2).limb 2 = 0 := ((word_y_inv ▸ split_iff (ρ .d2) (ρ .lo)).mp hinK).1
    rw [hsplit _ _ hd2] at hinK
    rw [hinK] at hs2
    refine ⟨rfl, ⟨_, _, _, hr⟩, k, h1, h16, hsel, ρ .msg, tag_reads.mp ⟨ht0, ht1⟩,
      ⟨_, _, _, hr2⟩, ?_, ?_, _, _, _, hk, hd2, slot_reads.mp ⟨hs0, hs1, hs2⟩⟩
    · rwa [show (word 4 0 : E) = gen ^ 2 from word_two_pow (a := 2) (by decide)] at hpk
    · by_cases hodd : k % 2 = 1
      · rw [ite_pos' hodd]
        exact ⟨_, hite.2.1 ((odd_word k).mpr hodd)⟩
      · rw [ite_neg' hodd]
        exact hite.2.2 fun h => hodd ((odd_word k).mp h)
  · rintro ⟨rfl, ⟨y, t1, t2, hr⟩, k, h1, h16, rfl, msg, htag, ⟨y', t1', t2', hr2⟩, hpk, hite,
      d0, d1, d2, hk, hd2, hslot⟩
    by_cases hodd : k % 2 = 1
    · rw [ite_pos' hodd] at hite
      obtain ⟨last, hl0, hl1⟩ := hite
      exact ⟨_, rfl, snRef_sat pack keccak Rp Rk h1 h16 hr htag hr2 hpk
        (by rw [ite_pos' hodd]; exact ⟨hl0, hl1⟩) hk hd2 hslot, rfl⟩
    · rw [ite_neg' hodd] at hite
      exact ⟨_, rfl, snRef_sat (last := 0) pack keccak Rp Rk h1 h16 hr htag hr2 hpk
        (by rw [ite_neg' hodd]; exact hite) hk hd2 hslot, rfl⟩

end
end LeanVM.Guest.B1.Pcs
