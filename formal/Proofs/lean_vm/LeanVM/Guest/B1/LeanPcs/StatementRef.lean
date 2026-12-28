/-
  LeanVM.Guest.B1.LeanPcs.StatementRef

  `lean_pcs_pack`, its loop and `lean_pcs_statement`: their reference functions and what they mean.
-/

module

public import LeanVM.Guest.B1.LeanPcs.StatementBytes
public import LeanVM.Guest.Ref.Link
import LeanVM.Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts
import LeanVM.Core.Value.Tower
import LeanVM.Core.Value.Bits
import Mathlib.Data.List.GetD

/-!
# A statement's hash, from its source

`lean_pcs_statement(hl, out, ksel, tabs)` (`LeanVM/Guest/Program/`) reads `k` claim hashes' lanes
at `hl`, `ksel = g^(k - 1)`, and writes the statement's three cells at `out`. Its shape is the arm
`r` of a `match` and `m` periods more, `k - 1 = LEAN_PCS_PERIOD · m + r`, `g^m` hinted. `pkRef`,
`ppRef` and `snRef` are the reference functions of `lean_pcs_pack`'s loop, `lean_pcs_pack` and
`lean_pcs_statement`, and `PackM` and `StatementAt` what they mean (`ppRef_sem`, `snRef_sem`).
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Guest.Ref
open LeanVM.Guest.B1.Digest LeanVM.Core.Value
open LeanVM.Core.Value.Keccak LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile (Bytes)
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

variable {rd : Reader}

/-- `LEAN_PCS_STMT_CELLS`: the most whole cells of a statement's claim hashes. -/
abbrev leanPcsStmtCells : ℕ := guest_const% LEAN_PCS_STMT_CELLS

/-! ## `lean_pcs_pack` -/

/-- The names of `lean_pcs_pack`'s loop. -/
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

/-- **`lean_pcs_pack`'s loop body**: the two lanes at `lanes · x²` as one cell at `cells · x`, then
itself (`self`, relation `R`) at `x · g`. -/
def pkRef (self : FnId) (R : Reader → List E → List E → Prop) : Func PkName where
  params := [.x, .n, .cells, .lanes]
  body := [.load (.v .lo) pkAt 0, .load (.v .hi) pkAt 1,
    .load (.add (.v .lo) (.mul (.const (word 0 1)) (.v .hi))) (.mul (.v .cells) (.v .x)) 0,
    .ifNz (.add pkNext (.v .n)) [] [.call self R [pkNext, .v .n, .v .cells, .v .lanes] []]]
  rets := []

/-- **An iteration of `lean_pcs_pack`** at `x`: the two lanes at `lanes · x²`, as one cell at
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

/-- The names of `lean_pcs_pack`. -/
inductive PpName where
  | lanes | cells | n
  deriving DecidableEq

instance : Coded PpName where
  code
    | .lanes => 0
    | .cells => 1
    | .n => 2

/-- **`lean_pcs_pack(lanes, cells, n_g)`**: its loop (`loop`, relation `R`) from `1` unless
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

/-- **`lean_pcs_pack(lanes, cells, n_g)`'s meaning**: it returns nothing, `n_g = g^m`, and every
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

/-! ## `lean_pcs_statement` -/

/-- The names of `lean_pcs_statement`. -/
inductive SnName where
  | hl | out | ksel | tabs | y | t1 | t2 | periods | py | pt1 | pt2 | rsel | ry | rt1 | rt2
  | odd | place | pad | half | pairs | sel | ky | kt1 | kt2 | cnt | hy | ht1 | ht2 | msg | last
  | d0 | d1 | d2 | lo
  deriving DecidableEq

instance : Coded SnName where
  code
    | .hl => 0
    | .out => 1
    | .ksel => 2
    | .tabs => 3
    | .y => 4
    | .t1 => 5
    | .t2 => 6
    | .periods => 7
    | .py => 8
    | .pt1 => 9
    | .pt2 => 10
    | .rsel => 11
    | .ry => 12
    | .rt1 => 13
    | .rt2 => 14
    | .odd => 15
    | .place => 16
    | .pad => 17
    | .half => 18
    | .pairs => 19
    | .sel => 20
    | .ky => 21
    | .kt1 => 22
    | .kt2 => 23
    | .cnt => 24
    | .hy => 25
    | .ht1 => 26
    | .ht2 => 27
    | .msg => 28
    | .last => 29
    | .d0 => 30
    | .d1 => 31
    | .d2 => 32
    | .lo => 33

/-- The bound of `assert log x < n`: `g^(n - 1)`. -/
def snBound (n : ℕ) : E := word (Pow.gpowM (n - 1)) 0

/-- The bounds the statement's range checks read are powers of `g`. -/
theorem snBound_eq {n : ℕ} (hn : n - 1 < 2 ^ 20) : snBound n = gen ^ (n - 1) := word_gpowM hn

/-- **The arm `r`**: the shape of `r + 1` claims, its words set in the order the arm sets them. -/
def snArm (r : ℕ) : List (Cmd SnName) :=
  [.eq (.v .odd) (.const ((statementShape (r + 1)).getD 1 0)),
    .eq (.v .place) (.const ((statementShape (r + 1)).getD 4 0)),
    .eq (.v .pad) (.const ((statementShape (r + 1)).getD 5 0)),
    .eq (.v .half) (.const ((statementShape (r + 1)).getD 0 0)),
    .eq (.v .pairs) (.const ((statementShape (r + 1)).getD 2 0)),
    .eq (.v .sel) (.const ((statementShape (r + 1)).getD 3 0))]

/-- `half_g`, the arm's times `m` periods' cells. -/
def snHalf : Tm SnName := .mul (.v .half) ((Tm.v .periods).powC leanPcsPeriodCells)

/-- `pairs_g`, the arm's times `m` periods' pairs. -/
def snPairs : Tm SnName := .mul (.v .pairs) ((Tm.v .periods).powC leanPcsPeriodPairs)

/-- `k_g = ksel · g`. -/
def snKg : Tm SnName := .mul (.v .ksel) (.const (word 2 0))

/-- The cell after the whole cells, at `msg · half_g`. -/
def snTail : Tm SnName := .mul (.v .msg) snHalf

/-- **`lean_pcs_statement(hl, out, ksel, tabs)`**, `lean_pcs_pack` (`pack`) of relation `Rp` and
`lean_pcs_shake` (`shake`) of relation `Rk`. -/
def snRef (pack shake : FnId) (Rp Rk : Reader → List E → List E → Prop) : Func SnName where
  params := [.hl, .out, .ksel, .tabs]
  body := [.range (.v .ksel) (.v .y) (.v .t1) (.v .t2) (.const (snBound leanPcsMaxClaims)),
    .range (.v .periods) (.v .py) (.v .pt1) (.v .pt2)
      (.const (snBound (leanPcsMaxClaims / leanPcsPeriod + 1))),
    .eq (.v .ksel) (.mul (.v .rsel) ((Tm.v .periods).powC leanPcsPeriod)),
    .range (.v .rsel) (.v .ry) (.v .rt1) (.v .rt2) (.const (snBound leanPcsPeriod)),
    .match_ (.v .rsel) ((List.range leanPcsPeriod).map snArm),
    .range snKg (.v .ky) (.v .kt1) (.v .kt2) (.const (snBound 256)),
    .load (.v .cnt) (.mul (.v .tabs) snKg) 0,
    .range snHalf (.v .hy) (.v .ht1) (.v .ht2) (.const (snBound (leanPcsStmtCells + 1))),
    .load (.const (statementTagCells.getD 0 0)) (.v .msg) 0,
    .load (.const (statementTagCells.getD 1 0)) (.v .msg) 1,
    .call pack Rp [.v .hl, .mul (.v .msg) (.const (word 4 0)), snHalf] [],
    .ifNz (.add (.v .odd) (.const (word 1 0)))
      [.load (.v .last) (.mul (.v .hl) ((Tm.v .ksel).powC 5)) 4, .load (.v .last) snTail 2]
      [.load (.const 0) snTail 2],
    .call shake Rk [.v .msg, snPairs, .v .sel, .add (.mul (.v .cnt) (.v .place)) (.v .pad)]
      [.v .d0, .v .d1, .v .d2],
    .inK (.v .lo) (.mul (.add (.v .d2) (.v .lo)) (.const (word 1 0 1))),
    .load (.v .d0) (.v .out) 0, .load (.v .d1) (.v .out) 1, .load (.v .lo) (.v .out) 2]
  rets := []

/-- **`assert log x < n`'s words**: `x` and its complement `y`, `x · y = g^(n - 1)`, read. -/
def RangeAt (rd : Reader) (x : E) (n : ℕ) : Prop :=
  ∃ y t1 t2, LoadHolds rd x 0 t1 ∧ snBound n = x * y ∧ LoadHolds rd y 0 t2

/-- **`lean_pcs_statement` at the arm `r` and the hinted `p = g^m`**, its callees' relations `Rp`
and `Rk`: `ksel = g^r · p^34`, each range check's words, the count's word `cnt` read in the window
table at `ksel · g`, and some buffer `msg` holding the tag, the lanes packed after it, the last lane
or zero in the cell after the whole cells, hashed at the shape of the arm and `m` periods, the pad
`cnt` where the count byte goes; at `out` the hash's first two words and the low limb of the third,
whose top limb is zero. -/
def StatementAt (Rp Rk : List E → List E → Prop) (rd : Reader) (hl out ksel tabs : E) (r : ℕ)
    (p : E) : Prop :=
  RangeAt rd ksel leanPcsMaxClaims ∧ RangeAt rd p (leanPcsMaxClaims / leanPcsPeriod + 1) ∧
    ksel = gen ^ r * p ^ leanPcsPeriod ∧ RangeAt rd (gen ^ r) leanPcsPeriod ∧
    RangeAt rd (ksel * gen) 256 ∧
    ∃ cnt msg, LoadHolds rd (tabs * (ksel * gen)) 0 cnt ∧
      RangeAt rd (gen ^ statementHalf (r + 1) * p ^ leanPcsPeriodCells) (leanPcsStmtCells + 1) ∧
      ReadsAt rd msg statementTagCells ∧
      Rp [hl, msg * gen ^ 2, gen ^ statementHalf (r + 1) * p ^ leanPcsPeriodCells] [] ∧
      (if (r + 1) % 2 = 1 then
        ∃ last, LoadHolds rd (hl * ksel ^ 5) 4 last ∧
          LoadHolds rd (msg * (gen ^ statementHalf (r + 1) * p ^ leanPcsPeriodCells)) 2 last
      else LoadHolds rd (msg * (gen ^ statementHalf (r + 1) * p ^ leanPcsPeriodCells)) 2 0) ∧
      ∃ d0 d1 d2, Rk [msg, gen ^ (statementWhole (r + 1) / 2) * p ^ leanPcsPeriodPairs,
          gen ^ statementSel (r + 1),
          cnt * litField (2 ^ (8 * statementOff (r + 1))) +
            litField (31 * 2 ^ (8 * statementOff (r + 1) + 8))] [d0, d1, d2] ∧
        d2.limb 2 = 0 ∧ ReadsAt rd out [d0, d1, ofK (d2.limb 0)]

/-- The arm `r` at a valuation. -/
theorem snArm_iff (ρ : SnName → E) {r : ℕ} (hr : r < leanPcsPeriod) :
    Cmd.SatList rd ρ (snArm r) ↔
      ρ .odd = word ((r + 1) % 2) 0 ∧ ρ .place = litField (2 ^ (8 * statementOff (r + 1))) ∧
        ρ .pad = litField (31 * 2 ^ (8 * statementOff (r + 1) + 8)) ∧
        ρ .half = gen ^ statementHalf (r + 1) ∧ ρ .pairs = gen ^ (statementWhole (r + 1) / 2) ∧
        ρ .sel = gen ^ statementSel (r + 1) := by
  simp only [snArm, statementShape_words (k := r + 1) (by omega) hr,
    Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, Tm.eval, List.getD_cons_succ,
    List.getD_cons_zero]

/-- The honest valuation of `lean_pcs_statement`'s names, at the arm's words. -/
def snVal (hl out ksel tabs y t1 t2 periods py pt1 pt2 rsel ry rt1 rt2 odd place pad half pairs sel
    ky kt1 kt2 cnt hy ht1 ht2 msg last d0 d1 d2 : E) : SnName → E
  | .hl => hl
  | .out => out
  | .ksel => ksel
  | .tabs => tabs
  | .y => y
  | .t1 => t1
  | .t2 => t2
  | .periods => periods
  | .py => py
  | .pt1 => pt1
  | .pt2 => pt2
  | .rsel => rsel
  | .ry => ry
  | .rt1 => rt1
  | .rt2 => rt2
  | .odd => odd
  | .place => place
  | .pad => pad
  | .half => half
  | .pairs => pairs
  | .sel => sel
  | .ky => ky
  | .kt1 => kt1
  | .kt2 => kt2
  | .cnt => cnt
  | .hy => hy
  | .ht1 => ht1
  | .ht2 => ht2
  | .msg => msg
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

/-- The powers the body raises, read as powers. -/
theorem sn_pows (ρ : SnName → E) :
    ((Tm.v SnName.periods).powC leanPcsPeriod).eval ρ = ρ .periods ^ leanPcsPeriod ∧
      snHalf.eval ρ = ρ .half * ρ .periods ^ leanPcsPeriodCells ∧
      snPairs.eval ρ = ρ .pairs * ρ .periods ^ leanPcsPeriodPairs ∧
      snKg.eval ρ = ρ .ksel * gen ∧
      ((Tm.v SnName.ksel).powC 5).eval ρ = ρ .ksel ^ 5 ∧
      snTail.eval ρ = ρ .msg * (ρ .half * ρ .periods ^ leanPcsPeriodCells) := by
  have hp : ∀ x : SnName, ∀ k, 1 ≤ k → ((Tm.v x).powC k).eval ρ = ρ x ^ k := fun x k hk =>
    Tm.powC_eval ρ _ hk
  have ehalf : snHalf.eval ρ = ρ .half * ρ .periods ^ leanPcsPeriodCells := by
    simp only [snHalf, Tm.eval, hp .periods leanPcsPeriodCells (by decide)]
  refine ⟨hp _ _ (by decide), ehalf, ?_, ?_, hp _ _ (by decide), ?_⟩
  · simp only [snPairs, Tm.eval, hp .periods leanPcsPeriodPairs (by decide)]
  · simp only [snKg, Tm.eval, word_gen]
  · simp only [snTail, Tm.eval, ehalf]

/-- `snRef`'s commands at a valuation. -/
private theorem snRef_body_iff (pack shake : FnId) (Rp Rk : Reader → List E → List E → Prop)
    (ρ : SnName → E) :
    Cmd.SatList rd ρ (snRef pack shake Rp Rk).body ↔
      (LoadHolds rd (ρ .ksel) 0 (ρ .t1) ∧ snBound leanPcsMaxClaims = ρ .ksel * ρ .y ∧
          LoadHolds rd (ρ .y) 0 (ρ .t2)) ∧
        (LoadHolds rd (ρ .periods) 0 (ρ .pt1) ∧
          snBound (leanPcsMaxClaims / leanPcsPeriod + 1) = ρ .periods * ρ .py ∧
          LoadHolds rd (ρ .py) 0 (ρ .pt2)) ∧
        ρ .ksel = ρ .rsel * ρ .periods ^ leanPcsPeriod ∧
        (LoadHolds rd (ρ .rsel) 0 (ρ .rt1) ∧ snBound leanPcsPeriod = ρ .rsel * ρ .ry ∧
          LoadHolds rd (ρ .ry) 0 (ρ .rt2)) ∧
        Cmd.SatArms rd ρ (ρ .rsel) 0 ((List.range leanPcsPeriod).map snArm) ∧
        (LoadHolds rd (ρ .ksel * gen) 0 (ρ .kt1) ∧ snBound 256 = ρ .ksel * gen * ρ .ky ∧
          LoadHolds rd (ρ .ky) 0 (ρ .kt2)) ∧
        LoadHolds rd (ρ .tabs * (ρ .ksel * gen)) 0 (ρ .cnt) ∧
        (LoadHolds rd (ρ .half * ρ .periods ^ leanPcsPeriodCells) 0 (ρ .ht1) ∧
          snBound (leanPcsStmtCells + 1) = ρ .half * ρ .periods ^ leanPcsPeriodCells * ρ .hy ∧
          LoadHolds rd (ρ .hy) 0 (ρ .ht2)) ∧
        LoadHolds rd (ρ .msg) 0 (statementTagCells.getD 0 0) ∧
        LoadHolds rd (ρ .msg) 1 (statementTagCells.getD 1 0) ∧
        Rp rd [ρ .hl, ρ .msg * word 4 0, ρ .half * ρ .periods ^ leanPcsPeriodCells] [] ∧
        (IsInK (ρ .odd + word 1 0) ∧
          (ρ .odd + word 1 0 = 0 → LoadHolds rd (ρ .hl * ρ .ksel ^ 5) 4 (ρ .last) ∧
            LoadHolds rd (ρ .msg * (ρ .half * ρ .periods ^ leanPcsPeriodCells)) 2 (ρ .last)) ∧
          (ρ .odd + word 1 0 ≠ 0 →
            LoadHolds rd (ρ .msg * (ρ .half * ρ .periods ^ leanPcsPeriodCells)) 2 0)) ∧
        Rk rd [ρ .msg, ρ .pairs * ρ .periods ^ leanPcsPeriodPairs, ρ .sel,
          ρ .cnt * ρ .place + ρ .pad] [ρ .d0, ρ .d1, ρ .d2] ∧
        (IsInK (ρ .lo) ∧ IsInK ((ρ .d2 + ρ .lo) * word 1 0 1)) ∧
        LoadHolds rd (ρ .out) 0 (ρ .d0) ∧ LoadHolds rd (ρ .out) 1 (ρ .d1) ∧
        LoadHolds rd (ρ .out) 2 (ρ .lo) := by
  obtain ⟨e34, ehalf, epairs, ekg, e5, etail⟩ := sn_pows ρ
  simp only [snRef, Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, List.map_cons,
    List.map_nil, Tm.eval]
  simp only [e34, ehalf, epairs, ekg, e5, etail]

/-- The `match` on `rsel`: the arm `r`, `rsel = g^r`. -/
private theorem snArms_iff (ρ : SnName → E) :
    Cmd.SatArms rd ρ (ρ .rsel) 0 ((List.range leanPcsPeriod).map snArm) ↔
      ∃ r < leanPcsPeriod, ρ .rsel = gen ^ r ∧ Cmd.SatList rd ρ (snArm r) := by
  rw [Cmd.satArms_iff]
  simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range, Nat.zero_add,
    ← gen_pow_eq_ofK]
  exact ⟨fun ⟨i, hi, h⟩ => ⟨i, hi, h⟩, fun ⟨i, hi, h⟩ => ⟨i, hi, h⟩⟩

private theorem out_reads {out d0 d1 lo : E} :
    (LoadHolds rd out 0 d0 ∧ LoadHolds rd out 1 d1 ∧ LoadHolds rd out 2 lo) ↔
      ReadsAt rd out [d0, d1, lo] := by
  constructor
  · rintro ⟨h0, h1, h2⟩ i hi
    have hi' : i < 3 := hi
    interval_cases i
    · exact h0
    · exact h1
    · exact h2
  · intro h
    exact ⟨h 0 (by simp), h 1 (by simp), h 2 (by simp)⟩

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

private theorem e4 : (word 4 0 : E) = gen ^ 2 := word_two_pow (a := 2) (by decide)

/-- **The honest valuation satisfies `snRef`'s commands** at the arm `r` and the hinted `p`, given
what each command reads and its callees' relations. -/
theorem snRef_sat (pack shake : FnId) (Rp Rk : Reader → List E → List E → Prop)
    {hl out ksel tabs y t1 t2 p py pt1 pt2 ry rt1 rt2 ky kt1 kt2 cnt hy ht1 ht2 msg last d0 d1 d2 : E}
    {r : ℕ} (hr : r < leanPcsPeriod)
    (hks : LoadHolds rd ksel 0 t1 ∧ snBound leanPcsMaxClaims = ksel * y ∧ LoadHolds rd y 0 t2)
    (hps : LoadHolds rd p 0 pt1 ∧ snBound (leanPcsMaxClaims / leanPcsPeriod + 1) = p * py ∧
      LoadHolds rd py 0 pt2)
    (hdiv : ksel = gen ^ r * p ^ leanPcsPeriod)
    (hrs : LoadHolds rd (gen ^ r) 0 rt1 ∧ snBound leanPcsPeriod = gen ^ r * ry ∧
      LoadHolds rd ry 0 rt2)
    (hkg : LoadHolds rd (ksel * gen) 0 kt1 ∧ snBound 256 = ksel * gen * ky ∧ LoadHolds rd ky 0 kt2)
    (hcnt : LoadHolds rd (tabs * (ksel * gen)) 0 cnt)
    (hhs : LoadHolds rd (gen ^ statementHalf (r + 1) * p ^ leanPcsPeriodCells) 0 ht1 ∧
      snBound (leanPcsStmtCells + 1) = gen ^ statementHalf (r + 1) * p ^ leanPcsPeriodCells * hy ∧
      LoadHolds rd hy 0 ht2)
    (htag : ReadsAt rd msg statementTagCells)
    (hpk : Rp rd [hl, msg * gen ^ 2, gen ^ statementHalf (r + 1) * p ^ leanPcsPeriodCells] [])
    (hite : if (r + 1) % 2 = 1 then LoadHolds rd (hl * ksel ^ 5) 4 last ∧
        LoadHolds rd (msg * (gen ^ statementHalf (r + 1) * p ^ leanPcsPeriodCells)) 2 last
      else LoadHolds rd (msg * (gen ^ statementHalf (r + 1) * p ^ leanPcsPeriodCells)) 2 0)
    (hk : Rk rd [msg, gen ^ (statementWhole (r + 1) / 2) * p ^ leanPcsPeriodPairs,
      gen ^ statementSel (r + 1),
      cnt * litField (2 ^ (8 * statementOff (r + 1))) +
        litField (31 * 2 ^ (8 * statementOff (r + 1) + 8))] [d0, d1, d2])
    (hd2 : d2.limb 2 = 0) (hout : ReadsAt rd out [d0, d1, ofK (d2.limb 0)]) :
    Cmd.SatList rd (snVal hl out ksel tabs y t1 t2 p py pt1 pt2 (gen ^ r) ry rt1 rt2
      (word ((r + 1) % 2) 0) (litField (2 ^ (8 * statementOff (r + 1))))
      (litField (31 * 2 ^ (8 * statementOff (r + 1) + 8))) (gen ^ statementHalf (r + 1))
      (gen ^ (statementWhole (r + 1) / 2)) (gen ^ statementSel (r + 1)) ky kt1 kt2 cnt hy ht1 ht2
      msg last d0 d1 d2)
      (snRef pack shake Rp Rk).body := by
  obtain ⟨ht0, ht1'⟩ := tag_reads.mpr htag
  obtain ⟨hs0, hs1, hs2⟩ := out_reads.mpr hout
  have hK : IsInK (word ((r + 1) % 2) 0 + word 1 0) := by
    rcases Nat.mod_two_eq_zero_or_one (r + 1) with h | h <;> rw [h] <;> decide
  refine (snRef_body_iff pack shake Rp Rk _).mpr ⟨hks, hps, hdiv, hrs, (snArms_iff _).mpr ⟨r, hr, rfl,
    (snArm_iff _ hr).mpr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩, hkg, hcnt, hhs, ht0, ht1', ?_,
    ⟨hK, fun h => ?_, fun h => ?_⟩, hk, ?_, hs0, hs1, hs2⟩
  · show Rp rd [hl, msg * word 4 0, gen ^ statementHalf (r + 1) * p ^ leanPcsPeriodCells] []
    rwa [e4]
  · rwa [ite_pos' ((odd_word (r + 1)).mp h)] at hite
  · rwa [ite_neg' fun e => h ((odd_word (r + 1)).mpr e)] at hite
  · have hsplit := split_iff d2 (ofK (d2.limb 0))
    rw [← word_y_inv] at hsplit
    exact hsplit.mpr ⟨hd2, rfl⟩

/-- **`snRef`'s relation**: it returns nothing, and `StatementAt` holds at some arm `r` and some
hinted word `p`. -/
theorem snRef_sem (pack shake : FnId) (Rp Rk : Reader → List E → List E → Prop)
    (hl out ksel tabs : E) (rets : List E) :
    (snRef pack shake Rp Rk).Sem rd [hl, out, ksel, tabs] rets ↔
      rets = [] ∧ ∃ r < leanPcsPeriod, ∃ p, StatementAt (Rp rd) (Rk rd) rd hl out ksel tabs r p := by
  constructor
  · rintro ⟨ρ, hp, hb, rfl⟩
    simp only [snRef, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hp
    obtain ⟨hks, hps, hdiv, hrs, harms, hkg, hcnt, hhs, ht0, ht1, hpk, hite, hk, hinK, hs0, hs1,
      hs2⟩ := (snRef_body_iff pack shake Rp Rk ρ).mp hb
    obtain ⟨r, hr, hsel, harm⟩ := (snArms_iff ρ).mp harms
    obtain ⟨eodd, eplace, epad, ehalf, epairs, esel⟩ := (snArm_iff ρ hr).mp harm
    rw [ehalf] at hhs hpk hite
    rw [eodd] at hite
    rw [epairs, esel, eplace, epad] at hk
    rw [hsel] at hdiv hrs
    have hd2 : (ρ .d2).limb 2 = 0 := ((word_y_inv ▸ split_iff (ρ .d2) (ρ .lo)).mp hinK).1
    have hlo : ρ .lo = ofK ((ρ .d2).limb 0) := by
      have := (word_y_inv ▸ split_iff (ρ .d2) (ρ .lo)).mp hinK
      exact this.2
    rw [hlo] at hs2
    refine ⟨rfl, r, hr, ρ .periods, ⟨_, _, _, hks⟩, ⟨_, _, _, hps⟩, hdiv, ⟨_, _, _, hrs⟩,
      ⟨_, _, _, hkg⟩, ρ .cnt, ρ .msg, hcnt, ⟨_, _, _, hhs⟩, tag_reads.mp ⟨ht0, ht1⟩, ?_, ?_, _, _, _,
      hk, hd2, out_reads.mp ⟨hs0, hs1, hs2⟩⟩
    · rwa [e4] at hpk
    · by_cases hodd : (r + 1) % 2 = 1
      · rw [ite_pos' hodd]
        exact ⟨_, hite.2.1 ((odd_word (r + 1)).mpr hodd)⟩
      · rw [ite_neg' hodd]
        exact hite.2.2 fun h => hodd ((odd_word (r + 1)).mp h)
  · rintro ⟨rfl, r, hr, p, ⟨y, t1, t2, hks⟩, ⟨py, pt1, pt2, hps⟩, hdiv, ⟨ry, rt1, rt2, hrs⟩,
      ⟨ky, kt1, kt2, hkg⟩, cnt, msg, hcnt, ⟨hy, ht1, ht2, hhs⟩, htag, hpk, hite, d0, d1, d2, hk, hd2,
      hout⟩
    by_cases hodd : (r + 1) % 2 = 1
    · rw [ite_pos' hodd] at hite
      obtain ⟨last, hl0, hl1⟩ := hite
      exact ⟨_, rfl, snRef_sat pack shake Rp Rk hr hks hps hdiv hrs hkg hcnt hhs htag hpk
        (by rw [ite_pos' hodd]; exact ⟨hl0, hl1⟩) hk hd2 hout, rfl⟩
    · rw [ite_neg' hodd] at hite
      exact ⟨_, rfl, snRef_sat (last := 0) pack shake Rp Rk hr hks hps hdiv hrs hkg hcnt hhs htag
        hpk (by rw [ite_neg' hodd]; exact hite) hk hd2 hout, rfl⟩

end
end LeanVM.Guest.B1.LeanPcs
