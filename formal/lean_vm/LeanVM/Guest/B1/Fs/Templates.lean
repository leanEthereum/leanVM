/-
  LeanVM.Guest.B1.Fs.Templates

  The expansions of the guest's inline Fiat-Shamir helpers as statement templates, what they ask
  of a valuation, and what their cells are.
-/

module

public import LeanVM.Guest.B1.Common.Run
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Guest.Value.Tower
import Mathlib.Tactic.IntervalCases

/-!
# The inline Fiat-Shamir helpers

The helpers of the guest's sponge (`guests/lean_ethereum.py`, G below, its Fiat-Shamir section)
are `@inline`: their atoms sit in their callers' core IR, numbered by the caller. Their expansions
are uniform (`Expand.lean`, the compiler's `builtins.rs`), so each is a template over its operands
and its first value `b`; a caller's body is checked equal to its composition of templates by
kernel evaluation (`stmtsEqb_sound`).

* `fsPackT x b t` (`fs_pack`, with `top_limb`): the low limb of `x·y` (`x`'s top limb) hinted into
  `b + 2`, in `K`, the rate cells `b + 5 = x + y²·top` and `b + 7 = top + y·t`; `fsPackT_top`,
  `fsPackT_cells`: once the first is a `KECCAK` cell (top limb zero), `top` is `x`'s top limb and
  the cells are `Keccak.scalarCells x t` (`top_pin_iff`).
* `fsPackCellT x b t` (`fs_pack_cell`, for `x` with a zero top limb): the cells `b = x` (a copy)
  and `b + 1 = y·t`; `fsPackCellT_cells`.
* `fsNextT cur off b` (`fs_next`): the word at `cur·g^off` into `b`, then `fsPackT (.n b) (b + 1)
  dsObserve`: its cells `b + 6`, `b + 8`. `fsNextCellT` (`fs_next_cell`): the same with
  `fsPackCellT`, its cells `b + 1`, `b + 2`. `fsNonceT cur off b` (`fs_absorb_nonce`'s
  `fs_pack`): `fsNextT` with the tag `dsPowNonce`.
* `padRunT b`: the constant run `[0x01, 0, 0, 0, 0]` a scope's first `KECCAK` sets
  (`keccak_pad_run`), whose zeros every permutation's missing rate cells and value slots read;
  `rateIns k rate z` (`fs_perm(sp, rate, k)`): the eight rate values its `KECCAK` reads, `z` the
  run's first zero, or at three scalars the tail run `tail3T` sets.
* `stLoadT p b` (`state=sp` with `sp` a pointer): the five loads of the state's cells `8..12`
  through `p` into `b … b + 4` (`stLoadT_capOf`: through a pointer naming `S`, `capOf S`).
* `permA ins outs` (`fs_perm`'s `KECCAK`, flags `fsFlags`): the eight rate values then the state's
  five, `KECCAK` cells; its thirteen outputs are the cells of `permOf` of the words read
  (`holds_permA`), the carried sponge's next state (`permA_carried`, `permA_loaded` from five
  loaded words).
* `addrT b outs` (`fs_ptr(nxt)`): the address of a permutation's output run, a run of its state
  (`addrT_stateAt`).
* `challengeT s0 s1 b` (`challenge_from_state`): `s0 + y²·s1` of a permutation's first two cells,
  its `challengeOf` (`challengeT_value`). `challengeLanesT s0 s1 b` (`challenge_lanes`): `s1`
  split (`split_limbs`), then the challenge; its second value is the proof-of-work lane `powLane`
  (`challengeLanesT_values`), which `grind_check` reads (`grindOk_iff`).
* `stateAt_iff`, `capAt_iff`, `readsAt_two`, `ofWords_absorbAll_squeeze`: a returned run, the five
  loads, two stream words and a squeeze after up to four scalars, in the forms `vc` computes.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val}

/-! ## `fs_pack` -/

/-- `fs_pack(rate, k, x, tag)`'s atoms from the value `b`: `top_limb(x)`, the low limb of
`x·Y_TOWER` (the constant `y` at `b`, the product at `b + 1`), which is `x`'s top limb, hinted into
`b + 2` and checked in `K`; then `rate[2k] = x + Y_SQ * top` at `b + 5` (the constant `y²` at
`b + 3`, the product at `b + 4`) and `rate[2k + 1] = top + Y_TOWER * tag` at `b + 7` (the constant
`word 0 t` at `b + 6`). -/
def fsPackT (x : V) (b t : ℕ) : List Stmt :=
  [.atom (.const (.n b) (word 0 1)), .atom (.mul (.n (b + 1)) x (.n b)),
    .atom (.hint (.limbs (.n (b + 1)) [.n (b + 2)])),
    .atom (.assertInK (.n (b + 2)) (.n (b + 2))), .atom (.const (.n (b + 3)) (word 0 0 1)),
    .atom (.mul (.n (b + 4)) (.n (b + 3)) (.n (b + 2))), .atom (.add (.n (b + 5)) x (.n (b + 4))),
    .atom (.const (.n (b + 6)) (word 0 t)), .atom (.add (.n (b + 7)) (.n (b + 2)) (.n (b + 6)))]

/-- What `fsPackT` asks of a valuation: the product, the hinted top limb in `K`, and the two cells
it builds. -/
def FsPackOk (σ : Val) (x : V) (b t : ℕ) : Prop :=
  σ (.n b) = word 0 1 ∧ σ (.n (b + 1)) = σ x * σ (.n b) ∧
  IsInK (σ (.n (b + 2))) ∧ σ (.n (b + 3)) = word 0 0 1 ∧
    σ (.n (b + 4)) = σ (.n (b + 3)) * σ (.n (b + 2)) ∧ σ (.n (b + 5)) = σ x + σ (.n (b + 4)) ∧
    σ (.n (b + 6)) = word 0 t ∧ σ (.n (b + 7)) = σ (.n (b + 2)) + σ (.n (b + 6))

theorem holds_fsPackT (x : V) (b t : ℕ) (next : Prop) (kret : List E → Prop) :
    Stmt.HoldsList C rd σ (fsPackT x b t) next kret ↔ FsPackOk σ x b t ∧ next := by
  simp only [fsPackT, FsPackOk, Stmt.HoldsList, Stmt.Holds, Atom.Holds, true_and, and_self,
    and_assoc]

/-- **`fs_pack`'s top limb is the scalar's**, once the first cell is a `KECCAK` cell (its top limb
zero, as the permutation reading it requires): `top_pin_iff`. -/
theorem fsPackT_top {x : V} {b t : ℕ} (h : FsPackOk σ x b t) (hz : (σ (.n (b + 5))).limb 2 = 0) :
    σ (.n (b + 2)) = ofK ((σ x).limb 2) := by
  obtain ⟨-, -, hk, h3, h4, h5, -, -⟩ := h
  rw [h5, h4, h3, word_y_sq] at hz
  exact (top_pin_iff _ _).mp ⟨hk, hz⟩

/-- **`fs_pack`'s cells** are the scalar's rate cells `Keccak.scalarCells x t`, once the first is a
`KECCAK` cell. -/
theorem fsPackT_cells {x : V} {b t : ℕ} (h : FsPackOk σ x b t) (hz : (σ (.n (b + 5))).limb 2 = 0) :
    (σ (.n (b + 5)), σ (.n (b + 7))) = Keccak.scalarCells (σ x) t := by
  have htop := fsPackT_top h hz
  obtain ⟨-, -, -, h3, h4, h5, h6, h7⟩ := h
  rw [h5, h4, h3, h7, h6, htop, scalarCells_eq]

/-- The honest values of `fsPackT` on the word `x`: `x·y`, its low limb (`x`'s top limb), then the
cells' terms. -/
def fsPackVals (x : E) (t : ℕ) : ℕ → E
  | 0 => word 0 1
  | 1 => x * word 0 1
  | 2 => ofK (x.limb 2)
  | 3 => word 0 0 1
  | 4 => word 0 0 1 * ofK (x.limb 2)
  | 5 => (Keccak.scalarCells x t).1
  | 6 => word 0 t
  | _ => (Keccak.scalarCells x t).2

/-- The low limb of `x·y`, `top_limb`'s hint, is `x`'s top limb. -/
theorem mul_y_limb0 (x : E) : (x * word 0 1).limb 0 = x.limb 2 := by
  rw [word_y, eq_ofLimbs x, ofLimbs_mul_y]
  rfl

theorem fsPackOk_of_vals {x : V} {b t : ℕ} (h : ∀ i < 8, σ (.n (b + i)) = fsPackVals (σ x) t i) :
    FsPackOk σ x b t := by
  have e : ∀ i, i < 8 → σ (.n (b + i)) = fsPackVals (σ x) t i := h
  have e0 : σ (.n b) = fsPackVals (σ x) t 0 := e 0 (by omega)
  refine ⟨e0, ?_, ?_, e 3 (by omega), ?_, ?_, e 6 (by omega), ?_⟩
  · rw [e 1 (by omega), e0]; rfl
  · rw [e 2 (by omega)]; exact ofK_isInK _
  · rw [e 4 (by omega), e 3 (by omega), e 2 (by omega)]; rfl
  · rw [e 5 (by omega), e 4 (by omega)]
    exact congrArg Prod.fst (scalarCells_eq (σ x) t)
  · rw [e 7 (by omega), e 2 (by omega), e 6 (by omega)]
    exact congrArg Prod.snd (scalarCells_eq (σ x) t)

/-- **`fs_pack` in `vc`'s form**: a hinted top limb `l` in `K` whose first cell is a `KECCAK` cell
makes the two cells the scalar's rate cells. -/
theorem fsPack_pin {x l : E} (hl : IsInK l) (hz : (x + y * y * l).limb 2 = 0) (t : ℕ) :
    x + y * y * l = (Keccak.scalarCells x t).1 ∧ l + word 0 t = (Keccak.scalarCells x t).2 := by
  obtain rfl := (top_pin_iff _ _).mp ⟨hl, hz⟩
  rw [scalarCells_eq, word_y_sq]
  exact ⟨rfl, rfl⟩

/-- **`fs_pack`'s honest top limb** meets `vc`'s conditions: it is in `K` and both cells are
`KECCAK` cells. -/
theorem fsPack_honest (x : E) (t : ℕ) :
    IsInK (ofK (x.limb 2)) ∧ (x + y * y * ofK (x.limb 2)).limb 2 = 0 ∧
      (ofK (x.limb 2) + word 0 t).limb 2 = 0 := by
  refine ⟨ofK_isInK _, ?_, ?_⟩
  · rw [top_pin_eq]; rfl
  · have := (fsPack_pin (ofK_isInK (x.limb 2)) (by rw [top_pin_eq]; rfl) t).2
    rw [this]; rfl

/-- The rate cells of a scalar are `KECCAK` cells: their top limbs are zero. -/
theorem scalarCells_limb2 (x : E) (t : ℕ) :
    (Keccak.scalarCells x t).1.limb 2 = 0 ∧ (Keccak.scalarCells x t).2.limb 2 = 0 :=
  ⟨rfl, rfl⟩

/-! ## `fs_pack_cell` -/

/-- `fs_pack_cell(rate, k, x, tag)`'s atoms from the value `b`, for a word `x` whose top limb is
zero: `rate[2k] = x` (a copy into `b`) and `rate[2k + 1] = Y_TOWER * tag` (the constant `word 0 t`
at `b + 1`). -/
def fsPackCellT (x : V) (b t : ℕ) : List Stmt :=
  [.atom (.copy (.n b) x), .atom (.const (.n (b + 1)) (word 0 t))]

/-- What `fsPackCellT` asks of a valuation. -/
def FsPackCellOk (σ : Val) (x : V) (b t : ℕ) : Prop :=
  σ (.n b) = σ x ∧ σ (.n (b + 1)) = word 0 t

theorem holds_fsPackCellT (x : V) (b t : ℕ) (next : Prop) (kret : List E → Prop) :
    Stmt.HoldsList C rd σ (fsPackCellT x b t) next kret ↔ FsPackCellOk σ x b t ∧ next := by
  simp only [fsPackCellT, FsPackCellOk, Stmt.HoldsList, Stmt.Holds, Atom.Holds, and_assoc]

/-- **`fs_pack_cell`'s cells** are the scalar's rate cells, its top limb zero (a `KECCAK` cell, a
digest half, a `K` value). -/
theorem fsPackCellT_cells {x : V} {b t : ℕ} (h : FsPackCellOk σ x b t) (hz : (σ x).limb 2 = 0) :
    (σ (.n b), σ (.n (b + 1))) = Keccak.scalarCells (σ x) t := by
  rw [h.1, h.2, Value.Keccak.scalarCells, word, K.ofBits_zero, hz, ← eq_ofLimbs_of_limb2 hz]

/-! ## `fs_next`, `fs_next_cell` and the nonce -/

/-- `fs_next(rate, k, cursor)`'s atoms from the value `b`: the word at `cur·g^off` into `b`, then
`fs_pack` of it with the tag `DS_OBSERVE = 1`, its cells `b + 6`, `b + 8`. -/
def fsNextT (cur : V) (off b : ℕ) : List Stmt :=
  .atom (.load (.n b) cur off) :: fsPackT (.n b) (b + 1) dsObserve

theorem holds_fsNextT (cur : V) (off b : ℕ) (next : Prop) (kret : List E → Prop) :
    Stmt.HoldsList C rd σ (fsNextT cur off b) next kret ↔
      (LoadHolds rd (σ cur) off (σ (.n b)) ∧ FsPackOk σ (.n b) (b + 1) dsObserve) ∧ next := by
  rw [fsNextT, Stmt.HoldsList, Stmt.Holds, Atom.Holds, holds_fsPackT, and_assoc]

/-- `fs_next_cell(rate, k, cursor)`'s atoms from the value `b`: the word at `cur·g^off` into `b`,
then `fs_pack_cell` of it with the tag `DS_OBSERVE = 1`, its cells `b + 1`, `b + 2`. -/
def fsNextCellT (cur : V) (off b : ℕ) : List Stmt :=
  .atom (.load (.n b) cur off) :: fsPackCellT (.n b) (b + 1) dsObserve

theorem holds_fsNextCellT (cur : V) (off b : ℕ) (next : Prop) (kret : List E → Prop) :
    Stmt.HoldsList C rd σ (fsNextCellT cur off b) next kret ↔
      (LoadHolds rd (σ cur) off (σ (.n b)) ∧ FsPackCellOk σ (.n b) (b + 1) dsObserve) ∧ next := by
  rw [fsNextCellT, Stmt.HoldsList, Stmt.Holds, Atom.Holds, holds_fsPackCellT, and_assoc]

/-- `fs_absorb_nonce`'s `fs_pack` of the nonce `cursor[GEN ** 0]`, from the value `b`: the
nonce loaded into `b`, its cells `b + 6`, `b + 8` with the tag `DS_POW_NONCE = 4`. -/
def fsNonceT (cur : V) (off b : ℕ) : List Stmt :=
  .atom (.load (.n b) cur off) :: fsPackT (.n b) (b + 1) dsPowNonce

/-! ## The padding run and the rate -/

/-- The constant run a scope's first `KECCAK` sets (`keccak_pad_run`): the padding byte at `b`,
then the zeros `b + 1 … b + 4` that every permutation's missing rate cells read. -/
def padRunT (b : ℕ) : List Stmt :=
  [.atom (.const (.n b) keccakPadValue), .atom (.const (.n (b + 1)) 0),
    .atom (.const (.n (b + 2)) 0), .atom (.const (.n (b + 3)) 0), .atom (.const (.n (b + 4)) 0)]

/-- What `padRunT` asks of a valuation. -/
def PadRunOk (σ : Val) (b : ℕ) : Prop :=
  σ (.n b) = keccakPadValue ∧ σ (.n (b + 1)) = 0 ∧ σ (.n (b + 2)) = 0 ∧ σ (.n (b + 3)) = 0 ∧
    σ (.n (b + 4)) = 0

theorem holds_padRunT (b : ℕ) (next : Prop) (kret : List E → Prop) :
    Stmt.HoldsList C rd σ (padRunT b) next kret ↔ PadRunOk σ b ∧ next := by
  simp only [padRunT, PadRunOk, Stmt.HoldsList, Stmt.Holds, Atom.Holds, and_assoc]

/-- The eight rate values `fs_perm(sp, rate, k)`'s `KECCAK` reads: the first `2k` rate values,
then the padding run's zeros from `z`: `z` for a message cell `m0 … m3`, the run `z … z + 3` for
the tail of cells `4 … 7` when it holds no scalar. At three scalars the tail is the run `z … z + 3`
of the third scalar's cells and two zeros (`tail3T`). -/
def rateIns (k : ℕ) (rate : List V) (z : ℕ) : List V :=
  match k with
  | 0 => [.n z, .n z, .n z, .n z, .n z, .n (z + 1), .n (z + 2), .n (z + 3)]
  | 1 => rate.take 2 ++ [.n z, .n z, .n z, .n (z + 1), .n (z + 2), .n (z + 3)]
  | 2 | 3 => rate.take 4 ++ [.n z, .n (z + 1), .n (z + 2), .n (z + 3)]
  | _ => rate.take 8

theorem length_rateIns {k : ℕ} (hk : k ≤ 4) {rate : List V} (hr : 2 * k ≤ rate.length) (z : ℕ) :
    (rateIns k rate z).length = 8 := by
  match k, hk with
  | 0, _ => rfl
  | 1, _ => simp [rateIns]; omega
  | 2, _ => simp [rateIns]; omega
  | 3, _ => simp [rateIns]; omega
  | 4, _ => simp [rateIns]; omega

/-- `fs_perm(sp, rate, 3)`'s tail run from `t` (`tail=[rate[4], rate[5], 0, 0]`): copies of the
third scalar's two cells `r4`, `r5`, then two zeros. -/
def tail3T (r4 r5 : V) (t : ℕ) : List Stmt :=
  [.atom (.copy (.n t) r4), .atom (.copy (.n (t + 1)) r5), .atom (.const (.n (t + 2)) 0),
    .atom (.const (.n (t + 3)) 0)]

/-- What `tail3T` asks of a valuation. -/
def Tail3Ok (σ : Val) (r4 r5 : V) (t : ℕ) : Prop :=
  σ (.n t) = σ r4 ∧ σ (.n (t + 1)) = σ r5 ∧ σ (.n (t + 2)) = 0 ∧ σ (.n (t + 3)) = 0

theorem holds_tail3T (r4 r5 : V) (t : ℕ) (next : Prop) (kret : List E → Prop) :
    Stmt.HoldsList C rd σ (tail3T r4 r5 t) next kret ↔ Tail3Ok σ r4 r5 t ∧ next := by
  simp only [tail3T, Tail3Ok, Stmt.HoldsList, Stmt.Holds, Atom.Holds, and_assoc]

/-- The rate words of a permutation taking the scalars `ps`, each with its tag: their rate cells
(`fs_pack`, `pendCells`), then zeros to eight. -/
def tagRate (ps : List (E × ℕ)) : List E :=
  pendCells ps ++ List.replicate (8 - 2 * ps.length) 0

theorem tagRate_eq (ps : List (E × ℕ)) (h : ps.length ≤ 4) : tagRate ps = rateOf ps := by
  rw [rateOf_eq_cells ps h, tagRate]

/-- **The rate words of `rateIns`** on the padding run's zeros and the packed scalars `ps`, other
than three: the tail is the padding run's. -/
theorem rateIns_words {ps : List (E × ℕ)} (hl : ps.length ≤ 4) (h3 : ps.length ≠ 3) {rate : List V}
    {z : ℕ} (hz : PadRunOk σ (z - 1)) (hz1 : 1 ≤ z)
    (hr : (rate.take (2 * ps.length)).map σ = pendCells ps) :
    (rateIns ps.length rate z).map σ = rateOf ps := by
  have h0 : σ (.n z) = 0 := by have := hz.2.1; rwa [Nat.sub_add_cancel hz1] at this
  have h1 : σ (.n (z + 1)) = 0 := by
    have := hz.2.2.1; rwa [show z - 1 + 2 = z + 1 by omega] at this
  have h2 : σ (.n (z + 2)) = 0 := by
    have := hz.2.2.2.1; rwa [show z - 1 + 3 = z + 2 by omega] at this
  have h3' : σ (.n (z + 3)) = 0 := by
    have := hz.2.2.2.2; rwa [show z - 1 + 4 = z + 3 by omega] at this
  rw [← tagRate_eq ps hl, tagRate, ← hr]
  match ps, hl, h3 with
  | [], _, _ => simp [rateIns, h0, h1, h2, h3']
  | [_], _, _ => simp [rateIns, h0, h1, h2, h3']
  | [_, _], _, _ => simp [rateIns, h0, h1, h2, h3']
  | [_, _, _, _], _, _ => simp [rateIns]

/-- **The rate words of `rateIns 3`** on the tail run `tail3T` of the third scalar's cells, the
rate values `rate` the packed scalars `ps`. -/
theorem rateIns_words_three {ps : List (E × ℕ)} (hl : ps.length = 3) {rate : List V} {t : ℕ}
    (ht : Tail3Ok σ (rate.getD 4 default) (rate.getD 5 default) t)
    (hr : (rate.take 6).map σ = pendCells ps) :
    (rateIns 3 rate t).map σ = rateOf ps := by
  rw [← tagRate_eq ps (by omega), tagRate]
  match ps, hl, rate with
  | [_, _, _], _, r0 :: r1 :: r2 :: r3 :: r4 :: r5 :: _ =>
    simp only [pendCells, List.take, List.map, List.flatMap_cons, List.flatMap_nil, List.cons_append,
      List.nil_append, List.cons.injEq] at hr
    obtain ⟨e0, e1, e2, e3, e4, e5, -⟩ := hr
    simp only [List.getD_cons_succ, List.getD_cons_zero] at ht
    simp [rateIns, pendCells, e0, e1, e2, e3, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2, e4, e5]
  | [_, _, _], _, [] | [_, _, _], _, [_] | [_, _, _], _, [_, _] | [_, _, _], _, [_, _, _]
  | [_, _, _], _, [_, _, _, _] | [_, _, _], _, [_, _, _, _, _] => simp [pendCells] at hr

/-! ## Loading the state through a pointer -/

/-- The run of `n` values from `b`. -/
def vRun (b n : ℕ) : List V := (List.range n).map fun k ↦ .n (b + k)

@[simp] theorem length_vRun (b n : ℕ) : (vRun b n).length = n := by simp [vRun]

theorem getElem_vRun (b n k : ℕ) (hk : k < (vRun b n).length) : (vRun b n)[k] = .n (b + k) := by
  simp [vRun]

/-- `state=sp` with `sp` a pointer (`state_run`): the five loads of the state's cells `8..12`
through `p` into `b … b + 4`. -/
def stLoadT (p : V) (b : ℕ) : List Stmt :=
  [.atom (.load (.n b) p 8), .atom (.load (.n (b + 1)) p 9), .atom (.load (.n (b + 2)) p 10),
    .atom (.load (.n (b + 3)) p 11), .atom (.load (.n (b + 4)) p 12)]

/-- What `stLoadT` asks of a valuation: the five loaded words. -/
def StLoadOk (rd : Reader) (σ : Val) (p : V) (b : ℕ) : Prop :=
  ∀ j < 5, LoadHolds rd (σ p) (8 + j) (σ (.n (b + j)))

theorem holds_stLoadT (p : V) (b : ℕ) (next : Prop) (kret : List E → Prop) :
    Stmt.HoldsList C rd σ (stLoadT p b) next kret ↔ StLoadOk rd σ p b ∧ next := by
  simp only [stLoadT, StLoadOk, Stmt.HoldsList, Stmt.Holds, Atom.Holds]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, hn⟩
    refine ⟨fun j hj ↦ ?_, hn⟩
    match j, hj with
    | 0, _ => exact h0
    | 1, _ => exact h1
    | 2, _ => exact h2
    | 3, _ => exact h3
    | 4, _ => exact h4
  · rintro ⟨h, hn⟩
    exact ⟨h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega), hn⟩

/-- **The five loads through a pointer naming `S`** read `capOf S`. -/
theorem stLoadT_capOf {p : V} {b : ℕ} {S : KeccakState} (h : StLoadOk rd σ p b)
    (hp : PtrOf rd (σ p) S) : (vRun b 5).map σ = capOf S :=
  hp.loads (by simp) fun j hj ↦ by simpa [vRun] using h j hj

/-! ## One permutation -/

/-- The value slots of a `KECCAK` without `val`: both at the scope's zero run `z`, `z + 1`
(`keccak_pad_run() + 1`). -/
def zeroSlots (z : ℕ) : List V := [.n z, .n (z + 1), .n z, .n (z + 1)]

/-- `fs_perm`'s `KECCAK` atom: the thirteen values `ins` it reads, the eight rate values then the
state's five (cells `8..12`), its value slots at the zero run `z`, and the thirteen of its output
run `outs`. -/
def permA (ins outs : List V) (z : ℕ) : Stmt := .atom (.keccak (ins ++ zeroSlots z) outs fsFlags)

/-- **`fs_perm`'s atom holds**, its slots zero, exactly when the thirteen words it reads are
`KECCAK` cells (their top limbs zero) and its thirteen output values are the cells of `permOf` of
them. -/
theorem holds_keccak_permA {ins outs : List V} (hi : ins.length = 13) (ho : outs.length = 13)
    {z : ℕ} (hz : σ (.n z) = 0 ∧ σ (.n (z + 1)) = 0) :
    (Atom.keccak (ins ++ zeroSlots z) outs fsFlags).Holds rd σ ↔
      (∀ k : Fin 13, (σ (ins[k.val]'(by omega))).limb 2 = 0) ∧
        ∀ c : Fin 13, σ (outs[c.val]'(by omega)) = cellsOfState (permOf (ins.map σ)) false c := by
  have hl : (ins ++ zeroSlots z).length = 17 := by simp [hi, zeroSlots]
  have hp : permOf ((ins ++ zeroSlots z).map σ) = permOf (ins.map σ) := by
    rw [List.map_append]
    exact permOf_append (cells := ins.map σ) (by rw [List.length_map, hi]) _
  rw [holds_keccak_fs hl ho, hp]
  have hs : ∀ k : Fin 4, σ ((ins ++ zeroSlots z)[13 + k.val]'(by omega)) = 0 := fun k ↦ by
    have e : (ins ++ zeroSlots z)[13 + k.val]'(by omega) = (zeroSlots z)[k.val]'(by
        simp [zeroSlots]) := by
      rw [List.getElem_append_right (by omega)]
      congr 1
      omega
    rw [e]
    match k with
    | 0 => exact hz.1
    | 1 => exact hz.2
    | 2 => exact hz.1
    | 3 => exact hz.2
  have ht : ∀ k : Fin 13, (σ ((ins ++ zeroSlots z)[k.val]'(by omega))).limb 2 =
      (σ (ins[k.val]'(by omega))).limb 2 := fun k ↦ by
    rw [List.getElem_append_left (by omega)]
  simp only [hs, ht, implies_true, true_and]

/-- **`fs_perm`'s statement holds**, its slots zero, exactly when the thirteen words it reads are
`KECCAK` cells and its thirteen output values are the cells of `permOf` of them. -/
theorem holds_permA {ins outs : List V} (hi : ins.length = 13) (ho : outs.length = 13) {z : ℕ}
    (hz : σ (.n z) = 0 ∧ σ (.n (z + 1)) = 0) (next : Prop) (kret : List E → Prop) :
    Stmt.HoldsList C rd σ [permA ins outs z] next kret ↔
      ((∀ k : Fin 13, (σ (ins[k.val]'(by omega))).limb 2 = 0) ∧
        ∀ c : Fin 13, σ (outs[c.val]'(by omega)) = cellsOfState (permOf (ins.map σ)) false c) ∧
        next := by
  simp only [permA, Stmt.HoldsList, Stmt.Holds]
  rw [holds_keccak_permA hi ho hz]

/-- The values `outs` hold the cells of the state `S` in the even layout (a permutation's output
run). -/
def RunOf (σ : Val) (outs : List V) (S : KeccakState) : Prop :=
  ∀ k (hk : k < 13), σ (outs.getD k default) = cellsOfState S false ⟨k, hk⟩

theorem runOf_of_holds {outs : List V} (ho : outs.length = 13) {S : KeccakState}
    (h : ∀ c : Fin 13, σ (outs[c.val]'(by omega)) = cellsOfState S false c) : RunOf σ outs S :=
  fun k hk ↦ by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact h ⟨k, hk⟩

/-- A run of `S`'s cells holds its `capOf` at `8..12`, what the next permutation reads of it. -/
theorem RunOf.cap_eq {outs : List V} {S : KeccakState} (h : RunOf σ outs S) (ho : outs.length = 13) :
    (outs.drop 8).map σ = capOf S := by
  refine List.ext_getElem (by simp [capOf, ho]) fun j hj _ ↦ ?_
  have hj5 : j < 5 := by simp [ho] at hj; omega
  have := h (8 + j) (by omega)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at this
  simp only [List.getElem_map, List.getElem_drop, this]
  interval_cases j <;> rfl

/-- **A permutation of the carried sponge** (`fs_perm`): on the rate words of the waiting scalars
and the state's `capOf`, the output run holds the carried sponge's next state. -/
theorem permA_carried {ins outs : List V} (ho : outs.length = 13) {S : KeccakState}
    {pend : List (E × ℕ)} (hin : ins.map σ = rateOf pend ++ capOf S)
    (h : ∀ c : Fin 13, σ (outs[c.val]'(by omega)) = cellsOfState (permOf (ins.map σ)) false c) :
    RunOf σ outs (⟨S, pend⟩ : Fs).perm := by
  rw [hin, permOf_carried] at h
  exact runOf_of_holds ho h

/-- **A permutation from five loaded words** (`fs_perm` from a pointer): the output run holds the
next state of the sponge `ofCap` of the words. -/
theorem permA_loaded {ins outs : List V} (ho : outs.length = 13) {ws : List E}
    {pend : List (E × ℕ)} (hin : ins.map σ = rateOf pend ++ ws)
    (h : ∀ c : Fin 13, σ (outs[c.val]'(by omega)) = cellsOfState (permOf (ins.map σ)) false c) :
    RunOf σ outs (⟨ofCap ws, pend⟩ : Fs).perm := by
  rw [hin, permOf_ofCap] at h
  exact runOf_of_holds ho h

/-! ## The returned pointer -/

/-- `fs_ptr(nxt)`: the address of the output run `outs` into `b`. -/
def addrT (b : ℕ) (outs : List V) : Stmt := .atom (.frameAddr (.n b) outs)

/-- **`fs_ptr` of a permutation's output run** is a run of its state. -/
theorem addrT_stateAt {b : ℕ} {outs : List V} (ho : outs.length = 13) {S : KeccakState}
    (h : (Atom.frameAddr (.n b) outs).Holds rd σ) (hr : RunOf σ outs S) : StateAt rd (σ (.n b)) S :=
  stateAt_of_frameAddr h ho fun k hk ↦ by
    have := hr k hk
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at this

/-! ## `challenge_from_state` and `challenge_lanes` -/

/-- `challenge_from_state(state)` from the value `b`: `state[0] + Y_SQ * state[1]` of a
permutation's first two output cells `s0`, `s1`, the constant `y²` at `b`, the product at `b + 1`,
the challenge at `b + 2`. -/
def challengeT (s0 s1 : V) (b : ℕ) : List Stmt :=
  [.atom (.const (.n b) (word 0 0 1)), .atom (.mul (.n (b + 1)) (.n b) s1),
    .atom (.add (.n (b + 2)) s0 (.n (b + 1)))]

/-- What `challengeT` asks of a valuation. -/
def ChallengeOk (σ : Val) (s0 s1 : V) (b : ℕ) : Prop :=
  σ (.n b) = word 0 0 1 ∧ σ (.n (b + 1)) = σ (.n b) * σ s1 ∧ σ (.n (b + 2)) = σ s0 + σ (.n (b + 1))

theorem holds_challengeT (s0 s1 : V) (b : ℕ) (next : Prop) (kret : List E → Prop) :
    Stmt.HoldsList C rd σ (challengeT s0 s1 b) next kret ↔ ChallengeOk σ s0 s1 b ∧ next := by
  simp only [challengeT, ChallengeOk, Stmt.HoldsList, Stmt.Holds, Atom.Holds, and_assoc]

/-- **`challenge_from_state`**: on a permutation's first two output cells, the challenge is its
state's (`challengeOf_cells`). -/
theorem challengeT_value {s0 s1 : V} {b : ℕ} {S : KeccakState} (h : ChallengeOk σ s0 s1 b)
    (h0 : σ s0 = cellsOfState S false 0) (h1 : σ s1 = cellsOfState S false 1) :
    σ (.n (b + 2)) = challengeOf S := by
  rw [h.2.2, h.2.1, h.1, h0, h1, word_y_sq, Keccak.challengeOf_cells]

/-- The honest values of `challengeT` on the cells `c0`, `c1`. -/
def challengeVals (c0 c1 : E) : ℕ → E
  | 0 => word 0 0 1
  | 1 => word 0 0 1 * c1
  | _ => c0 + word 0 0 1 * c1

theorem challengeOk_of_vals {s0 s1 : V} {b : ℕ}
    (h : ∀ i < 3, σ (.n (b + i)) = challengeVals (σ s0) (σ s1) i) : ChallengeOk σ s0 s1 b := by
  have e : ∀ i, i < 3 → σ (.n (b + i)) = challengeVals (σ s0) (σ s1) i := h
  have e0 : σ (.n b) = challengeVals (σ s0) (σ s1) 0 := e 0 (by omega)
  refine ⟨e0, ?_, ?_⟩
  · rw [e 1 (by omega), e0]; rfl
  · rw [e 2 (by omega), e 1 (by omega)]; rfl

/-- The proof of work a permutation's output carries: its lane `3` as a word of `K`
(`challenge_lanes`' second value, what `grind_check` reads). -/
def powLane (S : KeccakState) : E := ofK (K.ofLane (Keccak.lane S 3))

theorem powLane_isInK (S : KeccakState) : IsInK (powLane S) := ofK_isInK _

theorem powLane_lane (S : KeccakState) : ((powLane S).limb 0).lane = Keccak.lane S 3 := rfl

/-- `challenge_lanes(state)` from the value `b`: `split_limbs(state[1])`, its low limb hinted into
`b`, the high one `(state[1] + lo)·Y_INV` at `b + 3` (the sum at `b + 1`, the constant `y⁻¹` at
`b + 2`), both checked in `K`; then `challengeT` from `b + 4`, the challenge at `b + 6`. -/
def challengeLanesT (s0 s1 : V) (b : ℕ) : List Stmt :=
  ([.atom (.hint (.limbs s1 [.n b])), .atom (.add (.n (b + 1)) s1 (.n b)),
    .atom (.const (.n (b + 2)) (word 1 0 1)), .atom (.mul (.n (b + 3)) (.n (b + 1)) (.n (b + 2))),
    .atom (.assertInK (.n b) (.n (b + 3)))] : List Stmt) ++ challengeT s0 s1 (b + 4)

/-- What `challengeLanesT` asks of a valuation. -/
def ChallengeLanesOk (σ : Val) (s0 s1 : V) (b : ℕ) : Prop :=
  σ (.n (b + 1)) = σ s1 + σ (.n b) ∧ σ (.n (b + 2)) = word 1 0 1 ∧
    σ (.n (b + 3)) = σ (.n (b + 1)) * σ (.n (b + 2)) ∧ (IsInK (σ (.n b)) ∧ IsInK (σ (.n (b + 3)))) ∧
    ChallengeOk σ s0 s1 (b + 4)

theorem holds_challengeLanesT (s0 s1 : V) (b : ℕ) (next : Prop) (kret : List E → Prop) :
    Stmt.HoldsList C rd σ (challengeLanesT s0 s1 b) next kret ↔
      ChallengeLanesOk σ s0 s1 b ∧ next := by
  rw [challengeLanesT, holdsList_append, holds_challengeT]
  simp only [ChallengeLanesOk, Stmt.HoldsList, Stmt.Holds, Atom.Holds, true_and, and_assoc]

/-- **`challenge_lanes`**: on a permutation's first two output cells, its values are the state's
challenge and its proof-of-work lane (`split_iff`, `powLane_cells`). -/
theorem challengeLanesT_values {s0 s1 : V} {b : ℕ} {S : KeccakState}
    (h : ChallengeLanesOk σ s0 s1 b) (h0 : σ s0 = cellsOfState S false 0)
    (h1 : σ s1 = cellsOfState S false 1) :
    σ (.n (b + 6)) = challengeOf S ∧ σ (.n (b + 3)) = powLane S := by
  obtain ⟨e1, e2, e3, ⟨k0, k3⟩, hc⟩ := h
  refine ⟨challengeT_value hc h0 h1, ?_⟩
  rw [e3, e2, e1, word_y_inv] at k3 ⊢
  have hz : (σ s1).limb 2 = 0 := by rw [h1]; rfl
  obtain ⟨-, hlo⟩ := (split_iff _ _).mp ⟨k0, k3⟩
  rw [hlo, split_hi hz, h1, powLane, Keccak.powLane_cells]

/-- The honest values of `challengeLanesT` on the cells `c0`, `c1` (`c1`'s top limb zero). -/
def challengeLanesVals (c0 c1 : E) : ℕ → E
  | 0 => ofK (c1.limb 0)
  | 1 => c1 + ofK (c1.limb 0)
  | 2 => word 1 0 1
  | 3 => (c1 + ofK (c1.limb 0)) * word 1 0 1
  | i => challengeVals c0 c1 (i - 4)

theorem challengeLanesOk_of_vals {s0 s1 : V} {b : ℕ} (hz : (σ s1).limb 2 = 0)
    (h : ∀ i < 7, σ (.n (b + i)) = challengeLanesVals (σ s0) (σ s1) i) :
    ChallengeLanesOk σ s0 s1 b := by
  have e : ∀ i, i < 7 → σ (.n (b + i)) = challengeLanesVals (σ s0) (σ s1) i := h
  have e0 : σ (.n b) = challengeLanesVals (σ s0) (σ s1) 0 := e 0 (by omega)
  have hs := (split_iff (σ s1) (ofK ((σ s1).limb 0))).mpr ⟨hz, rfl⟩
  refine ⟨?_, e 2 (by omega), ?_, ⟨?_, ?_⟩, challengeOk_of_vals fun i hi ↦ ?_⟩
  · rw [e 1 (by omega), e0]; rfl
  · rw [e 3 (by omega), e 1 (by omega), e 2 (by omega)]; rfl
  · rw [e0]; exact hs.1
  · rw [e 3 (by omega)]
    show IsInK ((σ s1 + ofK ((σ s1).limb 0)) * word 1 0 1)
    rw [word_y_inv]; exact hs.2
  · rw [show b + 4 + i = b + (i + 4) by omega, e (i + 4) (by omega)]
    rfl

/-- **`challenge_lanes`' split in `vc`'s form**: on a cell `c₁` with a zero top limb, the hinted
low limb `lo` and the derived `(c₁ + lo)·y⁻¹` lie in `K` exactly when the latter is `c₁`'s high
limb. -/
theorem challengeLanes_vc {c1 : E} (hz : c1.limb 2 = 0) (P : E → Prop) :
    (∃ lo, IsInK lo ∧ IsInK ((c1 + lo) * y⁻¹) ∧ P ((c1 + lo) * y⁻¹)) ↔ P (ofK (c1.limb 1)) := by
  constructor
  · rintro ⟨lo, h0, h1, h⟩
    obtain ⟨-, rfl⟩ := (split_iff c1 lo).mp ⟨h0, h1⟩
    rwa [split_hi hz] at h
  · intro h
    obtain ⟨h0, h1⟩ := (split_iff c1 (ofK (c1.limb 0))).mpr ⟨hz, rfl⟩
    exact ⟨_, h0, h1, by rwa [split_hi hz]⟩

/-- A state's proof-of-work lane is its cell `1`'s high limb. -/
theorem powLane_eq (S : KeccakState) : powLane S = ofK ((cellsOfState S false 1).limb 1) := by
  rw [powLane, Keccak.powLane_cells]

/-- **The proof of work** of a grind (`Fs.GrindOk`, `powOk` of lane `3`) is `grind_check`'s
condition on the nonce's permutation's `powLane`. -/
theorem grindOk_iff {s : Fs} {bits : ℕ} (n : E) :
    s.GrindOk bits n ↔ ((powLane (s.nonceState n)).limb 0).lane.toNat % 2 ^ bits = 0 := by
  rw [Fs.GrindOk, powOk, decide_eq_true_iff, powLane_lane]

/-! ## The forms `vc` writes -/

/-- A state's thirteen cells in the even layout, as `vc` writes a permutation's output run. -/
def cellsList (S : KeccakState) : List E :=
  [cellsOfState S false 0, cellsOfState S false 1, cellsOfState S false 2, cellsOfState S false 3,
    cellsOfState S false 4, cellsOfState S false 5, cellsOfState S false 6, cellsOfState S false 7,
    cellsOfState S false 8, cellsOfState S false 9, cellsOfState S false 10,
    cellsOfState S false 11, cellsOfState S false 12]

theorem stateAt_iff {rd : Reader} {p : E} {S : KeccakState} :
    StateAt rd p S ↔ IsInK p ∧ ∀ k < 13, ∀ w : E, rd (p.limb 0 * addressOfIndex k) = some w →
      w = (cellsList S).getD k 0 := by
  constructor
  · rintro ⟨hp, h⟩
    refine ⟨hp, fun k hk w hw ↦ ?_⟩
    rw [h k hk w ⟨hp, hw⟩]
    interval_cases k <;> rfl
  · rintro ⟨hp, h⟩
    refine ⟨hp, fun k hk w hw ↦ ?_⟩
    rw [h k hk w hw.2]
    interval_cases k <;> rfl

theorem capAt_iff {rd : Reader} {p : E} {ws : List E} :
    CapAt rd p ws ↔ ∃ w0 w1 w2 w3 w4, ws = [w0, w1, w2, w3, w4] ∧ LoadHolds rd p 8 w0 ∧
      LoadHolds rd p 9 w1 ∧ LoadHolds rd p 10 w2 ∧ LoadHolds rd p 11 w3 ∧ LoadHolds rd p 12 w4 ∧
      (w0.limb 2 = 0 ∧ w1.limb 2 = 0 ∧ w2.limb 2 = 0 ∧ w3.limb 2 = 0 ∧ w4.limb 2 = 0) := by
  constructor
  · rintro ⟨hl, h⟩
    match ws, hl with
    | [w0, w1, w2, w3, w4], _ =>
      exact ⟨w0, w1, w2, w3, w4, rfl, (h 0 (by omega)).1, (h 1 (by omega)).1, (h 2 (by omega)).1,
        (h 3 (by omega)).1, (h 4 (by omega)).1, (h 0 (by omega)).2, (h 1 (by omega)).2,
        (h 2 (by omega)).2, (h 3 (by omega)).2, (h 4 (by omega)).2⟩
  · rintro ⟨w0, w1, w2, w3, w4, rfl, h0, h1, h2, h3, h4, t0, t1, t2, t3, t4⟩
    refine ⟨rfl, fun j hj ↦ ?_⟩
    match j, hj with
    | 0, _ => exact ⟨h0, t0⟩
    | 1, _ => exact ⟨h1, t1⟩
    | 2, _ => exact ⟨h2, t2⟩
    | 3, _ => exact ⟨h3, t3⟩
    | 4, _ => exact ⟨h4, t4⟩

theorem readsAt_two {rd : Reader} {p a b : E} :
    ReadsAt rd p [a, b] ↔ LoadHolds rd p 0 a ∧ LoadHolds rd p 1 b := by
  constructor
  · intro h
    exact ⟨h 0 (by simp), h 1 (by simp)⟩
  · rintro ⟨ha, hb⟩ k hk
    match k, hk with
    | 0, _ => exact ha
    | 1, _ => exact hb

/-- **Up to four scalars absorbed on the loaded words, then a squeeze**: the permutation of their
rate cells and the words, `vc`'s form. -/
theorem ofWords_absorbAll_squeeze (ws xs : List E) (t : ℕ) (hx : xs.length ≤ 4) :
    ((Fs.ofWords ws).absorbAll xs t).squeeze =
      (challengeOf (keccakF1600 (stateOfCells (cells13 (pendCells (xs.map (·, t)) ++
          List.replicate (8 - 2 * xs.length) 0 ++ ws)) false)),
        ⟨keccakF1600 (stateOfCells (cells13 (pendCells (xs.map (·, t)) ++
          List.replicate (8 - 2 * xs.length) 0 ++ ws)) false), []⟩) := by
  have hs : (Fs.ofWords ws).absorbAll xs t = ⟨ofCap ws, xs.map (·, t)⟩ := by
    rw [absorbAll_short _ xs t (by simpa [Fs.ofWords] using hx)]
    rfl
  have hr : rateOf (xs.map (·, t)) = pendCells (xs.map (·, t)) ++
      List.replicate (8 - 2 * xs.length) 0 := by
    rw [rateOf_eq_cells _ (by simpa using hx), List.length_map]
  rw [hs, Fs.squeeze, ← permOf_ofCap, hr, permOf]

/-! ## Absorbing scalars -/

/-- Absorb scalars, each with its own tag. -/
def Fs.absorbPairs (s : Fs) (ps : List (E × ℕ)) : Fs := ps.foldl (fun s p ↦ s.absorb p.1 p.2) s

/-- Absorbing below a full queue appends. -/
theorem Fs.absorbPairs_short (s : Fs) (ps : List (E × ℕ)) (h : s.pend.length + ps.length ≤ 4) :
    s.absorbPairs ps = ⟨s.state, s.pend ++ ps⟩ := by
  induction ps generalizing s with
  | nil => simp [Fs.absorbPairs]
  | cons p ps ih =>
    simp only [List.length_cons] at h
    have hl : s.pend.length ≠ rateScalars := by unfold rateScalars; omega
    simp only [Fs.absorbPairs, List.foldl_cons] at ih ⊢
    rw [show s.absorb p.1 p.2 = ⟨s.state, s.pend ++ [(p.1, p.2)]⟩ by simp [Fs.absorb, hl],
      ih _ (by simp; omega)]
    simp

/-- A run of the state's cells holds its `capOf` at `8..12`. -/
theorem ptrAt_of_reads {q : E} {S : KeccakState} (hq : ReadsAt rd q (cellsList S)) : PtrAt rd q S := by
  intro j hj
  interval_cases j
  exacts [hq 8 (by simp [cellsList]), hq 9 (by simp [cellsList]), hq 10 (by simp [cellsList]),
    hq 11 (by simp [cellsList]), hq 12 (by simp [cellsList])]

/-- A run of 13 values starts at its first and continues with the next 12. -/
theorem vRun_13 (r : ℕ) : vRun r 13 = .n r :: vRun (r + 1) 12 := by
  simp [vRun, List.range_succ_eq_map, Nat.add_comm, Nat.add_left_comm]

/-- Entry `k < 13` of a run of 13 values from `r` is the value `r + k`. -/
theorem vRun13_get (r k : ℕ) (hk : k < 13) :
    (V.n r :: vRun (r + 1) 12)[k]'(by simp; omega) = .n (r + k) := by
  interval_cases k <;> rfl

/-- A run of a state's cells is a run of the state. -/
theorem stateAt_of_readsAt {rd : Reader} {q : E} {S : KeccakState} (hq : ReadsAt rd q (cellsList S)) :
    StateAt rd q S :=
  ⟨(hq 0 (by simp [cellsList])).1, fun k hk w hw => by
    have := (hq k (by simpa [cellsList] using hk)).2
    rw [hw.2] at this
    rw [Option.some.inj this]
    interval_cases k <;> rfl⟩

end
end LeanVM.Guest.B1
