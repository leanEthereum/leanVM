/-
  Guest.Functions.FiatShamir.Templates

  The expansions of the guest's inline Fiat-Shamir helpers as statement templates, what they ask
  of a valuation, and what their cells are.
-/

module

public import Guest.Functions.Common.Run
import Mathlib.Tactic.IntervalCases

/-!
# The inline Fiat-Shamir helpers

The helpers of the guest's sponge (`guests/lean_ethereum.py`, G below, its Fiat-Shamir section)
are `@inline`: their atoms sit in their callers' core IR, numbered by the caller. Their expansions
are uniform (`Expand.lean`, the compiler's `builtins.rs`), so each is a template over its operands
and its first value `b`; a caller's body is checked equal to its composition of templates by
kernel evaluation (`stmtsEqb_sound`).

* `fsPackT x b t` (`fs_pack`): the rate cells `b = x` (a copy) and `b + 1 = y·t` (a constant,
  `word 0 t`); `fsPackT_cells`: they are `Keccak.scalarCells x t`.
* `fsNextT cur off b` (`fs_next`): the word at `cur·g^off` into `b`, then `fsPackT (.n b) (b + 1)
  dsObserve`: its cells `b + 1`, `b + 2`. `fsNonceT cur off b` (`fs_absorb_nonce`'s `fs_pack`):
  the same with the tag `dsPowNonce`.
* `padRunT b`: the constant run `[0x01, 0, 0, 0, 0]` a scope's first `KECCAK` sets
  (`keccak_pad_run`), whose zeros every permutation's missing rate cells and value slots read;
  `rateIns k rate z` (`fs_perm(sp, rate, k)`): the eight rate values its `KECCAK` reads, `z` the
  run's first zero, or at three scalars the tail run `tail3T` sets.
* `stLoadT p b` (`state=sp` with `sp` a pointer): the five loads of the state's cells `8..12`
  through `p` into `b … b + 4` (`stLoadT_capOf`: through a pointer naming `S`, `capOf S`).
* `permA ins outs` (`fs_perm`'s `KECCAK`, flags `fsFlags`): the eight rate values then the state's
  five; its thirteen outputs are the cells of `permOf` of the words read (`holds_permA`), the
  carried sponge's next state (`permA_carried`, `permA_loaded` from five loaded words).
* `addrT b outs` (`fs_ptr(nxt)`): the address of a permutation's output run, a run of its state
  (`addrT_stateAt`).
* `challengeT s0 b` (`challenge_from_state`, a returned `nxt[0]`): the copy into `b` of a
  permutation's challenge cell, `challengeOf` (`cellsOfState_zero`), its second cell `powCell`
  (`cellsOfState_one`) carrying a grind's proof of work (`grindSqueeze_cells`).
* `stateAt_iff`, `capAt_iff`, `readsAt_two`, `ofWords_absorbAll_squeeze`: a returned run, the five
  loads, two stream words and a squeeze after up to four scalars, in the forms `vc` computes.
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value Common
  Common.Parameters
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Common.Transcript

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val}

/-! ## `fs_pack` -/

/-- `fs_pack(rate, k, x, tag)`'s atoms from the value `b`: `rate[2k] = x` (a copy into `b`) and
`rate[2k + 1] = Y_TOWER * tag` (the constant `word 0 t` at `b + 1`). -/
def fsPackT (x : V) (b t : ℕ) : List Stmt :=
  [.atom (.copy (.n b) x), .atom (.const (.n (b + 1)) (word 0 t))]

/-- What `fsPackT` asks of a valuation. -/
def FsPackOk (σ : Val) (x : V) (b t : ℕ) : Prop :=
  σ (.n b) = σ x ∧ σ (.n (b + 1)) = word 0 t

theorem holds_fsPackT (x : V) (b t : ℕ) (next : Prop) (kret : List E → Prop) :
    Stmt.HoldsList C rd σ (fsPackT x b t) next kret ↔ FsPackOk σ x b t ∧ next := by
  simp only [fsPackT, FsPackOk, Stmt.HoldsList, Stmt.Holds, Atom.Holds, and_assoc]

/-- **`fs_pack`'s cells** are the scalar's rate cells `Keccak.scalarCells x t`. -/
theorem fsPackT_cells {x : V} {b t : ℕ} (h : FsPackOk σ x b t) :
    (σ (.n b), σ (.n (b + 1))) = Keccak.scalarCells (σ x) t := by
  rw [h.1, h.2]
  rfl

/-- The honest values of `fsPackT` on the word `x`. -/
def fsPackVals (x : E) (t : ℕ) : ℕ → E
  | 0 => x
  | _ => word 0 t

theorem fsPackOk_of_vals {x : V} {b t : ℕ} (h : ∀ i < 2, σ (.n (b + i)) = fsPackVals (σ x) t i) :
    FsPackOk σ x b t :=
  ⟨h 0 (by omega), h 1 (by omega)⟩

/-! ## `fs_next` and the nonce -/

/-- `fs_next(rate, k, cursor)`'s atoms from the value `b`: the word at `cur·g^off` into `b`, then
`fs_pack` of it with the tag `DS_OBSERVE = 1`, its cells `b + 1`, `b + 2`. -/
def fsNextT (cur : V) (off b : ℕ) : List Stmt :=
  .atom (.load (.n b) cur off) :: fsPackT (.n b) (b + 1) dsObserve

theorem holds_fsNextT (cur : V) (off b : ℕ) (next : Prop) (kret : List E → Prop) :
    Stmt.HoldsList C rd σ (fsNextT cur off b) next kret ↔
      (LoadHolds rd (σ cur) off (σ (.n b)) ∧ FsPackOk σ (.n b) (b + 1) dsObserve) ∧ next := by
  rw [fsNextT, Stmt.HoldsList, Stmt.Holds, Atom.Holds, holds_fsPackT, and_assoc]

/-- `fs_absorb_nonce`'s `fs_pack` of the nonce `cursor[GEN ** 0]`, from the value `b`: the
nonce loaded into `b`, its cells `b + 1`, `b + 2` with the tag `DS_POW_NONCE = 4`. -/
def fsNonceT (cur : V) (off b : ℕ) : List Stmt :=
  .atom (.load (.n b) cur off) :: fsPackT (.n b) (b + 1) dsPowNonce

theorem holds_fsNonceT (cur : V) (off b : ℕ) (next : Prop) (kret : List E → Prop) :
    Stmt.HoldsList C rd σ (fsNonceT cur off b) next kret ↔
      (LoadHolds rd (σ cur) off (σ (.n b)) ∧ FsPackOk σ (.n b) (b + 1) dsPowNonce) ∧ next := by
  rw [fsNonceT, Stmt.HoldsList, Stmt.Holds, Atom.Holds, holds_fsPackT, and_assoc]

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
(`fs_pack`), then zeros to eight. -/
def tagRate (ps : List (E × ℕ)) : List E :=
  ps.flatMap (fun p ↦ [p.1, word 0 p.2]) ++ List.replicate (8 - 2 * ps.length) 0

theorem tagRate_eq (ps : List (E × ℕ)) (h : ps.length ≤ 4) : tagRate ps = rateOf ps := by
  rw [rateOf_eq_cells ps h, tagRate, pendCells]
  rfl

/-- **The rate words of `rateIns`** on the padding run's zeros and the packed scalars `ps`, other
than three: the tail is the padding run's. -/
theorem rateIns_words {ps : List (E × ℕ)} (hl : ps.length ≤ 4) (h3 : ps.length ≠ 3) {rate : List V}
    {z : ℕ} (hz : PadRunOk σ (z - 1)) (hz1 : 1 ≤ z)
    (hr : (rate.take (2 * ps.length)).map σ = ps.flatMap (fun p ↦ [p.1, word 0 p.2])) :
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
    (hr : (rate.take 6).map σ = ps.flatMap (fun p ↦ [p.1, word 0 p.2])) :
    (rateIns 3 rate t).map σ = rateOf ps := by
  rw [← tagRate_eq ps (by omega), tagRate]
  match ps, hl, rate with
  | [_, _, _], _, r0 :: r1 :: r2 :: r3 :: r4 :: r5 :: _ =>
    simp only [List.take, List.map, List.flatMap_cons, List.flatMap_nil, List.cons_append,
      List.nil_append, List.cons.injEq] at hr
    obtain ⟨e0, e1, e2, e3, e4, e5, -⟩ := hr
    simp only [List.getD_cons_succ, List.getD_cons_zero] at ht
    simp [rateIns, e0, e1, e2, e3, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2, e4, e5]
  | [_, _, _], _, [] | [_, _, _], _, [_] | [_, _, _], _, [_, _] | [_, _, _], _, [_, _, _]
  | [_, _, _], _, [_, _, _, _] | [_, _, _], _, [_, _, _, _, _] => simp at hr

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

/-- **`fs_perm`'s atom holds**, its slots zero, exactly when its thirteen output values are the
cells of `permOf` of the thirteen words it reads. -/
theorem holds_keccak_permA {ins outs : List V} (hi : ins.length = 13) (ho : outs.length = 13)
    {z : ℕ} (hz : σ (.n z) = 0 ∧ σ (.n (z + 1)) = 0) :
    (Atom.keccak (ins ++ zeroSlots z) outs fsFlags).Holds rd σ ↔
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
  simp only [hs, implies_true, true_and]

/-- **`fs_perm`'s statement holds**, its slots zero, exactly when its thirteen output values are
the cells of `permOf` of the thirteen words it reads. -/
theorem holds_permA {ins outs : List V} (hi : ins.length = 13) (ho : outs.length = 13) {z : ℕ}
    (hz : σ (.n z) = 0 ∧ σ (.n (z + 1)) = 0) (next : Prop) (kret : List E → Prop) :
    Stmt.HoldsList C rd σ [permA ins outs z] next kret ↔
      (∀ c : Fin 13, σ (outs[c.val]'(by omega)) = cellsOfState (permOf (ins.map σ)) false c) ∧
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

/-! ## `challenge_from_state` -/

/-- `challenge_from_state(state)` (or a returned `nxt[0]`): the copy of the state's cell `0`
into `b`. -/
def challengeT (s0 : V) (b : ℕ) : List Stmt := [.atom (.copy (.n b) s0)]

/-- What `challengeT` asks of a valuation. -/
def ChallengeOk (σ : Val) (s0 : V) (b : ℕ) : Prop := σ (.n b) = σ s0

theorem holds_challengeT (s0 : V) (b : ℕ) (next : Prop) (kret : List E → Prop) :
    Stmt.HoldsList C rd σ (challengeT s0 b) next kret ↔ ChallengeOk σ s0 b ∧ next := by
  simp only [challengeT, ChallengeOk, Stmt.HoldsList, Stmt.Holds, Atom.Holds]

/-- **A state's cell `0` is its challenge** (`challenge_from_state`). -/
theorem cellsOfState_zero (S : KeccakState) : cellsOfState S false 0 = challengeOf S := by
  simp [cellsOfState, cellLanes, challengeOf]

/-- The second cell a permutation writes: its lanes `2` and `3`, whose low limb carries a grind's
proof of work (`grind_check`). -/
def powCell (S : KeccakState) : E := E.ofLimbs (K.ofLane (Keccak.lane S 2)) (K.ofLane (Keccak.lane S 3))

/-- **A state's cell `1` is its `powCell`.** -/
theorem cellsOfState_one (S : KeccakState) : cellsOfState S false 1 = powCell S := by
  simp [cellsOfState, cellLanes, powCell]

/-- **The proof of work** (`absorbNonce`'s lane `2`) is the low limb of `powCell`. -/
theorem lane_two_powCell (S : KeccakState) : Keccak.lane S 2 = ((powCell S).limb 0).lane := rfl

/-- **`challenge_from_state`**: a copy of a permutation's challenge cell is its challenge. -/
theorem challengeT_value {s0 : V} {b : ℕ} {S : KeccakState} (h : ChallengeOk σ s0 b)
    (h0 : σ s0 = challengeOf S) : σ (.n b) = challengeOf S := by
  rw [h, h0]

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
      LoadHolds rd p 9 w1 ∧ LoadHolds rd p 10 w2 ∧ LoadHolds rd p 11 w3 ∧ LoadHolds rd p 12 w4 := by
  constructor
  · rintro ⟨hl, h⟩
    match ws, hl with
    | [w0, w1, w2, w3, w4], _ =>
      exact ⟨w0, w1, w2, w3, w4, rfl, h 0 (by omega), h 1 (by omega), h 2 (by omega),
        h 3 (by omega), h 4 (by omega)⟩
  · rintro ⟨w0, w1, w2, w3, w4, rfl, h0, h1, h2, h3, h4⟩
    refine ⟨rfl, fun j hj ↦ ?_⟩
    match j, hj with
    | 0, _ => exact h0
    | 1, _ => exact h1
    | 2, _ => exact h2
    | 3, _ => exact h3
    | 4, _ => exact h4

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
      (cellsOfState (keccakF1600 (stateOfCells (cells13 (xs.flatMap (fun x ↦ [x, word 0 t]) ++
          List.replicate (8 - 2 * xs.length) 0 ++ ws)) false)) false 0,
        ⟨keccakF1600 (stateOfCells (cells13 (xs.flatMap (fun x ↦ [x, word 0 t]) ++
          List.replicate (8 - 2 * xs.length) 0 ++ ws)) false), []⟩) := by
  have hs : (Fs.ofWords ws).absorbAll xs t = ⟨ofCap ws, xs.map (·, t)⟩ := by
    rw [absorbAll_short _ xs t (by simpa [Fs.ofWords] using hx)]
    rfl
  have hr : rateOf (xs.map (·, t)) = xs.flatMap (fun x ↦ [x, word 0 t]) ++
      List.replicate (8 - 2 * xs.length) 0 := by
    rw [rateOf_eq_cells _ (by simpa using hx), pendCells, List.flatMap_map, List.length_map]
    rfl
  rw [hs, Fs.squeeze, ← permOf_ofCap, hr, permOf, cellsOfState_zero]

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

/-! ## A grind then a challenge (`fs_grind_squeeze`) -/

/-- **`fs_grind_squeeze`'s meaning**, from its permutation's cells: at `bits ≠ 0`, the challenge
cell and the second cell of the nonce's permutation, the `grind_check` on the second passing (the
low `bits` bits of its low limb zero), give `Fs.GrindOk` and `Fs.grindSqueeze`'s challenge and
sponge. -/
theorem grindSqueeze_cells {s : Fs} {bits : ℕ} (hb : bits ≠ 0) (n : E) (c0 c1 : E)
    (h0 : c0 = challengeOf (s.nonceState n)) (h1 : c1 = powCell (s.nonceState n))
    (hpow : (c1.limb 0).lane.toNat % 2 ^ bits = 0) :
    s.GrindOk bits n ∧ (s.grindSqueeze bits n).1 = c0 ∧
      (s.grindSqueeze bits n).2 = ⟨s.nonceState n, []⟩ := by
  rw [Fs.grindSqueeze_pos s hb n, h0]
  refine ⟨Or.inr ?_, rfl, rfl⟩
  rw [lane_two_powCell, ← h1]
  exact decide_eq_true hpow

/-- The proof of work passes exactly when `grind_check`'s condition holds of the nonce's
permutation's second cell. -/
theorem grindOk_iff {s : Fs} {bits : ℕ} (hb : bits ≠ 0) (n : E) :
    s.GrindOk bits n ↔ ((powCell (s.nonceState n)).limb 0).lane.toNat % 2 ^ bits = 0 := by
  rw [Fs.GrindOk, lane_two_powCell, powOk, decide_eq_true_iff]
  exact ⟨fun h => h.resolve_left hb, Or.inr⟩

end
end LeanVM.Guest.Functions
