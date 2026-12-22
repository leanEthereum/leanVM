module

public import Fast.Keccak

/-!
# Keccak-f[1600] on lanes of several states, as the Rust computes it

`keccak256::lanes` (`crates/keccak256/src/lanes.rs`) writes the permutation once over a lane type
(`Lane`): a value holds one lane of each of `WIDTH` states, a vector register on x86-64 (`Avx2`,
four states, the backend of the `x86v3clmul` tier, which has no AVX-512) and a `u64` for one state.
Register `i` holds lane `i` of every state. The x86-64 form (`permute`) keeps two states and goes
through the rounds in pairs, one into each; a round forms an output row at a time, its five lanes
taken by π from the input after θ and rotated by ρ (`piRow`), then χ, ι on row `0`, and folds the
row into the next round's column parities (`chiRow`, carried in `c`). `permute_first_row` computes
only the first row of the last round.

`LaneOps S` is a lane type's operations. `permute` and `permuteFirstRow` are the Rust's over any of
them; `u64Ops` is the scalar backend and `vecOps w` the vector one, lane `l` of a value the word of
state `l`. The proofs:

- `round_u64`: a whole round on scalars is `Fast.Keccak.roundLanes`, the specification's round
  (`round_eq_roundLanes`), with the column parities of its output;
- `permute_u64`: `permute` on scalars is `keccakF1600`, and `permuteFirstRow_u64` agrees with it on
  the first row;
- `permute_vec`: on `w` states held lane-interleaved (`gather`), `permute` is `keccakF1600` of each
  (`scatter`), and `permuteFirstRow_vec` agrees on the first row;
- `keccakFMany_eq`: `keccak_f_many` is `keccakF1600` of each state.
-/

@[expose] public section

namespace ProverAsm.Model.Keccak

open LeanVM.Parameters LeanVM.Semantics LeanVM.Fast.Keccak

/-- A lane type's operations (`Lane`): a lane of every state from one word, XOR, rotation left by
`n < 64`, and χ on one lane, `a ^ (!b & c)`. -/
structure LaneOps (S : Type) where
  splat : UInt64 → S
  xor : S → S → S
  rotl : S → Nat → S
  chi : S → S → S → S

/-- The scalar backend, `impl Lane for u64`. -/
def u64Ops : LaneOps UInt64 where
  splat x := x
  xor a b := a ^^^ b
  rotl a n := Keccak.rot a n
  chi a b c := a ^^^ (~~~ b &&& c)

/-- A vector backend of `w` states, lane-wise: `Avx2` at `w = 4`, its rotation a shift pair. -/
def vecOps (w : Nat) : LaneOps (Vector UInt64 w) where
  splat x := Vector.replicate w x
  xor a b := Vector.ofFn fun l ↦ a[l] ^^^ b[l]
  rotl a n := Vector.ofFn fun l ↦ Keccak.rot a[l] n
  chi a b c := Vector.ofFn fun l ↦ a[l] ^^^ (~~~ b[l] &&& c[l])

/-- `Avx2`: four states in a YMM register, the `x86v3clmul` tier's backend. -/
abbrev avx2Ops : LaneOps (Vector UInt64 4) := vecOps 4

section Permutation

variable {S : Type} (ops : LaneOps S)

/-- `xor5`. -/
def xor5 (a b c d e : S) : S := ops.xor (ops.xor (ops.xor (ops.xor a b) c) d) e

/-- `parities`: the column parities. -/
def parities (a : Vector S 25) : Vector S 5 :=
  Vector.ofFn fun x ↦ xor5 ops a[x.val] a[x.val + 5] a[x.val + 10] a[x.val + 15] a[x.val + 20]

/-- `theta`: θ's effect on each column, `c[x - 1] ^ rotl(c[x + 1], 1)`. -/
def theta (c : Vector S 5) : Vector S 5 :=
  Vector.ofFn fun x ↦ ops.xor c[(x.val + 4) % 5] (ops.rotl c[(x.val + 1) % 5] 1)

/-- `t`: lane `i` after θ. -/
def t (a : Vector S 25) (d : Vector S 5) (i : Nat) (h : i < 25 := by decide) : S :=
  ops.xor a[i] d[i % 5]

/-- `pi_row`: output row `y`'s lanes before χ, each from where π takes it, rotated by its ρ. -/
def piRow (a : Vector S 25) (d : Vector S 5) : Nat → Vector S 5
  | 0 => #v[t ops a d 0, ops.rotl (t ops a d 6) 44, ops.rotl (t ops a d 12) 43,
      ops.rotl (t ops a d 18) 21, ops.rotl (t ops a d 24) 14]
  | 1 => #v[ops.rotl (t ops a d 3) 28, ops.rotl (t ops a d 9) 20, ops.rotl (t ops a d 10) 3,
      ops.rotl (t ops a d 16) 45, ops.rotl (t ops a d 22) 61]
  | 2 => #v[ops.rotl (t ops a d 1) 1, ops.rotl (t ops a d 7) 6, ops.rotl (t ops a d 13) 25,
      ops.rotl (t ops a d 19) 8, ops.rotl (t ops a d 20) 18]
  | 3 => #v[ops.rotl (t ops a d 4) 27, ops.rotl (t ops a d 5) 36, ops.rotl (t ops a d 11) 10,
      ops.rotl (t ops a d 17) 15, ops.rotl (t ops a d 23) 56]
  | _ => #v[ops.rotl (t ops a d 2) 62, ops.rotl (t ops a d 8) 55, ops.rotl (t ops a d 14) 39,
      ops.rotl (t ops a d 15) 41, ops.rotl (t ops a d 21) 2]

/-- `chi_row`'s row: χ, then ι on row `0`. -/
def chiRow (b : Vector S 5) (y : Nat) (rc : UInt64) : Vector S 5 :=
  let r := #v[ops.chi b[0] b[1] b[2], ops.chi b[1] b[2] b[3], ops.chi b[2] b[3] b[4],
    ops.chi b[3] b[4] b[0], ops.chi b[4] b[0] b[1]]
  if y = 0 then r.set 0 (ops.xor r[0] (ops.splat rc)) else r

/-- Output row `y` of a round from `a`, with θ's effects `d`. -/
def outRow (a : Vector S 25) (d : Vector S 5) (y : Nat) (rc : UInt64) : Vector S 5 :=
  chiRow ops (piRow ops a d y) y rc

/-- The column parities of rows `0..k + 1`, folded as `chi_row` folds them: row `0`'s, then each
next row XORed in. -/
def foldRows (row : Nat → Vector S 5) (x : Fin 5) : Nat → S
  | 0 => (row 0)[x]
  | k + 1 => ops.xor (foldRows row x k) (row (k + 1))[x]

/-- `round::<S, ROWS>`: one round from `a` into the first `rows` rows of `out`, the others left as
they were; `c` holds the column parities of `a` on entry and of the rows written on exit. -/
def round (rows : Nat) (a out : Vector S 25) (c : Vector S 5) (rc : UInt64) :
    Vector S 25 × Vector S 5 :=
  let d := theta ops c
  let row := fun y ↦ outRow ops a d y rc
  (Vector.ofFn fun i ↦ if i.val / 5 < rows then (row (i.val / 5))[i.val % 5]'(Nat.mod_lt _ (by decide))
      else out[i],
    if rows = 0 then c else Vector.ofFn fun x ↦ foldRows ops row x (rows - 1))

/-- The rounds in pairs, one into each state, with the round constants `rcs`: the states `a` and
`e` and the column parities `c` they leave. -/
def pairs : List UInt64 → Vector S 25 → Vector S 25 → Vector S 5 →
    Vector S 25 × Vector S 25 × Vector S 5
  | rc0 :: rc1 :: rcs, a, e, c =>
    let r0 := round ops 5 a e c rc0
    let r1 := round ops 5 r0.1 a r0.2 rc1
    pairs rcs r1.1 r0.1 r1.2
  | _, a, e, c => (a, e, c)

/-- `permute`: the 24 rounds, in pairs, from `a`, `e = a` and `a`'s parities. -/
def permute (a : Vector S 25) : Vector S 25 := (pairs ops keccakRC a a (parities ops a)).1

/-- `permute_first_row`: the rounds but the last two in pairs, then the second last whole and the
last on its first row alone. Only lanes `0..5` of the result are read. -/
def permuteFirstRow (a : Vector S 25) : Vector S 25 :=
  let p := pairs ops (keccakRC.take 22) a a (parities ops a)
  let r := round ops 5 p.1 p.2.1 p.2.2 (keccakRC.getD 22 0)
  (round ops 1 r.1 p.1 r.2 (keccakRC.getD 23 0)).1

end Permutation

/-! ## On scalars, the specification's permutation -/

theorem lane_eq (a : KeccakState) (i : Nat) (h : i < 25) : Keccak.lane a i = a[i] := by
  simp [Keccak.lane, h]

theorem rot_zero (x : UInt64) : Keccak.rot x 0 = x := by simp [Keccak.rot]

/-- The parities a whole round leaves are its output's, on any lane type. -/
theorem round_snd {S : Type} (ops : LaneOps S) (a out : Vector S 25) (c : Vector S 5) (rc : UInt64) :
    (round ops 5 a out c rc).2 = parities ops (round ops 5 a out c rc).1 := by
  apply Vector.ext
  intro x hx
  match x, hx with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ =>
    simp [round, parities, foldRows, xor5]

/-- Lane `i` of a round's output: its row's, if the round writes it, else what was there. -/
theorem round_fst_getElem {S : Type} (ops : LaneOps S) (rows : Nat) (a out : Vector S 25)
    (c : Vector S 5) (rc : UInt64) (i : Nat) (h : i < 25) :
    (round ops rows a out c rc).1[i] =
      if i / 5 < rows then (outRow ops a (theta ops c) (i / 5) rc)[i % 5]'(Nat.mod_lt _ (by decide))
      else out[i] := by
  simp [round]

/-- **A whole round on scalars is the specification's round**, `roundLanes`. -/
theorem round_u64_fst (a out : KeccakState) (rc : UInt64) :
    (round u64Ops 5 a out (parities u64Ops a) rc).1 = roundLanes a rc := by
  simp (disch := decide) only [roundLanes, lane_eq]
  apply Vector.ext
  intro i hi
  match i, hi with
  | n + 25, h => exact absurd h (by omega)
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _
  | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ =>
    simp only [round_fst_getElem, Nat.reduceDiv, Nat.reduceMod, Nat.reduceLT, ↓reduceIte, outRow,
      chiRow, piRow, theta, t, parities, xor5, u64Ops, Vector.getElem_ofFn, Vector.getElem_set,
      Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ,
      rot_zero, Nat.reduceAdd, Nat.reduceEqDiff]

/-- The parities `pairs` carries out are its state's, on any lane type. -/
theorem pairs_parities {S : Type} (ops : LaneOps S) :
    ∀ (rcs : List UInt64) (a e : Vector S 25),
      (pairs ops rcs a e (parities ops a)).2.2 = parities ops (pairs ops rcs a e (parities ops a)).1
  | rc0 :: rc1 :: rcs, a, e => by
    simp only [pairs, round_snd]
    exact pairs_parities ops rcs _ _
  | [], _, _ => rfl
  | [_], _, _ => rfl

/-- `pairs` on scalars is the specification's rounds, from a state whose parities `c` holds. -/
theorem pairs_u64 :
    ∀ (rcs : List UInt64), rcs.length % 2 = 0 → ∀ (a e : KeccakState),
      (pairs u64Ops rcs a e (parities u64Ops a)).1 = rcs.foldl roundLanes a
  | [], _, a, e => rfl
  | [_], h, _, _ => by simp at h
  | rc0 :: rc1 :: rcs, h, a, e => by
    have h' : rcs.length % 2 = 0 := by simp at h; omega
    simp only [pairs, List.foldl_cons, round_snd, round_u64_fst]
    exact pairs_u64 rcs h' _ _

theorem keccakF1600_eq_foldl (a : KeccakState) : keccakF1600 a = keccakRC.foldl roundLanes a := by
  rw [keccakF1600, round_eq_roundLanes]

/-- **`permute` on scalars is `keccakF1600`.** -/
theorem permute_u64 (a : KeccakState) : permute u64Ops a = keccakF1600 a := by
  rw [permute, pairs_u64 keccakRC (by decide), keccakF1600_eq_foldl]

/-- The first `rows` rows of a round do not depend on how many more it writes. -/
theorem round_fst_row {S : Type} (ops : LaneOps S) (rows : Nat) (a out : Vector S 25)
    (c : Vector S 5) (rc : UInt64) (i : Nat) (hi : i < 5 * rows) (h25 : i < 25) :
    (round ops rows a out c rc).1[i] = (round ops 5 a out c rc).1[i] := by
  have h1 : i / 5 < rows := by omega
  have h2 : i / 5 < 5 := by omega
  simp only [round, Vector.getElem_ofFn, h1, h2, ↓reduceIte]

theorem keccakRC_split :
    keccakRC = keccakRC.take 22 ++ [keccakRC.getD 22 0, keccakRC.getD 23 0] := by
  decide

/-- **`permute_first_row` on scalars agrees with `keccakF1600` on the first row.** -/
theorem permuteFirstRow_u64 (a : KeccakState) (i : Nat) (hi : i < 5) :
    (permuteFirstRow u64Ops a)[i] = (keccakF1600 a)[i] := by
  simp only [permuteFirstRow]
  rw [round_fst_row u64Ops 1 _ _ _ _ i (by omega) (by omega), pairs_parities, round_snd,
    round_u64_fst, round_u64_fst, pairs_u64 _ (by decide), keccakF1600_eq_foldl, keccakRC_split,
    List.foldl_append]
  rfl

/-! ## On lanes of several states, the scalar permutation of each -/

section Vec

variable {w : Nat}

/-- Lane `l` of every value: the words of state `l`. -/
def proj {n : Nat} (l : Fin w) (v : Vector (Vector UInt64 w) n) : Vector UInt64 n := v.map (·[l])

theorem proj_getElem {n : Nat} (l : Fin w) (v : Vector (Vector UInt64 w) n) (i : Nat) (h : i < n) :
    (proj l v)[i] = v[i][l] := by
  simp [proj]

theorem theta_proj (l : Fin w) (c : Vector (Vector UInt64 w) 5) :
    proj l (theta (vecOps w) c) = theta u64Ops (proj l c) := by
  apply Vector.ext; intro x hx
  simp [proj, theta, vecOps, u64Ops]

theorem parities_proj (l : Fin w) (a : Vector (Vector UInt64 w) 25) :
    proj l (parities (vecOps w) a) = parities u64Ops (proj l a) := by
  apply Vector.ext; intro x hx
  simp [proj, parities, xor5, vecOps, u64Ops]

theorem outRow_proj (l : Fin w) (a : Vector (Vector UInt64 w) 25) (d : Vector (Vector UInt64 w) 5)
    (y : Nat) (rc : UInt64) :
    proj l (outRow (vecOps w) a d y rc) = outRow u64Ops (proj l a) (proj l d) y rc := by
  apply Vector.ext; intro x hx
  match y with
  | 0 | 1 | 2 | 3 | _ + 4 =>
    match x, hx with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ =>
      simp [proj, outRow, chiRow, piRow, t, vecOps, u64Ops]

theorem foldRows_proj (l : Fin w) (row : Nat → Vector (Vector UInt64 w) 5) (x : Fin 5) :
    ∀ k, (foldRows (vecOps w) row x k)[l] = foldRows u64Ops (fun y ↦ proj l (row y)) x k
  | 0 => by simp [foldRows, proj]
  | k + 1 => by
    rw [foldRows, foldRows, ← foldRows_proj l row x k]
    simp [vecOps, u64Ops, proj]

theorem round_proj (l : Fin w) (rows : Nat) (a out : Vector (Vector UInt64 w) 25)
    (c : Vector (Vector UInt64 w) 5) (rc : UInt64) :
    (proj l (round (vecOps w) rows a out c rc).1, proj l (round (vecOps w) rows a out c rc).2) =
      round u64Ops rows (proj l a) (proj l out) (proj l c) rc := by
  have hrow : ∀ y, proj l (outRow (vecOps w) a (theta (vecOps w) c) y rc) =
      outRow u64Ops (proj l a) (theta u64Ops (proj l c)) y rc := by
    intro y; rw [outRow_proj, theta_proj]
  simp only [round, Prod.mk.injEq]
  constructor
  · apply Vector.ext; intro i hi
    simp only [proj, Vector.getElem_map, Vector.getElem_ofFn]
    split
    · have e := congrArg (fun v : Vector UInt64 5 ↦ v[i % 5]'(Nat.mod_lt _ (by decide))) (hrow (i / 5))
      simpa [proj] using e
    · simp
  · split
    · rfl
    · apply Vector.ext; intro x hx
      simp only [proj_getElem, Vector.getElem_ofFn]
      rw [foldRows_proj]
      simp only [hrow]

theorem round_proj_fst (l : Fin w) (rows : Nat) (a out : Vector (Vector UInt64 w) 25)
    (c : Vector (Vector UInt64 w) 5) (rc : UInt64) :
    proj l (round (vecOps w) rows a out c rc).1 =
      (round u64Ops rows (proj l a) (proj l out) (proj l c) rc).1 :=
  congrArg Prod.fst (round_proj l rows a out c rc)

theorem round_proj_snd (l : Fin w) (rows : Nat) (a out : Vector (Vector UInt64 w) 25)
    (c : Vector (Vector UInt64 w) 5) (rc : UInt64) :
    proj l (round (vecOps w) rows a out c rc).2 =
      (round u64Ops rows (proj l a) (proj l out) (proj l c) rc).2 :=
  congrArg Prod.snd (round_proj l rows a out c rc)

theorem pairs_proj (l : Fin w) :
    ∀ (rcs : List UInt64) (a e : Vector (Vector UInt64 w) 25) (c : Vector (Vector UInt64 w) 5),
      (proj l (pairs (vecOps w) rcs a e c).1, proj l (pairs (vecOps w) rcs a e c).2.1,
          proj l (pairs (vecOps w) rcs a e c).2.2) =
        pairs u64Ops rcs (proj l a) (proj l e) (proj l c)
  | rc0 :: rc1 :: rcs, a, e, c => by
    simp only [pairs]
    rw [pairs_proj l rcs]
    simp only [round_proj_fst, round_proj_snd]
  | [], _, _, _ => rfl
  | [_], _, _, _ => rfl

theorem permute_proj (l : Fin w) (a : Vector (Vector UInt64 w) 25) :
    proj l (permute (vecOps w) a) = permute u64Ops (proj l a) := by
  rw [permute, permute, ← parities_proj]
  exact congrArg Prod.fst (pairs_proj l keccakRC a a (parities (vecOps w) a))

theorem permuteFirstRow_proj (l : Fin w) (a : Vector (Vector UInt64 w) 25) :
    proj l (permuteFirstRow (vecOps w) a) = permuteFirstRow u64Ops (proj l a) := by
  have hp := pairs_proj l (keccakRC.take 22) a a (parities (vecOps w) a)
  have h1 := congrArg Prod.fst hp
  have h2 := congrArg (fun p ↦ p.2.1) hp
  have h3 := congrArg (fun p ↦ p.2.2) hp
  simp only at h1 h2 h3
  simp only [permuteFirstRow, round_proj_fst, round_proj_snd, h1, h2, h3, parities_proj]

/-- `w` states held lane-interleaved: register `i` holds lane `i` of every state. -/
def gather (states : Vector KeccakState w) : Vector (Vector UInt64 w) 25 :=
  Vector.ofFn fun i ↦ Vector.ofFn fun l ↦ states[l][i]

/-- The states back from their interleaved lanes. -/
def scatter (st : Vector (Vector UInt64 w) 25) : Vector KeccakState w :=
  Vector.ofFn fun l ↦ proj l st

theorem proj_gather (states : Vector KeccakState w) (l : Fin w) : proj l (gather states) = states[l] := by
  apply Vector.ext; intro i hi
  simp [proj, gather]

/-- **On `w` states held lane-interleaved, `permute` is `keccakF1600` of each.** -/
theorem permute_vec (states : Vector KeccakState w) :
    scatter (permute (vecOps w) (gather states)) = states.map keccakF1600 := by
  apply Vector.ext; intro l hl
  simp only [scatter, Vector.getElem_ofFn, Vector.getElem_map]
  rw [permute_proj, proj_gather, permute_u64]
  rfl

/-- **On `w` states held lane-interleaved, `permute_first_row` agrees with `keccakF1600` of each on
the first row.** -/
theorem permuteFirstRow_vec (states : Vector KeccakState w) (l : Fin w) (i : Nat) (hi : i < 5) :
    (scatter (permuteFirstRow (vecOps w) (gather states)))[l][i] = (keccakF1600 states[l])[i] := by
  have hp := permuteFirstRow_proj l (gather states)
  rw [proj_gather] at hp
  calc (scatter (permuteFirstRow (vecOps w) (gather states)))[l][i]
      = (proj l (permuteFirstRow (vecOps w) (gather states)))[i] := by simp [scatter]
    _ = (permuteFirstRow u64Ops states[l])[i] := by rw [hp]
    _ = (keccakF1600 states[l])[i] := permuteFirstRow_u64 _ _ hi

/-- The first `w` states of a list, for a group (`chunks_exact_mut`). -/
def group (states : List KeccakState) : Vector KeccakState w :=
  Vector.ofFn fun l ↦ states.getD l.val default

/-- `keccak_f_many_with`, on `groups` groups: each group of `w` states permuted lane-interleaved,
then the remainder one at a time. -/
def keccakFManyGroups : Nat → List KeccakState → List KeccakState
  | 0, states => states.map keccakF1600
  | g + 1, states =>
    (scatter (permute (vecOps w) (gather (group states)))).toList ++
      keccakFManyGroups g (states.drop w)

/-- `keccak_f_many_with`: `len / w` groups. -/
def keccakFMany (w : Nat) (states : List KeccakState) : List KeccakState :=
  keccakFManyGroups (w := w) (states.length / w) states

theorem group_toList (states : List KeccakState) (h : w ≤ states.length) :
    (group (w := w) states).toList = states.take w := by
  apply List.ext_getElem
  · simp [group, Nat.min_eq_left h]
  · intro i h1 h2
    have hi : i < states.length := by simp at h2; omega
    simp [group, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem keccakFManyGroups_eq :
    ∀ (g : Nat) (states : List KeccakState), g * w ≤ states.length →
      keccakFManyGroups (w := w) g states = states.map keccakF1600
  | 0, states, _ => rfl
  | g + 1, states, h => by
    have hw : w ≤ states.length := by rw [Nat.succ_mul] at h; omega
    rw [keccakFManyGroups, permute_vec, Vector.toList_map, group_toList _ hw,
      keccakFManyGroups_eq g _ (by rw [List.length_drop, Nat.succ_mul] at *; omega), ← List.map_append,
      List.take_append_drop]

/-- **`keccak_f_many` is `keccakF1600` of each state.** -/
theorem keccakFMany_eq (states : List KeccakState) :
    keccakFMany w states = states.map keccakF1600 :=
  keccakFManyGroups_eq _ _ (Nat.div_mul_le_self _ _)

end Vec

end ProverAsm.Model.Keccak

end
