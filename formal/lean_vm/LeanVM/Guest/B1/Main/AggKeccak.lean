/-
  LeanVM.Guest.B1.Main.AggKeccak

  The `KECCAK` atoms of `aggregate_claims` and of its absorbing loop, exact.
-/

module

public import LeanVM.Guest.B1.Common.PathKeccak
public import LeanVM.Guest.B1.Main.AggBody
import LeanVM.Guest.B1.Common.Find
public import LeanVM.Guest.B1.Fs.PermKeccak
public import LeanVM.Guest.B1.Main.Interface
public import LeanVM.Guest.B1.Main.AggAtTB
import LeanVM.Guest.Value.KeccakConst
import Mathlib.Tactic.FinCases
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«aggregate_claims»
import LeanVM.Guest.Data.ValNames.«aggregate_claims_loop0»

/-!
# The batching's sponge, exact

`aggregate_claims` runs one transcript over its children's statements and claims:

* `aggregate_claims_keccakExact`: the seed, a fresh block over the batching label's cells writing a token naming
  `Batch.batchSeed` (`seed_out`); the last row's permutation, from the token `41` naming the state of a sponge `S`
  with four waiting scalars whose rate cells are the row's words `42` to `49`; the grinding nonce `56` absorbed with
  the tag `dsPowNonce` and permuted (`Fs.nonceState`), writing the challenge `58` and the proof of work's cell `59`.
* `aggregate_claims_loop0_keccakExact`: one child's row: the waiting scalars of the row's sponge `S` permuted, then
  twelve blocks of four observed scalars (`l0Blocks`), each permutation continuing the one before (`l0Fs`).

Each permutation is `keccakExact_perm` on its carried sponge. The tokens the node writes name the sponges' states;
the challenge and second cells of the permutations nothing reads are hypotheses (`hfull`'s words in
`aggregate_claims`, `hcd` in the loop).
* `aggHonest_keccakExact`: a valid `aggregate_claims` node of honest shape is exact, its words those of the
  batching's sponge `aggAbs cs` (`AggK`), on a table whose tokens name that sponge's states.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-! ## The seed -/

/-- **The seed's output is the batching seed.** -/
theorem seed_out : plainOut seedFlags (cells9 seedMsgs) 0 zeroState = Batch.batchSeed := by
  have hcells : withImmediate (cells9 seedMsgs) (K.ofBits 0) = blockMsg
      [word 3225554803577962359 10440387594429029835, word 3141269080130101615 2858618447650156248, 0, 0] := by
    rw [withImmediate_zero]
    funext c
    fin_cases c <;> rfl
  have hc : seedFlags.cont = false := by decide
  have hodd : seedFlags.odd = false := by decide
  have h1 : plainOut seedFlags (cells9 seedMsgs) 0 zeroState = absorbBlock zeroState (blockBytes false
      [word 3225554803577962359 10440387594429029835, word 3141269080130101615 2858618447650156248, 0, 0]) := by
    rw [plainOut, hc, hodd, ite_eq_right Bool.false_ne_true, hcells]
    exact keccak_fresh _ _
  have hseed := absorbChunks_seed batchLabelDigest (Vector.replicate 4 0)
  rw [absorbChunks, absorbChunks, absorbBlock_take, absorbBlock_eq] at hseed
  rw [h1, Batch.batchSeed, keccak256_batchLabel, ← hseed]
  rfl

/-- A permutation of four observed scalars: its message words, the tag's cells and the zero cell read. -/
theorem perm_obs {σ : Val} {a ca b cb c cc d cd z : V} (h1 : σ ca = word 0 1) (h2 : σ cb = word 0 1)
    (h3 : σ cc = word 0 1) (h4 : σ cd = word 0 1) (hz : σ z = word 0 0) :
    [a, ca, b, cb, c, cc, d, cd, z].map σ = permMsgs ([σ a, σ b, σ c, σ d].map (·, dsObserve)) := by
  rw [← obsMsgs_eq _ _ (by simp)]
  simp only [List.map_cons, List.map_nil, h1, h2, h3, h4, hz]
  rfl

/-! ## `aggregate_claims` -/

/-- `aggregate_claims`' three `KECCAK`s: the seed, the last row's permutation, the nonce's. -/
def acKeccaks : List Atom :=
  [.keccak [.n 10, .n 11, .n 13, .n 13, .n 13, .n 13, .n 13, .n 14, .n 13] (.n 13) [.n 15, .n 16, .n 17] 0 seedFlags,
    .keccak [.n 42, .n 43, .n 44, .n 45, .n 46, .n 47, .n 50, .n 51, .n 13] (.n 41) [.n 52, .n 53, .n 54] 0 fsFlags,
    .keccak [.n 56, .n 57, .n 13, .n 13, .n 13, .n 13, .n 13, .n 14, .n 13] (.n 54) [.n 58, .n 59, .n 60] 0 fsFlags]

/-- The atoms giving the words they read: the label's cells, the zeros, the nonce's tag, the row's last two cells
copied. -/
def acReads : List Atom :=
  [.const (.n 10) (word 3225554803577962359 10440387594429029835),
    .const (.n 11) (word 3141269080130101615 2858618447650156248), .const (.n 13) (word 0 0),
    .const (.n 14) (word 0 0), .const (.n 57) (word 0 4), .copy (.n 50) (.n 48), .copy (.n 51) (.n 49)]

/-- **`aggregate_claims`' `KECCAK`s are `acKeccaks`**, the atoms of `acReads` in its leading run. -/
theorem ac_shape : (keccaksIn acKeccaks (fn% «aggregate_claims»).body &&
    acReads.all fun a => (leadAtoms (fn% «aggregate_claims»).body).any (atomEqb · a)) = true := by
  decide +kernel

/-- **`aggregate_claims`' `KECCAK`s are exact**: on a node whose path holds on a reader `rdm` of the memory, the
last row's words `42` to `49` the rate cells of a sponge `S` with four waiting scalars, whose tokens name the seed's
state (`17`), `S`'s state (`41`, read from the row), its permutation (`54`) and the nonce's (`60`), whose last
row's permutation writes `S`'s challenge and second cell (`52`, `53`) and whose nonce's permutation writes its
challenge and second cell (`58`, `59`). -/
theorem aggregate_claims_keccakExact {rdm rd : Reader} {σ : Val} {es : List Memory.Ev} {vs : List V}
    (hw : walk σ (fn% «aggregate_claims»).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ) {S : Fs}
    (hS : S.pend.length = 4)
    (hrate : [σ (.n (val% «aggregate_claims» "s16.i0:fs_perm_pending.s1#0")),
      σ (.n (val% «aggregate_claims» "s16.i0:fs_perm_pending.s1#1")),
      σ (.n (val% «aggregate_claims» "s16.i0:fs_perm_pending.s1#2")),
      σ (.n (val% «aggregate_claims» "s16.i0:fs_perm_pending.s1#3")),
      σ (.n (val% «aggregate_claims» "s16.i0:fs_perm_pending.s1#4")),
      σ (.n (val% «aggregate_claims» "s16.i0:fs_perm_pending.s1#5")),
      σ (.n (val% «aggregate_claims» "s16.i0:fs_perm_pending.s1#6")),
      σ (.n (val% «aggregate_claims» "s16.i0:fs_perm_pending.s1#7"))] =
      rateOf S.pend)
    (hseed : rd.TokenOf (σ (.n (val% «aggregate_claims» "seed[2]"))) Batch.batchSeed) (hrow : rd.TokenOf
      (σ (.n (val% «aggregate_claims» "sp"))) S.state)
    (hfull : rd.TokenOf (σ (.n (val% «aggregate_claims» "fs_perm_pending.nxt[2]"))) S.perm) (hnonce : rd.TokenOf
      (σ (.n (val% «aggregate_claims» "fs_perm.nxt[2]"))) (S.nonceState
      (σ (.n (val% «aggregate_claims» "nonce_rate[0]")))))
    (hc : σ (.n (val% «aggregate_claims» "fs_perm_pending.nxt[0]")) = challengeOf S.perm)
      (hd : σ (.n (val% «aggregate_claims» "fs_perm_pending.nxt[1]")) = powCell S.perm)
    (hlam : σ (.n (val% «aggregate_claims» "fs_perm.nxt[0]")) = challengeOf (S.nonceState
      (σ (.n (val% «aggregate_claims» "nonce_rate[0]")))))
    (hpow : σ (.n (val% «aggregate_claims» "fs_perm.nxt[1]")) = powCell (S.nonceState
      (σ (.n (val% «aggregate_claims» "nonce_rate[0]"))))) :
    KeccakExactAt coreProgram rd fn_idx% «aggregate_claims» σ := by
  have hs := ac_shape
  rw [Bool.and_eq_true] at hs
  have hat := leadAll_holds hw hes hs.2
  simp only [acReads, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hat
  obtain ⟨h10, h11, h13, h14, h57, h50, h51⟩ := hat
  simp only [Atom.Holds] at h10 h11 h13 h14 h57 h50 h51
  unfold KeccakExactAt
  intro a ha
  rw [events_node find_aggregate_claims hw] at ha
  cases hk : a.isKeccak
  · exact keccakExact_of_not hk
  have hm := mem_of_keccaksIn hs.1 (by rw [hw]; exact ha) hk
  simp only [acKeccaks, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · refine keccakExact_plain (S := zeroState) seedFlags_plain (by decide) (fun h => absurd h (by decide))
      (fun _ => rfl) (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun _ => ?_)
    have hm : [V.n (val% «aggregate_claims» "s6#0"), .n (val% «aggregate_claims» "s6#1"),
      .n (val% «aggregate_claims» "s6#2[1]"), .n (val% «aggregate_claims» "s6#2[1]"),
      .n (val% «aggregate_claims» "s6#2[1]"), .n (val% «aggregate_claims» "s6#2[1]"),
      .n (val% «aggregate_claims» "s6#2[1]"), .n (val% «aggregate_claims» "s6#2[2]"),
      .n (val% «aggregate_claims» "s6#2[1]")].map σ = seedMsgs := by
      simp only [List.map_cons, List.map_nil, h10, h11, h13, h14]
      rfl
    rw [hm, seed_out]
    exact hseed
  · refine keccakExact_perm (s := S) (by omega) ?_ hrow hc hd hfull
    rw [permMsgs, ← hrate]
    simp only [List.map_cons, List.map_nil, h50, h51, h13]
    rfl
  · have hab : S.absorb (σ (.n (val% «aggregate_claims» "nonce_rate[0]"))) dsPowNonce =
        ⟨S.perm, [(σ (.n (val% «aggregate_claims» "nonce_rate[0]")), dsPowNonce)]⟩ := by
      simp [Fs.absorb, hS, rateScalars]
    refine keccakExact_perm (s := S.absorb (σ (.n (val% «aggregate_claims» "nonce_rate[0]"))) dsPowNonce)
      (by rw [hab]; simp) ?_ (by rw [hab]; exact hfull) hlam hpow hnonce
    rw [hab]
    show _ = permMsgs ([σ (.n (val% «aggregate_claims» "nonce_rate[0]"))].map (·, dsPowNonce))
    rw [← obsMsgs_eq [σ (.n (val% «aggregate_claims» "nonce_rate[0]"))] dsPowNonce (by simp)]
    simp only [List.map_cons, List.map_nil, h57, h13, h14]
    rfl

/-! ## `aggregate_claims_loop0` -/

/-- `aggregate_claims_loop0`'s thirteen `KECCAK`s: the row's waiting scalars permuted, then twelve blocks of four
observed scalars. -/
def l0Keccaks : List Atom :=
  [.keccak [.n 14, .n 15, .n 16, .n 17, .n 18, .n 19, .n 22, .n 23, .n 25] (.n 13) [.n 27, .n 28, .n 29] 0 fsFlags,
    .keccak [.n 47, .n 48, .n 51, .n 52, .n 54, .n 55, .n 57, .n 58, .n 25] (.n 29) [.n 59, .n 60, .n 61] 0 fsFlags,
    .keccak [.n 63, .n 64, .n 66, .n 67, .n 69, .n 70, .n 72, .n 73, .n 25] (.n 61) [.n 74, .n 75, .n 76] 0 fsFlags,
    .keccak [.n 78, .n 79, .n 81, .n 82, .n 84, .n 85, .n 87, .n 88, .n 25] (.n 76) [.n 89, .n 90, .n 91] 0 fsFlags,
    .keccak [.n 93, .n 94, .n 96, .n 97, .n 99, .n 100, .n 102, .n 103, .n 25] (.n 91) [.n 104, .n 105, .n 106] 0 fsFlags,
    .keccak [.n 108, .n 109, .n 111, .n 112, .n 114, .n 115, .n 117, .n 118, .n 25] (.n 106) [.n 119, .n 120, .n 121] 0 fsFlags,
    .keccak [.n 123, .n 124, .n 126, .n 127, .n 129, .n 130, .n 132, .n 133, .n 25] (.n 121) [.n 134, .n 135, .n 136] 0 fsFlags,
    .keccak [.n 138, .n 139, .n 141, .n 142, .n 144, .n 145, .n 147, .n 148, .n 25] (.n 136) [.n 149, .n 150, .n 151] 0 fsFlags,
    .keccak [.n 153, .n 154, .n 156, .n 157, .n 159, .n 160, .n 162, .n 163, .n 25] (.n 151) [.n 164, .n 165, .n 166] 0 fsFlags,
    .keccak [.n 168, .n 169, .n 171, .n 172, .n 174, .n 175, .n 177, .n 178, .n 25] (.n 166) [.n 179, .n 180, .n 181] 0 fsFlags,
    .keccak [.n 183, .n 184, .n 186, .n 187, .n 189, .n 190, .n 192, .n 193, .n 25] (.n 181) [.n 194, .n 195, .n 196] 0 fsFlags,
    .keccak [.n 198, .n 199, .n 201, .n 202, .n 204, .n 205, .n 207, .n 208, .n 25] (.n 196) [.n 209, .n 210, .n 211] 0 fsFlags,
    .keccak [.n 213, .n 214, .n 216, .n 217, .n 219, .n 220, .n 222, .n 223, .n 25] (.n 211) [.n 224, .n 225, .n 226] 0 fsFlags]

/-- The values of the observation tag's cells, `word 0 1`. -/
def l0Ones : List ℕ :=
  [48, 52, 55, 58, 64, 67, 70, 73, 79, 82, 85, 88, 94, 97, 100, 103, 109, 112, 115, 118, 124, 127, 130, 133, 139,
    142, 145, 148, 154, 157, 160, 163, 169, 172, 175, 178, 184, 187, 190, 193, 199, 202, 205, 208, 214, 217, 220,
    223]

/-- The scalars of the twelve observed blocks, on a node's values. -/
def l0Blocks (σ : Val) : List (List E) :=
  [[σ (.n 47), σ (.n 51), σ (.n 54), σ (.n 57)],
    [σ (.n 63), σ (.n 66), σ (.n 69), σ (.n 72)],
    [σ (.n 78), σ (.n 81), σ (.n 84), σ (.n 87)],
    [σ (.n 93), σ (.n 96), σ (.n 99), σ (.n 102)],
    [σ (.n 108), σ (.n 111), σ (.n 114), σ (.n 117)],
    [σ (.n 123), σ (.n 126), σ (.n 129), σ (.n 132)],
    [σ (.n 138), σ (.n 141), σ (.n 144), σ (.n 147)],
    [σ (.n 153), σ (.n 156), σ (.n 159), σ (.n 162)],
    [σ (.n 168), σ (.n 171), σ (.n 174), σ (.n 177)],
    [σ (.n 183), σ (.n 186), σ (.n 189), σ (.n 192)],
    [σ (.n 198), σ (.n 201), σ (.n 204), σ (.n 207)],
    [σ (.n 213), σ (.n 216), σ (.n 219), σ (.n 222)]]

/-- Each permutation's written values: its challenge cell, its second cell, its next token. -/
def l0Outs : List (ℕ × ℕ × ℕ) :=
  [(27, 28, 29), (59, 60, 61), (74, 75, 76), (89, 90, 91), (104, 105, 106), (119, 120, 121), (134, 135, 136),
    (149, 150, 151), (164, 165, 166), (179, 180, 181), (194, 195, 196), (209, 210, 211), (224, 225, 226)]

/-- **The sponges the loop permutes**: the row's, then each with the previous permutation's state and the next block
waiting. -/
def l0Fs (σ : Val) (S : Fs) : ℕ → Fs
  | 0 => S
  | k + 1 => ⟨(l0Fs σ S k).perm, ((l0Blocks σ).getD k []).map (·, dsObserve)⟩

/-- The atoms giving the words the row's permutation reads: its last two rate cells copied, the zero cell. -/
def l0Reads : List Atom :=
  .copy (.n 22) (.n 20) :: .copy (.n 23) (.n 21) :: .const (.n 25) (word 0 0) ::
    l0Ones.map fun i => .const (.n i) (word 0 1)

/-- **`aggregate_claims_loop0`'s `KECCAK`s are `l0Keccaks`**, the atoms of `l0Reads` in its leading run. -/
theorem l0_shape : (keccaksIn l0Keccaks (fn% «aggregate_claims_loop0»).body &&
    l0Reads.all fun a => (leadAtoms (fn% «aggregate_claims_loop0»).body).any (atomEqb · a)) = true := by
  decide +kernel

theorem find_aggregate_claims_loop0 :
    coreProgram.find? fn_idx% «aggregate_claims_loop0» = some fn% «aggregate_claims_loop0» :=
  coreProgram_find?_at (j := idx% «aggregate_claims_loop0») rfl

/-- **`aggregate_claims_loop0`'s `KECCAK`s are exact**: on a node whose path holds on a reader `rdm` of the memory,
the row's words `14` to `21` the rate cells of a sponge `S` with four waiting scalars, whose token `13` names `S`'s
state, whose permutation `k`'s token names the state of the sponge `l0Fs σ S k` permuted and whose challenge and
second cells are its. -/
theorem aggregate_claims_loop0_keccakExact {rdm rd : Reader} {σ : Val} {es : List Memory.Ev} {vs : List V}
    (hw : walk σ (fn% «aggregate_claims_loop0»).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ) {S : Fs}
    (hS : S.pend.length = 4)
    (hrate : [σ (.n (val% «aggregate_claims_loop0» "s2.i0:fs_perm_pending.s1#0")),
      σ (.n (val% «aggregate_claims_loop0» "s2.i0:fs_perm_pending.s1#1")),
      σ (.n (val% «aggregate_claims_loop0» "s2.i0:fs_perm_pending.s1#2")),
      σ (.n (val% «aggregate_claims_loop0» "s2.i0:fs_perm_pending.s1#3")),
      σ (.n (val% «aggregate_claims_loop0» "s2.i0:fs_perm_pending.s1#4")),
      σ (.n (val% «aggregate_claims_loop0» "s2.i0:fs_perm_pending.s1#5")),
      σ (.n (val% «aggregate_claims_loop0» "s2.i0:fs_perm_pending.s1#6")),
      σ (.n (val% «aggregate_claims_loop0» "s2.i0:fs_perm_pending.s1#7"))] =
      rateOf S.pend)
    (hrow : rd.TokenOf (σ (.n (val% «aggregate_claims_loop0» "sp"))) S.state)
    (htok : ∀ k < 13, rd.TokenOf (σ (.n (l0Outs.getD k (0, 0, 0)).2.2)) (l0Fs σ S k).perm)
    (hcd : ∀ k < 13, σ (.n (l0Outs.getD k (0, 0, 0)).1) = challengeOf (l0Fs σ S k).perm ∧
      σ (.n (l0Outs.getD k (0, 0, 0)).2.1) = powCell (l0Fs σ S k).perm) :
    KeccakExactAt coreProgram rd fn_idx% «aggregate_claims_loop0» σ := by
  have hs := l0_shape
  rw [Bool.and_eq_true] at hs
  have hat := leadAll_holds hw hes hs.2
  have hone : ∀ i ∈ l0Ones, σ (.n i) = word 0 1 := fun i hi =>
    hat _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hi))))
  have h22 : σ (.n (val% «aggregate_claims_loop0» "s2.i0:fs_perm_pending.s1#8")) =
    σ (.n (val% «aggregate_claims_loop0» "s2.i0:fs_perm_pending.s1#6")) := hat _ List.mem_cons_self
  have h23 : σ (.n (val% «aggregate_claims_loop0» "s2.i0:fs_perm_pending.s1#8[1]")) =
    σ (.n (val% «aggregate_claims_loop0» "s2.i0:fs_perm_pending.s1#7")) := hat _ (List.mem_cons_of_mem _
    List.mem_cons_self)
  have h25 : σ (.n (val% «aggregate_claims_loop0» "s2.i0:fs_perm_pending.s1#9[1]")) = word 0 0 := hat _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hm0 : [V.n (val% «aggregate_claims_loop0» "s2.i0:fs_perm_pending.s1#0"),
    .n (val% «aggregate_claims_loop0» "s2.i0:fs_perm_pending.s1#1"),
    .n (val% «aggregate_claims_loop0» "s2.i0:fs_perm_pending.s1#2"),
    .n (val% «aggregate_claims_loop0» "s2.i0:fs_perm_pending.s1#3"),
    .n (val% «aggregate_claims_loop0» "s2.i0:fs_perm_pending.s1#4"),
    .n (val% «aggregate_claims_loop0» "s2.i0:fs_perm_pending.s1#5"),
    .n (val% «aggregate_claims_loop0» "s2.i0:fs_perm_pending.s1#8"),
    .n (val% «aggregate_claims_loop0» "s2.i0:fs_perm_pending.s1#8[1]"),
    .n (val% «aggregate_claims_loop0» "s2.i0:fs_perm_pending.s1#9[1]")].map σ = permMsgs S.pend := by
    rw [permMsgs, ← hrate]
    simp only [List.map_cons, List.map_nil, h22, h23, h25]
    rfl
  unfold KeccakExactAt
  intro a ha
  rw [events_node find_aggregate_claims_loop0 hw] at ha
  cases hk : a.isKeccak
  · exact keccakExact_of_not hk
  have hm := mem_of_keccaksIn hs.1 (by rw [hw]; exact ha) hk
  simp only [l0Keccaks, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact keccakExact_perm (s := S) (by omega) hm0 hrow (hcd 0 (by norm_num)).1 (hcd 0 (by norm_num)).2
      (htok 0 (by norm_num))
  · exact keccakExact_perm (s := l0Fs σ S 1) (by simp [l0Fs, l0Blocks])
      (perm_obs (hone 48 (by decide)) (hone 52 (by decide)) (hone 55 (by decide)) (hone 58 (by decide)) h25)
      (htok 0 (by norm_num)) (hcd 1 (by norm_num)).1 (hcd 1 (by norm_num)).2 (htok 1 (by norm_num))
  · exact keccakExact_perm (s := l0Fs σ S 2) (by simp [l0Fs, l0Blocks])
      (perm_obs (hone 64 (by decide)) (hone 67 (by decide)) (hone 70 (by decide)) (hone 73 (by decide)) h25)
      (htok 1 (by norm_num)) (hcd 2 (by norm_num)).1 (hcd 2 (by norm_num)).2 (htok 2 (by norm_num))
  · exact keccakExact_perm (s := l0Fs σ S 3) (by simp [l0Fs, l0Blocks])
      (perm_obs (hone 79 (by decide)) (hone 82 (by decide)) (hone 85 (by decide)) (hone 88 (by decide)) h25)
      (htok 2 (by norm_num)) (hcd 3 (by norm_num)).1 (hcd 3 (by norm_num)).2 (htok 3 (by norm_num))
  · exact keccakExact_perm (s := l0Fs σ S 4) (by simp [l0Fs, l0Blocks])
      (perm_obs (hone 94 (by decide)) (hone 97 (by decide)) (hone 100 (by decide)) (hone 103 (by decide)) h25)
      (htok 3 (by norm_num)) (hcd 4 (by norm_num)).1 (hcd 4 (by norm_num)).2 (htok 4 (by norm_num))
  · exact keccakExact_perm (s := l0Fs σ S 5) (by simp [l0Fs, l0Blocks])
      (perm_obs (hone 109 (by decide)) (hone 112 (by decide)) (hone 115 (by decide)) (hone 118 (by decide)) h25)
      (htok 4 (by norm_num)) (hcd 5 (by norm_num)).1 (hcd 5 (by norm_num)).2 (htok 5 (by norm_num))
  · exact keccakExact_perm (s := l0Fs σ S 6) (by simp [l0Fs, l0Blocks])
      (perm_obs (hone 124 (by decide)) (hone 127 (by decide)) (hone 130 (by decide)) (hone 133 (by decide)) h25)
      (htok 5 (by norm_num)) (hcd 6 (by norm_num)).1 (hcd 6 (by norm_num)).2 (htok 6 (by norm_num))
  · exact keccakExact_perm (s := l0Fs σ S 7) (by simp [l0Fs, l0Blocks])
      (perm_obs (hone 139 (by decide)) (hone 142 (by decide)) (hone 145 (by decide)) (hone 148 (by decide)) h25)
      (htok 6 (by norm_num)) (hcd 7 (by norm_num)).1 (hcd 7 (by norm_num)).2 (htok 7 (by norm_num))
  · exact keccakExact_perm (s := l0Fs σ S 8) (by simp [l0Fs, l0Blocks])
      (perm_obs (hone 154 (by decide)) (hone 157 (by decide)) (hone 160 (by decide)) (hone 163 (by decide)) h25)
      (htok 7 (by norm_num)) (hcd 8 (by norm_num)).1 (hcd 8 (by norm_num)).2 (htok 8 (by norm_num))
  · exact keccakExact_perm (s := l0Fs σ S 9) (by simp [l0Fs, l0Blocks])
      (perm_obs (hone 169 (by decide)) (hone 172 (by decide)) (hone 175 (by decide)) (hone 178 (by decide)) h25)
      (htok 8 (by norm_num)) (hcd 9 (by norm_num)).1 (hcd 9 (by norm_num)).2 (htok 9 (by norm_num))
  · exact keccakExact_perm (s := l0Fs σ S 10) (by simp [l0Fs, l0Blocks])
      (perm_obs (hone 184 (by decide)) (hone 187 (by decide)) (hone 190 (by decide)) (hone 193 (by decide)) h25)
      (htok 9 (by norm_num)) (hcd 10 (by norm_num)).1 (hcd 10 (by norm_num)).2 (htok 10 (by norm_num))
  · exact keccakExact_perm (s := l0Fs σ S 11) (by simp [l0Fs, l0Blocks])
      (perm_obs (hone 199 (by decide)) (hone 202 (by decide)) (hone 205 (by decide)) (hone 208 (by decide)) h25)
      (htok 10 (by norm_num)) (hcd 11 (by norm_num)).1 (hcd 11 (by norm_num)).2 (htok 11 (by norm_num))
  · exact keccakExact_perm (s := l0Fs σ S 12) (by simp [l0Fs, l0Blocks])
      (perm_obs (hone 214 (by decide)) (hone 217 (by decide)) (hone 220 (by decide)) (hone 223 (by decide)) h25)
      (htok 11 (by norm_num)) (hcd 12 (by norm_num)).1 (hcd 12 (by norm_num)).2 (htok 12 (by norm_num))

/-- **A valid `aggregate_claims` node of honest shape is exact** on a table whose tokens name the batching's
sponge states: the seed's, `aggAbs cs`'s state and permutation, the nonce's permutation. -/
theorem aggHonest_keccakExact {m : ℕ} {cs : List Node.ChildClaims} {h : Node.BatchingHints} {t : Tree} {rdm rd : Reader}
    {args rets : List E} (ht : aggHonest m cs h t) (hv : t.Valid coreProgram rdm args rets) (hm : 0 < m)
    (hcl : cs.length = m)
    (hlen : ∀ c ∈ cs, c.freshClaim.bytecodePoint.length = 23 ∧ c.carriedClaim.bytecodePoint.length = 23)
    (hseed : rd.TokenOf (t.val (.n (val% «aggregate_claims» "seed[2]"))) Batch.batchSeed)
    (hrow : rd.TokenOf (t.val (.n (val% «aggregate_claims» "sp"))) (aggAbs cs).state)
    (hfull : rd.TokenOf (t.val (.n (val% «aggregate_claims» "fs_perm_pending.nxt[2]"))) (aggAbs cs).perm)
    (hnonce : rd.TokenOf (t.val (.n (val% «aggregate_claims» "fs_perm.nxt[2]")))
      ((aggAbs cs).nonceState (t.val (.n (val% «aggregate_claims» "nonce_rate[0]"))))) :
    KeccakExactAt coreProgram rd t.name t.val := by
  obtain ⟨σ, ks, rfl, ⟨-, -, -, hr, hc, hd, hlam, hpow⟩, -⟩ := ht
  obtain ⟨fn, hf, -, es, vs, hw, -, hes, -⟩ := id hv
  rw [find_aggregate_claims] at hf
  cases hf
  exact aggregate_claims_keccakExact hw hes (aggAbs_rate hm hcl hlen).1 hr hseed hrow hfull hnonce hc hd hlam hpow

end
end LeanVM.Guest.B1.Main
