/-
  LeanVM.Guest.CoreMode.Fn.verify_keccak.Body

  `verify_keccak`'s body, read: its exponents at `τ`, its layers' cursors, its opening's records' cursors.
-/

module

public import LeanVM.Guest.B1.Whir.Loops
public import LeanVM.Guest.CoreData
public import LeanVM.Guest.Core
public import LeanVM.Guest.Pack.P3.Core
public import LeanVM.Guest.Pack.P14.Core
public import LeanVM.Guest.Pack.P2.Core
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.StmtsAppend
import Mathlib.Tactic.Ring
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.IntervalCases

/-!
# `verify_keccak`'s body

Its body is flat (atoms, calls, its loop's conditional call) before its `ret` (`vk_body`), so it holds statement by
statement (`vk_allOk`).

* `vk_exps`: with `tau_g = g^τ`, `9 ≤ τ ≤ 28`, `pack_g = g^(τ - 4)`, `y_g = g^(τ - 3)`, and the hinted bits of
  `y = τ - 3`, pinned boolean and tied back by `step_g^8·rem_g = y_g`, give `step_g = g^(y / 8)`, `rem_g = g^(y % 8)` and
  each of their factors.
* `vk_layers`: on its layers' returned cursors (`LayRet`, `keccak_layer`'s), step `s` returns the cursor
  `1 + (s + 1)·(84 + 2y)` words past its own.
* `vk_open`: the pack rounds return the cursor `8` words on (`plain4_ret`), its loop moves its records' cursors two
  words a round (`vkLoop_step`), so the last record holds the cursor `8 + 2(τ - 4)` words past the last layer's.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Guest.B1 LeanVM.Guest.B1.Whir
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- `verify_keccak`'s body but its `ret`. -/
noncomputable def vkA : List Stmt := (Fn.«verify_keccak».core).body.take 3405

/-- Its loop's body before its tail call. -/
noncomputable def vkLA : List Stmt := (Fn.«verify_keccak_loop0».core).body.take 47

/-- Its loop's tail call's arguments. -/
def vkLTail : List V := [.n 49, .n 1, .n 2, .n 3, .n 4, .n 5, .n 6]

/-- `keccak_plain_rounds__L4`'s body but its `ret`. -/
noncomputable def pl4A : List Stmt := (Fn.«keccak_plain_rounds__L4».core).body.take 60

/-- **A layer's returned cursor** (`keccak_layer`'s `layer_ret`): `84 + 2y` words past its cursor, its pack rounds'
words `g^(y / 8)` and `g^(y % 8)`. -/
def LayRet (rd : Reader) : Prop :=
  ∀ f ∈ [fn_idx% «keccak_layer__L0», fn_idx% «keccak_layer__L1»], ∀ (args rets : List E) (y : ℕ), y < 32 →
    coreProgram.Rel rd f args rets → args.getD 5 0 = gen ^ (y / 8) → args.getD 6 0 = gen ^ (y % 8) →
      ∃ t, rets = [t, args.getD 3 0 * gen ^ (84 + 2 * y)]

end

public section

/-! ## The bodies -/

theorem vk_find : coreProgram.find? fn_idx% «verify_keccak» = some Fn.«verify_keccak».core :=
  coreProgram_find?_at (j := idx% «verify_keccak») rfl

theorem vkL_find : coreProgram.find? fn_idx% «verify_keccak_loop0» = some Fn.«verify_keccak_loop0».core :=
  coreProgram_find?_at (j := idx% «verify_keccak_loop0») rfl

theorem pl4_find : coreProgram.find? fn_idx% «keccak_plain_rounds__L4» = some Fn.«keccak_plain_rounds__L4».core :=
  coreProgram_find?_at (j := idx% «keccak_plain_rounds__L4») rfl

theorem vk_body : (Fn.«verify_keccak».core).body = vkA ⧺ [.ret [.n 3338, .n 3341]] :=
  stmtsEqb_sound (by decide +kernel)

theorem vkA_flat : vkA.all Stmt.flat = true := by decide +kernel

theorem vkL_body : (Fn.«verify_keccak_loop0».core).body =
    vkLA ⧺ [.callIf (.n 47) fn_idx% «verify_keccak_loop0» vkLTail, .ret []] := stmtsEqb_sound (by decide +kernel)

theorem vkLA_flat : vkLA.all Stmt.flat = true := by decide +kernel

theorem pl4_body : (Fn.«keccak_plain_rounds__L4».core).body = pl4A ⧺ [.ret [.n 64, .n 67, .n 68]] :=
  stmtsEqb_sound (by decide +kernel)

theorem pl4A_flat : pl4A.all Stmt.flat = true := by decide +kernel

variable {C : CallRel} {rd : Reader} {σ : Val}

/-- A statement of a block at index `k`, which `stmtsEqb` compares. -/
theorem stmtOk_at {l : List Stmt} (h : AllOk C rd σ l) (k : ℕ) (s : Stmt)
    (hk : (l[k]?.map fun t ↦ stmtsEqb [t] [s]) = some true) : StmtOk C rd σ s := by
  cases hl : l[k]? with
  | none => rw [hl] at hk; cases hk
  | some t =>
    rw [hl] at hk
    have e : [t] = [s] := stmtsEqb_sound (Option.some.inj hk)
    obtain rfl := List.cons.inj e |>.1
    exact h t (List.mem_of_getElem? hl)

/-- **The body holds statement by statement.** -/
theorem vk_allOk {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ (Fn.«verify_keccak».core).body next kret) : AllOk C rd σ vkA := by
  rw [vk_body, holdsList_append, holdsList_flat _ vkA_flat] at h
  exact h.1

private theorem eq_of_add_zero {a b : E} (h : a + b = 0) : a = b := by
  have := congrArg (· + b) h
  simpa [add_assoc, CharTwo.add_self_eq_zero] using this

/-! ## The exponents at `τ` -/

theorem vk_word_ginv4 : word 8070450532247928836 0 * gen ^ 4 = 1 := by
  rw [show gen ^ 4 = ofK (K.ofBits 16) by rw [← word_two_pow (a := 4) (by decide)]; exact word_eOfNat _,
    show word 8070450532247928836 0 = ofK (K.ofBits 8070450532247928836) from word_eOfNat _,
    ← ofK_mul, show K.ofBits 8070450532247928836 * K.ofBits 16 = 1 by decide +kernel, ofK_one]

private theorem vk_word_bit {n i : ℕ} (hn : n = 2 ^ (2 ^ i) ^^^ 1) (hi : 2 ^ i < 64) :
    word n 0 = gen ^ 2 ^ i + 1 := by
  rw [word_eOfNat, hn, eOfNat_xor, eOfNat_one, ← word_eOfNat, word_two_pow hi]

/-- A Boolean bit's factor `1 + b·(g^k + 1)` is `g^(k·b)`. -/
theorem vk_bit_factor {b : E} (hb : b * b = b) (k : ℕ) :
    1 + b * (gen ^ k + 1) = gen ^ (k * (decide (b = 1)).toNat) := by
  rw [bitE_of_mul_self hb]
  cases hd : decide (b = 1) <;> simp [bitE]
  rw [add_comm, add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- **`verify_keccak`'s exponents at `τ`**: `INV_GEN^4` is `g⁻⁴`, `pack_g = g^(τ - 4)`, `y_g = g^(τ - 3)`, `step_g` and
`rem_g` the quotient and remainder of `y = τ - 3` by `8`, and their bits' factors. -/
theorem vk_exps (hA : AllOk C rd σ vkA) {τ : ℕ} (hτ1 : 9 ≤ τ) (hτ2 : τ ≤ 28) (htg : σ (.n 2) = gen ^ τ) :
    σ (.n 11) * gen ^ 4 = 1 ∧ σ (.n 12) = gen ^ (τ - 4) ∧ σ (.n 14) = gen ^ (τ - 3) ∧
      σ (.n 28) = gen ^ ((τ - 3) / 8) ∧ σ (.n 42) = gen ^ ((τ - 3) % 8) ∧
      σ (.n 23) = gen ^ ((τ - 3) / 8 % 2) ∧ σ (.n 27) = gen ^ (2 * ((τ - 3) / 16 % 2)) ∧
      σ (.n 32) = gen ^ ((τ - 3) % 2) ∧ σ (.n 36) = gen ^ (2 * ((τ - 3) / 2 % 2)) ∧
      σ (.n 41) = gen ^ (4 * ((τ - 3) / 4 % 2)) := by
  have e11 : σ (.n 11) = word 8070450532247928836 0 :=
    stmtOk_at hA 0 (.atom (.const (.n 11) (word 8070450532247928836 0))) (by decide +kernel)
  have e12 : σ (.n 12) = σ (.n 2) * σ (.n 11) :=
    stmtOk_at hA 1 (.atom (.mul (.n 12) (.n 2) (.n 11))) (by decide +kernel)
  have e13 : σ (.n 13) = word 2 0 := stmtOk_at hA 2 (.atom (.const (.n 13) (word 2 0))) (by decide +kernel)
  have e14 : σ (.n 14) = σ (.n 12) * σ (.n 13) :=
    stmtOk_at hA 3 (.atom (.mul (.n 14) (.n 12) (.n 13))) (by decide +kernel)
  have b0 : σ (.n 15) = σ (.n 15) * σ (.n 15) :=
    stmtOk_at hA 5 (.atom (.mul (.n 15) (.n 15) (.n 15))) (by decide +kernel)
  have b1 : σ (.n 16) = σ (.n 16) * σ (.n 16) :=
    stmtOk_at hA 6 (.atom (.mul (.n 16) (.n 16) (.n 16))) (by decide +kernel)
  have b2 : σ (.n 17) = σ (.n 17) * σ (.n 17) :=
    stmtOk_at hA 7 (.atom (.mul (.n 17) (.n 17) (.n 17))) (by decide +kernel)
  have b3 : σ (.n 18) = σ (.n 18) * σ (.n 18) :=
    stmtOk_at hA 8 (.atom (.mul (.n 18) (.n 18) (.n 18))) (by decide +kernel)
  have b4 : σ (.n 19) = σ (.n 19) * σ (.n 19) :=
    stmtOk_at hA 9 (.atom (.mul (.n 19) (.n 19) (.n 19))) (by decide +kernel)
  have e20 : σ (.n 20) = word 1 0 := stmtOk_at hA 10 (.atom (.const (.n 20) (word 1 0))) (by decide +kernel)
  have e21 : σ (.n 21) = word 3 0 := stmtOk_at hA 11 (.atom (.const (.n 21) (word 3 0))) (by decide +kernel)
  have e22 : σ (.n 22) = σ (.n 18) * σ (.n 21) :=
    stmtOk_at hA 12 (.atom (.mul (.n 22) (.n 18) (.n 21))) (by decide +kernel)
  have e23 : σ (.n 23) = σ (.n 20) + σ (.n 22) :=
    stmtOk_at hA 13 (.atom (.add (.n 23) (.n 20) (.n 22))) (by decide +kernel)
  have e24 : σ (.n 24) = word 1 0 := stmtOk_at hA 14 (.atom (.const (.n 24) (word 1 0))) (by decide +kernel)
  have e25 : σ (.n 25) = word 5 0 := stmtOk_at hA 15 (.atom (.const (.n 25) (word 5 0))) (by decide +kernel)
  have e26 : σ (.n 26) = σ (.n 19) * σ (.n 25) :=
    stmtOk_at hA 16 (.atom (.mul (.n 26) (.n 19) (.n 25))) (by decide +kernel)
  have e27 : σ (.n 27) = σ (.n 24) + σ (.n 26) :=
    stmtOk_at hA 17 (.atom (.add (.n 27) (.n 24) (.n 26))) (by decide +kernel)
  have e28 : σ (.n 28) = σ (.n 23) * σ (.n 27) :=
    stmtOk_at hA 18 (.atom (.mul (.n 28) (.n 23) (.n 27))) (by decide +kernel)
  have e29 : σ (.n 29) = word 1 0 := stmtOk_at hA 19 (.atom (.const (.n 29) (word 1 0))) (by decide +kernel)
  have e30 : σ (.n 30) = word 3 0 := stmtOk_at hA 20 (.atom (.const (.n 30) (word 3 0))) (by decide +kernel)
  have e31 : σ (.n 31) = σ (.n 15) * σ (.n 30) :=
    stmtOk_at hA 21 (.atom (.mul (.n 31) (.n 15) (.n 30))) (by decide +kernel)
  have e32 : σ (.n 32) = σ (.n 29) + σ (.n 31) :=
    stmtOk_at hA 22 (.atom (.add (.n 32) (.n 29) (.n 31))) (by decide +kernel)
  have e33 : σ (.n 33) = word 1 0 := stmtOk_at hA 23 (.atom (.const (.n 33) (word 1 0))) (by decide +kernel)
  have e34 : σ (.n 34) = word 5 0 := stmtOk_at hA 24 (.atom (.const (.n 34) (word 5 0))) (by decide +kernel)
  have e35 : σ (.n 35) = σ (.n 16) * σ (.n 34) :=
    stmtOk_at hA 25 (.atom (.mul (.n 35) (.n 16) (.n 34))) (by decide +kernel)
  have e36 : σ (.n 36) = σ (.n 33) + σ (.n 35) :=
    stmtOk_at hA 26 (.atom (.add (.n 36) (.n 33) (.n 35))) (by decide +kernel)
  have e37 : σ (.n 37) = σ (.n 32) * σ (.n 36) :=
    stmtOk_at hA 27 (.atom (.mul (.n 37) (.n 32) (.n 36))) (by decide +kernel)
  have e38 : σ (.n 38) = word 1 0 := stmtOk_at hA 28 (.atom (.const (.n 38) (word 1 0))) (by decide +kernel)
  have e39 : σ (.n 39) = word 17 0 := stmtOk_at hA 29 (.atom (.const (.n 39) (word 17 0))) (by decide +kernel)
  have e40 : σ (.n 40) = σ (.n 17) * σ (.n 39) :=
    stmtOk_at hA 30 (.atom (.mul (.n 40) (.n 17) (.n 39))) (by decide +kernel)
  have e41 : σ (.n 41) = σ (.n 38) + σ (.n 40) :=
    stmtOk_at hA 31 (.atom (.add (.n 41) (.n 38) (.n 40))) (by decide +kernel)
  have e42 : σ (.n 42) = σ (.n 37) * σ (.n 41) :=
    stmtOk_at hA 32 (.atom (.mul (.n 42) (.n 37) (.n 41))) (by decide +kernel)
  have e43 : σ (.n 43) = σ (.n 28) * σ (.n 28) :=
    stmtOk_at hA 33 (.atom (.mul (.n 43) (.n 28) (.n 28))) (by decide +kernel)
  have e44 : σ (.n 44) = σ (.n 43) * σ (.n 43) :=
    stmtOk_at hA 34 (.atom (.mul (.n 44) (.n 43) (.n 43))) (by decide +kernel)
  have e45 : σ (.n 45) = σ (.n 44) * σ (.n 44) :=
    stmtOk_at hA 35 (.atom (.mul (.n 45) (.n 44) (.n 44))) (by decide +kernel)
  have e46 : σ (.n 46) = σ (.n 45) * σ (.n 42) :=
    stmtOk_at hA 36 (.atom (.mul (.n 46) (.n 45) (.n 42))) (by decide +kernel)
  have e47 : σ (.n 47) = word 2 0 := stmtOk_at hA 37 (.atom (.const (.n 47) (word 2 0))) (by decide +kernel)
  have e48 : σ (.n 48) = σ (.n 12) * σ (.n 47) :=
    stmtOk_at hA 38 (.atom (.mul (.n 48) (.n 12) (.n 47))) (by decide +kernel)
  have hchk : σ (.n 46) + σ (.n 48) = 0 := stmtOk_at hA 39 (.atom (.assertEq (.n 46) (.n 48))) (by decide +kernel)
  have w3 : word 3 0 = gen ^ 2 ^ 0 + 1 := vk_word_bit (i := 0) (by decide) (by decide)
  have w5 : word 5 0 = gen ^ 2 ^ 1 + 1 := vk_word_bit (i := 1) (by decide) (by decide)
  have w17 : word 17 0 = gen ^ 2 ^ 2 + 1 := vk_word_bit (i := 2) (by decide) (by decide)
  have h12 : σ (.n 12) = gen ^ (τ - 4) := by
    rw [e12, htg, e11, show τ = τ - 4 + 4 by omega, pow_add, mul_assoc, mul_comm (gen ^ 4), vk_word_ginv4,
      mul_one]
    congr 1
  have h14 : σ (.n 14) = gen ^ (τ - 3) := by
    rw [e14, h12, e13, word_gen, ← pow_succ]; congr 1; omega
  -- the bits' factors
  have f23 : σ (.n 23) = gen ^ (2 ^ 0 * (decide (σ (.n 18) = 1)).toNat) := by
    rw [e23, e22, e21, e20, word_one, w3]; exact vk_bit_factor b3.symm _
  have f27 : σ (.n 27) = gen ^ (2 ^ 1 * (decide (σ (.n 19) = 1)).toNat) := by
    rw [e27, e26, e25, e24, word_one, w5]; exact vk_bit_factor b4.symm _
  have f32 : σ (.n 32) = gen ^ (2 ^ 0 * (decide (σ (.n 15) = 1)).toNat) := by
    rw [e32, e31, e30, e29, word_one, w3]; exact vk_bit_factor b0.symm _
  have f36 : σ (.n 36) = gen ^ (2 ^ 1 * (decide (σ (.n 16) = 1)).toNat) := by
    rw [e36, e35, e34, e33, word_one, w5]; exact vk_bit_factor b1.symm _
  have f41 : σ (.n 41) = gen ^ (2 ^ 2 * (decide (σ (.n 17) = 1)).toNat) := by
    rw [e41, e40, e39, e38, word_one, w17]; exact vk_bit_factor b2.symm _
  have l0 := Bool.toNat_le (decide (σ (.n 15) = 1))
  have l1 := Bool.toNat_le (decide (σ (.n 16) = 1))
  have l2 := Bool.toNat_le (decide (σ (.n 17) = 1))
  have l3 := Bool.toNat_le (decide (σ (.n 18) = 1))
  have l4 := Bool.toNat_le (decide (σ (.n 19) = 1))
  generalize (decide (σ (.n 15) = 1)).toNat = d0 at f32 l0
  generalize (decide (σ (.n 16) = 1)).toNat = d1 at f36 l1
  generalize (decide (σ (.n 17) = 1)).toNat = d2 at f41 l2
  generalize (decide (σ (.n 18) = 1)).toNat = d3 at f23 l3
  generalize (decide (σ (.n 19) = 1)).toNat = d4 at f27 l4
  have f28 : σ (.n 28) = gen ^ (d3 + 2 * d4) := by rw [e28, f23, f27, ← pow_add]; congr 1; ring
  have f42 : σ (.n 42) = gen ^ (d0 + 2 * d1 + 4 * d2) := by
    rw [e42, e37, f32, f36, f41, ← pow_add, ← pow_add]; congr 1; ring
  -- the check ties them to `y`
  have hy : 8 * (d3 + 2 * d4) + (d0 + 2 * d1 + 4 * d2) = τ - 3 := by
    have h46 : σ (.n 46) = gen ^ (8 * (d3 + 2 * d4) + (d0 + 2 * d1 + 4 * d2)) := by
      rw [e46, e45, e44, e43, f28, f42]; ring
    have h48 : σ (.n 48) = gen ^ (τ - 3) := by
      rw [e48, h12, e47, word_gen, ← pow_succ]; congr 1; omega
    have h := eq_of_add_zero hchk
    rw [h46, h48] at h
    exact gen_pow_inj (by omega) (by omega) h
  refine ⟨by rw [e11]; exact vk_word_ginv4, h12, h14, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [f28]; congr 1; omega
  · rw [f42]; congr 1; omega
  · rw [f23]; congr 1; omega
  · rw [f27]; congr 1; omega
  · rw [f32]; congr 1; omega
  · rw [f36]; congr 1; omega
  · rw [f41]; congr 1; omega

/-! ## The layers' cursors -/

/-- An argument's word, by its value. -/
theorem vk_getD_map {l : List V} {k : ℕ} {v : V} (hk : k < l.length) (h : l.getD k (.n 0) = v) :
    (l.map σ).getD k 0 = σ v := by
  have h' : l[k]? = some v := by rw [← h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, h']; rfl

/-- Step `s`'s layer call: its index in the body, its function, its cursor argument and its returned cursor. -/
@[expose] def vkLayer : List (ℕ × FnId × ℕ × ℕ) :=
  [(288, fn_idx% «keccak_layer__L1», 241, 247), (318, fn_idx% «keccak_layer__L0», 247, 278),
    (347, fn_idx% «keccak_layer__L0», 278, 308), (385, fn_idx% «keccak_layer__L0», 308, 347),
    (421, fn_idx% «keccak_layer__L0», 347, 384), (459, fn_idx% «keccak_layer__L0», 384, 423),
    (487, fn_idx% «keccak_layer__L0», 423, 452), (523, fn_idx% «keccak_layer__L0», 452, 489),
    (556, fn_idx% «keccak_layer__L0», 489, 523), (594, fn_idx% «keccak_layer__L0», 523, 562),
    (630, fn_idx% «keccak_layer__L0», 562, 599), (665, fn_idx% «keccak_layer__L0», 599, 635)]

/-- Step `s`'s layer call's arguments, then its returned token's value. -/
@[expose] def vkLayerArgs : List (List V × ℕ) :=
  [([.n 65, .n 67, .n 68, .n 241, .n 243, .n 28, .n 42, .n 69, .n 245, .n 239, .n 9, .n 10], 246),
    ([.n 246, .n 269, .n 270, .n 247, .n 272, .n 28, .n 42, .n 274, .n 276, .n 268, .n 9, .n 10], 277),
    ([.n 277, .n 299, .n 300, .n 278, .n 302, .n 28, .n 42, .n 304, .n 306, .n 298, .n 9, .n 10], 307),
    ([.n 307, .n 338, .n 339, .n 308, .n 341, .n 28, .n 42, .n 343, .n 345, .n 337, .n 9, .n 10], 346),
    ([.n 346, .n 375, .n 376, .n 347, .n 378, .n 28, .n 42, .n 380, .n 382, .n 374, .n 9, .n 10], 383),
    ([.n 383, .n 414, .n 415, .n 384, .n 417, .n 28, .n 42, .n 419, .n 421, .n 413, .n 9, .n 10], 422),
    ([.n 422, .n 443, .n 444, .n 423, .n 446, .n 28, .n 42, .n 448, .n 450, .n 442, .n 9, .n 10], 451),
    ([.n 451, .n 480, .n 481, .n 452, .n 483, .n 28, .n 42, .n 485, .n 487, .n 479, .n 9, .n 10], 488),
    ([.n 488, .n 514, .n 515, .n 489, .n 517, .n 28, .n 42, .n 519, .n 521, .n 513, .n 9, .n 10], 522),
    ([.n 522, .n 553, .n 554, .n 523, .n 556, .n 28, .n 42, .n 558, .n 560, .n 552, .n 9, .n 10], 561),
    ([.n 561, .n 590, .n 591, .n 562, .n 593, .n 28, .n 42, .n 595, .n 597, .n 589, .n 9, .n 10], 598),
    ([.n 598, .n 626, .n 627, .n 599, .n 629, .n 28, .n 42, .n 631, .n 633, .n 625, .n 9, .n 10], 634)]

/-- **Each step's layer call** is in the body, of a layer, on its cursor and the pack rounds' words. -/
theorem vkLayer_calls : (List.range 12).all (fun s ↦
    let e := vkLayer.getD s (0, 0, 0, 0)
    let a := vkLayerArgs.getD s ([], 0)
    ((vkA[e.1]?.map fun t ↦ stmtsEqb [t] [.call e.2.1 a.1 [.n a.2, .n e.2.2.2]]) == some true) &&
      (e.2.1 == fn_idx% «keccak_layer__L0» || e.2.1 == fn_idx% «keccak_layer__L1») && (a.1.length == 12) &&
      (a.1.getD 3 (.n 0) == .n e.2.2.1) && (a.1.getD 5 (.n 0) == .n 28) && (a.1.getD 6 (.n 0) == .n 42)) = true := by
  decide +kernel

/-- **The steps chain**: the first layer's cursor is the value `241`, each next one the previous one's return. -/
theorem vkLayer_chain : (vkLayer.getD 0 (0, 0, 0, 0)).2.2.1 = 241 ∧
    (List.range 11).all (fun s ↦ (vkLayer.getD (s + 1) (0, 0, 0, 0)).2.2.1 == (vkLayer.getD s (0, 0, 0, 0)).2.2.2) =
      true := by decide +kernel

/-- **A step's layer returns its cursor `84 + 2y` words on**, `y = τ - 3`. -/
theorem vk_layer_step (hC : CallRel.Le C (coreProgram.Rel rd)) (hL : LayRet rd) (hA : AllOk C rd σ vkA) {y : ℕ}
    (hy : y < 32) (h28 : σ (.n 28) = gen ^ (y / 8)) (h42 : σ (.n 42) = gen ^ (y % 8)) {s : ℕ} (hs : s < 12) :
    σ (.n (vkLayer.getD s (0, 0, 0, 0)).2.2.2) = σ (.n (vkLayer.getD s (0, 0, 0, 0)).2.2.1) * gen ^ (84 + 2 * y) := by
  have hf := List.all_eq_true.mp vkLayer_calls s (List.mem_range.mpr hs)
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hf
  obtain ⟨⟨⟨⟨⟨hc, hfn⟩, hlen⟩, h3⟩, h5⟩, h6⟩ := hf
  have hrel := hC _ _ _ (stmtOk_at hA _ _ hc)
  have hmem : (vkLayer.getD s (0, 0, 0, 0)).2.1 ∈ [fn_idx% «keccak_layer__L0», fn_idx% «keccak_layer__L1»] := by
    rcases hfn with h | h
    · exact List.mem_cons.mpr (.inl h)
    · exact List.mem_cons.mpr (.inr (List.mem_singleton.mpr h))
  obtain ⟨t, ht⟩ := hL _ hmem _ _ y hy hrel
    (by rw [vk_getD_map (by omega) h5]; exact h28) (by rw [vk_getD_map (by omega) h6]; exact h42)
  have e := congrArg (·.getD 1 0) ht
  simp only [List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero] at e
  rw [e, vk_getD_map (by omega) h3]

/-- **The layers' returned cursors**: step `s` returns the cursor `1 + (s + 1)·(84 + 2y)` words past `verify_keccak`'s,
`y = τ - 3`. -/
theorem vk_layers (hC : CallRel.Le C (coreProgram.Rel rd)) (hL : LayRet rd) (hA : AllOk C rd σ vkA) {τ : ℕ}
    (hτ1 : 9 ≤ τ) (hτ2 : τ ≤ 28) (htg : σ (.n 2) = gen ^ τ) :
    ∀ s < 12, σ (.n (vkLayer.getD s (0, 0, 0, 0)).2.2.2) = σ (.n 1) * gen ^ (1 + (s + 1) * (84 + 2 * (τ - 3))) := by
  obtain ⟨-, -, -, h28, h42, -⟩ := vk_exps hA hτ1 hτ2 htg
  have e240 : σ (.n 240) = word 2 0 := stmtOk_at hA 282 (.atom (.const (.n 240) (word 2 0))) (by decide +kernel)
  have e241 : σ (.n 241) = σ (.n 1) * σ (.n 240) :=
    stmtOk_at hA 283 (.atom (.mul (.n 241) (.n 1) (.n 240))) (by decide +kernel)
  have hst := fun s (hs : s < 12) ↦ vk_layer_step hC hL hA (y := τ - 3) (by omega) h28 h42 hs
  obtain ⟨h0, hch⟩ := vkLayer_chain
  intro s hs
  induction s with
  | zero =>
    rw [hst 0 (by decide), h0, e241, e240, word_gen, mul_assoc, ← pow_succ']
    congr 2
    ring
  | succ s ih =>
    have hc := List.all_eq_true.mp hch s (List.mem_range.mpr (by omega))
    rw [beq_iff_eq] at hc
    rw [hst (s + 1) hs, hc, ih (by omega), mul_assoc, ← pow_add]
    congr 2
    ring

/-! ## The opening's records -/

/-- **`keccak_plain_rounds__L4` returns its cursor `8` words on.** -/
theorem plain4_ret {args rets : List E} (h : coreProgram.Rel rd fn_idx% «keccak_plain_rounds__L4» args rets) :
    rets.getD 1 0 = args.getD 1 0 * gen ^ 8 := by
  obtain ⟨σ', hp, hb⟩ := (rel_iff_sem pl4_find args rets).mp h
  rw [pl4_body, holdsList_flat_ret _ pl4A_flat] at hb
  obtain ⟨hA, rfl⟩ := hb
  have e65 : σ' (.n 65) = word 256 0 := stmtOk_at hA 56 (.atom (.const (.n 65) (word 256 0))) (by decide +kernel)
  have e66 : σ' (.n 66) = σ' (.n 1) * σ' (.n 65) :=
    stmtOk_at hA 57 (.atom (.mul (.n 66) (.n 1) (.n 65))) (by decide +kernel)
  have e67 : σ' (.n 67) = σ' (.n 66) := stmtOk_at hA 58 (.atom (.copy (.n 67) (.n 66))) (by decide +kernel)
  rw [← hp]
  simp only [Fn.«keccak_plain_rounds__L4».core, List.map_cons, List.map_nil, List.getD_cons_succ,
    List.getD_cons_zero]
  rw [e67, e66, e65, show (256 : ℕ) = 2 ^ 8 from rfl, word_two_pow (by decide)]

/-- **A round of its loop moves its record's cursor two words on**: the record `rounds·x^5` holding the cursor `c`, the
next record holds `c·g^2`. -/
@[expose] def VkStep (rd : Reader) (rounds x : E) : Prop :=
  ∀ c, LoadHolds rd (rounds * x ^ 5) 1 c → LoadHolds rd (rounds * (x * gen) ^ 5) 1 (c * gen ^ 2)

/-- **Its loop**, from its relation at `g^k`, ends at some `g^m`, every round between moving its record's cursor. -/
theorem vkLoop_sound {N rounds : E} {rest : List E} :
    ∀ k, coreProgram.Rel rd fn_idx% «verify_keccak_loop0» (gen ^ k :: N :: rounds :: rest) [] →
      ∃ m, k < m ∧ N = gen ^ m ∧ (∀ j, k < j → j < m → gen ^ j ≠ N) ∧
        ∀ j, k ≤ j → j < m → VkStep rd rounds (gen ^ j) := by
  refine loop_sound_flat vkL_find vkLA_flat vkL_body fun σ' x hp hA ↦ ?_
  simp only [Fn.«verify_keccak_loop0».core, List.map_cons, List.map_nil, List.cons.injEq] at hp
  obtain ⟨h0, h1, h2, h3⟩ := hp
  have e7 : σ' (.n 7) = σ' (.n 0) * σ' (.n 0) := stmtOk_at hA 0 (.atom (.mul (.n 7) (.n 0) (.n 0))) (by decide +kernel)
  have e8 : σ' (.n 8) = σ' (.n 7) * σ' (.n 7) := stmtOk_at hA 1 (.atom (.mul (.n 8) (.n 7) (.n 7))) (by decide +kernel)
  have e9 : σ' (.n 9) = σ' (.n 8) * σ' (.n 0) := stmtOk_at hA 2 (.atom (.mul (.n 9) (.n 8) (.n 0))) (by decide +kernel)
  have e10 : σ' (.n 10) = σ' (.n 2) * σ' (.n 9) :=
    stmtOk_at hA 3 (.atom (.mul (.n 10) (.n 2) (.n 9))) (by decide +kernel)
  have l12 : LoadHolds rd (σ' (.n 10)) 1 (σ' (.n 12)) :=
    stmtOk_at hA 5 (.atom (.load (.n 12) (.n 10) 1)) (by decide +kernel)
  have e28 : σ' (.n 28) = word 4 0 := stmtOk_at hA 21 (.atom (.const (.n 28) (word 4 0))) (by decide +kernel)
  have e29 : σ' (.n 29) = σ' (.n 12) * σ' (.n 28) :=
    stmtOk_at hA 22 (.atom (.mul (.n 29) (.n 12) (.n 28))) (by decide +kernel)
  have l29 : LoadHolds rd (σ' (.n 10)) 6 (σ' (.n 29)) :=
    stmtOk_at hA 23 (.atom (.load (.n 29) (.n 10) 6)) (by decide +kernel)
  have e45 : σ' (.n 45) = word 2 0 := stmtOk_at hA 42 (.atom (.const (.n 45) (word 2 0))) (by decide +kernel)
  have e46 : σ' (.n 46) = σ' (.n 0) * σ' (.n 45) :=
    stmtOk_at hA 43 (.atom (.mul (.n 46) (.n 0) (.n 45))) (by decide +kernel)
  have e47 : σ' (.n 47) = σ' (.n 46) + σ' (.n 1) :=
    stmtOk_at hA 44 (.atom (.add (.n 47) (.n 46) (.n 1))) (by decide +kernel)
  have e48 : σ' (.n 48) = word 2 0 := stmtOk_at hA 45 (.atom (.const (.n 48) (word 2 0))) (by decide +kernel)
  have e49 : σ' (.n 49) = σ' (.n 0) * σ' (.n 48) :=
    stmtOk_at hA 46 (.atom (.mul (.n 49) (.n 0) (.n 48))) (by decide +kernel)
  have hrec : σ' (.n 10) = rounds * x ^ 5 := by
    rw [e10, e9, e8, e7, h0, h2]; ring
  refine ⟨?_, by rw [e47, e46, e45, word_gen, h0, h1], ?_⟩
  · intro c hc
    rw [← hrec] at hc
    obtain rfl := loadHolds_unique hc l12
    rw [e29, e28, show (4 : ℕ) = 2 ^ 2 from rfl, word_two_pow (by decide)] at l29
    rw [show rounds * (x * gen) ^ 5 = σ' (.n 10) * gen ^ 5 by rw [hrec]; ring, loadHolds_mul_gen_pow]
    exact l29
  · simp only [vkLTail, List.map_cons, List.map_nil, e49, e48, word_gen, h0, h1, h2, ← h3]

/-- **Its loop returns nothing.** -/
theorem vkL_rets {args rets : List E} (h : coreProgram.Rel rd fn_idx% «verify_keccak_loop0» args rets) :
    rets = [] := by
  obtain ⟨σ', -, hb⟩ := (rel_iff_sem vkL_find args rets).mp h
  rw [vkL_body, holdsList_append, holdsList_flat _ vkLA_flat] at hb
  obtain ⟨-, hc⟩ := hb
  simp only [Stmt.HoldsList, Stmt.Holds, List.map_nil] at hc
  exact hc.2.2.symm

/-- **Its opening's last cursor** (`vkOpen`, value `685`): the pack rounds' `8` words past the last layer's returned
cursor (value `635`), then two a round over its `τ - 4` rounds; and each round's record, `rounds·g^(5j)`, holds the
cursor `8 + 2j` words past it. -/
theorem vk_open (hC : CallRel.Le C (coreProgram.Rel rd)) (hA : AllOk C rd σ vkA) {τ : ℕ} (hτ1 : 9 ≤ τ)
    (hτ2 : τ ≤ 28) (htg : σ (.n 2) = gen ^ τ) :
    (∀ j ≤ τ - 4, LoadHolds rd (σ (.n 54) * (gen ^ j) ^ 5) 1 (σ (.n 635) * gen ^ (8 + 2 * j))) ∧
      σ (.n 685) = σ (.n 635) * gen ^ (8 + 2 * (τ - 4)) := by
  obtain ⟨-, h12, -⟩ := vk_exps hA hτ1 hτ2 htg
  have hpl := hC _ _ _ (stmtOk_at hA 672
    (.call fn_idx% «keccak_plain_rounds__L4» [.n 638, .n 635, .n 643, .n 7, .n 9] [.n 644, .n 645, .n 646])
    (by decide +kernel))
  have e645 := plain4_ret hpl
  simp only [List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero] at e645
  have l645 : LoadHolds rd (σ (.n 54)) 1 (σ (.n 645)) :=
    stmtOk_at hA 698 (.atom (.load (.n 645) (.n 54) 1)) (by decide +kernel)
  have e672 : σ (.n 672) = word 1 0 := stmtOk_at hA 703 (.atom (.const (.n 672) (word 1 0))) (by decide +kernel)
  have e673 : σ (.n 673) = σ (.n 672) + σ (.n 12) :=
    stmtOk_at hA 704 (.atom (.add (.n 673) (.n 672) (.n 12))) (by decide +kernel)
  have e674 : σ (.n 674) = word 1 0 := stmtOk_at hA 705 (.atom (.const (.n 674) (word 1 0))) (by decide +kernel)
  have hloop : StmtOk C rd σ (.callIf (.n 673) fn_idx% «verify_keccak_loop0»
      [.n 674, .n 12, .n 54, .n 9, .n 676, .n 670, .n 678]) :=
        stmtOk_at hA 710 (.callIf (.n 673) 309 [.n 674, .n 12, .n 54, .n 9, .n 676, .n 670, .n 678]) (by decide +kernel)
  have e679 : σ (.n 679) = σ (.n 12) * σ (.n 12) :=
    stmtOk_at hA 711 (.atom (.mul (.n 679) (.n 12) (.n 12))) (by decide +kernel)
  have e680 : σ (.n 680) = σ (.n 679) * σ (.n 679) :=
    stmtOk_at hA 712 (.atom (.mul (.n 680) (.n 679) (.n 679))) (by decide +kernel)
  have e681 : σ (.n 681) = σ (.n 680) * σ (.n 12) :=
    stmtOk_at hA 713 (.atom (.mul (.n 681) (.n 680) (.n 12))) (by decide +kernel)
  have e682 : σ (.n 682) = σ (.n 54) * σ (.n 681) :=
    stmtOk_at hA 714 (.atom (.mul (.n 682) (.n 54) (.n 681))) (by decide +kernel)
  have l685 : LoadHolds rd (σ (.n 682)) 1 (σ (.n 685)) :=
    stmtOk_at hA 717 (.atom (.load (.n 685) (.n 682) 1)) (by decide +kernel)
  have hn0 : 0 < τ - 4 := by omega
  have hnl : τ - 4 < ordG := by unfold ordG; omega
  have hsteps := loop_guarded (P := coreProgram) (f := fn_idx% «verify_keccak_loop0») (n := τ - 4)
    (rest := [σ (.n 54), σ (.n 9), σ (.n 676), σ (.n 670), σ (.n 678)]) (B := VkStep rd (σ (.n 54))) hn0 hnl h12
    (fun k hk ↦ vkLoop_sound k hk) (fun hne ↦ by
      have := hC _ _ _ (hloop.2 (by rw [e673, e672, word_one]; exact hne))
      simp only [List.map_cons, List.map_nil, e674, word_one] at this
      exact this)
  have hrec : ∀ j ≤ τ - 4, LoadHolds rd (σ (.n 54) * (gen ^ j) ^ 5) 1 (σ (.n 635) * gen ^ (8 + 2 * j)) := by
    intro j hj
    induction j with
    | zero => simpa [← e645] using l645
    | succ j ih =>
      have h := hsteps j (by omega) _ (ih (by omega))
      have e1 : σ (.n 54) * (gen ^ (j + 1)) ^ 5 = σ (.n 54) * (gen ^ j * gen) ^ 5 := by ring
      have e2 : σ (.n 635) * gen ^ (8 + 2 * (j + 1)) = σ (.n 635) * gen ^ (8 + 2 * j) * gen ^ 2 := by ring
      rw [e1, e2]
      exact h
  refine ⟨hrec, ?_⟩
  have h := hrec (τ - 4) le_rfl
  rw [show σ (.n 54) * (gen ^ (τ - 4)) ^ 5 = σ (.n 682) by rw [e682, e681, e680, e679, h12]; ring] at h
  exact loadHolds_unique l685 h

end

end LeanVM.Guest.EndExec
