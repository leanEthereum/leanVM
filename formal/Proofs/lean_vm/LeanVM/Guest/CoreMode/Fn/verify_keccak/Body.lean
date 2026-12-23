/-
  LeanVM.Guest.CoreMode.Fn.verify_keccak.Body

  `verify_keccak`'s body, read: its exponents at `τ`, its layers' cursors, its opening's records'
  cursors.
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
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«keccak_plain_rounds__L4»
import LeanVM.Guest.Data.ValNames.«verify_keccak»
import LeanVM.Guest.Data.ValNames.«verify_keccak_loop0»

/-!
# `verify_keccak`'s body

Its body is flat (atoms, calls, its loop's conditional call) before its `ret` (`vk_body`), so it
holds statement by statement (`vk_allOk`).

* `vk_exps`: with `tau_g = g^τ`, `9 ≤ τ ≤ 28`, `pack_g = g^(τ - 4)`, `y_g = g^(τ - 3)`, and the
  hinted bits of `y = τ - 3`, pinned boolean and tied back by `step_g^8·rem_g = y_g`, give
  `step_g = g^(y / 8)`, `rem_g = g^(y % 8)` and each of their factors.
* `vk_layers`: on its layers' returned cursors (`LayRet`, `keccak_layer`'s), step `s` returns the
  cursor `1 + (s + 1)·(83 + 2y)` words past its own.
* `vk_open`: the pack rounds return the cursor `8` words on (`plain4_ret`), its loop moves its
  records' cursors two words a round (`vkLoop_step`), so the last record holds the cursor
  `8 + 2(τ - 4)` words past the last layer's.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Guest.B1 LeanVM.Guest.B1.Whir
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- `verify_keccak`'s body but its `ret`. -/
noncomputable def vkA : List Stmt :=
    (Fn.«verify_keccak».core).body.take (pos% «verify_keccak» "ret")

/-- Its loop's body before its tail call. -/
noncomputable def vkLA : List Stmt :=
    (Fn.«verify_keccak_loop0».core).body.take (pos% «verify_keccak_loop0» "s16#4+1")

/-- Its loop's tail call's arguments. -/
def vkLTail : List V := [.n 81, .n 1, .n 2, .n 3, .n 4, .n 5]

/-- `keccak_plain_rounds__L4`'s body but its `ret`. -/
noncomputable def pl4A : List Stmt :=
    (Fn.«keccak_plain_rounds__L4».core).body.take (pos% «keccak_plain_rounds__L4» "ret")

/-- **A layer's returned cursor** (`keccak_layer`'s `layer_ret`): `83 + 2y` words past its cursor,
its pack rounds' words `g^(y / 8)` and `g^(y % 8)`. -/
def LayRet (rd : Reader) : Prop :=
  ∀ f ∈ [fn_idx% «keccak_layer__L0», fn_idx% «keccak_layer__L1»],
      ∀ (args rets : List E) (y : ℕ), y < 32 →
    coreProgram.Rel rd f args rets → args.getD 5 0 = gen ^ (y / 8) → args.getD 6 0 = gen ^ (y % 8) →
      ∃ t, rets = [t, args.getD 3 0 * gen ^ (83 + 2 * y)]

end

public section

/-! ## The bodies -/

theorem vk_find : coreProgram.find? fn_idx% «verify_keccak» = some Fn.«verify_keccak».core :=
  find% «verify_keccak»

theorem vkL_find :
    coreProgram.find? fn_idx% «verify_keccak_loop0» = some Fn.«verify_keccak_loop0».core :=
  find% «verify_keccak_loop0»

theorem pl4_find :
    coreProgram.find? fn_idx% «keccak_plain_rounds__L4» = some Fn.«keccak_plain_rounds__L4».core :=
  find% «keccak_plain_rounds__L4»

theorem vk_body : (Fn.«verify_keccak».core).body = vkA ⧺
    [.ret [.n (val% «verify_keccak» "s81#0"), .n (val% «verify_keccak» "s81#0[1]"),
    .n (val% «verify_keccak» "s81#0[2]")]] :=
  stmtsEqb_sound (by decide +kernel)

theorem vkA_flat : vkA.all Stmt.flat = true := by decide +kernel

theorem vkL_body : (Fn.«verify_keccak_loop0».core).body =
    vkLA ⧺ [.callIf (.n (val% «verify_keccak_loop0» "s16#2")) fn_idx% «verify_keccak_loop0» vkLTail,
        .ret []] := stmtsEqb_sound (by decide +kernel)

theorem vkLA_flat : vkLA.all Stmt.flat = true := by decide +kernel

theorem pl4_body :
    (Fn.«keccak_plain_rounds__L4».core).body = pl4A ⧺
    [.ret [.n (val% «keccak_plain_rounds__L4» "s1#0"), .n
      (val% «keccak_plain_rounds__L4» "s1#0[1]"), .n (val% «keccak_plain_rounds__L4» "s1#0[2]")]] :=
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
  rw [show gen ^ 4 =
      ofK (K.ofBits 16) by rw [← word_two_pow (a := 4) (by decide)]; exact word_eOfNat _,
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

/-- **`verify_keccak`'s exponents at `τ`**: `INV_GEN^4` is `g⁻⁴`, `pack_g = g^(τ - 4)`,
`y_g = g^(τ - 3)`, `step_g` and `rem_g` the quotient and remainder of `y = τ - 3` by `8`, and their
bits' factors. -/
theorem vk_exps (hA : AllOk C rd σ vkA) {τ : ℕ} (hτ1 : 9 ≤ τ) (hτ2 : τ ≤ 28)
    (htg : σ (.n (val% «verify_keccak» "tau_g")) = gen ^ τ) :
    σ (.n (val% «verify_keccak» "pack_g~0")) * gen ^ 4 = 1 ∧
        σ (.n (val% «verify_keccak» "pack_g")) = gen ^ (τ - 4) ∧
        σ (.n (val% «verify_keccak» "s4#1")) = gen ^ (τ - 3) ∧
      σ (.n (val% «verify_keccak» "step_g@2")) = gen ^ ((τ - 3) / 8) ∧
          σ (.n (val% «verify_keccak» "rem_g@3")) = gen ^ ((τ - 3) % 8) ∧
      σ (.n (val% «verify_keccak» "step_g@1")) = gen ^ ((τ - 3) / 8 % 2) ∧
          σ (.n (val% «verify_keccak» "step_g@2~3")) = gen ^ (2 * ((τ - 3) / 16 % 2)) ∧
      σ (.n (val% «verify_keccak» "rem_g@1")) = gen ^ ((τ - 3) % 2) ∧
          σ (.n (val% «verify_keccak» "rem_g@2~3")) = gen ^ (2 * ((τ - 3) / 2 % 2)) ∧
      σ (.n (val% «verify_keccak» "rem_g@3~3")) = gen ^ (4 * ((τ - 3) / 4 % 2)) := by
  have e11 : σ (.n (val% «verify_keccak» "pack_g~0")) = word 8070450532247928836 0 :=
    stmtOk_at hA 0
        (.atom (.const (.n (val% «verify_keccak» "pack_g~0")) (word 8070450532247928836 0)))
        (by decide +kernel)
  have e12 : σ (.n (val% «verify_keccak» "pack_g")) = σ (.n (val% «verify_keccak» "tau_g")) *
      σ (.n (val% «verify_keccak» "pack_g~0")) :=
    stmtOk_at hA 1
        (.atom (.mul (.n (val% «verify_keccak» "pack_g")) (.n (val% «verify_keccak» "tau_g"))
          (.n (val% «verify_keccak» "pack_g~0")))) (by decide +kernel)
  have e13 : σ (.n (val% «verify_keccak» "s4#0")) = word 2 0 := stmtOk_at hA 2
      (.atom (.const (.n (val% «verify_keccak» "s4#0")) (word 2 0))) (by decide +kernel)
  have e14 : σ (.n (val% «verify_keccak» "s4#1")) = σ (.n (val% «verify_keccak» "pack_g")) *
      σ (.n (val% «verify_keccak» "s4#0")) :=
    stmtOk_at hA 3
        (.atom (.mul (.n (val% «verify_keccak» "s4#1")) (.n (val% «verify_keccak» "pack_g"))
          (.n (val% «verify_keccak» "s4#0")))) (by decide +kernel)
  have b0 : σ (.n (val% «verify_keccak» "y_bits[0]")) = σ (.n (val% «verify_keccak» "y_bits[0]")) *
      σ (.n (val% «verify_keccak» "y_bits[0]")) :=
    stmtOk_at hA 5
        (.atom (.mul (.n (val% «verify_keccak» "y_bits[0]")) (.n (val% «verify_keccak» "y_bits[0]"))
          (.n (val% «verify_keccak» "y_bits[0]")))) (by decide +kernel)
  have b1 : σ (.n (val% «verify_keccak» "y_bits[1]")) = σ (.n (val% «verify_keccak» "y_bits[1]")) *
      σ (.n (val% «verify_keccak» "y_bits[1]")) :=
    stmtOk_at hA 6
        (.atom (.mul (.n (val% «verify_keccak» "y_bits[1]")) (.n (val% «verify_keccak» "y_bits[1]"))
          (.n (val% «verify_keccak» "y_bits[1]")))) (by decide +kernel)
  have b2 : σ (.n (val% «verify_keccak» "y_bits[2]")) = σ (.n (val% «verify_keccak» "y_bits[2]")) *
      σ (.n (val% «verify_keccak» "y_bits[2]")) :=
    stmtOk_at hA 7
        (.atom (.mul (.n (val% «verify_keccak» "y_bits[2]")) (.n (val% «verify_keccak» "y_bits[2]"))
          (.n (val% «verify_keccak» "y_bits[2]")))) (by decide +kernel)
  have b3 : σ (.n (val% «verify_keccak» "y_bits[3]")) = σ (.n (val% «verify_keccak» "y_bits[3]")) *
      σ (.n (val% «verify_keccak» "y_bits[3]")) :=
    stmtOk_at hA 8
        (.atom (.mul (.n (val% «verify_keccak» "y_bits[3]")) (.n (val% «verify_keccak» "y_bits[3]"))
          (.n (val% «verify_keccak» "y_bits[3]")))) (by decide +kernel)
  have b4 : σ (.n (val% «verify_keccak» "y_bits[4]")) = σ (.n (val% «verify_keccak» "y_bits[4]")) *
      σ (.n (val% «verify_keccak» "y_bits[4]")) :=
    stmtOk_at hA 9
        (.atom (.mul (.n (val% «verify_keccak» "y_bits[4]")) (.n (val% «verify_keccak» "y_bits[4]"))
          (.n (val% «verify_keccak» "y_bits[4]")))) (by decide +kernel)
  have e20 : σ (.n (val% «verify_keccak» "step_g@1~0")) = word 1 0 := stmtOk_at hA 10
      (.atom (.const (.n (val% «verify_keccak» "step_g@1~0")) (word 1 0))) (by decide +kernel)
  have e21 : σ (.n (val% «verify_keccak» "step_g@1~1")) = word 3 0 := stmtOk_at hA 11
      (.atom (.const (.n (val% «verify_keccak» "step_g@1~1")) (word 3 0))) (by decide +kernel)
  have e22 : σ (.n (val% «verify_keccak» "step_g@1~2")) =
      σ (.n (val% «verify_keccak» "y_bits[3]")) * σ (.n (val% «verify_keccak» "step_g@1~1")) :=
    stmtOk_at hA 12
        (.atom (.mul (.n (val% «verify_keccak» "step_g@1~2"))
          (.n (val% «verify_keccak» "y_bits[3]")) (.n (val% «verify_keccak» "step_g@1~1"))))
          (by decide +kernel)
  have e23 : σ (.n (val% «verify_keccak» "step_g@1")) = σ (.n (val% «verify_keccak» "step_g@1~0")) +
      σ (.n (val% «verify_keccak» "step_g@1~2")) :=
    stmtOk_at hA 13
        (.atom (.add (.n (val% «verify_keccak» "step_g@1")) (.n (val% «verify_keccak» "step_g@1~0"))
          (.n (val% «verify_keccak» "step_g@1~2")))) (by decide +kernel)
  have e24 : σ (.n (val% «verify_keccak» "step_g@2~0")) = word 1 0 := stmtOk_at hA 14
      (.atom (.const (.n (val% «verify_keccak» "step_g@2~0")) (word 1 0))) (by decide +kernel)
  have e25 : σ (.n (val% «verify_keccak» "step_g@2~1")) = word 5 0 := stmtOk_at hA 15
      (.atom (.const (.n (val% «verify_keccak» "step_g@2~1")) (word 5 0))) (by decide +kernel)
  have e26 : σ (.n (val% «verify_keccak» "step_g@2~2")) =
      σ (.n (val% «verify_keccak» "y_bits[4]")) * σ (.n (val% «verify_keccak» "step_g@2~1")) :=
    stmtOk_at hA 16
        (.atom (.mul (.n (val% «verify_keccak» "step_g@2~2"))
          (.n (val% «verify_keccak» "y_bits[4]")) (.n (val% «verify_keccak» "step_g@2~1"))))
          (by decide +kernel)
  have e27 : σ (.n (val% «verify_keccak» "step_g@2~3")) =
      σ (.n (val% «verify_keccak» "step_g@2~0")) + σ (.n (val% «verify_keccak» "step_g@2~2")) :=
    stmtOk_at hA 17
        (.atom (.add (.n (val% «verify_keccak» "step_g@2~3"))
          (.n (val% «verify_keccak» "step_g@2~0")) (.n (val% «verify_keccak» "step_g@2~2"))))
          (by decide +kernel)
  have e28 : σ (.n (val% «verify_keccak» "step_g@2")) = σ (.n (val% «verify_keccak» "step_g@1")) *
      σ (.n (val% «verify_keccak» "step_g@2~3")) :=
    stmtOk_at hA 18
        (.atom (.mul (.n (val% «verify_keccak» "step_g@2")) (.n (val% «verify_keccak» "step_g@1"))
          (.n (val% «verify_keccak» "step_g@2~3")))) (by decide +kernel)
  have e29 : σ (.n (val% «verify_keccak» "rem_g@1~0")) = word 1 0 := stmtOk_at hA 19
      (.atom (.const (.n (val% «verify_keccak» "rem_g@1~0")) (word 1 0))) (by decide +kernel)
  have e30 : σ (.n (val% «verify_keccak» "rem_g@1~1")) = word 3 0 := stmtOk_at hA 20
      (.atom (.const (.n (val% «verify_keccak» "rem_g@1~1")) (word 3 0))) (by decide +kernel)
  have e31 : σ (.n (val% «verify_keccak» "rem_g@1~2")) = σ (.n (val% «verify_keccak» "y_bits[0]")) *
      σ (.n (val% «verify_keccak» "rem_g@1~1")) :=
    stmtOk_at hA 21
        (.atom (.mul (.n (val% «verify_keccak» "rem_g@1~2")) (.n (val% «verify_keccak» "y_bits[0]"))
          (.n (val% «verify_keccak» "rem_g@1~1")))) (by decide +kernel)
  have e32 : σ (.n (val% «verify_keccak» "rem_g@1")) = σ (.n (val% «verify_keccak» "rem_g@1~0")) +
      σ (.n (val% «verify_keccak» "rem_g@1~2")) :=
    stmtOk_at hA 22
        (.atom (.add (.n (val% «verify_keccak» "rem_g@1")) (.n (val% «verify_keccak» "rem_g@1~0"))
          (.n (val% «verify_keccak» "rem_g@1~2")))) (by decide +kernel)
  have e33 : σ (.n (val% «verify_keccak» "rem_g@2~0")) = word 1 0 := stmtOk_at hA 23
      (.atom (.const (.n (val% «verify_keccak» "rem_g@2~0")) (word 1 0))) (by decide +kernel)
  have e34 : σ (.n (val% «verify_keccak» "rem_g@2~1")) = word 5 0 := stmtOk_at hA 24
      (.atom (.const (.n (val% «verify_keccak» "rem_g@2~1")) (word 5 0))) (by decide +kernel)
  have e35 : σ (.n (val% «verify_keccak» "rem_g@2~2")) = σ (.n (val% «verify_keccak» "y_bits[1]")) *
      σ (.n (val% «verify_keccak» "rem_g@2~1")) :=
    stmtOk_at hA 25
        (.atom (.mul (.n (val% «verify_keccak» "rem_g@2~2")) (.n (val% «verify_keccak» "y_bits[1]"))
          (.n (val% «verify_keccak» "rem_g@2~1")))) (by decide +kernel)
  have e36 : σ (.n (val% «verify_keccak» "rem_g@2~3")) = σ (.n (val% «verify_keccak» "rem_g@2~0")) +
      σ (.n (val% «verify_keccak» "rem_g@2~2")) :=
    stmtOk_at hA 26
        (.atom (.add (.n (val% «verify_keccak» "rem_g@2~3")) (.n (val% «verify_keccak» "rem_g@2~0"))
          (.n (val% «verify_keccak» "rem_g@2~2")))) (by decide +kernel)
  have e37 : σ (.n (val% «verify_keccak» "rem_g@2")) = σ (.n (val% «verify_keccak» "rem_g@1")) *
      σ (.n (val% «verify_keccak» "rem_g@2~3")) :=
    stmtOk_at hA 27
        (.atom (.mul (.n (val% «verify_keccak» "rem_g@2")) (.n (val% «verify_keccak» "rem_g@1"))
          (.n (val% «verify_keccak» "rem_g@2~3")))) (by decide +kernel)
  have e38 : σ (.n (val% «verify_keccak» "rem_g@3~0")) = word 1 0 := stmtOk_at hA 28
      (.atom (.const (.n (val% «verify_keccak» "rem_g@3~0")) (word 1 0))) (by decide +kernel)
  have e39 : σ (.n (val% «verify_keccak» "rem_g@3~1")) = word 17 0 := stmtOk_at hA 29
      (.atom (.const (.n (val% «verify_keccak» "rem_g@3~1")) (word 17 0))) (by decide +kernel)
  have e40 : σ (.n (val% «verify_keccak» "rem_g@3~2")) = σ (.n (val% «verify_keccak» "y_bits[2]")) *
      σ (.n (val% «verify_keccak» "rem_g@3~1")) :=
    stmtOk_at hA 30
        (.atom (.mul (.n (val% «verify_keccak» "rem_g@3~2")) (.n (val% «verify_keccak» "y_bits[2]"))
          (.n (val% «verify_keccak» "rem_g@3~1")))) (by decide +kernel)
  have e41 : σ (.n (val% «verify_keccak» "rem_g@3~3")) = σ (.n (val% «verify_keccak» "rem_g@3~0")) +
      σ (.n (val% «verify_keccak» "rem_g@3~2")) :=
    stmtOk_at hA 31
        (.atom (.add (.n (val% «verify_keccak» "rem_g@3~3")) (.n (val% «verify_keccak» "rem_g@3~0"))
          (.n (val% «verify_keccak» "rem_g@3~2")))) (by decide +kernel)
  have e42 : σ (.n (val% «verify_keccak» "rem_g@3")) = σ (.n (val% «verify_keccak» "rem_g@2")) *
      σ (.n (val% «verify_keccak» "rem_g@3~3")) :=
    stmtOk_at hA 32
        (.atom (.mul (.n (val% «verify_keccak» "rem_g@3")) (.n (val% «verify_keccak» "rem_g@2"))
          (.n (val% «verify_keccak» "rem_g@3~3")))) (by decide +kernel)
  have e43 : σ (.n (val% «verify_keccak» "s10#0")) = σ (.n (val% «verify_keccak» "step_g@2")) *
      σ (.n (val% «verify_keccak» "step_g@2")) :=
    stmtOk_at hA 33
        (.atom (.mul (.n (val% «verify_keccak» "s10#0")) (.n (val% «verify_keccak» "step_g@2"))
          (.n (val% «verify_keccak» "step_g@2")))) (by decide +kernel)
  have e44 : σ (.n (val% «verify_keccak» "s10#1")) = σ (.n (val% «verify_keccak» "s10#0")) *
      σ (.n (val% «verify_keccak» "s10#0")) :=
    stmtOk_at hA 34
        (.atom (.mul (.n (val% «verify_keccak» "s10#1")) (.n (val% «verify_keccak» "s10#0"))
          (.n (val% «verify_keccak» "s10#0")))) (by decide +kernel)
  have e45 : σ (.n (val% «verify_keccak» "s10#2")) = σ (.n (val% «verify_keccak» "s10#1")) *
      σ (.n (val% «verify_keccak» "s10#1")) :=
    stmtOk_at hA 35
        (.atom (.mul (.n (val% «verify_keccak» "s10#2")) (.n (val% «verify_keccak» "s10#1"))
          (.n (val% «verify_keccak» "s10#1")))) (by decide +kernel)
  have e46 : σ (.n (val% «verify_keccak» "s10#3")) = σ (.n (val% «verify_keccak» "s10#2")) *
      σ (.n (val% «verify_keccak» "rem_g@3")) :=
    stmtOk_at hA 36
        (.atom (.mul (.n (val% «verify_keccak» "s10#3")) (.n (val% «verify_keccak» "s10#2"))
          (.n (val% «verify_keccak» "rem_g@3")))) (by decide +kernel)
  have e47 : σ (.n (val% «verify_keccak» "s10#4")) = word 2 0 := stmtOk_at hA 37
      (.atom (.const (.n (val% «verify_keccak» "s10#4")) (word 2 0))) (by decide +kernel)
  have e48 : σ (.n (val% «verify_keccak» "s10#5")) = σ (.n (val% «verify_keccak» "pack_g")) *
      σ (.n (val% «verify_keccak» "s10#4")) :=
    stmtOk_at hA 38
        (.atom (.mul (.n (val% «verify_keccak» "s10#5")) (.n (val% «verify_keccak» "pack_g"))
          (.n (val% «verify_keccak» "s10#4")))) (by decide +kernel)
  have hchk : σ (.n (val% «verify_keccak» "s10#3")) + σ (.n (val% «verify_keccak» "s10#5")) = 0 :=
      stmtOk_at hA 39
      (.atom (.assertEq (.n (val% «verify_keccak» "s10#3")) (.n (val% «verify_keccak» "s10#5"))))
      (by decide +kernel)
  have w3 : word 3 0 = gen ^ 2 ^ 0 + 1 := vk_word_bit (i := 0) (by decide) (by decide)
  have w5 : word 5 0 = gen ^ 2 ^ 1 + 1 := vk_word_bit (i := 1) (by decide) (by decide)
  have w17 : word 17 0 = gen ^ 2 ^ 2 + 1 := vk_word_bit (i := 2) (by decide) (by decide)
  have h12 : σ (.n (val% «verify_keccak» "pack_g")) = gen ^ (τ - 4) := by
    rw [e12, htg, e11, show τ = τ - 4 + 4 by omega, pow_add, mul_assoc, mul_comm (gen ^ 4),
        vk_word_ginv4,
      mul_one]
    congr 1
  have h14 : σ (.n (val% «verify_keccak» "s4#1")) = gen ^ (τ - 3) := by
    rw [e14, h12, e13, word_gen, ← pow_succ]; congr 1; omega
  -- the bits' factors
  have f23 : σ (.n (val% «verify_keccak» "step_g@1")) = gen ^
      (2 ^ 0 * (decide (σ (.n (val% «verify_keccak» "y_bits[3]")) = 1)).toNat) := by
    rw [e23, e22, e21, e20, word_one, w3]; exact vk_bit_factor b3.symm _
  have f27 : σ (.n (val% «verify_keccak» "step_g@2~3")) = gen ^
      (2 ^ 1 * (decide (σ (.n (val% «verify_keccak» "y_bits[4]")) = 1)).toNat) := by
    rw [e27, e26, e25, e24, word_one, w5]; exact vk_bit_factor b4.symm _
  have f32 : σ (.n (val% «verify_keccak» "rem_g@1")) = gen ^
      (2 ^ 0 * (decide (σ (.n (val% «verify_keccak» "y_bits[0]")) = 1)).toNat) := by
    rw [e32, e31, e30, e29, word_one, w3]; exact vk_bit_factor b0.symm _
  have f36 : σ (.n (val% «verify_keccak» "rem_g@2~3")) = gen ^
      (2 ^ 1 * (decide (σ (.n (val% «verify_keccak» "y_bits[1]")) = 1)).toNat) := by
    rw [e36, e35, e34, e33, word_one, w5]; exact vk_bit_factor b1.symm _
  have f41 : σ (.n (val% «verify_keccak» "rem_g@3~3")) = gen ^
      (2 ^ 2 * (decide (σ (.n (val% «verify_keccak» "y_bits[2]")) = 1)).toNat) := by
    rw [e41, e40, e39, e38, word_one, w17]; exact vk_bit_factor b2.symm _
  have l0 := Bool.toNat_le (decide (σ (.n (val% «verify_keccak» "y_bits[0]")) = 1))
  have l1 := Bool.toNat_le (decide (σ (.n (val% «verify_keccak» "y_bits[1]")) = 1))
  have l2 := Bool.toNat_le (decide (σ (.n (val% «verify_keccak» "y_bits[2]")) = 1))
  have l3 := Bool.toNat_le (decide (σ (.n (val% «verify_keccak» "y_bits[3]")) = 1))
  have l4 := Bool.toNat_le (decide (σ (.n (val% «verify_keccak» "y_bits[4]")) = 1))
  generalize (decide (σ (.n (val% «verify_keccak» "y_bits[0]")) = 1)).toNat = d0 at f32 l0
  generalize (decide (σ (.n (val% «verify_keccak» "y_bits[1]")) = 1)).toNat = d1 at f36 l1
  generalize (decide (σ (.n (val% «verify_keccak» "y_bits[2]")) = 1)).toNat = d2 at f41 l2
  generalize (decide (σ (.n (val% «verify_keccak» "y_bits[3]")) = 1)).toNat = d3 at f23 l3
  generalize (decide (σ (.n (val% «verify_keccak» "y_bits[4]")) = 1)).toNat = d4 at f27 l4
  have f28 : σ (.n (val% «verify_keccak» "step_g@2")) = gen ^ (d3 + 2 * d4) := by
    rw [e28, f23, f27, ← pow_add]; congr 1; ring
  have f42 : σ (.n (val% «verify_keccak» "rem_g@3")) = gen ^ (d0 + 2 * d1 + 4 * d2) := by
    rw [e42, e37, f32, f36, f41, ← pow_add, ← pow_add]; congr 1; ring
  -- the check ties them to `y`
  have hy : 8 * (d3 + 2 * d4) + (d0 + 2 * d1 + 4 * d2) = τ - 3 := by
    have h46 : σ (.n (val% «verify_keccak» "s10#3")) = gen ^
        (8 * (d3 + 2 * d4) + (d0 + 2 * d1 + 4 * d2)) := by
      rw [e46, e45, e44, e43, f28, f42]; ring
    have h48 : σ (.n (val% «verify_keccak» "s10#5")) = gen ^ (τ - 3) := by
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
  have h' : l[k]? = some v := by
    rw [← h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, h']; rfl

/-- Step `s`'s layer call: its index in the body, its function, its cursor argument and its returned
cursor. -/
@[expose] def vkLayer : List (ℕ × FnId × ℕ × ℕ) :=
  [(pos% «verify_keccak» "fs0@1", fn_idx% «keccak_layer__L1», val% «verify_keccak» "fs0@1~4",
      val% «verify_keccak» "cursor@2"),
    (pos% «verify_keccak» "fs0@2", fn_idx% «keccak_layer__L0», val% «verify_keccak» "cursor@2",
        val% «verify_keccak» "cursor@3"),
    (pos% «verify_keccak» "fs0@3", fn_idx% «keccak_layer__L0», val% «verify_keccak» "cursor@3",
        val% «verify_keccak» "cursor@4"),
    (pos% «verify_keccak» "fs0@4", fn_idx% «keccak_layer__L0», val% «verify_keccak» "cursor@4",
        val% «verify_keccak» "cursor@5"),
    (pos% «verify_keccak» "fs0@5", fn_idx% «keccak_layer__L0», val% «verify_keccak» "cursor@5",
        val% «verify_keccak» "cursor@6"),
    (pos% «verify_keccak» "fs0@6", fn_idx% «keccak_layer__L0», val% «verify_keccak» "cursor@6",
        val% «verify_keccak» "cursor@7"),
    (pos% «verify_keccak» "fs0@7", fn_idx% «keccak_layer__L0», val% «verify_keccak» "cursor@7",
        val% «verify_keccak» "cursor@8"),
    (pos% «verify_keccak» "fs0@8", fn_idx% «keccak_layer__L0», val% «verify_keccak» "cursor@8",
        val% «verify_keccak» "cursor@9"),
    (pos% «verify_keccak» "fs0@9", fn_idx% «keccak_layer__L0», val% «verify_keccak» "cursor@9",
        val% «verify_keccak» "cursor@10"),
    (pos% «verify_keccak» "fs0@10", fn_idx% «keccak_layer__L0», val% «verify_keccak» "cursor@10",
        val% «verify_keccak» "cursor@11"),
    (pos% «verify_keccak» "fs0@11", fn_idx% «keccak_layer__L0», val% «verify_keccak» "cursor@11",
        val% «verify_keccak» "cursor@12"),
    (pos% «verify_keccak» "fs0@12", fn_idx% «keccak_layer__L0», val% «verify_keccak» "cursor@12",
        val% «verify_keccak» "cursor@13")]

/-- Step `s`'s layer call's arguments, then the value it returns. -/
@[expose] def vkLayerArgs : List (List V × ℕ) :=
  [([.n 256, .n 89, .n 91, .n 258, .n 260, .n 27, .n 41, .n 92, .n 262, .n 255, .n 9], 263),
    ([.n 263, .n 286, .n 287, .n 264, .n 289, .n 27, .n 41, .n 291, .n 293, .n 285, .n 9], 294),
    ([.n 294, .n 316, .n 317, .n 295, .n 319, .n 27, .n 41, .n 321, .n 323, .n 315, .n 9], 324),
    ([.n 324, .n 355, .n 356, .n 325, .n 358, .n 27, .n 41, .n 360, .n 362, .n 354, .n 9], 363),
    ([.n 363, .n 392, .n 393, .n 364, .n 395, .n 27, .n 41, .n 397, .n 399, .n 391, .n 9], 400),
    ([.n 400, .n 431, .n 432, .n 401, .n 434, .n 27, .n 41, .n 436, .n 438, .n 430, .n 9], 439),
    ([.n 439, .n 460, .n 461, .n 440, .n 463, .n 27, .n 41, .n 465, .n 467, .n 459, .n 9], 468),
    ([.n 468, .n 497, .n 498, .n 469, .n 500, .n 27, .n 41, .n 502, .n 504, .n 496, .n 9], 505),
    ([.n 505, .n 531, .n 532, .n 506, .n 534, .n 27, .n 41, .n 536, .n 538, .n 530, .n 9], 539),
    ([.n 539, .n 570, .n 571, .n 540, .n 573, .n 27, .n 41, .n 575, .n 577, .n 569, .n 9], 578),
    ([.n 578, .n 607, .n 608, .n 579, .n 610, .n 27, .n 41, .n 612, .n 614, .n 606, .n 9], 615),
    ([.n 615, .n 643, .n 644, .n 616, .n 646, .n 27, .n 41, .n 648, .n 650, .n 642, .n 9], 651)]

/-- **Each step's layer call** is in the body, of a layer, on its cursor and the pack rounds' words.
-/
theorem vkLayer_calls : (List.range 12).all (fun s ↦
    let e := vkLayer.getD s (0, 0, 0, 0)
    let a := vkLayerArgs.getD s ([], 0)
    ((vkA[e.1]?.map fun t ↦ stmtsEqb [t] [.call e.2.1 a.1 [.n a.2, .n e.2.2.2]]) == some true) &&
      (e.2.1 == fn_idx% «keccak_layer__L0» || e.2.1 == fn_idx% «keccak_layer__L1») &&
          (a.1.length == 11) &&
      (a.1.getD 3 (.n 0) == .n e.2.2.1) &&
          (a.1.getD 5 (.n 0) == .n (val% «verify_keccak» "step_g@2")) &&
          (a.1.getD 6 (.n 0) == .n (val% «verify_keccak» "rem_g@3"))) = true := by
  decide +kernel

/-- **The steps chain**: the first layer's cursor is `fs0@1~4`, each next one the previous one's
return. -/
theorem vkLayer_chain : (vkLayer.getD 0 (0, 0, 0, 0)).2.2.1 = val% «verify_keccak» "fs0@1~4" ∧
    (List.range 11).all
    (fun s ↦ (vkLayer.getD (s + 1) (0, 0, 0, 0)).2.2.1 == (vkLayer.getD s (0, 0, 0, 0)).2.2.2) =
      true := by decide +kernel

/-- **A step's layer returns its cursor `83 + 2y` words on**, `y = τ - 3`. -/
theorem vk_layer_step (hC : CallRel.Le C (coreProgram.Rel rd)) (hL : LayRet rd)
    (hA : AllOk C rd σ vkA) {y : ℕ} (hy : y < 32)
    (h28 : σ (.n (val% «verify_keccak» "step_g@2")) = gen ^ (y / 8))
    (h42 : σ (.n (val% «verify_keccak» "rem_g@3")) = gen ^ (y % 8)) {s : ℕ} (hs : s < 12) :
    σ (.n (vkLayer.getD s (0, 0, 0, 0)).2.2.2) = σ (.n (vkLayer.getD s (0, 0, 0, 0)).2.2.1) * gen ^
    (83 + 2 * y) := by
  have hf := List.all_eq_true.mp vkLayer_calls s (List.mem_range.mpr hs)
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hf
  obtain ⟨⟨⟨⟨⟨hc, hfn⟩, hlen⟩, h3⟩, h5⟩, h6⟩ := hf
  have hrel := hC _ _ _ (stmtOk_at hA _ _ hc)
  have hmem : (vkLayer.getD s (0, 0, 0, 0)).2.1 ∈
      [fn_idx% «keccak_layer__L0», fn_idx% «keccak_layer__L1»] := by
    rcases hfn with h | h
    · exact List.mem_cons.mpr (.inl h)
    · exact List.mem_cons.mpr (.inr (List.mem_singleton.mpr h))
  obtain ⟨t, ht⟩ := hL _ hmem _ _ y hy hrel
    (by rw [vk_getD_map (by omega) h5]; exact h28) (by rw [vk_getD_map (by omega) h6]; exact h42)
  have e := congrArg (·.getD 1 0) ht
  simp only [List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero] at e
  rw [e, vk_getD_map (by omega) h3]

/-- **The layers' returned cursors**: step `s` returns the cursor `1 + (s + 1)·(83 + 2y)` words past
`verify_keccak`'s, `y = τ - 3`. -/
theorem vk_layers (hC : CallRel.Le C (coreProgram.Rel rd)) (hL : LayRet rd) (hA : AllOk C rd σ vkA)
    {τ : ℕ} (hτ1 : 9 ≤ τ) (hτ2 : τ ≤ 28) (htg : σ (.n (val% «verify_keccak» "tau_g")) = gen ^ τ) :
    ∀ s < 12, σ (.n (vkLayer.getD s (0, 0, 0, 0)).2.2.2) =
        σ (.n (val% «verify_keccak» "cursor@1")) * gen ^ (1 + (s + 1) * (83 + 2 * (τ - 3))) := by
  obtain ⟨-, -, -, h28, h42, -⟩ := vk_exps hA hτ1 hτ2 htg
  have e240 : σ (.n (val% «verify_keccak» "fs0@1~3")) = word 2 0 :=
      stmtOk_at hA (pos% «verify_keccak» "fs0@1~3")
      (.atom (.const (.n (val% «verify_keccak» "fs0@1~3")) (word 2 0))) (by decide +kernel)
  have e241 : σ (.n (val% «verify_keccak» "fs0@1~4")) = σ (.n (val% «verify_keccak» "cursor@1")) *
      σ (.n (val% «verify_keccak» "fs0@1~3")) :=
    stmtOk_at hA (pos% «verify_keccak» "fs0@1~4")
        (.atom (.mul (.n (val% «verify_keccak» "fs0@1~4")) (.n (val% «verify_keccak» "cursor@1"))
          (.n (val% «verify_keccak» "fs0@1~3")))) (by decide +kernel)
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
theorem plain4_ret {args rets : List E}
    (h : coreProgram.Rel rd fn_idx% «keccak_plain_rounds__L4» args rets) :
    rets.getD 1 0 = args.getD 1 0 * gen ^ 8 := by
  obtain ⟨σ', hp, hb⟩ := (rel_iff_sem pl4_find args rets).mp h
  rw [pl4_body, holdsList_flat_ret _ pl4A_flat] at hb
  obtain ⟨hA, rfl⟩ := hb
  have e65 : σ' (.n (val% «keccak_plain_rounds__L4» "s1#2")) = word 256 0 := stmtOk_at hA 132
      (.atom (.const (.n (val% «keccak_plain_rounds__L4» "s1#2")) (word 256 0))) (by decide +kernel)
  have e66 :
      σ' (.n (val% «keccak_plain_rounds__L4» "s1#3")) =
      σ' (.n (val% «keccak_plain_rounds__L4» "cursor")) *
      σ' (.n (val% «keccak_plain_rounds__L4» "s1#2")) :=
    stmtOk_at hA 133
        (.atom (.mul (.n (val% «keccak_plain_rounds__L4» "s1#3"))
          (.n (val% «keccak_plain_rounds__L4» "cursor"))
          (.n (val% «keccak_plain_rounds__L4» "s1#2")))) (by decide +kernel)
  have e67 :
      σ' (.n (val% «keccak_plain_rounds__L4» "s1#0[1]")) =
      σ' (.n (val% «keccak_plain_rounds__L4» "s1#3")) :=
      stmtOk_at hA 134
      (.atom (.copy (.n (val% «keccak_plain_rounds__L4» "s1#0[1]"))
        (.n (val% «keccak_plain_rounds__L4» "s1#3")))) (by decide +kernel)
  rw [← hp]
  simp only [Fn.«keccak_plain_rounds__L4».core, List.map_cons, List.map_nil, List.getD_cons_succ,
    List.getD_cons_zero]
  rw [e67, e66, e65, show (256 : ℕ) = 2 ^ 8 from rfl, word_two_pow (by decide)]

/-- **A round of its loop moves its record's cursor two words on**: the record `rounds·x^5` holding
the cursor `c`, the next record holds `c·g^2`. -/
@[expose] def VkStep (rd : Reader) (rounds x : E) : Prop :=
  ∀ c, LoadHolds rd (rounds * x ^ 5) 1 c → LoadHolds rd (rounds * (x * gen) ^ 5) 1 (c * gen ^ 2)

/-- **Its loop**, from its relation at `g^k`, ends at some `g^m`, every round between moving its
record's cursor. -/
theorem vkLoop_sound {N rounds : E} {rest : List E} :
    ∀ k, coreProgram.Rel rd fn_idx% «verify_keccak_loop0» (gen ^ k :: N :: rounds :: rest) [] →
      ∃ m, k < m ∧ N = gen ^ m ∧ (∀ j, k < j → j < m → gen ^ j ≠ N) ∧
        ∀ j, k ≤ j → j < m → VkStep rd rounds (gen ^ j) := by
  refine loop_sound_flat vkL_find vkLA_flat vkL_body fun σ' x hp hA ↦ ?_
  simp only [Fn.«verify_keccak_loop0».core, List.map_cons, List.map_nil, List.cons.injEq] at hp
  obtain ⟨h0, h1, h2, h3⟩ := hp
  have e7 :
      σ' (.n (val% «verify_keccak_loop0» "rd~0")) = σ' (.n (val% «verify_keccak_loop0» "xt")) *
      σ' (.n (val% «verify_keccak_loop0» "xt")) :=
      stmtOk_at hA 0
      (.atom (.mul (.n (val% «verify_keccak_loop0» "rd~0")) (.n (val% «verify_keccak_loop0» "xt"))
        (.n (val% «verify_keccak_loop0» "xt")))) (by decide +kernel)
  have e8 :
      σ' (.n (val% «verify_keccak_loop0» "rd~1")) = σ' (.n (val% «verify_keccak_loop0» "rd~0")) *
      σ' (.n (val% «verify_keccak_loop0» "rd~0")) :=
      stmtOk_at hA 1
      (.atom (.mul (.n (val% «verify_keccak_loop0» "rd~1")) (.n (val% «verify_keccak_loop0» "rd~0"))
        (.n (val% «verify_keccak_loop0» "rd~0")))) (by decide +kernel)
  have e9 :
      σ' (.n (val% «verify_keccak_loop0» "rd~2")) = σ' (.n (val% «verify_keccak_loop0» "rd~1")) *
      σ' (.n (val% «verify_keccak_loop0» "xt")) :=
      stmtOk_at hA 2
      (.atom (.mul (.n (val% «verify_keccak_loop0» "rd~2")) (.n (val% «verify_keccak_loop0» "rd~1"))
        (.n (val% «verify_keccak_loop0» "xt")))) (by decide +kernel)
  have e10 : σ' (.n (val% «verify_keccak_loop0» "rd")) =
      σ' (.n (val% «verify_keccak_loop0» "rounds")) * σ' (.n (val% «verify_keccak_loop0» "rd~2")) :=
    stmtOk_at hA 3
        (.atom (.mul (.n (val% «verify_keccak_loop0» "rd"))
          (.n (val% «verify_keccak_loop0» "rounds")) (.n (val% «verify_keccak_loop0» "rd~2"))))
          (by decide +kernel)
  have l12 : LoadHolds rd (σ' (.n (val% «verify_keccak_loop0» "rd"))) 1
      (σ' (.n (val% «verify_keccak_loop0» "cur"))) :=
    stmtOk_at hA 5
        (.atom (.load (.n (val% «verify_keccak_loop0» "cur")) (.n (val% «verify_keccak_loop0» "rd"))
          1)) (by decide +kernel)
  have e28 : σ' (.n (val% «verify_keccak_loop0» "s11#0")) = word 4 0 := stmtOk_at hA 46
      (.atom (.const (.n (val% «verify_keccak_loop0» "s11#0")) (word 4 0))) (by decide +kernel)
  have e29 : σ' (.n (val% «verify_keccak_loop0» "s11#1")) =
      σ' (.n (val% «verify_keccak_loop0» "cur")) * σ' (.n (val% «verify_keccak_loop0» "s11#0")) :=
    stmtOk_at hA 47
        (.atom (.mul (.n (val% «verify_keccak_loop0» "s11#1"))
          (.n (val% «verify_keccak_loop0» "cur")) (.n (val% «verify_keccak_loop0» "s11#0"))))
          (by decide +kernel)
  have l29 : LoadHolds rd (σ' (.n (val% «verify_keccak_loop0» "rd"))) 6
      (σ' (.n (val% «verify_keccak_loop0» "s11#1"))) :=
    stmtOk_at hA 48
        (.atom (.load (.n (val% «verify_keccak_loop0» "s11#1"))
          (.n (val% «verify_keccak_loop0» "rd")) 6)) (by decide +kernel)
  have e45 : σ' (.n (val% «verify_keccak_loop0» "s16#0")) = word 2 0 := stmtOk_at hA 67
      (.atom (.const (.n (val% «verify_keccak_loop0» "s16#0")) (word 2 0))) (by decide +kernel)
  have e46 : σ' (.n (val% «verify_keccak_loop0» "s16#1")) =
      σ' (.n (val% «verify_keccak_loop0» "xt")) * σ' (.n (val% «verify_keccak_loop0» "s16#0")) :=
    stmtOk_at hA 68
        (.atom (.mul (.n (val% «verify_keccak_loop0» "s16#1"))
          (.n (val% «verify_keccak_loop0» "xt")) (.n (val% «verify_keccak_loop0» "s16#0"))))
          (by decide +kernel)
  have e47 : σ' (.n (val% «verify_keccak_loop0» "s16#2")) =
      σ' (.n (val% «verify_keccak_loop0» "s16#1")) + σ' (.n (val% «verify_keccak_loop0» "bound")) :=
    stmtOk_at hA 69
        (.atom (.add (.n (val% «verify_keccak_loop0» "s16#2"))
          (.n (val% «verify_keccak_loop0» "s16#1")) (.n (val% «verify_keccak_loop0» "bound"))))
          (by decide +kernel)
  have e48 : σ' (.n (val% «verify_keccak_loop0» "s16#3")) = word 2 0 := stmtOk_at hA 70
      (.atom (.const (.n (val% «verify_keccak_loop0» "s16#3")) (word 2 0))) (by decide +kernel)
  have e49 : σ' (.n (val% «verify_keccak_loop0» "s16#4")) =
      σ' (.n (val% «verify_keccak_loop0» "xt")) * σ' (.n (val% «verify_keccak_loop0» "s16#3")) :=
    stmtOk_at hA 71
        (.atom (.mul (.n (val% «verify_keccak_loop0» "s16#4"))
          (.n (val% «verify_keccak_loop0» "xt")) (.n (val% «verify_keccak_loop0» "s16#3"))))
          (by decide +kernel)
  have hrec : σ' (.n (val% «verify_keccak_loop0» "rd")) = rounds * x ^ 5 := by
    rw [e10, e9, e8, e7, h0, h2]; ring
  refine ⟨?_, by rw [e47, e46, e45, word_gen, h0, h1], ?_⟩
  · intro c hc
    rw [← hrec] at hc
    obtain rfl := loadHolds_unique hc l12
    rw [e29, e28, show (4 : ℕ) = 2 ^ 2 from rfl, word_two_pow (by decide)] at l29
    rw [show rounds * (x * gen) ^ 5 = σ' (.n (val% «verify_keccak_loop0» "rd")) * gen ^
        5 by rw [hrec]; ring, loadHolds_mul_gen_pow]
    exact l29
  · simp only [vkLTail, List.map_cons, List.map_nil, e49, e48, word_gen, h0, h1, h2, ← h3]

/-- **Its loop returns nothing.** -/
theorem vkL_rets {args rets : List E}
    (h : coreProgram.Rel rd fn_idx% «verify_keccak_loop0» args rets) :
    rets = [] := by
  obtain ⟨σ', -, hb⟩ := (rel_iff_sem vkL_find args rets).mp h
  rw [vkL_body, holdsList_append, holdsList_flat _ vkLA_flat] at hb
  obtain ⟨-, hc⟩ := hb
  simp only [Stmt.HoldsList, Stmt.Holds, List.map_nil] at hc
  exact hc.2.2.symm

/-- **Its opening's last cursor** (`sp@2~4`): the pack rounds' `8` words past the last layer's
returned cursor (`cursor@13`), then two a round over its `τ - 4` rounds; and each round's record,
`rounds·g^(5j)`, holds the cursor `8 + 2j` words past it. -/
theorem vk_open (hC : CallRel.Le C (coreProgram.Rel rd)) (hA : AllOk C rd σ vkA) {τ : ℕ}
    (hτ1 : 9 ≤ τ) (hτ2 : τ ≤ 28) (htg : σ (.n (val% «verify_keccak» "tau_g")) = gen ^ τ) :
    (∀ j ≤ τ - 4, LoadHolds rd (σ (.n (val% «verify_keccak» "rounds")) * (gen ^ j) ^ 5) 1
        (σ (.n (val% «verify_keccak» "cursor@13")) * gen ^ (8 + 2 * j))) ∧
      σ (.n (val% «verify_keccak» "sp@2~4")) = σ (.n (val% «verify_keccak» "cursor@13")) * gen ^
          (8 + 2 * (τ - 4)) := by
  obtain ⟨-, h12, -⟩ := vk_exps hA hτ1 hτ2 htg
  have hpl := hC _ _ _ (stmtOk_at hA (pos% «verify_keccak» "fs0@13")
    (.call fn_idx% «keccak_plain_rounds__L4»
        [.n (val% «verify_keccak» "fs0@13~4"), .n (val% «verify_keccak» "cursor@13"),
          .n (val% «verify_keccak» "value@1"), .n (val% «verify_keccak» "z_vals")]
          [.n (val% «verify_keccak» "fs0@13"), .n (val% «verify_keccak» "cursor@14"),
            .n (val% «verify_keccak» "value@2")])
    (by decide +kernel))
  have e645 := plain4_ret hpl
  simp only [List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero] at e645
  have l645 : LoadHolds rd (σ (.n (val% «verify_keccak» "rounds"))) 1
      (σ (.n (val% «verify_keccak» "cursor@14"))) :=
    stmtOk_at hA (pos% «verify_keccak» "last_point+2")
        (.atom (.load (.n (val% «verify_keccak» "cursor@14")) (.n (val% «verify_keccak» "rounds"))
          1)) (by decide +kernel)
  have e672 : σ (.n (val% «verify_keccak» "s45#0")) = word 1 0 :=
      stmtOk_at hA (pos% «verify_keccak» "s45#0")
      (.atom (.const (.n (val% «verify_keccak» "s45#0")) (word 1 0))) (by decide +kernel)
  have e673 : σ (.n (val% «verify_keccak» "s45#1")) = σ (.n (val% «verify_keccak» "s45#0")) +
      σ (.n (val% «verify_keccak» "pack_g")) :=
    stmtOk_at hA (pos% «verify_keccak» "s45#1")
        (.atom (.add (.n (val% «verify_keccak» "s45#1")) (.n (val% «verify_keccak» "s45#0"))
          (.n (val% «verify_keccak» "pack_g")))) (by decide +kernel)
  have e674 : σ (.n (val% «verify_keccak» "s45#2")) = word 1 0 :=
      stmtOk_at hA (pos% «verify_keccak» "s45#2")
      (.atom (.const (.n (val% «verify_keccak» "s45#2")) (word 1 0))) (by decide +kernel)
  have hloop :
      StmtOk C rd σ (.callIf (.n (val% «verify_keccak» "s45#1")) fn_idx% «verify_keccak_loop0»
      [.n (val% «verify_keccak» "s45#2"), .n (val% «verify_keccak» "pack_g"),
          .n (val% «verify_keccak» "rounds"), .n (val% «verify_keccak» "s45#4"),
          .n (val% «verify_keccak» "last_point"), .n (val% «verify_keccak» "s45#6")]) :=
        stmtOk_at hA (pos% «verify_keccak» "s45#6+1")
            (.callIf (.n (val% «verify_keccak» "s45#1")) fn_idx% «verify_keccak_loop0»
              [.n (val% «verify_keccak» "s45#2"), .n (val% «verify_keccak» "pack_g"),
                .n (val% «verify_keccak» "rounds"), .n (val% «verify_keccak» "s45#4"),
                .n (val% «verify_keccak» "last_point"), .n (val% «verify_keccak» "s45#6")])
                (by decide +kernel)
  have e679 : σ (.n (val% «verify_keccak» "opened~0")) = σ (.n (val% «verify_keccak» "pack_g")) *
      σ (.n (val% «verify_keccak» "pack_g")) :=
    stmtOk_at hA (pos% «verify_keccak» "opened~0")
        (.atom (.mul (.n (val% «verify_keccak» "opened~0")) (.n (val% «verify_keccak» "pack_g"))
          (.n (val% «verify_keccak» "pack_g")))) (by decide +kernel)
  have e680 : σ (.n (val% «verify_keccak» "opened~1")) = σ (.n (val% «verify_keccak» "opened~0")) *
      σ (.n (val% «verify_keccak» "opened~0")) :=
    stmtOk_at hA (pos% «verify_keccak» "opened~1")
        (.atom (.mul (.n (val% «verify_keccak» "opened~1")) (.n (val% «verify_keccak» "opened~0"))
          (.n (val% «verify_keccak» "opened~0")))) (by decide +kernel)
  have e681 : σ (.n (val% «verify_keccak» "opened~2")) = σ (.n (val% «verify_keccak» "opened~1")) *
      σ (.n (val% «verify_keccak» "pack_g")) :=
    stmtOk_at hA (pos% «verify_keccak» "opened~2")
        (.atom (.mul (.n (val% «verify_keccak» "opened~2")) (.n (val% «verify_keccak» "opened~1"))
          (.n (val% «verify_keccak» "pack_g")))) (by decide +kernel)
  have e682 : σ (.n (val% «verify_keccak» "opened")) = σ (.n (val% «verify_keccak» "rounds")) *
      σ (.n (val% «verify_keccak» "opened~2")) :=
    stmtOk_at hA (pos% «verify_keccak» "opened")
        (.atom (.mul (.n (val% «verify_keccak» "opened")) (.n (val% «verify_keccak» "rounds"))
          (.n (val% «verify_keccak» "opened~2")))) (by decide +kernel)
  have l685 : LoadHolds rd (σ (.n (val% «verify_keccak» "opened"))) 1
      (σ (.n (val% «verify_keccak» "sp@2~4"))) :=
    stmtOk_at hA (pos% «verify_keccak» "sp@2~4")
        (.atom (.load (.n (val% «verify_keccak» "sp@2~4")) (.n (val% «verify_keccak» "opened")) 1))
        (by decide +kernel)
  have hn0 : 0 < τ - 4 := by omega
  have hnl : τ - 4 < ordG := by unfold ordG; omega
  have hsteps := loop_guarded (P := coreProgram) (f := fn_idx% «verify_keccak_loop0») (n := τ - 4)
    (rest :=
        [σ (.n (val% «verify_keccak» "rounds")), σ (.n (val% «verify_keccak» "s45#4")),
          σ (.n (val% «verify_keccak» "last_point")), σ (.n (val% «verify_keccak» "s45#6"))])
          (B := VkStep rd (σ (.n (val% «verify_keccak» "rounds")))) hn0 hnl h12
    (fun k hk ↦ vkLoop_sound k hk) (fun hne ↦ by
      have := hC _ _ _ (hloop.2 (by rw [e673, e672, word_one]; exact hne))
      simp only [List.map_cons, List.map_nil, e674, word_one] at this
      exact this)
  have hrec : ∀ j ≤ τ - 4, LoadHolds rd (σ (.n (val% «verify_keccak» "rounds")) * (gen ^ j) ^ 5) 1
      (σ (.n (val% «verify_keccak» "cursor@13")) * gen ^ (8 + 2 * j)) := by
    intro j hj
    induction j with
    | zero => simpa [← e645] using l645
    | succ j ih =>
      have h := hsteps j (by omega) _ (ih (by omega))
      have e1 : σ (.n (val% «verify_keccak» "rounds")) * (gen ^ (j + 1)) ^ 5 =
          σ (.n (val% «verify_keccak» "rounds")) * (gen ^ j * gen) ^ 5 := by ring
      have e2 : σ (.n (val% «verify_keccak» "cursor@13")) * gen ^ (8 + 2 * (j + 1)) =
          σ (.n (val% «verify_keccak» "cursor@13")) * gen ^ (8 + 2 * j) * gen ^ 2 := by ring
      rw [e1, e2]
      exact h
  refine ⟨hrec, ?_⟩
  have h := hrec (τ - 4) le_rfl
  rw [show σ (.n (val% «verify_keccak» "rounds")) * (gen ^ (τ - 4)) ^ 5 =
      σ (.n (val% «verify_keccak» "opened")) by rw [e682, e681, e680, e679, h12]; ring] at h
  exact loadHolds_unique l685 h

end

end LeanVM.Guest.EndExec
