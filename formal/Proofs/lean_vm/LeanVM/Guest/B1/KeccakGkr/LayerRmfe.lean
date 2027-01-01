/-
  LeanVM.Guest.B1.KeccakGkr.LayerRmfe

  The instance weights in `keccak_layer`: the powers of `s`, the RMFE embeddings
  evaluated at `s` as products of small factors, their sum, and their stores in the next claim.
-/

module

import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«keccak_layer__L0»
import LeanVM.Guest.Data.ValNames.«keccak_layer__L1»
public import LeanVM.Guest.B1.KeccakGkr.Lib
public import LeanVM.Protocol.Keccak.Rmfe
import LeanVM.Core.Value.Bits
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

/-!
# The instance weights

The two specializations of `keccak_layer` share this block up to the value it starts from, the point `s` (`LayS`): the
powers `s^0 .. s^5`, the eight factors
(`KECCAK_FAC_START`, `KECCAK_FAC_IDX`), their products (`KECCAK_EMB_A`, `KECCAK_EMB_B`), the
embeddings stored (`KECCAK_EMB_OUT`) and summed. Its values are binary polynomials in `s` (`Mask`); by
kernel evaluation (`rmfeCheck`) the sixteen stored at `out[6 + i]` are the embeddings
`RMFE_EMBED[i]` and the one stored at `out[1]` their sum, which `rmfeBlock_holds` turns into
`keccakInstanceWeights s` and its sum.
-/

/-!
# Polynomials in `s` over the bits

The instance weights of a layer are sums of powers of the challenge `s`, combined at
compile time by `x·` (a product with `s`), `+` and products of such polynomials. A polynomial over `GF(2)` is a bit
mask `m`; its value at `s` is `pe m s = Σ_b [bit b of m] s^b`, and `+` is `xor` (characteristic two) and `s·`
a shift (`pe_xor`, `pe_shl`), a product of two a carry-less product (`clmul`, `pe_clmul`).

`maskRun sv st block` walks a block of constants `1`, additions, products with the value `sv` or
of two masked values, copies and loads (stores, skipped), keeping each value's mask; `maskRun_sound`: if the block
holds, every value the pass records is `pe` of its mask at `σ sv`.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Finset

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val}

/-- The value of the binary polynomial of mask `m` at `x` (degrees below 64). -/
def pe (m : ℕ) (x : E) : E := ∑ b ∈ range 64, if m.testBit b then x ^ b else 0

theorem pe_xor (a b : ℕ) (x : E) : pe (a ^^^ b) x = pe a x + pe b x := by
  simp only [pe, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> simp [e_add_self]

theorem pe_shl (a : ℕ) (ha : a < 2 ^ 63) (x : E) : pe (a <<< 1) x = x * pe a x := by
  have hb : ∀ i, (a <<< 1).testBit (i + 1) = a.testBit i := by
    intro i; rw [Nat.testBit_shiftLeft]; simp
  have h0 : (a <<< 1).testBit 0 = false := by rw [Nat.testBit_shiftLeft]; simp
  have h63 : a.testBit 63 = false := Nat.testBit_eq_false_of_lt ha
  unfold pe
  rw [Finset.sum_range_succ', Finset.sum_range_succ (fun b => if a.testBit b then x ^ b else 0) 63,
    mul_add, Finset.mul_sum]
  simp only [hb, h0, h63, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  split <;> simp [pow_succ, mul_comm]

theorem pe_one (x : E) : pe 1 x = 1 := by
  unfold pe
  rw [Finset.sum_range_succ']
  simp [Nat.testBit_succ]

/-- The carry-less product of two masks of at most `32` bits: a product of polynomials over
`GF(2)`. -/
def clmul (a b : ℕ) : ℕ :=
  (List.range 32).foldl (fun acc i ↦ if b.testBit i then acc ^^^ (a <<< i) else acc) 0

theorem pe_shl_n (a : ℕ) (x : E) : ∀ n, a < 2 ^ (64 - n) → n ≤ 63 →
    pe (a <<< n) x = x ^ n * pe a x
  | 0, _, _ => by simp
  | n + 1, ha, hn => by
    have h1 : a <<< n < 2 ^ 63 := by
      rw [Nat.shiftLeft_eq]
      calc a * 2 ^ n < 2 ^ (64 - (n + 1)) * 2 ^ n :=
            Nat.mul_lt_mul_of_pos_right ha (Nat.two_pow_pos n)
        _ = 2 ^ 63 := by rw [← pow_add]; congr 1; omega
    have ih := pe_shl_n a x n (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (by omega)))
      (by omega)
    rw [show a <<< (n + 1) = (a <<< n) <<< 1 by rw [Nat.shiftLeft_add], pe_shl _ h1, ih]
    ring

theorem pe_of_lt' (m n : ℕ) (hm : m < 2 ^ n) (hn : n ≤ 64) (x : E) :
    pe m x = ∑ b ∈ range n, if m.testBit b then x ^ b else 0 := by
  unfold pe
  refine (Finset.sum_subset (fun b hb ↦ by simp at hb ⊢; omega) fun b _ hb ↦ ?_).symm
  have hnb : n ≤ b := by simpa using hb
  rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) hnb))]
  simp

theorem pe_clmul_aux (a b : ℕ) (ha : a < 2 ^ 32) (x : E) : ∀ n ≤ 32,
    pe ((List.range n).foldl (fun acc i ↦ if b.testBit i then acc ^^^ (a <<< i) else acc) 0) x =
      pe a x * ∑ i ∈ range n, if b.testBit i then x ^ i else 0
  | 0, _ => by simp [pe]
  | n + 1, hn => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Finset.sum_range_succ, mul_add, ← pe_clmul_aux a b ha x n (by omega)]
    split
    · rename_i hb
      rw [pe_xor, pe_shl_n a x n (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (by omega)))
        (by omega)]
      ring
    · rename_i hb
      rw [mul_zero, add_zero]

/-- **A carry-less product is the product of the polynomials.** -/
theorem pe_clmul (a b : ℕ) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (x : E) :
    pe (clmul a b) x = pe a x * pe b x := by
  rw [clmul, pe_clmul_aux a b ha x 32 le_rfl, pe_of_lt' b 32 hb (by norm_num)]

/-- One atom of the pass. -/
def maskStep (sv : V) (st : List (V × ℕ)) : Stmt → Option (List (V × ℕ))
  | .atom (.const d c) => if eEqb c (word 1 0) then some ((d, 1) :: st) else none
  | .atom (.add d a b) =>
      match st.lookup a, st.lookup b with
      | some ma, some mb => some ((d, ma ^^^ mb) :: st)
      | _, _ => none
  | .atom (.mul d a b) =>
      if b = sv then
        match st.lookup a with
        | some ma => if ma < 2 ^ 63 then some ((d, ma <<< 1) :: st) else none
        | none => none
      else if a = sv then
        match st.lookup b with
        | some mb => if mb < 2 ^ 63 then some ((d, mb <<< 1) :: st) else none
        | none => none
      else
        match st.lookup a, st.lookup b with
        | some ma, some mb =>
            if ma < 2 ^ 32 ∧ mb < 2 ^ 32 then some ((d, clmul ma mb) :: st) else none
        | _, _ => none
  | .atom (.copy d a) =>
      match st.lookup a with
      | some ma => some ((d, ma) :: st)
      | none => none
  | .atom (.load _ _ _) => some st
  | _ => none

/-- The pass over a block. -/
def maskRun (sv : V) : List (V × ℕ) → List Stmt → Option (List (V × ℕ))
  | st, [] => some st
  | st, s :: ss =>
      match maskStep sv st s with
      | some st' => maskRun sv st' ss
      | none => none

/-- Every recorded value is its mask's polynomial at `x`. -/
def MaskOk (σ : Val) (x : E) (st : List (V × ℕ)) : Prop := ∀ p ∈ st, σ p.1 = pe p.2 x

theorem MaskOk.lookup {x : E} {st : List (V × ℕ)} (h : MaskOk σ x st) {v : V} {m : ℕ}
    (hl : st.lookup v = some m) : σ v = pe m x := by
  induction st with
  | nil => simp at hl
  | cons p st ih =>
    rcases p with ⟨w, mw⟩
    by_cases hw : v = w
    · subst hw
      simp at hl
      subst hl
      exact h _ (List.mem_cons_self ..)
    · simp only [List.lookup, show (v == w) = false by simpa using hw] at hl
      exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) hl

theorem maskStep_sound {sv : V} {st st' : List (V × ℕ)} {s : Stmt} (hs : maskStep sv st s = some st')
    (hok : MaskOk σ (σ sv) st) {next : Prop} {kret : List E → Prop}
    (h : Stmt.Holds C rd σ s next kret) : MaskOk σ (σ sv) st' ∧ next := by
  cases s with
  | atom a =>
    cases a with
    | const d c =>
      simp only [maskStep] at hs
      split at hs
      · rename_i hc
        cases hs
        obtain ⟨hd, hn⟩ := h
        refine ⟨fun p hp => ?_, hn⟩
        rcases List.mem_cons.1 hp with rfl | hp
        · simp only [Atom.Holds] at hd; rw [hd, eEqb_sound hc, word_one, pe_one]
        · exact hok p hp
      · cases hs
    | add d a b =>
      simp only [maskStep] at hs
      split at hs
      · rename_i ma mb ha hb
        cases hs
        obtain ⟨hd, hn⟩ := h
        refine ⟨fun p hp => ?_, hn⟩
        rcases List.mem_cons.1 hp with rfl | hp
        · simp only [Atom.Holds] at hd; rw [hd, hok.lookup ha, hok.lookup hb, pe_xor]
        · exact hok p hp
      · cases hs
    | mul d a b =>
      simp only [maskStep] at hs
      split at hs
      · rename_i hb
        split at hs
        · rename_i ma ha
          split at hs
          · rename_i hlt
            cases hs
            obtain ⟨hd, hn⟩ := h
            refine ⟨fun p hp => ?_, hn⟩
            rcases List.mem_cons.1 hp with rfl | hp
            · simp only [Atom.Holds] at hd; subst hb
              rw [hd, hok.lookup ha, pe_shl _ hlt, mul_comm]
            · exact hok p hp
          · cases hs
        · cases hs
      · split at hs
        · rename_i ha'
          split at hs
          · rename_i mb hb'
            split at hs
            · rename_i hlt
              cases hs
              obtain ⟨hd, hn⟩ := h
              refine ⟨fun p hp => ?_, hn⟩
              rcases List.mem_cons.1 hp with rfl | hp
              · simp only [Atom.Holds] at hd; subst ha'
                rw [hd, hok.lookup hb', pe_shl _ hlt]
              · exact hok p hp
            · cases hs
          · cases hs
        · split at hs
          · rename_i ma mb ha hb
            split at hs
            · rename_i hlt
              cases hs
              obtain ⟨hd, hn⟩ := h
              refine ⟨fun p hp => ?_, hn⟩
              rcases List.mem_cons.1 hp with rfl | hp
              · simp only [Atom.Holds] at hd
                rw [hd, hok.lookup ha, hok.lookup hb, pe_clmul _ _ hlt.1 hlt.2]
              · exact hok p hp
            · cases hs
          · cases hs
    | copy d a =>
      simp only [maskStep] at hs
      split at hs
      · rename_i ma ha
        cases hs
        obtain ⟨hd, hn⟩ := h
        refine ⟨fun p hp => ?_, hn⟩
        rcases List.mem_cons.1 hp with rfl | hp
        · simp only [Atom.Holds] at hd; rw [hd, hok.lookup ha]
        · exact hok p hp
      · cases hs
    | load _ _ _ =>
      simp only [maskStep, Option.some.injEq] at hs
      subst hs
      exact ⟨hok, h.2⟩
    | _ => simp [maskStep] at hs
  | _ => simp [maskStep] at hs

/-- **The pass is sound**: from a sound start, if the block holds, every value the pass records is
its mask's polynomial at `σ sv`. -/
theorem maskRun_sound {sv : V} : ∀ {st st' : List (V × ℕ)} {ss : List Stmt},
    maskRun sv st ss = some st' → MaskOk σ (σ sv) st → ∀ {next : Prop} {kret : List E → Prop},
    Stmt.HoldsList C rd σ ss next kret → MaskOk σ (σ sv) st' ∧ next
  | st, st', [], hr, hok, _, _, h => by
    simp only [maskRun, Option.some.injEq] at hr
    subst hr; exact ⟨hok, h⟩
  | st, st', s :: ss, hr, hok, next, kret, h => by
    simp only [maskRun] at hr
    split at hr
    · rename_i st1 h1
      obtain ⟨hok1, hrest⟩ := maskStep_sound h1 hok h
      exact maskRun_sound hr hok1 hrest
    · cases hr

end
end LeanVM.Guest.B1.VerifySub

namespace LeanVM.Guest.B1.VerifySub

set_option guest.valFn "keccak_layer__L1"

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr Finset

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val}

/-- The block from the value `s`, the point. -/
def rmfeBlockT (s : ℕ) : List Stmt :=
  [.atom (.const (.n (s + 1)) (word 1 0)),
    .atom (.copy (.n (s + 2)) (.n s)),
    .atom (.mul (.n (s + 3)) (.n (s + 2)) (.n s)),
    .atom (.mul (.n (s + 4)) (.n (s + 3)) (.n s)),
    .atom (.mul (.n (s + 5)) (.n (s + 4)) (.n s)),
    .atom (.mul (.n (s + 6)) (.n (s + 5)) (.n s)),
    .atom (.copy (.n (s + 7)) (.n (s + 2))),
    .atom (.add (.n (s + 8)) (.n (s + 1)) (.n (s + 2))),
    .atom (.copy (.n (s + 9)) (.n (s + 8))),
    .atom (.add (.n (s + 10)) (.n (s + 1)) (.n (s + 2))),
    .atom (.add (.n (s + 11)) (.n (s + 10)) (.n (s + 3))),
    .atom (.copy (.n (s + 12)) (.n (s + 11))),
    .atom (.add (.n (s + 13)) (.n (s + 1)) (.n (s + 2))),
    .atom (.add (.n (s + 14)) (.n (s + 13)) (.n (s + 4))),
    .atom (.copy (.n (s + 15)) (.n (s + 14))),
    .atom (.add (.n (s + 16)) (.n (s + 1)) (.n (s + 3))),
    .atom (.add (.n (s + 17)) (.n (s + 16)) (.n (s + 4))),
    .atom (.copy (.n (s + 18)) (.n (s + 17))),
    .atom (.add (.n (s + 19)) (.n (s + 1)) (.n (s + 3))),
    .atom (.add (.n (s + 20)) (.n (s + 19)) (.n (s + 6))),
    .atom (.copy (.n (s + 21)) (.n (s + 20))),
    .atom (.add (.n (s + 22)) (.n (s + 1)) (.n (s + 4))),
    .atom (.add (.n (s + 23)) (.n (s + 22)) (.n (s + 6))),
    .atom (.copy (.n (s + 24)) (.n (s + 23))),
    .atom (.add (.n (s + 25)) (.n (s + 1)) (.n (s + 2))),
    .atom (.add (.n (s + 26)) (.n (s + 25)) (.n (s + 3))),
    .atom (.add (.n (s + 27)) (.n (s + 26)) (.n (s + 4))),
    .atom (.add (.n (s + 28)) (.n (s + 27)) (.n (s + 6))),
    .atom (.copy (.n (s + 29)) (.n (s + 28))),
    .atom (.mul (.n (s + 30)) (.n (s + 7)) (.n (s + 9))),
    .atom (.mul (.n (s + 31)) (.n (s + 15)) (.n (s + 18))),
    .atom (.mul (.n (s + 32)) (.n (s + 21)) (.n (s + 30))),
    .atom (.mul (.n (s + 33)) (.n (s + 24)) (.n (s + 29))),
    .atom (.mul (.n (s + 34)) (.n (s + 9)) (.n (s + 31))),
    .atom (.mul (.n (s + 35)) (.n (s + 7)) (.n (s + 32))),
    .atom (.mul (.n (s + 36)) (.n (s + 31)) (.n (s + 33))),
    .atom (.mul (.n (s + 37)) (.n (s + 34)) (.n (s + 35))),
    .atom (.mul (.n (s + 38)) (.n (s + 15)) (.n (s + 33))),
    .atom (.mul (.n (s + 39)) (.n (s + 7)) (.n (s + 24))),
    .atom (.mul (.n (s + 40)) (.n (s + 7)) (.n (s + 36))),
    .atom (.mul (.n (s + 41)) (.n (s + 9)) (.n (s + 18))),
    .atom (.mul (.n (s + 42)) (.n (s + 9)) (.n (s + 29))),
    .atom (.mul (.n (s + 43)) (.n (s + 12)) (.n (s + 32))),
    .atom (.mul (.n (s + 44)) (.n (s + 33)) (.n (s + 41))),
    .atom (.mul (.n (s + 45)) (.n (s + 37)) (.n (s + 39))),
    .atom (.mul (.n (s + 46)) (.n (s + 7)) (.n (s + 45))),
    .atom (.mul (.n (s + 47)) (.n (s + 9)) (.n (s + 32))),
    .atom (.mul (.n (s + 48)) (.n (s + 9)) (.n (s + 45))),
    .atom (.mul (.n (s + 49)) (.n (s + 21)) (.n (s + 33))),
    .atom (.mul (.n (s + 50)) (.n (s + 21)) (.n (s + 40))),
    .atom (.mul (.n (s + 51)) (.n (s + 24)) (.n (s + 31))),
    .atom (.mul (.n (s + 52)) (.n (s + 29)) (.n (s + 37))),
    .atom (.mul (.n (s + 53)) (.n (s + 30)) (.n (s + 34))),
    .atom (.mul (.n (s + 54)) (.n (s + 30)) (.n (s + 36))),
    .atom (.mul (.n (s + 55)) (.n (s + 30)) (.n (s + 40))),
    .atom (.mul (.n (s + 56)) (.n (s + 32)) (.n (s + 34))),
    .atom (.mul (.n (s + 57)) (.n (s + 32)) (.n (s + 36))),
    .atom (.mul (.n (s + 58)) (.n (s + 32)) (.n (s + 38))),
    .atom (.mul (.n (s + 59)) (.n (s + 34)) (.n (s + 49))),
    .atom (.mul (.n (s + 60)) (.n (s + 35)) (.n (s + 44))),
    .atom (.mul (.n (s + 61)) (.n (s + 37)) (.n (s + 42))),
    .atom (.mul (.n (s + 62)) (.n (s + 38)) (.n (s + 43))),
    .atom (.mul (.n (s + 63)) (.n (s + 38)) (.n (s + 53))),
    .atom (.mul (.n (s + 64)) (.n (s + 42)) (.n (s + 56))),
    .atom (.mul (.n (s + 65)) (.n (s + 43)) (.n (s + 51))),
    .atom (.mul (.n (s + 66)) (.n (s + 44)) (.n (s + 47))),
    .atom (.load (.n (s + 59)) (.n v% "out") 6),
    .atom (.load (.n (s + 50)) (.n v% "out") 7),
    .atom (.add (.n (s + 67)) (.n (s + 59)) (.n (s + 50))),
    .atom (.load (.n (s + 66)) (.n v% "out") 8),
    .atom (.add (.n (s + 68)) (.n (s + 67)) (.n (s + 66))),
    .atom (.load (.n (s + 60)) (.n v% "out") 9),
    .atom (.add (.n (s + 69)) (.n (s + 68)) (.n (s + 60))),
    .atom (.load (.n (s + 62)) (.n v% "out") 10),
    .atom (.add (.n (s + 70)) (.n (s + 69)) (.n (s + 62))),
    .atom (.load (.n (s + 58)) (.n v% "out") 11),
    .atom (.add (.n (s + 71)) (.n (s + 70)) (.n (s + 58))),
    .atom (.load (.n (s + 54)) (.n v% "out") 12),
    .atom (.add (.n (s + 72)) (.n (s + 71)) (.n (s + 54))),
    .atom (.load (.n (s + 63)) (.n v% "out") 13),
    .atom (.add (.n (s + 73)) (.n (s + 72)) (.n (s + 63))),
    .atom (.load (.n (s + 55)) (.n v% "out") 14),
    .atom (.add (.n (s + 74)) (.n (s + 73)) (.n (s + 55))),
    .atom (.load (.n (s + 64)) (.n v% "out") 15),
    .atom (.add (.n (s + 75)) (.n (s + 74)) (.n (s + 64))),
    .atom (.load (.n (s + 52)) (.n v% "out") 16),
    .atom (.add (.n (s + 76)) (.n (s + 75)) (.n (s + 52))),
    .atom (.load (.n (s + 61)) (.n v% "out") 17),
    .atom (.add (.n (s + 77)) (.n (s + 76)) (.n (s + 61))),
    .atom (.load (.n (s + 48)) (.n v% "out") 18),
    .atom (.add (.n (s + 78)) (.n (s + 77)) (.n (s + 48))),
    .atom (.load (.n (s + 46)) (.n v% "out") 19),
    .atom (.add (.n (s + 79)) (.n (s + 78)) (.n (s + 46))),
    .atom (.load (.n (s + 65)) (.n v% "out") 20),
    .atom (.add (.n (s + 80)) (.n (s + 79)) (.n (s + 65))),
    .atom (.load (.n (s + 57)) (.n v% "out") 21),
    .atom (.add (.n (s + 81)) (.n (s + 80)) (.n (s + 57))),
    .atom (.load (.n (s + 81)) (.n v% "out") 1)]

/-- The values stored at `out[6 + i]`. -/
def rmfeStores : List ℕ :=
  [59, 50, 66, 60, 62, 58, 54, 63, 55, 64, 52, 61, 48, 46, 65, 57]

/-- The sum of the embeddings, as a mask. -/
def embedXor : ℕ := embedLit.foldl (· ^^^ ·) 0

/-- The point's value `s` in `keccak_layer`'s two specializations. -/
def LayS (s : ℕ) : Prop := s = val% «keccak_layer__L1» "s" ∨ s = val% «keccak_layer__L0» "s"

/-- The block's masks, checked. -/
def rmfeCheck (s : ℕ) : Bool :=
  match maskRun (.n s) [(.n s, 2)] (rmfeBlockT s) with
  | some st => (List.range 16).all (fun i ↦ st.lookup (.n (s + rmfeStores.getD i 0)) ==
      some (embedLit.getD i 0)) && st.lookup (.n (s + 81)) == some embedXor
  | none => false

theorem rmfeCheck_true {s : ℕ} (ho : LayS s) : rmfeCheck s = true := by
  rcases ho with rfl | rfl <;> decide +kernel

theorem rmfeBlock_atoms (s : ℕ) : (rmfeBlockT s).all isAtom = true := rfl

theorem rmfeBlock_stores {s : ℕ} (ho : LayS s) : ∀ i < 16, (rmfeBlockT s).any (fun t ↦ stmtEqb t
    (.atom (.load (.n (s + rmfeStores.getD i 0)) (.n v% "out") (6 + i)))) = true := by
  rcases ho with rfl | rfl <;> decide +kernel

theorem rmfeBlock_kappa {s : ℕ} (ho : LayS s) :
    (rmfeBlockT s).any (fun t ↦ stmtEqb t (.atom (.load (.n (s + 81)) (.n v% "out") 1))) = true := by
  rcases ho with rfl | rfl <;> decide +kernel

/-! ## The weights as masks -/

theorem pe_zero (x : E) : pe 0 x = 0 := by simp [pe]

theorem pe_two (x : E) : pe 2 x = x := by
  rw [show (2 : ℕ) = 1 <<< 1 from rfl, pe_shl 1 (by norm_num), pe_one, mul_one]

theorem pe_of_lt (m : ℕ) (hm : m < 2 ^ 24) (x : E) :
    pe m x = ∑ b ∈ range 24, if m.testBit b then x ^ b else 0 := by
  unfold pe
  refine (Finset.sum_subset (fun b hb ↦ by simp at hb ⊢; omega) fun b _ hb ↦ ?_).symm
  have h24 : 24 ≤ b := by simpa using hb
  rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) h24))]
  simp

theorem embedLit_lt : ∀ e ∈ embedLit, e < 2 ^ 24 := by decide +kernel

/-- The instance weights at `s` are the embeddings' masks at `s`. -/
theorem keccakInstanceWeights_pe (s : E) :
    keccakInstanceWeights s = embedLit.map (fun e ↦ pe e s) := by
  simp only [keccakInstanceWeights]
  rw [rmfeEmbed_eq]
  refine List.map_congr_left fun e he ↦ ?_
  rw [sumE_filterMap_range, show embedBits = 24 from rfl, pe_of_lt e (embedLit_lt e he)]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  rw [powers_getD s (Finset.mem_range.1 hb)]

theorem keccakInstanceWeights_getD_pe (s : E) {i : ℕ} (hi : i < 16) :
    (keccakInstanceWeights s).getD i 0 = pe (embedLit.getD i 0) s := by
  have hl : i < embedLit.length := hi
  rw [keccakInstanceWeights_pe, List.getD_eq_getElem _ _ (by simpa using hl),
    List.getD_eq_getElem _ _ hl, List.getElem_map]

theorem pe_foldl_xor (x : E) :
    ∀ (l : List ℕ) (a : ℕ), pe (l.foldl (· ^^^ ·) a) x = pe a x + (l.map (pe · x)).sum
  | [], a => by simp
  | e :: l, a => by
    rw [List.foldl_cons, pe_foldl_xor x l, pe_xor, List.map_cons, List.sum_cons, add_assoc]

theorem sumE_keccakInstanceWeights (s : E) :
    sumE (keccakInstanceWeights s) = pe embedXor s := by
  rw [keccakInstanceWeights_pe, LeanVM.Protocol.KeccakGkr.sumE_eq_sum, embedXor, pe_foldl_xor,
    pe_zero, zero_add]

/-- **The instance weights, stored**: if the block holds, the next
claim's record holds `keccakInstanceWeights s` at `out[6 + i]` and their sum at `out[1]`. -/
theorem rmfeBlock_holds {s : ℕ} (ho : LayS s) {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ (rmfeBlockT s) next kret) :
    (∀ i < 16, LoadHolds rd (σ (.n v% "out")) (6 + i)
      ((keccakInstanceWeights (σ (.n s))).getD i 0)) ∧
    LoadHolds rd (σ (.n v% "out")) 1 (sumE (keccakInstanceWeights (σ (.n s)))) := by
  have hc := rmfeCheck_true ho
  unfold rmfeCheck at hc
  split at hc
  · rename_i st hst
    have hok0 : MaskOk σ (σ (.n s)) [(.n s, 2)] := by
      intro p hp
      rw [List.mem_singleton] at hp
      subst hp
      exact (pe_two _).symm
    obtain ⟨hok, -⟩ := maskRun_sound hst hok0 h
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hc
    obtain ⟨hst16, hk⟩ := hc
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · have hl := atom_of_block (rmfeBlock_atoms s) h _ (rmfeBlock_stores ho i hi)
      simp only [Atom.Holds] at hl
      rwa [hok.lookup (hst16 i hi), ← keccakInstanceWeights_getD_pe _ hi] at hl
    · have hl := atom_of_block (rmfeBlock_atoms s) h _ (rmfeBlock_kappa ho)
      simp only [Atom.Holds] at hl
      rwa [hok.lookup hk, ← sumE_keccakInstanceWeights] at hl
  · cases hc

end
end LeanVM.Guest.B1.VerifySub
