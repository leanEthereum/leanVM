/-
  Guest.Functions.KeccakGkr.LayerRmfe

  The instance weights in `keccak_layer`: the powers of `s`, the RMFE embeddings
  evaluated at `s` as products of small factors, their sum, and their stores in the next claim.
-/

module

import Guest.ValRef
import Guest.Data.ValNames.keccak_layer__L
public import Guest.Functions.KeccakGkr.Lib
public import Zkvm.Piop.Keccak.Rmfe
import Guest.Value.Bits
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

/-!
# The instance weights

The two specializations of `keccak_layer` share this block up to an offset `o` of their values
(`LayOff`: `127` for `__L0`, `142` for `__L1`; `s` the value `o + 406`, `out` the parameter `8`): the powers `s^0 .. s^5`, the eight factors
(`KECCAK_FAC_START`, `KECCAK_FAC_IDX`), their products (`KECCAK_EMB_A`, `KECCAK_EMB_B`), the
embeddings stored (`KECCAK_EMB_OUT`) and summed. Its values are binary polynomials in `s` (`Mask`); by
kernel evaluation (`rmfeCheck`) the sixteen stored at `out[6 + i]` are the embeddings
`RMFE_EMBED[i]` and the one stored at `out[1]` their sum, which `rmfeBlock_holds` turns into
`keccakInstanceWeights s` and its sum.
-/

/-!
# Polynomials in `s` over the bits

The instance weights of a layer are sums of powers of the challenge `s`, combined at
compile time by `x·` (a product with `s`), `+` and products of such polynomials. A polynomial over `GF(2)` is a bit mask `m`;
its value at `s` is `pe m s = Σ_b [bit b of m] s^b`, and `+` is `xor` (characteristic two) and `s·`
a shift (`pe_xor`, `pe_shl`), a product of two a carry-less product (`clmul`, `pe_clmul`).

`maskRun sv st block` walks a block of constants `1`, additions, products with the value `sv` or
of two masked values, copies and loads (stores, skipped), keeping each value's mask; `maskRun_sound`: if the block
holds, every value the pass records is `pe` of its mask at `σ sv`.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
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
end LeanVM.Guest.Functions.VerifySub

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Iop
open LeanVM.Protocol.KeccakGkr Finset

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val}

/-- The block from `s = o + 406` (`o` the specialization's offset). -/
def rmfeBlockT (o : ℕ) : List Stmt :=
  [.atom (.const (.n (o + 483)) (word 1 0)),
    .atom (.copy (.n (o + 484)) (.n (o + 406))),
    .atom (.mul (.n (o + 485)) (.n (o + 484)) (.n (o + 406))),
    .atom (.mul (.n (o + 486)) (.n (o + 485)) (.n (o + 406))),
    .atom (.mul (.n (o + 487)) (.n (o + 486)) (.n (o + 406))),
    .atom (.mul (.n (o + 488)) (.n (o + 487)) (.n (o + 406))),
    .atom (.copy (.n (o + 489)) (.n (o + 484))),
    .atom (.add (.n (o + 490)) (.n (o + 483)) (.n (o + 484))),
    .atom (.copy (.n (o + 491)) (.n (o + 490))),
    .atom (.add (.n (o + 492)) (.n (o + 483)) (.n (o + 484))),
    .atom (.add (.n (o + 493)) (.n (o + 492)) (.n (o + 485))),
    .atom (.copy (.n (o + 494)) (.n (o + 493))),
    .atom (.add (.n (o + 495)) (.n (o + 483)) (.n (o + 484))),
    .atom (.add (.n (o + 496)) (.n (o + 495)) (.n (o + 486))),
    .atom (.copy (.n (o + 497)) (.n (o + 496))),
    .atom (.add (.n (o + 498)) (.n (o + 483)) (.n (o + 485))),
    .atom (.add (.n (o + 499)) (.n (o + 498)) (.n (o + 486))),
    .atom (.copy (.n (o + 500)) (.n (o + 499))),
    .atom (.add (.n (o + 501)) (.n (o + 483)) (.n (o + 485))),
    .atom (.add (.n (o + 502)) (.n (o + 501)) (.n (o + 488))),
    .atom (.copy (.n (o + 503)) (.n (o + 502))),
    .atom (.add (.n (o + 504)) (.n (o + 483)) (.n (o + 486))),
    .atom (.add (.n (o + 505)) (.n (o + 504)) (.n (o + 488))),
    .atom (.copy (.n (o + 506)) (.n (o + 505))),
    .atom (.add (.n (o + 507)) (.n (o + 483)) (.n (o + 484))),
    .atom (.add (.n (o + 508)) (.n (o + 507)) (.n (o + 485))),
    .atom (.add (.n (o + 509)) (.n (o + 508)) (.n (o + 486))),
    .atom (.add (.n (o + 510)) (.n (o + 509)) (.n (o + 488))),
    .atom (.copy (.n (o + 511)) (.n (o + 510))),
    .atom (.mul (.n (o + 512)) (.n (o + 489)) (.n (o + 491))),
    .atom (.mul (.n (o + 513)) (.n (o + 497)) (.n (o + 500))),
    .atom (.mul (.n (o + 514)) (.n (o + 503)) (.n (o + 512))),
    .atom (.mul (.n (o + 515)) (.n (o + 506)) (.n (o + 511))),
    .atom (.mul (.n (o + 516)) (.n (o + 491)) (.n (o + 513))),
    .atom (.mul (.n (o + 517)) (.n (o + 489)) (.n (o + 514))),
    .atom (.mul (.n (o + 518)) (.n (o + 513)) (.n (o + 515))),
    .atom (.mul (.n (o + 519)) (.n (o + 516)) (.n (o + 517))),
    .atom (.mul (.n (o + 520)) (.n (o + 497)) (.n (o + 515))),
    .atom (.mul (.n (o + 521)) (.n (o + 489)) (.n (o + 506))),
    .atom (.mul (.n (o + 522)) (.n (o + 489)) (.n (o + 518))),
    .atom (.mul (.n (o + 523)) (.n (o + 491)) (.n (o + 500))),
    .atom (.mul (.n (o + 524)) (.n (o + 491)) (.n (o + 511))),
    .atom (.mul (.n (o + 525)) (.n (o + 494)) (.n (o + 514))),
    .atom (.mul (.n (o + 526)) (.n (o + 515)) (.n (o + 523))),
    .atom (.mul (.n (o + 527)) (.n (o + 519)) (.n (o + 521))),
    .atom (.mul (.n (o + 528)) (.n (o + 489)) (.n (o + 527))),
    .atom (.mul (.n (o + 529)) (.n (o + 491)) (.n (o + 514))),
    .atom (.mul (.n (o + 530)) (.n (o + 491)) (.n (o + 527))),
    .atom (.mul (.n (o + 531)) (.n (o + 503)) (.n (o + 515))),
    .atom (.mul (.n (o + 532)) (.n (o + 503)) (.n (o + 522))),
    .atom (.mul (.n (o + 533)) (.n (o + 506)) (.n (o + 513))),
    .atom (.mul (.n (o + 534)) (.n (o + 511)) (.n (o + 519))),
    .atom (.mul (.n (o + 535)) (.n (o + 512)) (.n (o + 516))),
    .atom (.mul (.n (o + 536)) (.n (o + 512)) (.n (o + 518))),
    .atom (.mul (.n (o + 537)) (.n (o + 512)) (.n (o + 522))),
    .atom (.mul (.n (o + 538)) (.n (o + 514)) (.n (o + 516))),
    .atom (.mul (.n (o + 539)) (.n (o + 514)) (.n (o + 518))),
    .atom (.mul (.n (o + 540)) (.n (o + 514)) (.n (o + 520))),
    .atom (.mul (.n (o + 541)) (.n (o + 516)) (.n (o + 531))),
    .atom (.mul (.n (o + 542)) (.n (o + 517)) (.n (o + 526))),
    .atom (.mul (.n (o + 543)) (.n (o + 519)) (.n (o + 524))),
    .atom (.mul (.n (o + 544)) (.n (o + 520)) (.n (o + 525))),
    .atom (.mul (.n (o + 545)) (.n (o + 520)) (.n (o + 535))),
    .atom (.mul (.n (o + 546)) (.n (o + 524)) (.n (o + 538))),
    .atom (.mul (.n (o + 547)) (.n (o + 525)) (.n (o + 533))),
    .atom (.mul (.n (o + 548)) (.n (o + 526)) (.n (o + 529))),
    .atom (.load (.n (o + 541)) (.n (valf% «keccak_layer» "out")) 6),
    .atom (.load (.n (o + 532)) (.n (valf% «keccak_layer» "out")) 7),
    .atom (.add (.n (o + 549)) (.n (o + 541)) (.n (o + 532))),
    .atom (.load (.n (o + 548)) (.n (valf% «keccak_layer» "out")) 8),
    .atom (.add (.n (o + 550)) (.n (o + 549)) (.n (o + 548))),
    .atom (.load (.n (o + 542)) (.n (valf% «keccak_layer» "out")) 9),
    .atom (.add (.n (o + 551)) (.n (o + 550)) (.n (o + 542))),
    .atom (.load (.n (o + 544)) (.n (valf% «keccak_layer» "out")) 10),
    .atom (.add (.n (o + 552)) (.n (o + 551)) (.n (o + 544))),
    .atom (.load (.n (o + 540)) (.n (valf% «keccak_layer» "out")) 11),
    .atom (.add (.n (o + 553)) (.n (o + 552)) (.n (o + 540))),
    .atom (.load (.n (o + 536)) (.n (valf% «keccak_layer» "out")) 12),
    .atom (.add (.n (o + 554)) (.n (o + 553)) (.n (o + 536))),
    .atom (.load (.n (o + 545)) (.n (valf% «keccak_layer» "out")) 13),
    .atom (.add (.n (o + 555)) (.n (o + 554)) (.n (o + 545))),
    .atom (.load (.n (o + 537)) (.n (valf% «keccak_layer» "out")) 14),
    .atom (.add (.n (o + 556)) (.n (o + 555)) (.n (o + 537))),
    .atom (.load (.n (o + 546)) (.n (valf% «keccak_layer» "out")) 15),
    .atom (.add (.n (o + 557)) (.n (o + 556)) (.n (o + 546))),
    .atom (.load (.n (o + 534)) (.n (valf% «keccak_layer» "out")) 16),
    .atom (.add (.n (o + 558)) (.n (o + 557)) (.n (o + 534))),
    .atom (.load (.n (o + 543)) (.n (valf% «keccak_layer» "out")) 17),
    .atom (.add (.n (o + 559)) (.n (o + 558)) (.n (o + 543))),
    .atom (.load (.n (o + 530)) (.n (valf% «keccak_layer» "out")) 18),
    .atom (.add (.n (o + 560)) (.n (o + 559)) (.n (o + 530))),
    .atom (.load (.n (o + 528)) (.n (valf% «keccak_layer» "out")) 19),
    .atom (.add (.n (o + 561)) (.n (o + 560)) (.n (o + 528))),
    .atom (.load (.n (o + 547)) (.n (valf% «keccak_layer» "out")) 20),
    .atom (.add (.n (o + 562)) (.n (o + 561)) (.n (o + 547))),
    .atom (.load (.n (o + 539)) (.n (valf% «keccak_layer» "out")) 21),
    .atom (.add (.n (o + 563)) (.n (o + 562)) (.n (o + 539))),
    .atom (.load (.n (o + 563)) (.n (valf% «keccak_layer» "out")) 1)]

/-- The values stored at `out[6 + i]`. -/
def rmfeStores : List ℕ :=
  [541, 532, 548, 542, 544, 540, 536, 545, 537, 546, 534, 543, 530, 528, 547, 539]

/-- The sum of the embeddings, as a mask. -/
def embedXor : ℕ := embedLit.foldl (· ^^^ ·) 0

/-- The block's offsets in `keccak_layer`'s two specializations: `127` (`__L0`), `142` (`__L1`). -/
def LayOff (o : ℕ) : Prop := o = 127 ∨ o = 142

/-- The block's masks, checked. -/
def rmfeCheck (o : ℕ) : Bool :=
  match maskRun (.n (o + 406)) [(.n (o + 406), 2)] (rmfeBlockT o) with
  | some st => (List.range 16).all (fun i ↦ st.lookup (.n (o + rmfeStores.getD i 0)) ==
      some (embedLit.getD i 0)) && st.lookup (.n (o + 563)) == some embedXor
  | none => false

theorem rmfeCheck_true {o : ℕ} (ho : LayOff o) : rmfeCheck o = true := by
  rcases ho with rfl | rfl <;> decide +kernel

theorem rmfeBlock_atoms (o : ℕ) : (rmfeBlockT o).all isAtom = true := rfl

theorem rmfeBlock_stores {o : ℕ} (ho : LayOff o) : ∀ i < 16, (rmfeBlockT o).any (fun s ↦ stmtEqb s
    (.atom (.load (.n (o + rmfeStores.getD i 0)) (.n (valf% «keccak_layer» "out")) (6 + i)))) = true := by
  rcases ho with rfl | rfl <;> decide +kernel

theorem rmfeBlock_kappa {o : ℕ} (ho : LayOff o) :
    (rmfeBlockT o).any (fun s ↦ stmtEqb s (.atom (.load (.n (o + 563)) (.n (valf% «keccak_layer» "out")) 1))) = true := by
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
theorem rmfeBlock_holds {o : ℕ} (ho : LayOff o) {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ (rmfeBlockT o) next kret) :
    (∀ i < 16, LoadHolds rd (σ (.n (valf% «keccak_layer» "out"))) (6 + i)
      ((keccakInstanceWeights (σ (.n (o + 406)))).getD i 0)) ∧
    LoadHolds rd (σ (.n (valf% «keccak_layer» "out"))) 1 (sumE (keccakInstanceWeights (σ (.n (o + 406))))) := by
  have hc := rmfeCheck_true ho
  unfold rmfeCheck at hc
  split at hc
  · rename_i st hst
    have hok0 : MaskOk σ (σ (.n (o + 406))) [(.n (o + 406), 2)] := by
      intro p hp
      rw [List.mem_singleton] at hp
      subst hp
      exact (pe_two _).symm
    obtain ⟨hok, -⟩ := maskRun_sound hst hok0 h
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hc
    obtain ⟨hst16, hk⟩ := hc
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · have hl := atom_of_block (rmfeBlock_atoms o) h _ (rmfeBlock_stores ho i hi)
      simp only [Atom.Holds] at hl
      rwa [hok.lookup (hst16 i hi), ← keccakInstanceWeights_getD_pe _ hi] at hl
    · have hl := atom_of_block (rmfeBlock_atoms o) h _ (rmfeBlock_kappa ho)
      simp only [Atom.Holds] at hl
      rwa [hok.lookup hk, ← sumE_keccakInstanceWeights] at hl
  · cases hc

end
end LeanVM.Guest.Functions.VerifySub
