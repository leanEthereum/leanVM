/-
  LeanVM.Guest.B1.KeccakGkr.LayerRmfe

  The instance weights in `keccak_layer`: the powers of `s`, the RMFE embeddings
  evaluated at `s` as products of small factors, their sum, and their stores in the next claim.
-/

module

import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.keccak_layer__L
public import LeanVM.Guest.B1.KeccakGkr.Lib
public import LeanVM.Protocol.Keccak.Rmfe
import LeanVM.Guest.Value.Bits
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

/-!
# The instance weights

The two specializations of `keccak_layer` share this block up to an offset `o` of their values
(`LayOff`: `0` for `__L0`, `20` for `__L1`; `s` the value `o + 531`, `out` the parameter `12`): the powers `s^0 .. s^5`, the eight factors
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

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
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
  match s, hs with
  | .atom (.const d c), hs =>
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
  | .atom (.add d a b), hs =>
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
  | .atom (.mul d a b), hs =>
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
  | .atom (.copy d a), hs =>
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
  | .atom (.load _ _ _), hs =>
    simp only [maskStep, Option.some.injEq] at hs
    subst hs
    exact ⟨hok, h.2⟩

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

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr Finset

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val}

/-- The block from `s = o + 531` (`o` the specialization's offset). -/
def rmfeBlockT (o : ℕ) : List Stmt :=
  [.atom (.const (.n (o + 608)) (word 1 0)),
    .atom (.copy (.n (o + 609)) (.n (o + 531))),
    .atom (.mul (.n (o + 610)) (.n (o + 609)) (.n (o + 531))),
    .atom (.mul (.n (o + 611)) (.n (o + 610)) (.n (o + 531))),
    .atom (.mul (.n (o + 612)) (.n (o + 611)) (.n (o + 531))),
    .atom (.mul (.n (o + 613)) (.n (o + 612)) (.n (o + 531))),
    .atom (.copy (.n (o + 614)) (.n (o + 609))),
    .atom (.add (.n (o + 615)) (.n (o + 608)) (.n (o + 609))),
    .atom (.copy (.n (o + 616)) (.n (o + 615))),
    .atom (.add (.n (o + 617)) (.n (o + 608)) (.n (o + 609))),
    .atom (.add (.n (o + 618)) (.n (o + 617)) (.n (o + 610))),
    .atom (.copy (.n (o + 619)) (.n (o + 618))),
    .atom (.add (.n (o + 620)) (.n (o + 608)) (.n (o + 609))),
    .atom (.add (.n (o + 621)) (.n (o + 620)) (.n (o + 611))),
    .atom (.copy (.n (o + 622)) (.n (o + 621))),
    .atom (.add (.n (o + 623)) (.n (o + 608)) (.n (o + 610))),
    .atom (.add (.n (o + 624)) (.n (o + 623)) (.n (o + 611))),
    .atom (.copy (.n (o + 625)) (.n (o + 624))),
    .atom (.add (.n (o + 626)) (.n (o + 608)) (.n (o + 610))),
    .atom (.add (.n (o + 627)) (.n (o + 626)) (.n (o + 613))),
    .atom (.copy (.n (o + 628)) (.n (o + 627))),
    .atom (.add (.n (o + 629)) (.n (o + 608)) (.n (o + 611))),
    .atom (.add (.n (o + 630)) (.n (o + 629)) (.n (o + 613))),
    .atom (.copy (.n (o + 631)) (.n (o + 630))),
    .atom (.add (.n (o + 632)) (.n (o + 608)) (.n (o + 609))),
    .atom (.add (.n (o + 633)) (.n (o + 632)) (.n (o + 610))),
    .atom (.add (.n (o + 634)) (.n (o + 633)) (.n (o + 611))),
    .atom (.add (.n (o + 635)) (.n (o + 634)) (.n (o + 613))),
    .atom (.copy (.n (o + 636)) (.n (o + 635))),
    .atom (.mul (.n (o + 637)) (.n (o + 614)) (.n (o + 616))),
    .atom (.mul (.n (o + 638)) (.n (o + 622)) (.n (o + 625))),
    .atom (.mul (.n (o + 639)) (.n (o + 628)) (.n (o + 637))),
    .atom (.mul (.n (o + 640)) (.n (o + 631)) (.n (o + 636))),
    .atom (.mul (.n (o + 641)) (.n (o + 616)) (.n (o + 638))),
    .atom (.mul (.n (o + 642)) (.n (o + 614)) (.n (o + 639))),
    .atom (.mul (.n (o + 643)) (.n (o + 638)) (.n (o + 640))),
    .atom (.mul (.n (o + 644)) (.n (o + 641)) (.n (o + 642))),
    .atom (.mul (.n (o + 645)) (.n (o + 622)) (.n (o + 640))),
    .atom (.mul (.n (o + 646)) (.n (o + 614)) (.n (o + 631))),
    .atom (.mul (.n (o + 647)) (.n (o + 614)) (.n (o + 643))),
    .atom (.mul (.n (o + 648)) (.n (o + 616)) (.n (o + 625))),
    .atom (.mul (.n (o + 649)) (.n (o + 616)) (.n (o + 636))),
    .atom (.mul (.n (o + 650)) (.n (o + 619)) (.n (o + 639))),
    .atom (.mul (.n (o + 651)) (.n (o + 640)) (.n (o + 648))),
    .atom (.mul (.n (o + 652)) (.n (o + 644)) (.n (o + 646))),
    .atom (.mul (.n (o + 653)) (.n (o + 614)) (.n (o + 652))),
    .atom (.mul (.n (o + 654)) (.n (o + 616)) (.n (o + 639))),
    .atom (.mul (.n (o + 655)) (.n (o + 616)) (.n (o + 652))),
    .atom (.mul (.n (o + 656)) (.n (o + 628)) (.n (o + 640))),
    .atom (.mul (.n (o + 657)) (.n (o + 628)) (.n (o + 647))),
    .atom (.mul (.n (o + 658)) (.n (o + 631)) (.n (o + 638))),
    .atom (.mul (.n (o + 659)) (.n (o + 636)) (.n (o + 644))),
    .atom (.mul (.n (o + 660)) (.n (o + 637)) (.n (o + 641))),
    .atom (.mul (.n (o + 661)) (.n (o + 637)) (.n (o + 643))),
    .atom (.mul (.n (o + 662)) (.n (o + 637)) (.n (o + 647))),
    .atom (.mul (.n (o + 663)) (.n (o + 639)) (.n (o + 641))),
    .atom (.mul (.n (o + 664)) (.n (o + 639)) (.n (o + 643))),
    .atom (.mul (.n (o + 665)) (.n (o + 639)) (.n (o + 645))),
    .atom (.mul (.n (o + 666)) (.n (o + 641)) (.n (o + 656))),
    .atom (.mul (.n (o + 667)) (.n (o + 642)) (.n (o + 651))),
    .atom (.mul (.n (o + 668)) (.n (o + 644)) (.n (o + 649))),
    .atom (.mul (.n (o + 669)) (.n (o + 645)) (.n (o + 650))),
    .atom (.mul (.n (o + 670)) (.n (o + 645)) (.n (o + 660))),
    .atom (.mul (.n (o + 671)) (.n (o + 649)) (.n (o + 663))),
    .atom (.mul (.n (o + 672)) (.n (o + 650)) (.n (o + 658))),
    .atom (.mul (.n (o + 673)) (.n (o + 651)) (.n (o + 654))),
    .atom (.load (.n (o + 666)) (.n (valf% «keccak_layer» "out")) 6),
    .atom (.load (.n (o + 657)) (.n (valf% «keccak_layer» "out")) 7),
    .atom (.add (.n (o + 674)) (.n (o + 666)) (.n (o + 657))),
    .atom (.load (.n (o + 673)) (.n (valf% «keccak_layer» "out")) 8),
    .atom (.add (.n (o + 675)) (.n (o + 674)) (.n (o + 673))),
    .atom (.load (.n (o + 667)) (.n (valf% «keccak_layer» "out")) 9),
    .atom (.add (.n (o + 676)) (.n (o + 675)) (.n (o + 667))),
    .atom (.load (.n (o + 669)) (.n (valf% «keccak_layer» "out")) 10),
    .atom (.add (.n (o + 677)) (.n (o + 676)) (.n (o + 669))),
    .atom (.load (.n (o + 665)) (.n (valf% «keccak_layer» "out")) 11),
    .atom (.add (.n (o + 678)) (.n (o + 677)) (.n (o + 665))),
    .atom (.load (.n (o + 661)) (.n (valf% «keccak_layer» "out")) 12),
    .atom (.add (.n (o + 679)) (.n (o + 678)) (.n (o + 661))),
    .atom (.load (.n (o + 670)) (.n (valf% «keccak_layer» "out")) 13),
    .atom (.add (.n (o + 680)) (.n (o + 679)) (.n (o + 670))),
    .atom (.load (.n (o + 662)) (.n (valf% «keccak_layer» "out")) 14),
    .atom (.add (.n (o + 681)) (.n (o + 680)) (.n (o + 662))),
    .atom (.load (.n (o + 671)) (.n (valf% «keccak_layer» "out")) 15),
    .atom (.add (.n (o + 682)) (.n (o + 681)) (.n (o + 671))),
    .atom (.load (.n (o + 659)) (.n (valf% «keccak_layer» "out")) 16),
    .atom (.add (.n (o + 683)) (.n (o + 682)) (.n (o + 659))),
    .atom (.load (.n (o + 668)) (.n (valf% «keccak_layer» "out")) 17),
    .atom (.add (.n (o + 684)) (.n (o + 683)) (.n (o + 668))),
    .atom (.load (.n (o + 655)) (.n (valf% «keccak_layer» "out")) 18),
    .atom (.add (.n (o + 685)) (.n (o + 684)) (.n (o + 655))),
    .atom (.load (.n (o + 653)) (.n (valf% «keccak_layer» "out")) 19),
    .atom (.add (.n (o + 686)) (.n (o + 685)) (.n (o + 653))),
    .atom (.load (.n (o + 672)) (.n (valf% «keccak_layer» "out")) 20),
    .atom (.add (.n (o + 687)) (.n (o + 686)) (.n (o + 672))),
    .atom (.load (.n (o + 664)) (.n (valf% «keccak_layer» "out")) 21),
    .atom (.add (.n (o + 688)) (.n (o + 687)) (.n (o + 664))),
    .atom (.load (.n (o + 688)) (.n (valf% «keccak_layer» "out")) 1)]

/-- The values stored at `out[6 + i]`. -/
def rmfeStores : List ℕ :=
  [666, 657, 673, 667, 669, 665, 661, 670, 662, 671, 659, 668, 655, 653, 672, 664]

/-- The sum of the embeddings, as a mask. -/
def embedXor : ℕ := embedLit.foldl (· ^^^ ·) 0

/-- The offsets of `keccak_layer`'s two specializations past `s`: `0` (`__L0`), `20` (`__L1`). -/
def LayOff (o : ℕ) : Prop := o = 1 ∨ o = 21

/-- The block's masks, checked. -/
def rmfeCheck (o : ℕ) : Bool :=
  match maskRun (.n (o + 531)) [(.n (o + 531), 2)] (rmfeBlockT o) with
  | some st => (List.range 16).all (fun i ↦ st.lookup (.n (o + rmfeStores.getD i 0)) ==
      some (embedLit.getD i 0)) && st.lookup (.n (o + 688)) == some embedXor
  | none => false

theorem rmfeCheck_true {o : ℕ} (ho : LayOff o) : rmfeCheck o = true := by
  rcases ho with rfl | rfl <;> decide +kernel

theorem rmfeBlock_atoms (o : ℕ) : (rmfeBlockT o).all isAtom = true := rfl

theorem rmfeBlock_stores {o : ℕ} (ho : LayOff o) : ∀ i < 16, (rmfeBlockT o).any (fun s ↦ stmtEqb s
    (.atom (.load (.n (o + rmfeStores.getD i 0)) (.n (valf% «keccak_layer» "out")) (6 + i)))) = true := by
  rcases ho with rfl | rfl <;> decide +kernel

theorem rmfeBlock_kappa {o : ℕ} (ho : LayOff o) :
    (rmfeBlockT o).any (fun s ↦ stmtEqb s (.atom (.load (.n (o + 688)) (.n (valf% «keccak_layer» "out")) 1))) = true := by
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
      ((keccakInstanceWeights (σ (.n (o + 531)))).getD i 0)) ∧
    LoadHolds rd (σ (.n (valf% «keccak_layer» "out"))) 1 (sumE (keccakInstanceWeights (σ (.n (o + 531))))) := by
  have hc := rmfeCheck_true ho
  unfold rmfeCheck at hc
  split at hc
  · rename_i st hst
    have hok0 : MaskOk σ (σ (.n (o + 531))) [(.n (o + 531), 2)] := by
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
end LeanVM.Guest.B1.VerifySub
