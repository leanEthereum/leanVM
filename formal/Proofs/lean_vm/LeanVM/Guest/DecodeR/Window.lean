module

import LeanVM.ToMathlib.List
public import LeanVM.Guest.DecodeR.Cells
public import LeanVM.Guest.B1.Sig.Names
public import LeanVM.Ram.Lang.Rewrite
public import LeanVM.Ram.Decoder.Bytes

/-!
# A value's number, and a site's words

A value is the `20` bytes of one word (`wordValue`), or of two in a key's stream where a block boundary cuts it
(`cutValue`). `wordNat w` is the number of a word's bytes and `cutNat cut a b` that of the value cut after `cut` bytes
(`0`: not cut, `b` not read), whose `20` low bytes are the value's (`wordValue_eq`, `cutValue_eq`). `valueOnto` writes a
word's value before a tail, each byte off the number itself. `siteWordsR` is the words of a site's entries off a frame.
-/

namespace LeanVM.Guest.DecodeR

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref
open LeanVM.Guest.Fast LeanVM.Guest.Sites LeanVM.Ram LeanVM.Guest.B1.Sig LeanVM.Guest.Located
open LeanVM.Protocol.Verifier (kToNat)

@[expose] public section

variable {κ : ℕ}

theorem flatMap_congr_left {α β : Type} {l : List α} {f g : α → List β} (h : ∀ x ∈ l, f x = g x) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons]
    rw [h a List.mem_cons_self, ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx)]

/-- **The number of a word's bytes.** -/
def wordNat (w : E) : ℕ := cellNat w + 2 ^ 128 * kToNat (w.limb 2)

/-- The number whose `20` low bytes are the value of the words `a`, `b`, cut after `cut` bytes, or of `a` alone at
`cut = 0`. -/
def cutNat (cut : ℕ) (a b : E) : ℕ :=
  if cut = 0 then wordNat a else wordNat a % 2 ^ (8 * cut) + 2 ^ (8 * cut) * wordNat b

theorem toBytes_eq (w : E) : E.toBytes w = leBytes (wordNat w) 24 := by
  rw [E.toBytes, show K.toBytes (w.limb 0) ++ K.toBytes (w.limb 1) = Value.Keccak.cellBytes w from rfl,
    cellBytes_eq_leBytes, kBytes_eq, wordNat, show (2 : ℕ) ^ 128 = 256 ^ 16 by norm_num, show 24 = 16 + 8 from rfl,
    leBytes_add_mul _ _ _ _ (by have := cellNat_lt w; norm_num at this ⊢; exact this)]

theorem firstBytes_eq {n : ℕ} (hn : n ≤ 24) (w : E) : Value.Keccak.firstBytes n w = leBytes (wordNat w) n := by
  rw [Value.Keccak.firstBytes, toBytes_eq, show 24 = n + (24 - n) by omega, ← leBytes_append,
    List.take_left' (length_leBytes _ _)]

/-- **A word's value is its number's `20` low bytes.** -/
theorem wordValue_eq (w : E) : Value.Keccak.wordValue w = leBytes (wordNat w) 20 := firstBytes_eq (by decide) w

/-- **A cut value is its number's `20` low bytes.** -/
theorem cutValue_eq {cut : ℕ} (h : cut ≤ 20) (ws : List E) :
    cutValue cut ws = leBytes (cutNat cut (ws.getD 0 0) (ws.getD 1 0)) 20 := by
  unfold cutValue cutNat
  split_ifs
  · exact wordValue_eq _
  · have hp : (2 : ℕ) ^ (8 * cut) = 256 ^ cut := by rw [pow_mul]; norm_num
    rw [firstBytes_eq (by omega), firstBytes_eq (by omega), hp, show 20 = cut + (20 - cut) by omega,
      leBytes_add_mul _ _ _ _ (Nat.mod_lt _ (by positivity)), leBytes_mod, Nat.add_sub_cancel_left]

/-- A word's value before `tl`. -/
def valueOnto (w : E) (tl : List UInt8) : List UInt8 := Ram.Decoder.digest20Onto (wordNat w) tl

theorem valueOnto_eq (w : E) (tl : List UInt8) : valueOnto w tl = Value.Keccak.wordValue w ++ tl := by
  rw [valueOnto, Ram.Decoder.digest20Onto_eq, Ram.Decoder.bytesOnto_eq_leBytes, wordValue_eq]

theorem length_valueOnto (w : E) (tl : List UInt8) : (valueOnto w tl).length = 20 + tl.length := by
  rw [valueOnto, Ram.Decoder.digest20Onto_eq, Ram.Decoder.length_bytesOnto]

/-- The words of entries `j, j + 1, …` of a site, `n` of them, off the frame `fo`. -/
def siteWordsR (d : Dict) (L : MemoryImage κ) (fo : Option K) (a : Array ℕ) : ℕ → ℕ → List E
  | 0, _ => []
  | n + 1, j => fwR d L fo (siteAt a j) :: siteWordsR d L fo a n (j + 1)

end

end LeanVM.Guest.DecodeR
