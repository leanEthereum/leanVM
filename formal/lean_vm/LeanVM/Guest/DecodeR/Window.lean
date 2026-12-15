module

import LeanVM.ToMathlib.List
public import LeanVM.Guest.DecodeR.Cells
public import LeanVM.Ram.Lang.Rewrite
public import LeanVM.Ram.Decoder.Bytes

/-!
# A value's window of cells, and a site's words

A value is `20` bytes (`keccakValueBytes`): a placed write at byte `2c` puts it at bytes `2c` to
`2c + 19` of the bytes of its cells' limbs `0` and `1`, in two cells, in three when `c = 7`
(`placedCells`). `windowNumR c a b e` is its number off the cells (`e` the third, read only at
`c = 7`), `valueOnto` writes its bytes before a tail, each byte off the number itself
(`valueOnto_eq`: the statement's `placedBytes`). `siteWordsR` is the words of a site's entries off
a frame.
-/

namespace LeanVM.Guest.DecodeR

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Fast LeanVM.Guest.Sites LeanVM.Ram LeanVM.Guest.B1.Sig LeanVM.Guest.Located

@[expose] public section

variable {κ : ℕ}

theorem flatMap_congr_left {α β : Type} {l : List α} {f g : α → List β} (h : ∀ x ∈ l, f x = g x) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons]
    rw [h a List.mem_cons_self, ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx)]

/-- **A value's number**, off its cells' numbers: the `20` bytes from byte `2c` of two cells, or of
three at `c = 7`, where the third's two low bytes end it (`placedBytes`, `windowNumR_eq`). -/
def windowNumR (c : ℕ) (a b e : E) : ℕ :=
  if c = 7 then cellNat a / 2 ^ 112 + 2 ^ 16 * cellNat b + 2 ^ 144 * (cellNat e % 2 ^ 16)
  else (cellNat a + 2 ^ 128 * cellNat b) / 2 ^ (16 * c) % 2 ^ 160

/-- Below `c = 7` the third cell is not read. -/
theorem windowNumR_of_ne {c : ℕ} (h : c ≠ 7) (a b e e' : E) : windowNumR c a b e = windowNumR c a b e' := by
  simp [windowNumR, h]

/-- **A value's bytes** are its window's number's, two cells below `c = 7`. -/
theorem placedBytes_two (c : Fin 8) (hc : c.val ≠ 7) (a b : E) :
    placedBytes c [a, b] = leBytes (windowNumR c.val a b 0) 20 := by
  have hc' : c.val < 7 := by omega
  have hN : Value.Keccak.cellBytes a ++ Value.Keccak.cellBytes b =
      leBytes (cellNat a + 256 ^ 16 * cellNat b) (16 + 16) := by
    rw [leBytes_add_mul _ _ _ _ (by have := cellNat_lt a; norm_num; omega),
      ← cellBytes_eq_leBytes, ← cellBytes_eq_leBytes]
  have h2 : (2 : ℕ) ^ (16 * c.val) = 256 ^ (2 * c.val) := by
    rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]
    ring_nf
  show ((Value.Keccak.cellBytes a ++ Value.Keccak.cellBytes b).drop (2 * c.val)).take 20 = _
  rw [hN, show 16 + 16 = 2 * c.val + (20 + (12 - 2 * c.val)) by omega, ← leBytes_append,
    List.drop_left' (length_leBytes _ _), ← leBytes_append, List.take_left' (length_leBytes _ _)]
  simp only [windowNumR, show c.val ≠ 7 from hc, ite_false, h2, show (2 : ℕ) ^ 128 = 256 ^ 16 by norm_num]
  rw [← leBytes_mod, show (2 : ℕ) ^ 160 = 256 ^ 20 by norm_num]

/-- **A value's bytes** are its window's number's, three cells at `c = 7`. -/
theorem placedBytes_three (a b e : E) :
    placedBytes 7 [a, b, e] = leBytes (windowNumR 7 a b e) 20 := by
  have hN : Value.Keccak.cellBytes a ++ (Value.Keccak.cellBytes b ++ Value.Keccak.cellBytes e) =
      leBytes (cellNat a + 256 ^ 16 * (cellNat b + 256 ^ 16 * cellNat e)) (16 + (16 + 16)) := by
    rw [leBytes_add_mul _ _ _ _ (by have := cellNat_lt a; norm_num; omega),
      leBytes_add_mul _ _ _ _ (by have := cellNat_lt b; norm_num; omega),
      ← cellBytes_eq_leBytes, ← cellBytes_eq_leBytes, ← cellBytes_eq_leBytes]
  show ((Value.Keccak.cellBytes a ++ (Value.Keccak.cellBytes b ++ (Value.Keccak.cellBytes e ++ []))).drop
    (2 * (7 : Fin 8).val)).take 20 = _
  rw [List.append_nil, hN, show 2 * (7 : Fin 8).val = 14 from rfl,
    show 16 + (16 + 16) = 14 + (20 + 14) by omega, ← leBytes_append,
    List.drop_left' (length_leBytes _ _), ← leBytes_append, List.take_left' (length_leBytes _ _),
    ← leBytes_mod, show (256 : ℕ) ^ 20 = 2 ^ 160 by norm_num]
  have ha := cellNat_lt a
  have hb := cellNat_lt b
  have he := cellNat_lt e
  congr 1
  simp only [windowNumR, ite_true]
  generalize cellNat a = x at *
  generalize cellNat b = y at *
  generalize cellNat e = z at *
  norm_num at *
  omega

/-- **A value's bytes are its window's number's**, off the cells a placed write at byte `2c` writes
(`placedCells`), a longer run's other cells not read below `c = 7`. -/
theorem placedBytes_windowNum (c : Fin 8) (cs : List E) (hcs : cs.length = placedCells c) :
    placedBytes c cs = leBytes (windowNumR c.val (cs.getD 0 0) (cs.getD 1 0) (cs.getD 2 0)) 20 := by
  have hl : cs.length = (2 * c.val + 35) / 16 := hcs
  have hc8 := c.isLt
  by_cases hc : c.val = 7
  · have hc7 : c = 7 := Fin.ext hc
    subst hc7
    match cs, (by omega : cs.length = 3) with
    | [a, b, e], _ => exact placedBytes_three a b e
  · match cs, (by omega : cs.length = 2) with
    | [a, b], _ => exact placedBytes_two c hc a b

/-- **A value's bytes before `tl`**: the `20` bytes of its window's number, written out. -/
def valueOnto (c : ℕ) (a b e : E) (tl : List UInt8) : List UInt8 :=
  Ram.Decoder.digest20Onto (windowNumR c a b e) tl

theorem valueOnto_eq (c : Fin 8) (cs : List E) (hcs : cs.length = placedCells c) (tl : List UInt8) :
    valueOnto c.val (cs.getD 0 0) (cs.getD 1 0) (cs.getD 2 0) tl = placedBytes c cs ++ tl := by
  rw [valueOnto, Ram.Decoder.digest20Onto_eq, Ram.Decoder.bytesOnto_eq_leBytes, placedBytes_windowNum c cs hcs]

theorem valueOnto_zero (a b : E) (tl : List UInt8) : valueOnto 0 a b 0 tl = slotValue a b ++ tl := by
  have := valueOnto_eq 0 [a, b] (by simp [placedCells, placedCellsAt, keccakValueBytes]) tl
  simpa [B1.Sig.slotValue] using this

theorem length_valueOnto (c : ℕ) (a b e : E) (tl : List UInt8) :
    (valueOnto c a b e tl).length = 20 + tl.length := by
  rw [valueOnto, Ram.Decoder.digest20Onto_eq, Ram.Decoder.length_bytesOnto]

/-- The words of entries `j, j + 1, …` of a site, `n` of them, off the frame `fo`. -/
def siteWordsR (d : Dict) (L : MemoryImage κ) (fo : Option K) (a : Array ℕ) : ℕ → ℕ → List E
  | 0, _ => []
  | n + 1, j => fwR d L fo (siteAt a j) :: siteWordsR d L fo a n (j + 1)

theorem siteWordsR_eq (d : Dict) (L : MemoryImage κ) (fo : Option K) (a : Array ℕ) : ∀ n j,
    siteWordsR d L fo a n j = (List.range' j n).map fun j ↦ fwR d L fo (siteAt a j)
  | 0, _ => rfl
  | n + 1, j => by rw [siteWordsR, siteWordsR_eq d L fo a n (j + 1), List.range'_succ, List.map_cons]

@[simp] theorem length_siteWordsR (d : Dict) (L : MemoryImage κ) (fo : Option K) (a : Array ℕ) :
    ∀ n j, (siteWordsR d L fo a n j).length = n
  | 0, _ => rfl
  | n + 1, j => by rw [siteWordsR, List.length_cons, length_siteWordsR d L fo a n (j + 1)]

end

end LeanVM.Guest.DecodeR
