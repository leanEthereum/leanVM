/-
  Rv64mcFaithful.ProofF.Layout.AddScaled.Defs

  **The cut predicates of `Form::add_scaled`** (`Rv64mc.GenF.Verifier.Layout.Form.AddScaled`, 325 instructions; a
  label `l` is the program counter `2 l`). The function's frame is `0xc0` bytes; its slots: `sp + 0` the weight's
  limbs XORed (`w0 ^ w1`, Karatsuba's middle factor), `sp + 8` the end of `other`'s terms, `sp + 0x10`, `sp + 0x18`
  the weight's limbs, `sp + 0x20` `self`, `sp + 0x28` the cloned monomial's pointer, `sp + 0x30` the next term of
  `other`, `sp + 0x38` `self`'s length at the head, `sp + 0x40` the allocation's result slot, `sp + 0x58` to
  `sp + 0xb8` the saved registers.

  The regions: the prologue (labels 0 to 32); the outer loop's head (81), one term of `other` per iteration; the
  binary search (81 to 153: `partitionPointRust`, the loop at 120 with the word comparison at 133, the last
  comparison at 87 with its word loop at 97); the equality test at 154 (lengths, then `memcmp`); the insert path
  (167 to 232, 298 to 307, 33 to 80: clone the monomial, the product by three `clmul`s, `grow_one` when full,
  `memmove` of the tail, the new term written, the length stored); the update path (233 to 296: the product added
  into the coefficient); the epilogue (308) and the allocation failure (323, `halt`).

  This module holds the facts every part shares and the word-level view of a `Vec<usize>` the comparisons read.

  ## Main definitions

  * `Fx`, `At`, `UsizesAt`, `KeepCmp`
-/

import Rv64mcFaithful.ProofF.Layout.AddScaled.Model
import Rv64mcFaithful.ProofF.Layout.Callees
import Rv64mc.GenF.Tmpl.Verifier.Layout.Form.AddScaled
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Layout.AddScaled

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.GenF.Verifier.Layout.Form.AddScaled (Link tmpl)

/-- **The facts every part shares**: the template at `i`, its link, the entry's stack top `top` aligned with room
for the frame, the windows at the entry. -/
structure Fx (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (top : Word) (m0 : MachineState) : Prop where
  hp : p[i]? = some (tmpl L)
  hL : L.WF p
  room : env.stackLimit.toNat + 0xc0 ≤ top.toNat
  al : top.toNat % 16 = 0
  win : WindowsH env top m0

/-- The state at label `pc / 2` of the function, with registers `r` and memory `M`. -/
abbrev At (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame)
    (pc : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, r, M⟩

/-- **The `usize`s `xs` at `pa`** in the heap's window, 8-aligned: what a comparison loop reads. -/
def UsizesAt (M : MachineState) (pa : Nat) (xs : List Nat) : Prop :=
  pa % 8 = 0 ∧ 0x10000000 ≤ pa ∧ pa + 8 * xs.length ≤ 0x78000000 ∧
    ∀ j (h : j < xs.length), xs[j] < 2 ^ 64 ∧ M.getMem (BitVec.ofNat 64 (pa + 8 * j)) = BitVec.ofNat 64 xs[j]

/-- **`self`'s monomials** from the terms' buffer at `ptr` (40-byte terms): each term's monomial length at `+16` and
its words at the pointer at `+8`, read where non-empty. -/
def MonosAt (M : MachineState) (ptr : Nat) (ms : List (List Nat)) : Prop :=
  ptr % 8 = 0 ∧ 0x10000000 ≤ ptr ∧ ptr + 40 * ms.length ≤ 0x78000000 ∧
    ∀ j (h : j < ms.length), M.getMem (BitVec.ofNat 64 (ptr + 40 * j + 16)) = BitVec.ofNat 64 ms[j].length ∧
      ∃ q, M.getMem (BitVec.ofNat 64 (ptr + 40 * j + 8)) = BitVec.ofNat 64 q ∧ (ms[j] = [] ∨ UsizesAt M q ms[j])

/-- **The registers the binary search keeps**: all but its scratch and its cursor (`x12` to `x17`, `x5` to `x7`,
`x19`). -/
def KeepS (r r' : Reg → Word) : Prop :=
  ∀ x : Reg, x ≠ .x5 → x ≠ .x6 → x ≠ .x7 → x ≠ .x12 → x ≠ .x13 → x ≠ .x14 → x ≠ .x15 → x ≠ .x16 → x ≠ .x17 →
    x ≠ .x19 → r' x = r x

theorem KeepS.trans {r r' r'' : Reg → Word} (h : KeepS r r') (h' : KeepS r' r'') : KeepS r r'' :=
  fun x a b c d e f g h1 h2 h3 => (h' x a b c d e f g h1 h2 h3).trans (h x a b c d e f g h1 h2 h3)

theorem sh53 {w : Word} (h : w.toNat < 2 ^ 40) : (w <<< 5 + w <<< 3).toNat = 40 * w.toNat := by
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  omega

/-- **The registers a comparison keeps**: all but its scratch (`x5`, `x6`, `x7`, `x15`, `x16`, `x17`) and the
index it leaves in `x19`. -/
def KeepCmp (r r' : Reg → Word) : Prop :=
  ∀ x : Reg, x ≠ .x5 → x ≠ .x6 → x ≠ .x7 → x ≠ .x15 → x ≠ .x16 → x ≠ .x17 → x ≠ .x19 → r' x = r x

theorem KeepCmp.refl (r : Reg → Word) : KeepCmp r r := fun _ _ _ _ _ _ _ _ => rfl

theorem KeepCmp.keepS {r r' : Reg → Word} (h : KeepCmp r r') : KeepS r r' :=
  fun x a b c _ _ _ e f g h1 => h x a b c e f g h1

theorem KeepCmp.trans {r r' r'' : Reg → Word} (h : KeepCmp r r') (h' : KeepCmp r' r'') : KeepCmp r r'' :=
  fun x a b c d e f g => (h' x a b c d e f g).trans (h x a b c d e f g)

/-- **A register write outside `KeepCmp`'s registers keeps it.** -/
theorem KeepCmp.upd {r r' : Reg → Word} (h : KeepCmp r r') {y : Reg} (v : Word)
    (hy : y = .x5 ∨ y = .x6 ∨ y = .x7 ∨ y = .x15 ∨ y = .x16 ∨ y = .x17 ∨ y = .x19) : KeepCmp r (updReg r' y v) := by
  intro x h5 h6 h7 h15 h16 h17 h19
  have hx : x ≠ y := by rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  simp only [updReg, hx, ↓reduceIte]
  exact h x h5 h6 h7 h15 h16 h17 h19

/-- `sltu` of two numbers below `2^64` is `0` exactly when the first is not below the second. -/
theorem ult_ofNat_eq_zero {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    BinOp.ult.eval (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = 0#64 ↔ ¬ x < y := by
  unfold BinOp.eval
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, decide_eq_true_eq]
  split <;> simp_all

/-- `sltu` of two numbers below `2^64`, as a value. -/
theorem ult_ofNat_eval {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    BinOp.ult.eval (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = if x < y then 1#64 else 0#64 := by
  unfold BinOp.eval
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, decide_eq_true_eq]
  split <;> rfl

/-- **The registers the last comparison keeps**: all but `x10` to `x16`. -/
def KeepL (r r' : Reg → Word) : Prop :=
  ∀ x : Reg, x ≠ .x10 → x ≠ .x11 → x ≠ .x12 → x ≠ .x13 → x ≠ .x14 → x ≠ .x15 → x ≠ .x16 → r' x = r x

theorem KeepL.trans {r r' r'' : Reg → Word} (h : KeepL r r') (h' : KeepL r' r'') : KeepL r r'' :=
  fun x a b c d e f g => (h' x a b c d e f g).trans (h x a b c d e f g)

theorem lt_ofNat {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    BitVec.ofNat 64 x < BitVec.ofNat 64 y ↔ x < y := by
  rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

theorem le_ofNat {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    BitVec.ofNat 64 x ≤ BitVec.ofNat 64 y ↔ x ≤ y := by
  rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

theorem ofNat_inj {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    BitVec.ofNat 64 x = BitVec.ofNat 64 y ↔ x = y := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
  · rintro rfl; rfl

end Rv64mc.ProofF.Layout.AddScaled
