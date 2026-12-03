/-
  Rv64mcFaithful.ProofF.Keccak.Open.Common

  **What every part of `keccak::open` reads off its cuts**: the entry's `OpenPre` and its bounds (`Entry.pre`,
  `Entry.wlen`, `Entry.slots`, ...), `Loop`'s components and its independence of the registers it does not name
  (`Loop.congr`), and the word arithmetic the cursors use.

  ## Main results

  * `Entry.pre`, `Entry.x2`, `Entry.wlen`, `Entry.slots`, `Entry.count_le`, `Entry.depth`, `Entry.logSteps`
  * `Loop.congr`, `Loop.fr`, `Loop.al`, `Loop.hd`, `Loop.wat`, `Loop.masks`, `Loop.mid`
  * `EVecAtH.len_word`, `ofNat_add_ofNat`, `add_neg64`, `shl4_eq`, `sp_toNat`, `at_toNat`
-/

import Rv64mcFaithful.ProofF.Keccak.Open.Parts
import Rv64mcFaithful.ProofF.Heap.Step
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Keccak.Open

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending

variable {X : Ctx} {need : Nat} {ret : Word}

/-! ## The entry -/

theorem Entry.pre (hE : Entry X need ret) : OpenPre X.env X.t X.bs X.c X.bsc X.v X.live [] X.τ X.regs X.m :=
  hE.1.2.2.2.1.1

theorem Entry.x2 (hE : Entry X need ret) : X.regs .x2 = X.top := hE.1.1.2

theorem Entry.heap (hE : Entry X need ret) : HeapPre X.env.alloc X.live [] X.τ X.m := hE.1.2.2.2.1.2

theorem Entry.wlen (hE : Entry X need ret) : X.W.length = 1600 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := hE.pre
  exact h

theorem Entry.slots (hE : Entry X need ret) : 25 * (X.first + X.count) ≤ 2 ^ X.sb := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hE.pre
  exact h

theorem Entry.count_le (hE : Entry X need ret) : X.count ≤ 2 ^ tailOf X.c (X.regs .x12).toNat := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -, -⟩ := hE.pre
  exact h

theorem Entry.tail (hE : Entry X need ret) : tailOf X.c (X.regs .x12).toNat < 59 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -, -, -⟩ := hE.pre
  exact h

theorem Entry.depth (hE : Entry X need ret) : (X.regs .x13).toNat ≤ 24 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hE.pre
  exact h

theorem Entry.logSteps (hE : Entry X need ret) :
    4 ≤ (X.regs .x12).toNat ∧ (X.regs .x12).toNat - 4 ≤ X.c.point.length := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h1, h2, -⟩ := hE.pre
  exact ⟨h1, h2⟩

/-! ## The loops' facts -/

/-- **The loop's facts read only `sp` and the four class masks of the register file.** -/
theorem Loop.congr {slot : List E} {v' : E} {t' : Model.TState} {r r' : Reg → Word} {M : MachineState}
    (h : Loop X slot v' t' r M) (h2 : r' .x2 = r .x2) (h7 : r' .x7 = r .x7) (h23 : r' .x23 = r .x23)
    (h24 : r' .x24 = r .x24) (h25 : r' .x25 = r .x25) : Loop X slot v' t' r' M := by
  obtain ⟨hFr, hAl, hHd, hWA, hMk, hMid, hW⟩ := h
  refine ⟨?_, hAl, hHd, hWA, ?_, hMid, hW⟩
  · unfold Fr at hFr ⊢; rw [h2]; exact hFr
  · unfold Masks at hMk ⊢; rw [h7, h23, h24, h25]; exact hMk

section
variable {slot : List E} {v' : E} {t' : Model.TState} {r : Reg → Word} {M : MachineState}
theorem Loop.fr (h : Loop X slot v' t' r M) : Fr X r M := h.1
theorem Loop.al (h : Loop X slot v' t' r M) : Al X M := h.2.1
theorem Loop.hd (h : Loop X slot v' t' r M) : Hd X M := h.2.2.1
theorem Loop.wat (h : Loop X slot v' t' r M) : WAt X M := h.2.2.2.1
theorem Loop.masks (h : Loop X slot v' t' r M) : Masks X r M := h.2.2.2.2.1
theorem Loop.mid (h : Loop X slot v' t' r M) : ∃ bS bSeg bT, Mid X slot v' t' M bS bSeg bT := h.2.2.2.2.2.1
end

/-! ## Words -/

/-- A `Vec`'s length word. -/
theorem EVecAtH.len_word {M : MachineState} {a : Word} {xs : List (Word × Word)} {bs : List Hole}
    (h : EVecAtH M a xs bs) : M.getMem (a + 16#64) = BitVec.ofNat 64 xs.length := by
  obtain ⟨_, _, _, _, -, -, hl, -⟩ := h
  exact hl

theorem ofNat_add_ofNat (a b : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]

theorem ofNat_mul_ofNat (a b : Nat) : BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, Nat.mul_mod]

/-- Subtracting `64` as the code does, adding `2^64 - 64`. -/
theorem add_neg64 {a : Nat} (h : 64 ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a + 18446744073709551552#64 = BitVec.ofNat 64 (a - 64) := by
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, show (18446744073709551552#64 : Word).toNat = 18446744073709551552 from rfl,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, h64]
  rw [h64] at ha
  omega

/-- A length in bytes, `len << 4`. -/
theorem shl4_eq {a : Nat} (h : a < 2 ^ 59) : BitVec.ofNat 64 a <<< 4 = BitVec.ofNat 64 (16 * a) := by
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, h64]
  have h' : a < 576460752303423488 := by simpa using h
  omega

theorem sp_toNat (h : 0x770 ≤ X.top.toNat) : X.sp.toNat = X.top.toNat - 0x770 :=
  Rv64mc.ProofF.Heap.toNat_neg rfl h

theorem at_toNat {o : Nat} (h : 0x770 ≤ X.top.toNat) (ho : o < 0x770) :
    (X.at_ o).toNat = X.top.toNat - 0x770 + o := by
  have := X.top.isLt
  unfold Ctx.at_
  rw [BitVec.toNat_add, sp_toNat h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem fr_toNat {o : Nat} (h : 0x770 ≤ X.top.toNat) (ho : o < 0x770) :
    (X.sp + BitVec.ofNat 64 o).toNat = X.top.toNat - 0x770 + o := at_toNat h ho

/-- The frame's top: `sp + 0x770`. -/
theorem sp_add_frame : X.sp + 1904#64 = X.top := by
  rw [Ctx.sp, BitVec.add_assoc, show (0xfffffffffffff890#64 + 1904#64 : Word) = 0#64 from rfl, BitVec.add_zero]

theorem ne_toNat {a b : Word} (h : a.toNat ≠ b.toNat) : a ≠ b := fun e => h (by rw [e])

theorem fr_ne {a : Word} {o : Nat} (h : 0x770 ≤ X.top.toNat) (ho : o < 0x770)
    (ha : a.toNat < X.top.toNat - 0x770) : X.sp + BitVec.ofNat 64 o ≠ a :=
  ne_toNat (by rw [fr_toNat h ho]; omega)

theorem at_add (o k : Nat) : X.at_ o + BitVec.ofNat 64 k = X.at_ (o + k) := by
  unfold Ctx.at_; rw [BitVec.add_assoc, ofNat_add_ofNat]

/-- The frame's top room: `0x770 ≤ top`. -/
theorem top_ge {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Verifier.Keccak.Open.Link}
    {nS nE nC : Nat} (F : Fx env p i L nS nE nC X.top X.m) : 0x770 ≤ X.top.toNat := by
  have := F.roomD; omega

/-- A frame access's side goals: its window, its alignment, no code at a store. -/
macro "fr_side" htop:term:max hwin:term:max hcode:term:max : tactic => `(tactic| first
  | (rw [inWindow_iff, fr_toNat $htop (by norm_num)]; omega)
  | (rw [fr_toNat $htop (by norm_num)]; omega)
  | exact (WindowsH.after $hwin (by
        first | (simp only [MachineState.code_setMem]; exact $hcode) | exact $hcode)).noCodeAt
      (by rw [inWindow_iff, fr_toNat $htop (by norm_num)]; omega) (by decide))

end Rv64mc.ProofF.Keccak.Open
