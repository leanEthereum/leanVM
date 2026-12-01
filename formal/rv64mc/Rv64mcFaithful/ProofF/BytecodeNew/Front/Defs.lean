/-
  Rv64mcFaithful.ProofF.BytecodeNew.Front.Defs

  What package P-A of `Bytecode::new`'s machine proof (the front and the whole function: the prologue, the
  validation, `Err`, the IV, the outer vector and loop, `blocks.push`, `Ok`, the epilogue; `scratchpad/runP1/C-map.md`
  regions R0 to R7, R17 to R20) needs besides the interface `Cut.lean`.

  **The validation's state** (`VI`): `Cut.VInv` (the registers and slots of the loop at label 87) with the instruction
  still to check (`j < n`: the code exits from the back edge, not from the head), the frame since the prologue
  (`VFrame`), the words at `base` in the prologue's memory outside the stack (`WordsIn`) and the length's bound.
  A word is read through the frame (`vload`).

  ## Main definitions

  * `WordsIn`, `VI`

  ## Main results

  * `vload`, `slot_lt`, `toNat_off`
-/

import Rv64mcFaithful.ProofF.BytecodeNew.Cut
import Rv64mcFaithful.ProofF.Heap.Step
import Rv64mcFaithful.ProofF.Alloc.DeallocateDefs
import Rv64mc.TacticH.SymTH
import Rv64mc.GenF.Tmpl.Verifier.Bytecode.Bytecode.New
import Rv64mc.Proof.Bytecode.IsValidEncoding

namespace Rv64mc.ProofF.BytecodeNew.Front

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.BytecodeNew
open Rv64mc.Model

/-- **The words** `ws` at `base` in `M`: 8-aligned, each in a window, outside the stack below `sp + 0x130` (the
function's entry stack pointer). -/
structure WordsIn (env : EnvH) (sp : Word) (M : MachineState) (base : Word) (ws : List Word) : Prop where
  al : base.toNat % 8 = 0
  fit : base.toNat + 8 * ws.length + 8 < 2 ^ 64
  win : ∀ k < ws.length, inWindow (base + BitVec.ofNat 64 (8 * k)) 8 = true
  val : ∀ k (hk : k < ws.length), M.getMem (base + BitVec.ofNat 64 (8 * k)) = ws[k]
  prot : ∀ a : Word, base.toNat ≤ a.toNat → a.toNat < base.toNat + 8 * ws.length →
    ¬ (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < sp.toNat + 0x130)

/-- The validation loop's registers at its head (label 87) after `j` of the `n` instructions (map C1;
`max len (2 n) = len` on a length of `16 n`). -/
def VRegs (sp res base : Word) (len n j : Nat) (R : Reg → Word) : Prop :=
  let o := fun k => BitVec.ofNat 64 k
  R .x2 = sp ∧ R .x10 = res ∧ R .x11 = base ∧
    R .x30 = o (8 * j) ∧ R .x14 = o (7 * n + j) ∧ R .x28 = o (8 * n + j) ∧ R .x15 = o (9 * n + j) ∧
    R .x31 = o (10 * n + j) ∧ R .x8 = o (11 * n + j) ∧ R .x17 = o (12 * n + j) ∧ R .x5 = o (13 * n + j) ∧
    R .x6 = o (14 * n + j) ∧ R .x7 = o (15 * n + j) ∧ R .x18 = o (len - n - j) ∧
    R .x19 = o (len - 2 * n - j) ∧ R .x20 = o (len - 3 * n - j) ∧
    R .x21 = base + o (8 * n) ∧ R .x22 = base + o (16 * n) ∧ R .x23 = base + o (24 * n) ∧
    R .x13 = base + o (96 * n) ∧ R .x16 = base + o (104 * n) ∧ R .x1 = base + o (112 * n) ∧
    R .x9 = o (8 * len) ∧ R .x29 = o (8 * n) ∧ R .x26 = 0x10016#64 ∧ R .x12 = o len

/-- The validation's frame slots (stored by labels 49 to 86). -/
def VSlots (sp base : Word) (len n : Nat) (M : MachineState) : Prop :=
  let o := fun k => BitVec.ofNat 64 k
  M.getMem (sp + 0x58#64) = base + o (56 * n) ∧ M.getMem (sp + 0x50#64) = base + o (64 * n) ∧
    M.getMem (sp + 0x40#64) = base + o (72 * n) ∧ M.getMem (sp + 0x38#64) = base + o (80 * n) ∧
    M.getMem (sp + 0x30#64) = base + o (88 * n) ∧ M.getMem (sp + 0x48#64) = base + o (120 * n) ∧
    M.getMem (sp + 0x28#64) = o len ∧ M.getMem (sp + 0x20#64) = o len ∧
    M.getMem (sp + 0x18#64) = o len

/-- **The validation loop's head** (label 87) with instruction `j < n` to check (the code exits from the back edge,
not from the head): `Cut.VInv`'s registers and slots, the instructions before `j` valid, the frame since the
prologue's memory `M0`, the words in `M0`, the length's shape and bounds, the windows. -/
def VI (env : EnvH) (sp res base : Word) (ws : List Word) (n : Nat) (M0 : MachineState) (j : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  ws.length = 16 * n ∧ j < n ∧ VRegs sp res base ws.length n j R ∧ VSlots sp base ws.length n M ∧
    (∀ pc < j, instructionOkRust ws n pc = true) ∧ VFrame env sp M0 M ∧ WordsIn env sp M0 base ws ∧
    ws.length < 17179869200 ∧ sp.toNat + 0x130 ≤ 0xc0000000 ∧ sp.toNat % 16 = 0 ∧ n.isPowerOfTwo ∧
    WindowsH env sp M0 ∧ env.stackLimit.toNat ≤ sp.toNat

/-- A word's address as a number. -/
theorem toNat_off {base : Word} {c : Nat} (h : base.toNat + c < 2 ^ 64) :
    (base + BitVec.ofNat 64 c).toNat = base.toNat + c := toNat_add_ofNat h

/-- **A word read through the validation's frame.** -/
theorem vload {env : EnvH} {sp base : Word} {ws : List Word} {M0 M : MachineState} (hV : VFrame env sp M0 M)
    (hW : WordsIn env sp M0 base ws) (k : Nat) (hk : k < ws.length) {a : Word}
    (ha : a.toNat = base.toNat + 8 * k) : M.getMem a = ws[k] := by
  have hfit := hW.fit
  have e : a = base + BitVec.ofNat 64 (8 * k) := BitVec.eq_of_toNat_eq (by rw [ha, toNat_off (by omega)])
  rw [hV.1 a fun ⟨h1, h2⟩ => hW.prot a (by omega) (by omega) ⟨h1, by omega⟩, e]
  exact hW.val k hk

/-- Slot `s` of instruction `j` is inside the words. -/
theorem slot_lt {n j s : Nat} (hj : j < n) (hs : s < 16) : s * n + j < 16 * n := by
  have := Nat.mul_le_mul_right n (show s + 1 ≤ 16 by omega); rw [Nat.succ_mul] at this; omega

end Rv64mc.ProofF.BytecodeNew.Front
