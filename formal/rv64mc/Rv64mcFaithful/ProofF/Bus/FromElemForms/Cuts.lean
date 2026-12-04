/-
  Rv64mcFaithful.ProofF.Bus.FromElemForms.Cuts

  **`from_elem::<Vec<Form>>`'s cut predicates** (wave B2), one per program counter a part starts or stops at: the
  registers live there, the frame's words read later, the memory (`Mm`), and the rows written so far. `n` rows of the
  element's `k` forms, the rows' buffer `B`, the clones' buffers `cs` (none for `k = 0`).

  * `C166`: `n = 0`, to the drop of the element (label 166).
  * `C67 r`: the outer loop's head (label 67), `r` rows cloned, `k ≠ 0`.
  * `C101 r t`: the inner loop's head (label 101), row `r`'s buffer `C` with its first `t` forms written.
  * `C57 r`: row `r`'s buffer filled (label 57).
  * `C242 j`: `k = 0`, the empty rows' loop (label 242), `j` rows written.
  * `C247`: the last row (label 247), every other row written.

  ## Main definitions

  * `Stk`, `StkK`, `C166`, `C67`, `C101`, `C57`, `C242`, `C247`

  ## Main results

  * `StkK.keep`
-/

import Rv64mcFaithful.ProofF.Bus.FromElemForms.Basic

namespace Rv64mc.ProofF.Bus.FromElemForms

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Protocol.Verifier

/-- **The frame's words written before the first allocation's result is read**: `a0`, the rows' buffer `B`, `a1`. -/
def Stk (top : Word) (regs : Reg → Word) (B : Word) (M : MachineState) : Prop :=
  M.getMem (top + 18446744073709551384#64) = regs .x10 ∧ M.getMem (top + 18446744073709551392#64) = B ∧
    M.getMem (top + 18446744073709551400#64) = regs .x11

/-- **The frame's words of the cloning loops**: `Stk`, then `k`, `n`, the element's buffer `p0`, `24 k` and the
buffer's end. -/
def StkK (top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (B : Word) (M : MachineState) : Prop :=
  Stk top regs B M ∧ M.getMem (top + 18446744073709551408#64) = BitVec.ofNat 64 k ∧
    M.getMem (top + 18446744073709551416#64) = regs .x12 ∧
    M.getMem (top + 18446744073709551424#64) = m.getMem (regs .x11 + 8#64) ∧
    M.getMem (top + 18446744073709551432#64) = BitVec.ofNat 64 (24 * k) ∧
    M.getMem (top + 18446744073709551456#64) = m.getMem (regs .x11 + 8#64) + BitVec.ofNat 64 (24 * k)

/-- **`StkK` is kept** where the frame's words below the saves are. -/
theorem StkK.keep {top : Word} {regs : Reg → Word} {m M M' : MachineState} {k : Nat} {B : Word}
    (h : StkK top regs m k B M)
    (hk : ∀ (c : Word) (j : Nat), c.toNat + j = 2 ^ 64 → 104 < j → j ≤ 240 → M'.getMem (top + c) = M.getMem (top + c)) :
    StkK top regs m k B M' :=
  ⟨⟨(hk _ 232 rfl (by omega) (by omega)).trans h.1.1, (hk _ 224 rfl (by omega) (by omega)).trans h.1.2.1,
    (hk _ 216 rfl (by omega) (by omega)).trans h.1.2.2⟩, (hk _ 208 rfl (by omega) (by omega)).trans h.2.1,
    (hk _ 200 rfl (by omega) (by omega)).trans h.2.2.1, (hk _ 192 rfl (by omega) (by omega)).trans h.2.2.2.1,
    (hk _ 184 rfl (by omega) (by omega)).trans h.2.2.2.2.1, (hk _ 160 rfl (by omega) (by omega)).trans h.2.2.2.2.2⟩

/-- **`n = 0`** (label 166): the saves, nothing else written; `a0` in `s9`, `a1` in `s10`. -/
def C166 (top ret : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) : Prop :=
  (R .x2 = top + 18446744073709551376#64 ∧ R .x25 = regs .x10 ∧ R .x26 = regs .x11) ∧ (regs .x12).toNat = 0 ∧
    M = mem0 m top ret regs

/-- **The outer loop's head** (label 67), `r` rows cloned, `r + 1 < n`, `k ≠ 0`: the clones' buffers `cs`. -/
def C67 (env : EnvH) (live : List Hole) (τ : Nat) (top ret : Word) (regs : Reg → Word) (m : MachineState) (k : Nat)
    (B : Word) (cs : List Nat) (r : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  (R .x2 = top + 18446744073709551376#64 ∧ R .x8 = BitVec.ofNat 64 k ∧ R .x13 = B + BitVec.ofNat 64 (24 * r) ∧
    R .x18 = BitVec.ofNat 64 (r + 1) ∧ R .x26 = 0xa0002008#64) ∧
  r + 1 < (regs .x12).toNat ∧ k ≠ 0 ∧ cs.length = r ∧ StkK top regs m k B M ∧
  Mm env live ((cs.map (cblk k)).reverse ++ ⟨B.toNat, alignSize (24 * (regs .x12).toNat)⟩ :: live)
    (τ + alignSize (24 * (regs .x12).toNat) + r * alignSize (24 * k)) top ret regs m M ∧
  RowsAt M B k cs r

/-- **The inner loop's head** (label 101): row `r`'s buffer `C`, its first `t < k` forms written. -/
def C101 (env : EnvH) (live : List Hole) (τ : Nat) (top ret : Word) (regs : Reg → Word) (m : MachineState) (k : Nat)
    (B : Word) (cs : List Nat) (r : Nat) (C t : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  (R .x2 = top + 18446744073709551376#64 ∧ R .x8 = BitVec.ofNat 64 (k - t) ∧ R .x13 = BitVec.ofNat 64 t ∧
    R .x25 = m.getMem (regs .x11 + 8#64) + BitVec.ofNat 64 (24 * t) ∧ R .x26 = 0xa0002008#64) ∧
  t < k ∧ r + 1 < (regs .x12).toNat ∧ cs.length = r ∧ StkK top regs m k B M ∧
  M.getMem (top + 18446744073709551440#64) = BitVec.ofNat 64 (r + 2) ∧
  M.getMem (top + 18446744073709551448#64) = B + BitVec.ofNat 64 (24 * r) ∧
  M.getMem (top + 18446744073709551464#64) = BitVec.ofNat 64 C ∧
  Mm env live (cblk k C :: (cs.map (cblk k)).reverse ++ ⟨B.toNat, alignSize (24 * (regs .x12).toNat)⟩ :: live)
    (τ + alignSize (24 * (regs .x12).toNat) + (r + 1) * alignSize (24 * k)) top ret regs m M ∧
  RowsAt M B k cs r ∧ ∀ u < t, FormEmpty M (BitVec.ofNat 64 C + BitVec.ofNat 64 (24 * u))

/-- **Row `r`'s buffer `C` filled** (label 57). -/
def C57 (env : EnvH) (live : List Hole) (τ : Nat) (top ret : Word) (regs : Reg → Word) (m : MachineState) (k : Nat)
    (B : Word) (cs : List Nat) (r : Nat) (C : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  (R .x2 = top + 18446744073709551376#64 ∧ R .x26 = 0xa0002008#64) ∧
  k ≠ 0 ∧ r + 1 < (regs .x12).toNat ∧ cs.length = r ∧ StkK top regs m k B M ∧
  M.getMem (top + 18446744073709551440#64) = BitVec.ofNat 64 (r + 2) ∧
  M.getMem (top + 18446744073709551448#64) = B + BitVec.ofNat 64 (24 * r) ∧
  M.getMem (top + 18446744073709551464#64) = BitVec.ofNat 64 C ∧
  Mm env live (cblk k C :: (cs.map (cblk k)).reverse ++ ⟨B.toNat, alignSize (24 * (regs .x12).toNat)⟩ :: live)
    (τ + alignSize (24 * (regs .x12).toNat) + (r + 1) * alignSize (24 * k)) top ret regs m M ∧
  RowsAt M B k cs r ∧ ∀ u < k, FormEmpty M (BitVec.ofNat 64 C + BitVec.ofNat 64 (24 * u))

/-- **The empty rows' loop** (label 242), `k = 0`, `j < n - 1` rows written. -/
def C242 (env : EnvH) (live : List Hole) (τ : Nat) (top ret : Word) (regs : Reg → Word) (m : MachineState)
    (B : Word) (j : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  (R .x2 = top + 18446744073709551376#64 ∧ R .x9 = regs .x12 ∧ R .x13 = B + BitVec.ofNat 64 (24 * j) ∧
    R .x10 = B + BitVec.ofNat 64 (24 * ((regs .x12).toNat - 1)) ∧ R .x11 = 8#64) ∧
  j + 1 < (regs .x12).toNat ∧ Stk top regs B M ∧
  Mm env live (⟨B.toNat, alignSize (24 * (regs .x12).toNat)⟩ :: live) (τ + alignSize (24 * (regs .x12).toNat)) top
    ret regs m M ∧
  RowsAt M B 0 [] j

/-- **The last row** (label 247): every other row written, the clones' buffers `cs` (`n - 1` of them, none for
`k = 0`). -/
def C247 (env : EnvH) (live : List Hole) (τ : Nat) (top ret : Word) (regs : Reg → Word) (m : MachineState) (k : Nat)
    (B : Word) (cs : List Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  (R .x2 = top + 18446744073709551376#64 ∧ R .x9 = regs .x12 ∧
    R .x13 = B + BitVec.ofNat 64 (24 * ((regs .x12).toNat - 1))) ∧
  (regs .x12).toNat ≠ 0 ∧ (if k = 0 then cs = [] else cs.length = (regs .x12).toNat - 1) ∧ Stk top regs B M ∧
  Mm env live ((rowsB k cs).reverse ++ ⟨B.toNat, alignSize (24 * (regs .x12).toNat)⟩ :: live)
    (τ + fromElemFormsP (regs .x12).toNat k) top ret regs m M ∧
  RowsAt M B k cs ((regs .x12).toNat - 1)

end Rv64mc.ProofF.Bus.FromElemForms
