/-
  Rv64mcFaithful.ProofF.Bus.BusLayout.Cuts

  **`bus_layout`'s cut predicates** (wave B2), one per program counter a part starts or stops at: the registers live
  there, the memory (`Mm`), the buffers' blocks and the words written so far. `n = k + nb` sizes, `k` the framework's.

  * `C37`, `C42`: before and after the framework's `memcpy` (labels 37, 42).
  * `C49 j`: the first loop's head (label 49), `j` blocks' `log_rows` copied after the framework's sizes in `S`.
  * `C55`: before `stack_offsets` (label 55), the `n` sizes in `S`.

  ## Main definitions

  * `SzAt`, `R42`, `C37`, `C42`, `C49`, `C55`
-/

import Rv64mcFaithful.ProofF.Bus.BusLayout.Basic

namespace Rv64mc.ProofF.Bus.BusLayout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bus.Pending Rv64mc.ProofF.Shared.Contracts
open LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.BusLayout (Link tmpl)

/-- **The callees' frame**: the stack below the saves and the callee's own. -/
theorem Fx.lim {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState} {live : List Hole} {τ : Nat}
    {fl : List Nat} {bl : List BusBlock} (F : Fx env p i L need Q ret top rest regs m live τ fl bl) :
    env.stackLimit.toNat + 128 ≤ top.toNat := by
  obtain ⟨nM, -, h⟩ := F.hM
  have := F.stk
  omega

/-- **The first `c` sizes at `S`**, a word each. -/
def SzAt (M : MachineState) (S : Word) (fl : List Nat) (bl : List BusBlock) (c : Nat) : Prop :=
  ∀ t (h : t < c) (h' : t < (sizes fl bl).length),
    M.getMem (S + BitVec.ofNat 64 (8 * t)) = BitVec.ofNat 64 (sizes fl bl)[t]

/-- **The registers at labels 37 and 42**: the sizes' buffer `S`, `k`, the slot, the framework's sizes, the blocks,
`nb`, `8 k`, `n`. -/
def R42 (top : Word) (regs : Reg → Word) (fl : List Nat) (bl : List BusBlock) (S : Word) (R : Reg → Word) : Prop :=
  R .x2 = top + 18446744073709551488#64 ∧ R .x8 = regs .x12 ∧ R .x9 = regs .x10 ∧ R .x18 = S ∧ R .x19 = regs .x11 ∧
    R .x20 = regs .x13 ∧ R .x21 = regs .x14 ∧ R .x22 = BitVec.ofNat 64 (8 * fl.length) ∧
    R .x23 = BitVec.ofNat 64 (fl.length + bl.length) ∧ R .x27 = regs .x27

/-- **Before the framework's `memcpy`** (label 37): `k > 0`; `S` owning `bS`. -/
def C37 (env : EnvH) (live : List Hole) (τ : Nat) (top ret : Word) (regs : Reg → Word) (m : MachineState)
    (fl : List Nat) (bl : List BusBlock) (S : Word) (bS : List Hole) (R : Reg → Word) (M : MachineState) : Prop :=
  R42 top regs fl bl S R ∧ 0 < fl.length ∧
  Mm env live (bS ++ live) (τ + allocP (8 * (fl.length + bl.length))) top ret regs m M ∧
  BlkOk env live S (8 * (fl.length + bl.length)) bS

/-- **After the framework's sizes** (label 42): `S` owning `bS`, the `k` framework sizes at `S`. -/
def C42 (env : EnvH) (live : List Hole) (τ : Nat) (top ret : Word) (regs : Reg → Word) (m : MachineState)
    (fl : List Nat) (bl : List BusBlock) (S : Word) (bS : List Hole) (R : Reg → Word) (M : MachineState) : Prop :=
  R42 top regs fl bl S R ∧ Mm env live (bS ++ live) (τ + allocP (8 * (fl.length + bl.length))) top ret regs m M ∧
  BlkOk env live S (8 * (fl.length + bl.length)) bS ∧ SzAt M S fl bl fl.length

/-- **The first loop's head** (label 49), `j < nb` blocks done: the registers; the sizes' buffer `S` owning `bS`, in
use; the framework's sizes and the first `j` blocks' `log_rows` at `S`. -/
def C49 (env : EnvH) (live : List Hole) (τ : Nat) (top ret : Word) (regs : Reg → Word) (m : MachineState)
    (fl : List Nat) (bl : List BusBlock) (S : Word) (bS : List Hole) (j : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  (R .x2 = top + 18446744073709551488#64 ∧ R .x8 = regs .x12 ∧ R .x9 = regs .x10 ∧ R .x18 = S ∧
    R .x22 = BitVec.ofNat 64 (8 * fl.length) ∧ R .x23 = BitVec.ofNat 64 (fl.length + bl.length) ∧
    R .x10 = S + BitVec.ofNat 64 (8 * (fl.length + j)) ∧
    R .x11 = S + BitVec.ofNat 64 (8 * (fl.length + bl.length)) ∧
    R .x20 = regs .x13 + BitVec.ofNat 64 (24 + 48 * j) ∧ R .x27 = regs .x27) ∧
  j < bl.length ∧ Mm env live (bS ++ live) (τ + allocP (8 * (fl.length + bl.length))) top ret regs m M ∧
  BlkOk env live S (8 * (fl.length + bl.length)) bS ∧ SzAt M S fl bl (fl.length + j)

/-- **Before `stack_offsets`** (label 55): the registers; `S` owning `bS`; the `n` sizes at `S`. -/
def C55 (env : EnvH) (live : List Hole) (τ : Nat) (top ret : Word) (regs : Reg → Word) (m : MachineState)
    (fl : List Nat) (bl : List BusBlock) (S : Word) (bS : List Hole) (R : Reg → Word) (M : MachineState) : Prop :=
  (R .x2 = top + 18446744073709551488#64 ∧ R .x8 = regs .x12 ∧ R .x9 = regs .x10 ∧ R .x18 = S ∧
    R .x19 = BitVec.ofNat 64 (fl.length + bl.length) ∧ R .x23 = BitVec.ofNat 64 (fl.length + bl.length) ∧
    R .x27 = regs .x27) ∧
  Mm env live (bS ++ live) (τ + allocP (8 * (fl.length + bl.length))) top ret regs m M ∧
  BlkOk env live S (8 * (fl.length + bl.length)) bS ∧ SzAt M S fl bl (fl.length + bl.length)

/-- **The placements**, the Model's before the split. -/
def pls (fl : List Nat) (bl : List BusBlock) : List Model.PlacementRust :=
  ((sizes fl bl).zip (Model.stackOffsetsRust (sizes fl bl)).1).map fun (v, i) => ⟨v, i⟩

/-- **The sizes are words.** -/
theorem sizes_lt {fl : List Nat} {bl : List BusBlock} (hfl : ∀ k (h : k < fl.length), fl[k] < 2 ^ 64)
    (hbl : ∀ k (h : k < bl.length), bl[k].logRows < 2 ^ 64) (t : Nat) (ht : t < (sizes fl bl).length) :
    (sizes fl bl)[t] < 2 ^ 64 := by
  rw [sizes_length] at ht
  rcases Nat.lt_or_ge t fl.length with h | h
  · rw [sizes_get_fl h]; exact hfl t h
  · have e := sizes_get_bl (fl := fl) (bl := bl) (t := t - fl.length) (by omega)
    simp only [Nat.add_sub_cancel' h] at e
    rw [e]; exact hbl _ _

/-- **A placement**: the size and the offset. -/
theorem pls_get {fl : List Nat} {bl : List BusBlock} {t : Nat} (h : t < (pls fl bl).length) :
    (pls fl bl)[t] = ⟨(sizes fl bl)[t]'(by simp [pls] at h; omega),
      (Model.stackOffsetsRust (sizes fl bl)).1[t]'(by simp [pls] at h; omega)⟩ := by
  simp [pls]

theorem pls_length (fl : List Nat) (bl : List BusBlock) : (pls fl bl).length = fl.length + bl.length := by
  simp [pls, Model.stackOffsetsRust_length, sizes_length]

/-- **The offsets at `O`**, a word each. -/
def OffAt (M : MachineState) (O : Word) (fl : List Nat) (bl : List BusBlock) : Prop :=
  ∀ u (h : u < (Model.stackOffsetsRust (sizes fl bl)).1.length),
    M.getMem (O + BitVec.ofNat 64 (8 * u)) = (Model.stackOffsetsRust (sizes fl bl)).1[u]

/-- **The first `c` placements at `P`**, 16 bytes each. -/
def PlAt (M : MachineState) (P : Word) (fl : List Nat) (bl : List BusBlock) (c : Nat) : Prop :=
  ∀ u (h : u < c) (h' : u < (pls fl bl).length), PlacementAtH M (P + BitVec.ofNat 64 (16 * u)) (pls fl bl)[u]

/-- **The tops after `S`, the offsets and `P`.** -/
abbrev τ3 (τ : Nat) (fl : List Nat) (bl : List BusBlock) : Nat :=
  τ + allocP (8 * (fl.length + bl.length)) + stackOffsetsP (fl.length + bl.length) +
    allocP (16 * (fl.length + bl.length))

/-- **After `stack_offsets`** (label 60): the registers; the result at the slot `sp` (the offsets' `Vec` header and
the depth), its buffer `O` of capacity `oc` owning `bO`; `S`; the sizes and the offsets. -/
def C60 (env : EnvH) (live : List Hole) (τ : Nat) (top ret : Word) (regs : Reg → Word) (m : MachineState)
    (fl : List Nat) (bl : List BusBlock) (S : Word) (bS : List Hole) (O : Word) (oc : Nat) (bO : List Hole)
    (R : Reg → Word) (M : MachineState) : Prop :=
  (R .x2 = top + 18446744073709551488#64 ∧ R .x8 = regs .x12 ∧ R .x9 = regs .x10 ∧ R .x18 = S ∧
    R .x19 = BitVec.ofNat 64 (fl.length + bl.length) ∧ R .x23 = BitVec.ofNat 64 (fl.length + bl.length) ∧
    R .x27 = regs .x27) ∧
  fl.length + bl.length ≤ oc ∧ oc < 2 ^ 64 ∧
  M.getMem (top + 18446744073709551488#64) = BitVec.ofNat 64 oc ∧
  M.getMem (top + 18446744073709551488#64 + 8#64) = O ∧
  M.getMem (top + 18446744073709551488#64 + 16#64) = BitVec.ofNat 64 (fl.length + bl.length) ∧
  M.getMem (top + 18446744073709551488#64 + 24#64) = BitVec.ofNat 64 (Model.stackOffsetsRust (sizes fl bl)).2 ∧
  Mm env live (bO ++ bS ++ live) (τ + allocP (8 * (fl.length + bl.length)) + stackOffsetsP (fl.length + bl.length))
    top ret regs m M ∧
  BlkOk env live S (8 * (fl.length + bl.length)) bS ∧ BlkOk env live O (8 * oc) bO ∧
  SzAt M S fl bl (fl.length + bl.length) ∧ OffAt M O fl bl

/-- **The second loop's head** (label 91), `t < n` placements written: the registers; `S`, the offsets' buffer `O`
of capacity `oc` and `P`, owning `bS`, `bO`, `bP`; the sizes, the offsets, the first `t` placements. -/
def C91 (env : EnvH) (live : List Hole) (τ : Nat) (top ret : Word) (regs : Reg → Word) (m : MachineState)
    (fl : List Nat) (bl : List BusBlock) (S : Word) (bS : List Hole) (O : Word) (oc : Nat) (bO : List Hole)
    (P : Word) (bP : List Hole) (t : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  (R .x2 = top + 18446744073709551488#64 ∧ R .x8 = regs .x12 ∧ R .x9 = regs .x10 ∧ R .x18 = S ∧
    R .x19 = BitVec.ofNat 64 (fl.length + bl.length) ∧ R .x20 = O ∧
    R .x22 = BitVec.ofNat 64 (Model.stackOffsetsRust (sizes fl bl)).2 ∧
    R .x23 = BitVec.ofNat 64 (fl.length + bl.length) ∧ R .x24 = P ∧ R .x25 = BitVec.ofNat 64 oc ∧
    R .x10 = P + BitVec.ofNat 64 (16 * t + 8) ∧ R .x11 = S + BitVec.ofNat 64 (8 * t) ∧
    R .x12 = O + BitVec.ofNat 64 (8 * t) ∧ R .x21 = P + BitVec.ofNat 64 (16 * (fl.length + bl.length) + 8) ∧
    R .x27 = regs .x27) ∧
  t < fl.length + bl.length ∧ fl.length + bl.length ≤ oc ∧ oc < 2 ^ 64 ∧
  Mm env live (bP ++ bO ++ bS ++ live) (τ3 τ fl bl) top ret regs m M ∧
  BlkOk env live S (8 * (fl.length + bl.length)) bS ∧ BlkOk env live O (8 * oc) bO ∧
  BlkOk env live P (16 * (fl.length + bl.length)) bP ∧
  SzAt M S fl bl (fl.length + bl.length) ∧ OffAt M O fl bl ∧ PlAt M P fl bl t

/-- **Before freeing the offsets** (label 100), `oc ≠ 0`: the registers, the buffers, the placements. -/
def C100 (env : EnvH) (live : List Hole) (τ : Nat) (top ret : Word) (regs : Reg → Word) (m : MachineState)
    (fl : List Nat) (bl : List BusBlock) (S : Word) (bS : List Hole) (O : Word) (oc : Nat) (bO : List Hole)
    (P : Word) (bP : List Hole) (R : Reg → Word) (M : MachineState) : Prop :=
  (R .x2 = top + 18446744073709551488#64 ∧ R .x8 = regs .x12 ∧ R .x9 = regs .x10 ∧ R .x18 = S ∧
    R .x19 = BitVec.ofNat 64 (fl.length + bl.length) ∧ R .x20 = O ∧
    R .x22 = BitVec.ofNat 64 (Model.stackOffsetsRust (sizes fl bl)).2 ∧
    R .x23 = BitVec.ofNat 64 (fl.length + bl.length) ∧ R .x24 = P ∧ R .x25 = BitVec.ofNat 64 oc ∧
    R .x27 = regs .x27) ∧
  oc ≠ 0 ∧ oc < 2 ^ 64 ∧
  Mm env live (bP ++ bO ++ bS ++ live) (τ3 τ fl bl) top ret regs m M ∧
  BlkOk env live S (8 * (fl.length + bl.length)) bS ∧ BlkOk env live O (8 * oc) bO ∧
  BlkOk env live P (16 * (fl.length + bl.length)) bP ∧ PlAt M P fl bl (fl.length + bl.length)

/-- **After the offsets** (label 111): the registers, `S` and `P`, the placements. -/
def C111 (env : EnvH) (live : List Hole) (τ : Nat) (top ret : Word) (regs : Reg → Word) (m : MachineState)
    (fl : List Nat) (bl : List BusBlock) (S : Word) (bS : List Hole) (P : Word) (bP : List Hole) (R : Reg → Word)
    (M : MachineState) : Prop :=
  (R .x2 = top + 18446744073709551488#64 ∧ R .x8 = regs .x12 ∧ R .x9 = regs .x10 ∧ R .x18 = S ∧
    R .x19 = BitVec.ofNat 64 (fl.length + bl.length) ∧
    R .x22 = BitVec.ofNat 64 (Model.stackOffsetsRust (sizes fl bl)).2 ∧
    R .x23 = BitVec.ofNat 64 (fl.length + bl.length) ∧ R .x24 = P ∧ R .x27 = regs .x27) ∧
  Mm env live (bP ++ bS ++ live) (τ3 τ fl bl) top ret regs m M ∧
  BlkOk env live S (8 * (fl.length + bl.length)) bS ∧ BlkOk env live P (16 * (fl.length + bl.length)) bP ∧
  PlAt M P fl bl (fl.length + bl.length)

/-- **A buffer kept word by word keeps its placements.** -/
theorem PlAt_keep {M M' : MachineState} {P : Word} {fl : List Nat} {bl : List BusBlock} {c n : Nat}
    (h : PlAt M P fl bl c) (hc : c ≤ n) (hP : P.toNat + 16 * n < 2 ^ 64)
    (hk : ∀ a : Word, P.toNat ≤ a.toNat → a.toNat < P.toNat + 16 * n → M'.getMem a = M.getMem a) :
    PlAt M' P fl bl c := fun u hu hu' => by
  have := h u hu hu'
  simp only [PlacementAtH, GenF.Layouts.Placement.variables, GenF.Layouts.Placement.index] at this ⊢
  have e : (P + BitVec.ofNat 64 (16 * u)).toNat = P.toNat + 16 * u := toNat_add_lt (by omega)
  refine ⟨this.1, ?_, ?_⟩
  · rw [hk _ (by rw [toNat_add_lt (by omega), e]; omega) (by rw [toNat_add_lt (by omega), e]; omega)]
    exact this.2.1
  · rw [hk _ (by rw [toNat_add_lt (by omega), e]; omega) (by rw [toNat_add_lt (by omega), e]; omega)]
    exact this.2.2

end Rv64mc.ProofF.Bus.BusLayout
