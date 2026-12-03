/-
  Rv64mcFaithful.ProofF.Whir.FoldRow.Defs

  What the parts of `fold_row`'s proof (`Rv64mc.GenF.Verifier.Whir.FoldRow`, 970 instructions,
  `campaign/faithful/maps/fold_row.md`) share. The frame's words from `sp` up are described as a list of slots
  stored over some memory (`wr`, `FrameAt`): the thirteen saves (`saves`), the words the prologue leaves (`base`:
  the header's address, `x`, the rounds' end, the buffer's pointer plus `8` and `16`, the masks of the inlined
  carry-less product), the round's cursor and the length at `sp + 0x30`, `sp + 0x38`, and in the inner loop the
  combiner's 24 mask planes (`affL`) and the loop's end at `sp + 0x40`. The row's values sit in the buffer at `P`
  (`BufE`), as `FoldRowW`'s `part` of the round's input after the pairs folded so far.

  ## Main definitions

  * `wr`, `FrameAt`, `saves`, `base`, `affL`, `Masks`, `BufE`, `BW`
  * `inL`, `InI`, `InX`: the inner loop's frame, head and exit; `outL`, `OutI`, `ExI`: the outer loop's, and the assert

  ## Main results

  * `wr_self`, `FrameAt.of`, `foldl_len_le`, `bufE_step`, `BufE.frame`
-/

import Rv64mcFaithful.ProofF.Whir.Contracts
import Rv64mcFaithful.ProofF.Heap.Step
import Rv64mcFaithful.ProofF.Shared.Lemmas.Exec
import Rv64mcFaithful.ProofF.Shared.Lemmas.FieldBlocks
import Rv64mc.Proof.Whir.FoldRowW.Model
import Rv64mc.GenF.Tmpl.Verifier.Whir.FoldRow
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Whir.FoldRow

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier

/-! ## The frame -/

/-- The memory `X` with the words `l` stored in order. -/
def wr (X : MachineState) : List (Word × Word) → MachineState
  | [] => X
  | (a, v) :: l => wr (X.setMem a v) l

/-- **A memory holding the words `l` reads as `l` stored over itself.** -/
theorem wr_self {M : MachineState} : ∀ {l : List (Word × Word)} {X : MachineState},
    (∀ a, M.getMem a = X.getMem a) → (∀ p ∈ l, M.getMem p.1 = p.2) → ∀ a, M.getMem a = (wr X l).getMem a
  | [], _, hX, _, a => hX a
  | (s, v) :: l, X, hX, hl, a => by
    refine wr_self (X := X.setMem s v) (fun b => ?_) (fun q hq => hl q (List.mem_cons_of_mem _ hq)) a
    by_cases h : b = s
    · subst h; rw [MachineState.getMem_setMem_eq]; exact hl _ List.mem_cons_self
    · rw [MachineState.getMem_setMem_ne h]; exact hX b

/-- **The frame's words from `sp = top - 0x200` up**: those of `l`, stored over some memory. -/
def FrameAt (M : MachineState) (top : Word) (l : List (Word × Word)) : Prop :=
  ∃ X : MachineState, ∀ a, top + 0xfffffffffffffe00#64 ≤ a → M.getMem a = (wr X l).getMem a

theorem FrameAt.of {M : MachineState} {top : Word} {l : List (Word × Word)} (h : ∀ p ∈ l, M.getMem p.1 = p.2) :
    FrameAt M top l :=
  ⟨M, fun a _ => wr_self (fun _ => rfl) h a⟩

/-- The thirteen registers the prologue saves, from `sp + 0x1f8` down. -/
def saves (top ret : Word) (regs : Reg → Word) : List (Word × Word) :=
  [(top + 0xfffffffffffffff8#64, ret),
    (top + 0xfffffffffffffff0#64, regs .x8),
    (top + 0xffffffffffffffe8#64, regs .x9),
    (top + 0xffffffffffffffe0#64, regs .x18),
    (top + 0xffffffffffffffd8#64, regs .x19),
    (top + 0xffffffffffffffd0#64, regs .x20),
    (top + 0xffffffffffffffc8#64, regs .x21),
    (top + 0xffffffffffffffc0#64, regs .x22),
    (top + 0xffffffffffffffb8#64, regs .x23),
    (top + 0xffffffffffffffb0#64, regs .x24),
    (top + 0xffffffffffffffa8#64, regs .x25),
    (top + 0xffffffffffffffa0#64, regs .x26),
    (top + 0xffffffffffffff98#64, regs .x27)]

/-- **The words the prologue leaves**: the header's address, `x`, the rounds' end, the buffer's pointer plus `8` and
`16`, and the masks of the inlined carry-less product. -/
def base (top rend P : Word) (regs : Reg → Word) : List (Word × Word) :=
  [(top + 0xfffffffffffffe08#64, regs .x10),
    (top + 0xfffffffffffffe20#64, regs .x11),
    (top + 0xfffffffffffffe28#64, rend),
    (top + 0xfffffffffffffe18#64, P + 8#64),
    (top + 0xfffffffffffffe10#64, P + 16#64),
    (top + 0xffffffffffffff08#64, 0x000000000000ff00#64),
    (top + 0xffffffffffffff50#64, 0x00000000ff000000#64),
    (top + 0xffffffffffffff80#64, 0x8888888888888888#64),
    (top + 0xffffffffffffff78#64, 0x4444444444444444#64),
    (top + 0xffffffffffffff70#64, 0x0f0f0f0f0f0f0f0f#64),
    (top + 0xffffffffffffff68#64, 0x3333333333333333#64),
    (top + 0xffffffffffffff60#64, 0x5555555555555555#64),
    (top + 0xffffffffffffff88#64, 0x2222222222222222#64),
    (top + 0xffffffffffffff58#64, 0x1111111111111111#64)]

/-- **The combiner's mask planes**: `a0`, its reversal, `a1`, its reversal, their sum and its reversal, each masked by
the four class masks, from `sp + 0x100` down. -/
def affL (top a0 a1 : Word) : List (Word × Word) :=
  [(top + 0xffffffffffffff00#64, a0 &&& 0x1111111111111111#64),
    (top + 0xfffffffffffffef8#64, a0 &&& 0x2222222222222222#64),
    (top + 0xfffffffffffffef0#64, a0 &&& 0x4444444444444444#64),
    (top + 0xfffffffffffffee8#64, a0 &&& 0x8888888888888888#64),
    (top + 0xfffffffffffffee0#64, a0.reverse &&& 0x1111111111111111#64),
    (top + 0xfffffffffffffed8#64, a0.reverse &&& 0x2222222222222222#64),
    (top + 0xfffffffffffffed0#64, a0.reverse &&& 0x4444444444444444#64),
    (top + 0xfffffffffffffec8#64, a0.reverse &&& 0x8888888888888888#64),
    (top + 0xfffffffffffffec0#64, a1 &&& 0x1111111111111111#64),
    (top + 0xfffffffffffffeb8#64, a1 &&& 0x2222222222222222#64),
    (top + 0xfffffffffffffeb0#64, a1 &&& 0x4444444444444444#64),
    (top + 0xfffffffffffffea8#64, a1 &&& 0x8888888888888888#64),
    (top + 0xfffffffffffffea0#64, a1.reverse &&& 0x1111111111111111#64),
    (top + 0xfffffffffffffe98#64, a1.reverse &&& 0x2222222222222222#64),
    (top + 0xfffffffffffffe90#64, a1.reverse &&& 0x4444444444444444#64),
    (top + 0xfffffffffffffe88#64, a1.reverse &&& 0x8888888888888888#64),
    (top + 0xfffffffffffffe80#64, (a0 ^^^ a1) &&& 0x1111111111111111#64),
    (top + 0xfffffffffffffe78#64, (a0 ^^^ a1) &&& 0x2222222222222222#64),
    (top + 0xfffffffffffffe70#64, (a0 ^^^ a1) &&& 0x4444444444444444#64),
    (top + 0xfffffffffffffe68#64, (a0 ^^^ a1) &&& 0x8888888888888888#64),
    (top + 0xfffffffffffffe60#64, (a0 ^^^ a1).reverse &&& 0x1111111111111111#64),
    (top + 0xfffffffffffffe58#64, (a0 ^^^ a1).reverse &&& 0x2222222222222222#64),
    (top + 0xfffffffffffffe50#64, (a0 ^^^ a1).reverse &&& 0x4444444444444444#64),
    (top + 0xfffffffffffffe48#64, (a0 ^^^ a1).reverse &&& 0x8888888888888888#64)]

/-- The masks the loops' heads hold in registers. -/
def Masks (R : Reg → Word) : Prop :=
  R .x18 = 0x1111111111111111#64 ∧ R .x23 = 0x2222222222222222#64 ∧ R .x25 = 0x4444444444444444#64 ∧
    R .x19 = 0x8888888888888888#64 ∧ R .x20 = 0x0f0f0f0f0f0f0f0f#64 ∧ R .x22 = 0x5555555555555555#64 ∧
    R .x26 = 0x3333333333333333#64

/-! ## The buffer -/

/-- **The buffer at `P` holding `xs`**, element `t` at `P + 16 t`. -/
def BufE (M : MachineState) (P : Word) (xs : List E) : Prop :=
  ∀ t (h : t < xs.length), EAtH M (P + BitVec.ofNat 64 (16 * t)) (Model.limbs xs[t])

/-- **What the function writes**: its frame below `top`, and the buffer's `n` elements at `P`. -/
def BW (env : EnvH) (top P : Word) (n : Nat) (a : Word) : Prop :=
  (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) ∨ (P.toNat ≤ a.toNat ∧ a.toNat < P.toNat + 16 * n)

/-- A round's values are at most its input's, so the values after any rounds at most the row's. -/
theorem foldl_len_le (x : K) : ∀ (l : List FoldRound) (vs : List E),
    (l.foldl (Model.foldRowRound x) vs).length ≤ vs.length
  | [], _ => le_rfl
  | r :: l, vs => by
    rw [List.foldl_cons]
    exact (foldl_len_le x l _).trans (by rw [Rv64mc.Proof.Whir.FoldRowW.round_length]; omega)

open Rv64mc.Proof.Whir.FoldRowW (part part_succ part_length) in
/-- **One pair folded in place**: element `j` of the buffer stored as `xs[2 j + 1] + aff * xs[2 j]`, from a memory
keeping the other elements. -/
theorem bufE_step {M M' : MachineState} {P : Word} {xs : List E} {aff : E} {j : Nat}
    (hB : BufE M P (part xs aff j)) (hj : 2 * j + 1 < xs.length)
    (hk : ∀ t, t < xs.length → t ≠ j → M'.getMem (P + BitVec.ofNat 64 (16 * t)) =
        M.getMem (P + BitVec.ofNat 64 (16 * t)) ∧
      M'.getMem (P + BitVec.ofNat 64 (16 * t) + 8#64) = M.getMem (P + BitVec.ofNat 64 (16 * t) + 8#64))
    (h0 : M'.getMem (P + BitVec.ofNat 64 (16 * j)) =
      (Model.eMul (Model.limbs aff) (Model.limbs ((part xs aff j).getD (2 * j) 0))).1 ^^^
        (Model.limbs ((part xs aff j).getD (2 * j + 1) 0)).1)
    (h1 : M'.getMem (P + BitVec.ofNat 64 (16 * j) + 8#64) =
      (Model.eMul (Model.limbs aff) (Model.limbs ((part xs aff j).getD (2 * j) 0))).2 ^^^
        (Model.limbs ((part xs aff j).getD (2 * j + 1) 0)).2) :
    BufE M' P (part xs aff (j + 1)) := by
  have hl : (part xs aff j).length = xs.length := part_length _ _ _
  intro t ht
  simp only [part_succ, Model.foldRowStep, List.length_set, hl] at ht ⊢
  simp only [EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1, BitVec.add_zero]
  by_cases htj : t = j
  · subst htj
    rw [List.getElem_set_self, add_comm, step_limbs]
    exact ⟨h0, h1⟩
  · rw [List.getElem_set_ne (Ne.symm htj)]
    obtain ⟨k0, k1⟩ := hk t ht htj
    obtain ⟨e0, e1⟩ := hB t (by omega)
    simp only [GenF.Layouts.E.c0, GenF.Layouts.E.c1, BitVec.add_zero] at e0 e1
    exact ⟨k0.trans e0, k1.trans e1⟩

/-! ## The inner loop's states -/

/-- **The inner loop's frame**: the saves, the prologue's words, the round's cursor `rc` and the half `h` at
`sp + 0x30`, `sp + 0x38`, the combiner's planes and the loop's end `P + 16 + 32 h` at `sp + 0x40`. -/
def inL (top ret rend P rc : Word) (regs : Reg → Word) (h : Nat) (a : Word × Word) : List (Word × Word) :=
  saves top ret regs ++ base top rend P regs ++
    [(top + 0xfffffffffffffe30#64, rc), (top + 0xfffffffffffffe38#64, BitVec.ofNat 64 h)] ++ affL top a.1 a.2 ++
    [(top + 0xfffffffffffffe40#64, P + BitVec.ofNat 64 (16 + 32 * h))]

open Rv64mc.Proof.Whir.FoldRowW (part) in
/-- **The inner loop's head** (label 282) at pair `j` of the round with input `xs` and combiner `aff`: the cursor
`P + 16 + 32 j` in `a1`, the destination `P + 8 + 16 j` in `a2`, the masks, the buffer holding the round's values
after `j` pairs, the frame, and everything written since the entry `m` in the frame or the buffer's first `n0`
elements. -/
def InI (env : EnvH) (top ret rend P rc : Word) (regs : Reg → Word) (m : MachineState) (n0 : Nat) (xs : List E)
    (aff : E) (j : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 0xfffffffffffffe00#64 ∧ R .x11 = P + BitVec.ofNat 64 (16 + 32 * j) ∧
    R .x12 = P + BitVec.ofNat 64 (8 + 16 * j) ∧ Masks R ∧ j < xs.length / 2 ∧ BufE M P (part xs aff j) ∧
    FrameAt M top (inL top ret rend P rc regs (xs.length / 2) (Model.limbs aff)) ∧ M.code = m.code ∧
    env.Static M ∧ FrameW (BW env top P n0) m M

open Rv64mc.Proof.Whir.FoldRowW (part) in
/-- **The inner loop's exit** (label 919): every pair folded. -/
def InX (env : EnvH) (top ret rend P rc : Word) (regs : Reg → Word) (m : MachineState) (n0 : Nat) (xs : List E)
    (aff : E) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 0xfffffffffffffe00#64 ∧ Masks R ∧ BufE M P (part xs aff (xs.length / 2)) ∧
    FrameAt M top (inL top ret rend P rc regs (xs.length / 2) (Model.limbs aff)) ∧ M.code = m.code ∧
    env.Static M ∧ FrameW (BW env top P n0) m M

/-! ## The outer loop's states -/

/-- **The outer loop's frame**: the saves, the prologue's words and the current length at `sp + 0x38`. -/
def outL (top ret rend P : Word) (regs : Reg → Word) (n : Nat) : List (Word × Word) :=
  saves top ret regs ++ base top rend P regs ++ [(top + 0xfffffffffffffe38#64, BitVec.ofNat 64 n)]

open Rv64mc.Proof.Whir.FoldRowW (cur) in
/-- **The outer loop's head** (label 72) at round `k`: the round's address in `a2`, the masks, the buffer holding
the values after `k` rounds, their number at `sp + 0x38`, and everything written since the entry `m` in the frame or
the buffer's first `n0` elements. -/
def OutI (env : EnvH) (top ret P : Word) (regs : Reg → Word) (m : MachineState) (n0 : Nat) (values : List E)
    (rs : List FoldRound) (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 0xfffffffffffffe00#64 ∧ R .x12 = regs .x12 + BitVec.ofNat 64 (32 * k) ∧ Masks R ∧ k < rs.length ∧
    BufE M P (cur values (BF64.ofBitVec (regs .x11)) rs k) ∧
    FrameAt M top (outL top ret (regs .x12 + BitVec.ofNat 64 (32 * rs.length)) P regs
      (cur values (BF64.ofBitVec (regs .x11)) rs k).length) ∧
    M.code = m.code ∧ env.Static M ∧ FrameW (BW env top P n0) m M

/-- **The assert** (label 922): the values after every round in the buffer, their number at `sp + 0x38`. -/
def ExI (env : EnvH) (top ret P : Word) (regs : Reg → Word) (m : MachineState) (n0 : Nat) (fin : List E)
    (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 0xfffffffffffffe00#64 ∧ BufE M P fin ∧
    FrameAt M top (saves top ret regs ++ [(top + 0xfffffffffffffe08#64, regs .x10),
      (top + 0xfffffffffffffe38#64, BitVec.ofNat 64 fin.length)]) ∧
    M.code = m.code ∧ env.Static M ∧ FrameW (BW env top P n0) m M

/-- **The buffer kept** by a memory in a frame missing its words. -/
theorem BufE.frame {M M' : MachineState} {P : Word} {xs : List E} {W : Word → Prop} (h : BufE M P xs)
    (hf : FrameW W M M')
    (hw : ∀ t, t < xs.length → ¬ W (P + BitVec.ofNat 64 (16 * t) + BitVec.ofNat 64 GenF.Layouts.E.c0) ∧
      ¬ W (P + BitVec.ofNat 64 (16 * t) + BitVec.ofNat 64 GenF.Layouts.E.c1)) :
    BufE M' P xs := fun t ht =>
  ⟨(hf _ (hw t ht).1).trans (h t ht).1, (hf _ (hw t ht).2).trans (h t ht).2⟩

end Rv64mc.ProofF.Whir.FoldRow
