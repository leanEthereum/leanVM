/-
  Rv64mcFaithful.ProofF.Keccak.LinearTranspose.Defs

  **The contract of `verifier::keccak::linear_transpose::<E>(w: &[E]) -> Vec<E>`** at the faithful image
  (`Rv64mc.GenF.Verifier.Keccak.LinearTransposeE`, 203 instructions, a frame of `30816` bytes), owned by track K
  (wave K1), over the heap framework (`CoreH/Contract.lean`).

  **Arguments.** The result's slot (`sret`) in `a0`: 8-aligned, its `24` bytes on the caller's stack
  (`Shared.VecSlotOk`). The slice `w` at `(a1, a2)` (`Callees.ESliceH`, track F's slice: the elements' limbs and,
  unless it is empty, the pointer 8-aligned and the bytes in a window and outside the callee's stack). The call
  consumes nothing (`own = []`).

  **Result, two-sided** (`WFcommon.md` 3): a return implies `Model.linearTransposeRust w = some v`, the slot then
  holding a `Vec<E>` of `v` (`EVecAtH`) whose buffer is one fresh block (`bufs`, not in the entry's live set), the
  live set on return `bufs ++ live`. **Exact stop** (`ContractXTH`): `a0 = 2` only without `Room` for the peak or
  where the Model fails (`w.len() != BITS`, `assert_eq!`). Peak and drift: `alignSize (16 * 1600)`, the result's
  buffer (`ltP`).

  **Tables.** The code reads `KECCAK_PI`, `KECCAK_RHO` and the multiplier of its division by `5` from the image's
  static data. That they hold the image's words is an environment fact (`LtData`), taken by the image theorem only.
  `DataWords` is track T's (`Hash/KeccakF/Defs.lean` on `formal/rv64mc-faithful-wt1`), restated verbatim here for
  reconciliation at the merge.

  ## Main definitions

  * `LtPre`, `LtPost`, `LtOut`, `ltP`, `LtFail`, `LinearTransposeC`, `DataWords`, `LtDataAt`, `LtData`
-/

import Rv64mc.CoreH.Contract
import Rv64mc.Model.KeccakGkr
import Rv64mc.GenF.Link.Verifier.Keccak
import Rv64mcFaithful.ProofF.Shared.Repr.Keccak
import Rv64mcFaithful.ProofF.Keccak.Data
import Rv64mcFaithful.ProofF.Keccak.Callees

namespace Rv64mc.ProofF.Keccak.LinearTranspose

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared (EVecAtH VecSlotOk)
open Rv64mc.ProofF.Keccak.Callees (ESliceH)

/-- **`linear_transpose`'s precondition** for the weights `ws`: it consumes nothing, `w`'s slice at `(a1, a2)`, the
slot at `a0`. -/
def LtPre (env : EnvH) (ws : List E) (_live own : List Hole) (_τ : Nat) (regs : Reg → Word) (m : MachineState) :
    Prop :=
  own = [] ∧ ESliceH env (regs .x2) (regs .x11) (regs .x12) ws m ∧ VecSlotOk regs

/-- **`linear_transpose`'s result, two-sided**: the Model has a value `v`, the slot holds a `Vec<E>` of `v` owning
`bs`, fresh, and the live set on return is `bs ++ live`. -/
def LtPost (ws : List E) (live _own : List Hole) (_τ : Nat) (regs : Reg → Word) (_m : MachineState)
    (_r' : Reg → Word) (m' : MachineState) (live' : List Hole) : Prop :=
  ∃ v bs, Model.linearTransposeRust ws = some v ∧ EVecAtH m' (regs .x10) (v.map Model.limbs) bs ∧
    live' = bs ++ live ∧ ∀ b ∈ bs, b ∉ live

/-- What it writes besides its stack, the allocator's static and the free heap: the slot. -/
def LtOut (regs : Reg → Word) (_m : MachineState) (a : Word) : Prop :=
  (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.Vec.byteSize

/-- **The peak and the drift**: the result's buffer, `1600` elements of `16` bytes, `alignSize`-charged. -/
def ltP : Nat := alignSize (GenF.Layouts.E.byteSize * 1600)

/-- **The Model's failure**: `w.len() != BITS`. -/
def LtFail (ws : List E) : Prop := Model.linearTransposeRust ws = none

/-- **The total contract of `linear_transpose::<E>`** with exact stops, for every slice `ws`. -/
def LinearTransposeC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ws : List E, ContractXTH env p i need (LtPre env ws) (LtPost ws) LtOut (fun _ _ => ltP) (fun _ _ => ltP)
    fun _ _ _ _ _ => LtFail ws

/-- The words `ws` from `a` in the static data: word `k` at `a + 8k` in `env.data` (track T's `DataWords`,
verbatim). -/
def DataWords (env : EnvH) (a : Word) (ws : List Word) : Prop :=
  ∀ k (h : k < ws.length), (a + BitVec.ofNat 64 (8 * k), ws[k]) ∈ env.data

namespace T
export _root_.Rv64mc.GenF.Verifier.Keccak.LinearTransposeE (link d_c200_f4afdee4_words d_c100_179d68cc_words
  d_c8_e5d50e4a_words)
end T

/-- **`linear_transpose`'s tables at a link `L`**: `KECCAK_PI`, `KECCAK_RHO` and the multiplier `0x3333333333333334` at
the addresses `L` gives them, with the image's words. -/
def LtDataAt (env : EnvH) (L : GenF.Verifier.Keccak.LinearTransposeE.Link) : Prop :=
  DataWords env L.d_c200_f4afdee4.addr T.d_c200_f4afdee4_words ∧
    DataWords env L.d_c100_179d68cc.addr T.d_c100_179d68cc_words ∧
    DataWords env L.d_c8_e5d50e4a.addr T.d_c8_e5d50e4a_words

/-- **`linear_transpose`'s tables in the image's static data**, at the image's link: `KECCAK_PI`, `KECCAK_RHO`, and
the divide-by-5 multiplier (`DivFiveData`, stated once for track K). An environment fact. -/
def LtData (env : EnvH) : Prop :=
  DataWords env T.link.d_c200_f4afdee4.addr T.d_c200_f4afdee4_words ∧
    DataWords env T.link.d_c100_179d68cc.addr T.d_c100_179d68cc_words ∧ DivFiveData env

/-- `LtData` is `LtDataAt` at the image's link. -/
theorem LtData.at {env : EnvH} (h : LtData env) : LtDataAt env T.link := by
  refine ⟨h.1, h.2.1, fun k hk => ?_⟩
  have hk0 : k = 0 := by simpa [T.d_c8_e5d50e4a_words] using hk
  subst hk0
  exact h.2.2

end Rv64mc.ProofF.Keccak.LinearTranspose
