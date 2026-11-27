/-
  Rv64mc.Proof.Bytecode.MembersReprT

  The representation of a block's groups, `Vec<(K, Vec<u16>)>`, for total proofs: what `group_by_word` (218) and
  `block_members` (217) return, `Bytecode::new` (215) stores per block, and `Bytecode::evaluate` (161) reads through
  `E::sum` (23) and its block value (24, `ESumBlockT`). In terms of `VecReprT`'s predicates: the outer vector is
  `VecT` of `32`-byte elements, and each element (the word at `+ 0`, then the positions' `Vec<u16>`: capacity at
  `+ 8`, pointer at `+ 16`, length at `+ 24`) has its positions' buffer `BufT` of `2`-byte elements, its length at
  most its capacity and its pointer even (`ElemT`). An empty `Vec<u16>` (capacity `0`, `Vec::new()`'s pointer `2`,
  the one `mem::take` leaves) satisfies `ElemT`, so `block_members` keeps it for an element taken twice.

  Nothing here says the inner buffers are apart from the outer one or from each other: a reader never needs it, and
  `group_by_word`, which stores into them, carries its own apartness. What `ElemT` reads is the element's three
  header words and `NEXT`, so `MembersT` is kept by a memory that keeps the elements' words (`MembersT.keep`); a
  caller keeps it across a callee whose frame keeps memory below `NEXT`.

  ## Main definitions

  * `ElemT`, `MembersT`, `MembersVecT`

  ## Main results

  * `ElemT.keep`, `ElemT.empty`, `ElemT.u16s`
  * `MembersT.keep`, `MembersT.snoc`, `MembersT.zero`, `MembersT.u16sW`: what `ESumBlockT.SumPreT` asks of the
    elements
  * `MembersVecT.keep`
-/

import Rv64mc.Proof.Field.ESumBlockT
import Rv64mc.Proof.Runtime.VecReprT

namespace Rv64mc.Proof.Bytecode.MembersReprT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT VecT)
open Rv64mc.Proof.Field.ESumBlockT (U16sW)

variable {env : Env}

/-- **A block's group at `e`**: its positions' `Vec<u16>` (capacity at `e + 8`, pointer at `e + 16`, length at
    `e + 24`) a buffer of `2`-byte elements (`BufT`) of fewer than `2 ^ 63` bytes, its length at most its capacity,
    its pointer even. -/
def ElemT (env : Env) (m : MachineState) (e : Word) : Prop :=
  BufT env m (m.getMem (e + 8#64)) (m.getMem (e + 16#64)) 2 ∧ (m.getMem (e + 8#64)).toNat * 2 < 2 ^ 63 ∧
    (m.getMem (e + 24#64)).toNat ≤ (m.getMem (e + 8#64)).toNat ∧ (m.getMem (e + 16#64)).toNat % 2 = 0

/-- **The `n` groups from `q`**, `32` bytes apart, each `ElemT`. -/
def MembersT (env : Env) (m : MachineState) (q : Word) (n : Nat) : Prop :=
  ∀ j, j < n → ElemT env m (q + BitVec.ofNat 64 (32 * j))

/-- **The `Vec<(K, Vec<u16>)>` at `a`**: `VecT` of `32`-byte elements, its elements `MembersT`. -/
def MembersVecT (env : Env) (m : MachineState) (a : Word) : Prop :=
  VecT env m a 32 ∧ MembersT env m (vecPtr m a) (vecLen m a).toNat

namespace ElemT

variable {m M : MachineState} {e : Word}

/-- A group whose three header words are kept, after `NEXT` grew. -/
theorem keep (h : ElemT env m e) (h8 : M.getMem (e + 8#64) = m.getMem (e + 8#64))
    (h16 : M.getMem (e + 16#64) = m.getMem (e + 16#64)) (h24 : M.getMem (e + 24#64) = m.getMem (e + 24#64))
    (hn : (env.next m).toNat ≤ (env.next M).toNat) : ElemT env M e := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨by rw [h8, h16]; exact h1.mono hn, by rw [h8]; exact h2, by rw [h8, h24]; exact h3, by rw [h16]; exact h4⟩

/-- An empty group: capacity `0`, an even pointer, length `0`. -/
theorem empty (h8 : m.getMem (e + 8#64) = 0#64) (h16 : (m.getMem (e + 16#64)).toNat % 2 = 0)
    (h24 : m.getMem (e + 24#64) = 0#64) : ElemT env m e := by
  refine ⟨by rw [h8]; exact .inl rfl, by rw [h8]; simp, by rw [h8, h24], h16⟩

/-- **A group's positions as `ESumBlockT` reads them**: the pointer even and, unless there are none, its `u16`s in a
    window. -/
theorem u16s (h : ElemT env m e) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) :
    (m.getMem (e + 16#64)).toNat % 2 = 0 ∧
      ((m.getMem (e + 24#64)).toNat = 0 ∨ InWin env (m.getMem (e + 16#64)) (2 * (m.getMem (e + 24#64)).toNat)) := by
  obtain ⟨h1, -, h3, h4⟩ := h
  refine ⟨h4, ?_⟩
  rcases h1 with h0 | ⟨hlo, hl, -⟩
  · exact .inl (by omega)
  · unfold Env.Live at hl
    exact .inr (.inl ⟨hlo, by omega⟩)

end ElemT

namespace MembersT

variable {m M : MachineState} {q : Word} {n : Nat}

/-- No groups. -/
theorem zero : MembersT env m q 0 := fun _ h => absurd h (Nat.not_lt_zero _)

/-- **The groups kept** by a memory that keeps their `32 n` bytes, after `NEXT` grew. -/
theorem keep (h : MembersT env m q n) (hk : Keeps m M q (32 * n)) (hq : q.toNat + 32 * n < 2 ^ 64)
    (hn : (env.next m).toNat ≤ (env.next M).toNat) : MembersT env M q n := fun j hj => by
  have e : (q + BitVec.ofNat 64 (32 * j)).toNat = q.toNat + 32 * j := toNat_add_ofNat (by omega)
  have ek : ∀ o : Nat, o < 32 → o % 8 = 0 →
      M.getMem (q + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 o) =
        m.getMem (q + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 o) := fun o ho _ => by
    have e' : (q + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 o).toNat = q.toNat + 32 * j + o := by
      rw [toNat_add_ofNat (by omega), e]
    exact hk _ ⟨by omega, by omega⟩
  exact (h j hj).keep (ek 8 (by omega) rfl) (ek 16 (by omega) rfl) (ek 24 (by omega) rfl) hn

/-- One more group, at `q + 32 n`. -/
theorem snoc (h : MembersT env m q n) (he : ElemT env m (q + BitVec.ofNat 64 (32 * n))) :
    MembersT env m q (n + 1) := fun j hj => by
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
  · exact h j hj
  · exact he

/-- **What `ESumBlockT.SumPreT` asks of a block's elements** (`U16sW`). -/
theorem u16sW (h : MembersT env m q n) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) : U16sW env m q n :=
  fun j hj => (h j hj).u16s hnx

end MembersT

/-- **The vector kept** by a memory that keeps its header's `24` bytes and its elements' words, after `NEXT` grew. -/
theorem MembersVecT.keep {m M : MachineState} {a : Word} (h : MembersVecT env m a) (hh : Keeps m M a 24)
    (hk : Keeps m M (vecPtr m a) (32 * (vecLen m a).toNat))
    (hq : (vecPtr m a).toNat + 32 * (vecLen m a).toNat < 2 ^ 64)
    (hn : (env.next m).toNat ≤ (env.next M).toNat) : MembersVecT env M a := by
  obtain ⟨⟨hw, ⟨hw16, ha8, hb, hc⟩, hl⟩, hm⟩ := h
  have a24 : a.toNat + 24 < 2 ^ 64 := hw.lt
  have e : ∀ o : Nat, o < 24 → o % 8 = 0 → M.getMem (a + BitVec.ofNat 64 o) = m.getMem (a + BitVec.ofNat 64 o) :=
    fun o ho _ => hh _ ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩
  have ec : vecCap M a = vecCap m a := e 0 (by omega) rfl
  have ep : vecPtr M a = vecPtr m a := e 8 (by omega) rfl
  have el : vecLen M a = vecLen m a := e 16 (by omega) rfl
  have ec' : M.getMem (rvCapAt a) = m.getMem (rvCapAt a) := ec
  have ep' : M.getMem (rvPtrAt a) = m.getMem (rvPtrAt a) := ep
  refine ⟨⟨hw, ⟨hw16, ha8, by rw [ec', ep']; exact hb.mono hn, by rw [ec']; exact hc⟩, by rw [el, ec]; exact hl⟩,
    ?_⟩
  rw [ep, el]
  exact hm.keep hk hq hn

end Rv64mc.Proof.Bytecode.MembersReprT
