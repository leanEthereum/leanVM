/-
  Rv64mc.Proof.Bytecode.BlocksReprT

  The blocks of a `Bytecode` (`Vec<Vec<(K, Vec<u16>)>>`), as `Bytecode::new` (215) builds them and `Bytecode::evaluate`
  (161) reads them: `BlocksT`, the `n` block headers (`24` bytes apart from `a`) each `MembersReprT.MembersVecT`. Its
  bridge to what `E::sum` over the blocks (`ESumBlocksT.BlocksW`, from index `0`) asks, `blocksW_of`, is stated with
  `BlocksW`'s body spelled out (this module predates `ESumBlocksT` on its branch), so that `BlocksW env m top a 0 n`
  follows from it by unfolding. It needs `NEXT` within the heap besides.

  ## Main definitions

  * `BlocksT`, `After`

  ## Main results

  * `BlocksT.keep`, `BlocksT.keep_after`, `MembersVecT.move`, `blocksW_of`
-/

import Rv64mc.Proof.Bytecode.MembersReprT
import Rv64mc.Proof.Runtime.ReserveT

namespace Rv64mc.Proof.Bytecode.BlocksReprT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT VecT)
open Rv64mc.Proof.Field.ESumBlockT (U16sW)
open Rv64mc.Proof.Bytecode.MembersReprT (ElemT MembersT MembersVecT)

variable {env : Env}

/-- **The `n` blocks from `a`**: `24`-byte `Vec` headers, each a `Vec<(K, Vec<u16>)>` (`MembersVecT`). -/
def BlocksT (env : Env) (m : MachineState) (a : Word) (n : Nat) : Prop :=
  ∀ j, j < n → MembersVecT env m (a + BitVec.ofNat 64 (24 * j))

/-- **The blocks kept** by a memory that keeps each block's header and elements, after `NEXT` grew. -/
theorem BlocksT.keep {m M : MachineState} {a : Word} {n : Nat} (h : BlocksT env m a n)
    (hk : ∀ j, j < n → Keeps m M (a + BitVec.ofNat 64 (24 * j)) 24 ∧
      Keeps m M (vecPtr m (a + BitVec.ofNat 64 (24 * j))) (32 * (vecLen m (a + BitVec.ofNat 64 (24 * j))).toNat))
    (hn : (env.next m).toNat ≤ (env.next M).toNat) :
    BlocksT env M a n := fun j hj => by
  have hb := h j hj
  refine hb.keep (hk j hj).1 (hk j hj).2 ?_ hn
  obtain ⟨-, ⟨-, -, hB, -⟩, hl⟩ := hb.1
  have hl' : (vecLen m (a + BitVec.ofNat 64 (24 * j))).toNat ≤
      (m.getMem (rvCapAt (a + BitVec.ofNat 64 (24 * j)))).toNat := by
    rw [show rvCapAt (a + BitVec.ofNat 64 (24 * j)) = a + BitVec.ofNat 64 (24 * j) from BitVec.add_zero _,
      ← Runtime.ReserveT.vecCap_eq]; exact hl
  change BufT env m _ (vecPtr m (a + BitVec.ofNat 64 (24 * j))) 32 at hB
  have := (vecPtr m (a + BitVec.ofNat 64 (24 * j))).isLt
  rcases Nat.eq_zero_or_pos (vecLen m (a + BitVec.ofNat 64 (24 * j))).toNat with h0 | h0
  · rw [h0]; omega
  · obtain ⟨-, hL, -⟩ := hB.resolve_left (by omega)
    unfold Env.Live at hL; omega

/-- Each of the `n` blocks' elements, unless it has none, after the `K` headers from `a`. -/
def After (m : MachineState) (a : Word) (n K : Nat) : Prop :=
  ∀ j, j < n → (vecCap m (a + BitVec.ofNat 64 (24 * j))).toNat = 0 ∨
    a.toNat + 24 * K ≤ (vecPtr m (a + BitVec.ofNat 64 (24 * j))).toNat

/-- **The blocks kept** by a memory that keeps their `n` headers and everything from the `K`-th header's end up to
    `NEXT`, where `After` puts their elements. -/
theorem BlocksT.keep_after {m X : MachineState} {a : Word} {n K : Nat} (h : BlocksT env m a n)
    (hf : After m a n K) (hnK : n ≤ K) (haK : a.toNat + 24 * K < 2 ^ 64)
    (hk : ∀ b : Word, (a.toNat ≤ b.toNat ∧ b.toNat < a.toNat + 24 * n) ∨
      (a.toNat + 24 * K ≤ b.toNat ∧ b.toNat < (env.next m).toNat) → X.getMem b = m.getMem b)
    (hn : (env.next m).toNat ≤ (env.next X).toNat) : BlocksT env X a n := by
  refine h.keep (fun j hj => ⟨fun b hb => hk b (.inl ?_), fun b hb => hk b (.inr ?_)⟩) hn
  · have e : (a + BitVec.ofNat 64 (24 * j)).toNat = a.toNat + 24 * j := toNat_add_ofNat (by omega)
    unfold InRange at hb; omega
  · obtain ⟨-, ⟨-, -, hB, -⟩, hl⟩ := (h j hj).1
    have ec : m.getMem (rvCapAt (a + BitVec.ofNat 64 (24 * j))) = vecCap m (a + BitVec.ofNat 64 (24 * j)) := by
      rw [Runtime.ReserveT.vecCap_eq]; exact congrArg m.getMem (BitVec.add_zero _)
    rw [ec] at hB
    change BufT env m _ (vecPtr m (a + BitVec.ofNat 64 (24 * j))) 32 at hB
    unfold InRange at hb
    rcases hf j hj with h0 | h0
    · omega
    · obtain ⟨-, hL, -⟩ := hB.resolve_left (by omega)
      unfold Env.Live at hL; omega

/-- **A block's header moved** from `s` to `d`: its three words copied, its elements kept, `NEXT` grown. -/
theorem MembersVecT.move {m X : MachineState} {s d : Word} (h : MembersVecT env m s) (hw : InWin env d 24)
    (hal : d.toNat % 8 = 0) (h0 : X.getMem d = m.getMem s) (h8 : X.getMem (d + 8#64) = m.getMem (s + 8#64))
    (h16 : X.getMem (d + 16#64) = m.getMem (s + 16#64))
    (hk : Keeps m X (vecPtr m s) (32 * (vecLen m s).toNat)) (hn : (env.next m).toNat ≤ (env.next X).toNat) :
    MembersVecT env X d := by
  obtain ⟨⟨-, ⟨-, -, hB, hC⟩, hl⟩, hm⟩ := h
  have ec : ∀ (M : MachineState) (a : Word), M.getMem (rvCapAt a) = M.getMem a :=
    fun M a => congrArg M.getMem (BitVec.add_zero _)
  have hc0 : X.getMem (rvCapAt d) = m.getMem (rvCapAt s) := by rw [ec, ec, h0]
  have hp0 : X.getMem (rvPtrAt d) = m.getMem (rvPtrAt s) := h8
  have hl0 : vecLen X d = vecLen m s := h16
  have hcap : vecCap X d = vecCap m s := by rw [Runtime.ReserveT.vecCap_eq, Runtime.ReserveT.vecCap_eq, h0]
  have hptr : vecPtr X d = vecPtr m s := h8
  have hq : (vecPtr m s).toNat + 32 * (vecLen m s).toNat < 2 ^ 64 := by
    have := (vecPtr m s).isLt
    have hl' : (vecLen m s).toNat ≤ (m.getMem (rvCapAt s)).toNat := by rw [ec, ← Runtime.ReserveT.vecCap_eq]; exact hl
    change BufT env m _ (vecPtr m s) 32 at hB
    rcases Nat.eq_zero_or_pos (vecLen m s).toNat with h0 | h0
    · rw [h0]; omega
    · obtain ⟨-, hL, -⟩ := hB.resolve_left (by omega)
      unfold Env.Live at hL; omega
  refine ⟨⟨hw, ⟨Runtime.MemsetT.InWin.sub hw (by omega) (by simp only [Layouts.RawVecInner.byteSize]; omega), hal,
    by rw [hc0, hp0]; exact hB.mono hn, by rw [hc0]; exact hC⟩, by rw [hl0, hcap]; exact hl⟩, ?_⟩
  rw [hptr, hl0]
  exact hm.keep hk hq hn

/-- **`ESumBlocksT.BlocksW`'s body from `BlocksT`**: each block's elements, unless none, in a window, 8-byte aligned
    and the caller's (allocated), each element's `u16`s `U16sW`. -/
theorem blocksW_of {m : MachineState} {top a : Word} {n : Nat} (h : BlocksT env m a n)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) :
    ∀ j, 0 ≤ j → j < n →
      ((m.getMem (a + BitVec.ofNat 64 (24 * j) + 16#64)).toNat = 0 ∨
        InWin env (m.getMem (a + BitVec.ofNat 64 (24 * j) + 8#64))
            (32 * (m.getMem (a + BitVec.ofNat 64 (24 * j) + 16#64)).toNat) ∧
          (m.getMem (a + BitVec.ofNat 64 (24 * j) + 8#64)).toNat % 8 = 0 ∧
          env.Owned m top (m.getMem (a + BitVec.ofNat 64 (24 * j) + 8#64))
            (32 * (m.getMem (a + BitVec.ofNat 64 (24 * j) + 16#64)).toNat)) ∧
        U16sW env m (m.getMem (a + BitVec.ofNat 64 (24 * j) + 8#64))
          (m.getMem (a + BitVec.ofNat 64 (24 * j) + 16#64)).toNat := by
  intro j _ hj
  obtain ⟨⟨-, ⟨-, -, hB, -⟩, hl⟩, hm⟩ := h j hj
  have ec : m.getMem (rvCapAt (a + BitVec.ofNat 64 (24 * j))) = m.getMem (a + BitVec.ofNat 64 (24 * j)) :=
    congrArg m.getMem (BitVec.add_zero _)
  have ec' : vecCap m (a + BitVec.ofNat 64 (24 * j)) = m.getMem (a + BitVec.ofNat 64 (24 * j)) :=
    Runtime.ReserveT.vecCap_eq m _
  change BufT env m _ (m.getMem (a + BitVec.ofNat 64 (24 * j) + 8#64)) 32 at hB
  change (m.getMem (a + BitVec.ofNat 64 (24 * j) + 16#64)).toNat ≤ _ at hl
  rw [ec] at hB
  rw [ec'] at hl
  change MembersT env m (m.getMem (a + BitVec.ofNat 64 (24 * j) + 8#64))
    (m.getMem (a + BitVec.ofNat 64 (24 * j) + 16#64)).toNat at hm
  refine ⟨?_, hm.u16sW hnx⟩
  rcases Nat.eq_zero_or_pos (m.getMem (a + BitVec.ofNat 64 (24 * j) + 16#64)).toNat with h0 | h0
  · exact .inl h0
  · obtain ⟨h1, h2, h3⟩ := hB.resolve_left (by omega)
    unfold Env.Live at h2
    exact .inr ⟨.inl ⟨h1, by omega⟩, h3, .inl (by omega), by omega⟩

end Rv64mc.Proof.Bytecode.BlocksReprT
