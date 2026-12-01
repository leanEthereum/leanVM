/-
  Rv64mc.Proof.Bytecode.BytecodeNewPosB

  What `Bytecode::new`'s proof with no abort keeps of its blocks' positions (`BPos`): for each of the blocks made so
  far, each element's positions none (count `0`, pointer at most `NEXT`) or in a buffer in `[lo, NEXT)` (`lo` the end
  of the blocks' headers, so after every header), every position below `bound`. A memory that keeps the headers and
  everything from the headers' end up to `NEXT` keeps it (`BPos.keep_after`, beside `BlocksReprT.BlocksT.keep_after`);
  one pass of the blocks loop adds the block `block_members` returned (`BPos.snoc`), from its `PostB`.

  ## Main definitions

  * `BPos`

  ## Main results

  * `BPos.keep_after`, `BPos.snoc`, `BPos.zero`
-/

import Rv64mc.Proof.Bytecode.BlockMembersPartsB
import Rv64mc.Proof.Bytecode.BlocksReprT

namespace Rv64mc.Proof.Bytecode.BytecodeNewB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (BufT VecT)
open Rv64mc.Proof.Bytecode.MembersReprT (ElemT MembersT MembersVecT)
open Rv64mc.Proof.Bytecode.BlocksReprT (BlocksT After)
open Rv64mc.Proof.Bytecode.BytecodeOkB (PositionsOk)
open Rv64mc.Proof.Bytecode.GroupByWordT (ne_of_toNat)

/-- Element `e`'s positions as `BPos` keeps them, the element at `q`: none (pointer at most `NEXT`), or a buffer in
    `[lo, NEXT)` holding positions below `bound`. -/
def EPos (env : Env) (lo bound : Nat) (M : MachineState) (q : Word) : Prop :=
  ((M.getMem (q + 24#64)).toNat = 0 ∧ (M.getMem (q + 16#64)).toNat ≤ (env.next M).toNat) ∨
    (lo ≤ (M.getMem (q + 16#64)).toNat ∧
      (M.getMem (q + 16#64)).toNat + 2 * (M.getMem (q + 24#64)).toNat ≤ (env.next M).toNat ∧
      ∀ t, t < (M.getMem (q + 24#64)).toNat →
        (M.getHalfword (M.getMem (q + 16#64) + BitVec.ofNat 64 (2 * t))).toNat < bound)

/-- **The `n` blocks' positions from `a`**: every element of every block `EPos`. -/
def BPos (env : Env) (lo bound : Nat) (M : MachineState) (a : Word) (n : Nat) : Prop :=
  ∀ j, j < n → ∀ e, e < (vecLen M (a + BitVec.ofNat 64 (24 * j))).toNat →
    EPos env lo bound M (vecPtr M (a + BitVec.ofNat 64 (24 * j)) + BitVec.ofNat 64 (32 * e))

theorem BPos.zero {env : Env} {lo bound : Nat} {M : MachineState} {a : Word} : BPos env lo bound M a 0 :=
  fun _ h => absurd h (Nat.not_lt_zero _)

/-- `EPos` kept by a memory keeping the element's two words and every doubleword from `lo` (aligned) to `NEXT`. -/
theorem EPos.keep {env : Env} {lo bound : Nat} {M X : MachineState} {q : Word} (h : EPos env lo bound M q)
    (hlo : lo % 8 = 0) (h16 : X.getMem (q + 16#64) = M.getMem (q + 16#64))
    (h24 : X.getMem (q + 24#64) = M.getMem (q + 24#64))
    (hk : ∀ b : Word, lo ≤ b.toNat → b.toNat < (env.next M).toNat → X.getMem b = M.getMem b)
    (hn : (env.next M).toNat ≤ (env.next X).toNat) : EPos env lo bound X q := by
  unfold EPos at h ⊢
  rw [h16, h24]
  rcases h with ⟨h0, h1⟩ | ⟨p1, p2, p3⟩
  · exact .inl ⟨h0, by omega⟩
  · refine .inr ⟨p1, by omega, fun t ht => ?_⟩
    have := (env.next M).isLt
    have et : (M.getMem (q + 16#64) + BitVec.ofNat 64 (2 * t)).toNat = (M.getMem (q + 16#64)).toNat + 2 * t :=
      toNat_add_ofNat (by omega)
    have hal := toNat_alignToDword (M.getMem (q + 16#64) + BitVec.ofNat 64 (2 * t))
    rw [et] at hal
    simp only [MachineState.getHalfword] at p3 ⊢
    rw [hk _ (by omega) (by omega)]
    exact p3 t ht

/-- **The blocks' positions kept** by a memory that keeps their `n` headers and everything from the `K`-th header's
    end up to `NEXT`. -/
theorem BPos.keep_after {env : Env} {bound : Nat} {m X : MachineState} {a : Word} {n K : Nat}
    (h : BPos env (a.toNat + 24 * K) bound m a n) (hb : BlocksT env m a n) (hf : After m a n K) (ha8 : a.toNat % 8 = 0)
    (hnK : n ≤ K) (haK : a.toNat + 24 * K < 2 ^ 64)
    (hk : ∀ b : Word, (a.toNat ≤ b.toNat ∧ b.toNat < a.toNat + 24 * n) ∨
      (a.toNat + 24 * K ≤ b.toNat ∧ b.toNat < (env.next m).toNat) → X.getMem b = m.getMem b)
    (hn : (env.next m).toNat ≤ (env.next X).toNat) : BPos env (a.toNat + 24 * K) bound X a n := by
  intro j hj e he
  have ea : (a + BitVec.ofNat 64 (24 * j)).toNat = a.toNat + 24 * j := toNat_add_ofNat (by omega)
  have e8 : (a + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 Layouts.Vec.ptr).toNat = a.toNat + 24 * j + 8 := by
    rw [toNat_add_ofNat (by simp only [Layouts.Vec.ptr]; omega), ea]
  have e16 : (a + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 Layouts.Vec.len).toNat = a.toNat + 24 * j + 16 := by
    rw [toNat_add_ofNat (by simp only [Layouts.Vec.len]; omega), ea]
  have hp : vecPtr X (a + BitVec.ofNat 64 (24 * j)) = vecPtr m (a + BitVec.ofNat 64 (24 * j)) :=
    hk _ (.inl (by rw [e8]; omega))
  have hl : vecLen X (a + BitVec.ofNat 64 (24 * j)) = vecLen m (a + BitVec.ofNat 64 (24 * j)) :=
    hk _ (.inl (by rw [e16]; omega))
  rw [hl] at he
  rw [hp]
  obtain ⟨-, ⟨-, -, hB, -⟩, hlc⟩ := (hb j hj).1
  have ec : m.getMem (rvCapAt (a + BitVec.ofNat 64 (24 * j))) = vecCap m (a + BitVec.ofNat 64 (24 * j)) := by
    rw [Runtime.ReserveT.vecCap_eq]; exact congrArg m.getMem (BitVec.add_zero _)
  rw [ec] at hB
  change BufT env m _ (vecPtr m (a + BitVec.ofNat 64 (24 * j))) 32 at hB
  have hc0 : (vecCap m (a + BitVec.ofNat 64 (24 * j))).toNat ≠ 0 := by omega
  obtain ⟨-, hL, -⟩ := hB.resolve_left hc0
  unfold Env.Live at hL
  have hA := (hf j hj).resolve_left hc0
  have eq : ∀ o, o < 32 → (vecPtr m (a + BitVec.ofNat 64 (24 * j)) + BitVec.ofNat 64 (32 * e) +
      BitVec.ofNat 64 o).toNat = (vecPtr m (a + BitVec.ofNat 64 (24 * j))).toNat + 32 * e + o := fun o ho => by
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  exact (h j hj e he).keep (by omega) (hk _ (.inr (by rw [eq 16 (by omega)]; omega)))
    (hk _ (.inr (by rw [eq 24 (by omega)]; omega))) (fun b h1 h2 => hk b (.inr ⟨h1, h2⟩)) hn

/-- **One block more**: the block `block_members` returned in `m1` at `s` (its positions below `N ≤ bound` and fresh
    since its call's `M`, `PostB`; its elements fresh since `M` unless it has none), its header's pointer and count
    copied to the `i`-th header `q` of `X`, which keeps everything from `lo` (at most `M`'s `NEXT`) up to `m1`'s. -/
theorem BPos.snoc {env : Env} {lo bound N : Nat} {M m1 X : MachineState} {a q s : Word} {i : Nat}
    (h : BPos env lo bound X a i) (hlo8 : lo % 8 = 0) (hq : q = a + BitVec.ofNat 64 (24 * i))
    (h8 : X.getMem (q + 8#64) = m1.getMem (s + 8#64)) (h16 : X.getMem (q + 16#64) = m1.getMem (s + 16#64))
    (hpos : PositionsOk m1 (vecPtr m1 s) (vecLen m1 s).toNat N) (hN : N ≤ bound)
    (hfr : BlockMembersB.PosFresh env M m1 (vecPtr m1 s) (vecLen m1 s).toNat)
    (hel : (vecLen m1 s).toNat = 0 ∨ ((env.next M).toNat ≤ (vecPtr m1 s).toNat ∧
      (vecPtr m1 s).toNat + 32 * (vecLen m1 s).toNat ≤ (env.next m1).toNat))
    (hlo : lo ≤ (env.next M).toNat)
    (hk : ∀ b : Word, lo ≤ b.toNat → b.toNat < (env.next m1).toNat → X.getMem b = m1.getMem b)
    (hn : env.next X = env.next m1) : BPos env lo bound X a (i + 1) := by
  intro j hj e he
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
  · exact h j hj e he
  rw [← hq] at he ⊢
  have hp : vecPtr X q = vecPtr m1 s := h8
  have hl : vecLen X q = vecLen m1 s := h16
  rw [hl] at he
  rw [hp]
  obtain ⟨h1, h2⟩ := hel.resolve_left (by omega)
  have := (env.next m1).isLt
  have eq : ∀ o, o < 32 → (vecPtr m1 s + BitVec.ofNat 64 (32 * e) + BitVec.ofNat 64 o).toNat =
      (vecPtr m1 s).toNat + 32 * e + o := fun o ho => by
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  have hE : EPos env lo bound m1 (vecPtr m1 s + BitVec.ofNat 64 (32 * e)) := by
    rcases hfr e he with ⟨c0, c1⟩ | ⟨f1, f2⟩
    · exact .inl ⟨c0, by omega⟩
    · exact .inr ⟨by omega, f2, fun t ht => Nat.lt_of_lt_of_le (hpos e he t ht) hN⟩
  exact hE.keep hlo8 (hk _ (by rw [eq 16 (by omega)]; omega) (by rw [eq 16 (by omega)]; omega))
    (hk _ (by rw [eq 24 (by omega)]; omega) (by rw [eq 24 (by omega)]; omega)) (fun b h1 h2 => hk b h1 h2)
    (by rw [hn])

end Rv64mc.Proof.Bytecode.BytecodeNewB
