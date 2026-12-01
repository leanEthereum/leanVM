/-
  Rv64mc.Proof.MainT.SPeKeep

  What a heap store keeps of `main`'s cuts: `Fr` (the frame, the reader, the bytecode, `Grow` from `M0`) and `PL`
  across a store above `M0`'s `NEXT` and below the current one, and a phase's header stores (`hdr3`), which add phase
  `k` to `Done` from `Ph`'s paths built (part `SPe`).

  ## Main results

  * `fr_heap_store`, `pl_heap_store`, `doneP_store_below`, `done_succ`
-/

import Rv64mc.Proof.MainT.S93Keep

namespace Rv64mc.Proof.MainT.KPe

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Proof.MainT
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Transcript.MerkleT (PathT PathsT)
open Rv64mc.Proof.WalkT (slots)

variable {env : Env}

/-- The frame words lie at or above the stack's limit, apart from a heap store below `NEXT`. -/
theorem stack_ne {M : MachineState} {a b : Word} (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (ha : a.toNat + 8 ≤ (env.next M).toNat) (hb : env.stackLimit.toNat ≤ b.toNat) (v : Word) :
    (M.setMem a v).getMem b = M.getMem b := by
  have := env.layout
  exact MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))

/-- **`Fr` across a heap store** above `M0`'s `NEXT` and below the current one. -/
theorem fr_heap_store {ret top : Word} {regs : Reg → Word} {m M0 M : MachineState} {R R' : Reg → Word} {a v : Word}
    (h : Fr env ret top regs m M0 R M) (hR : R' .x2 = sp top) (hlim : env.stackLimit.toNat + 416 ≤ top.toNat)
    (hm : (env.next m).toNat ≤ (env.next M0).toNat) (ha : (env.next M0).toNat ≤ a.toNat)
    (ha' : a.toNat + 8 ≤ (env.next M).toNat) :
    Fr env ret top regs m M0 R' (M.setMem a v) ∧ env.next (M.setMem a v) = env.next M := by
  obtain ⟨-, hM, hRB, hBc, hG, hk, h0⟩ := h
  have hlay := env.layout
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hM.1.2.1
  obtain ⟨hM', hn⟩ := hM.fresh slots (by omega) (by omega) ha'
  obtain ⟨r1, r2⟩ := K93.reader_at (by omega : 416 ≤ top.toNat)
  have e288 := K93.e288 (by omega : 416 ≤ top.toNat)
  refine ⟨⟨hR, hM', hRB.of_eq (stack_ne hnx ha' (by omega) v) (stack_ne hnx ha' (by omega) v),
    hBc, hG.setMem (by omega) (Tactic.ne_of_toNat (by omega)),
    fun b h1 h2 => (stack_ne hnx ha' (by omega) v).trans (hk b h1 h2), h0⟩, hn⟩

/-- **`PL` across a heap store** below `NEXT`. -/
theorem pl_heap_store {top : Word} {M0 M : MachineState} {a v : Word} (h : PL env top M0 M)
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (ha' : a.toNat + 8 ≤ (env.next M).toNat) (hn : env.next (M.setMem a v) = env.next M) :
    PL env top M0 (M.setMem a v) := by
  have e216 : (top + 18446744073709551216#64).toNat = top.toNat - 400 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e232 : (top + 18446744073709551232#64).toNat = top.toNat - 384 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e240 : (top + 18446744073709551240#64).toNat = top.toNat - 376 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e248 : (top + 18446744073709551248#64).toNat = top.toNat - 368 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  unfold PL
  rw [stack_ne hnx ha' (by omega), stack_ne hnx ha' (by omega), stack_ne hnx ha' (by omega),
    stack_ne hnx ha' (by omega)]
  exact ⟨h.1.grow (by rw [hn]), h.2.grow (by rw [hn])⟩

/-- **The paths built kept by a store** below them. -/
theorem doneP_store_below {M : MachineState} {Q b v : Word} {i : Nat} (h : DoneP env M Q i)
    (hQ : Q.toNat + 56 * i < 2 ^ 64) (hb : b.toNat + 8 ≤ Q.toNat) (hn : b ≠ env.nextAddr) :
    DoneP env (M.setMem b v) Q i := fun j hj => by
  obtain ⟨e1, e2⟩ := elem_at (s := 56) (j := j) (Nat.le_refl _) hQ hj
  exact pathT_store (h j hj) (by omega) (by omega) hn

/-- **Phase `k`'s header stored**: its capacity, `Q` and `n` at `A = P + 24 k`, after `Done` of the phases `< k`
    and the `n` paths at `Q` built, gives `Done` of the phases `< k + 1`. -/
theorem done_succ {M : MachineState} {P Q A c n : Word} {ph k : Nat} (hd : Done env M P ph k)
    (hdp : DoneP env M Q n.toNat) (hk : k < ph) (hP : P.toNat + 24 * ph ≤ (env.next M).toNat)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) (hA : A.toNat = P.toNat + 24 * k)
    (hQ : n.toNat = 0 ∨ (P.toNat + 24 * ph ≤ Q.toNat ∧ Q.toNat + 56 * n.toNat ≤ (env.next M).toNat ∧
      Q.toNat % 8 = 0 ∧ 0x10000000 ≤ Q.toNat)) :
    Done env (((M.setMem A c).setMem (A + 8#64) Q).setMem (A + 16#64) n) P ph (k + 1) := by
  have hlay := env.layout
  have hB := (env.next M).isLt
  have e8 : (A + 8#64).toNat = A.toNat + 8 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e16 : (A + 16#64).toNat = A.toNat + 16 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hna : ∀ x : Word, x.toNat + 8 ≤ (env.next M).toNat → x ≠ env.nextAddr := fun x hx =>
    Tactic.ne_of_toNat (by omega)
  have hnA : env.next (((M.setMem A c).setMem (A + 8#64) Q).setMem (A + 16#64) n) = env.next M := by
    rw [Tactic.next_setMem (hna _ (by omega)), Tactic.next_setMem (hna _ (by omega)),
      Tactic.next_setMem (hna _ (by omega))]
  intro j hj
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
  · have h1 := ((hd.store (b := A) (by omega) (by omega) (by omega) (by omega) (hna _ (by omega)) (v := c)).store
      (b := A + 8#64) (by omega) (by omega) (by omega) (by omega) (hna _ (by omega)) (v := Q)).store
      (b := A + 16#64) (by omega) (by omega) (by omega) (by omega) (hna _ (by omega)) (v := n)
    exact h1 j hj
  · have eA : P + BitVec.ofNat 64 (24 * j) = A := BitVec.eq_of_toNat_eq (by rw [hA, toNat_add_ofNat (by omega)])
    rw [eA]
    have r16 : (((M.setMem A c).setMem (A + 8#64) Q).setMem (A + 16#64) n).getMem (A + 16#64) = n :=
      MachineState.getMem_setMem_eq
    have r8 : (((M.setMem A c).setMem (A + 8#64) Q).setMem (A + 16#64) n).getMem (A + 8#64) = Q := by
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
    refine ⟨?_, ?_⟩
    · unfold PathsT
      rw [r16, r8]
      rcases hQ with h0 | ⟨hq1, hq2, hq3, hq4⟩
      · exact .inl h0
      · refine .inr ⟨hq3, by unfold Env.Live; rw [hnA]; exact hq2, .inl ⟨by omega, by omega⟩, fun j hj => ?_⟩
        have hb : ∀ x : Word, x.toNat + 8 ≤ Q.toNat → x ≠ env.nextAddr := fun x hx => hna x (by omega)
        exact doneP_store_below (b := A + 16#64) (doneP_store_below (b := A + 8#64)
          (doneP_store_below hdp (by omega) (by omega) (hb A (by omega)) (v := c)) (by omega) (by omega)
          (hb _ (by omega)) (v := Q)) (by omega) (by omega) (hb _ (by omega)) (v := n) j hj
    · rw [r16, r8]
      rcases hQ with h0 | ⟨hq1, -⟩
      · exact .inl h0
      · exact .inr hq1

end Rv64mc.Proof.MainT.KPe
