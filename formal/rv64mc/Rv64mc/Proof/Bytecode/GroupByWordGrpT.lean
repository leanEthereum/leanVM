/-
  Rv64mc.Proof.Bytecode.GroupByWordGrpT

  How `group_by_word`'s grouping loop keeps its groups (`GroupByWordPartsT.Grp`) from one memory to the next: when
  every group's three header words are kept (`grp_keep`), when one group's words change to another group's that is
  still `ElemT` and `InnerT` (`grp_set`), when a group is pushed with room (`grp_push`), and when the groups' buffer
  is moved by `grow_one`, whose copied bytes carry every group's words (`grp_grown`).

  ## Main definitions

  * `ElemEq`

  ## Main results

  * `elemT_move`, `grp_keep`, `grp_set`, `grp_push`, `grp_grown`
-/

import Rv64mc.Proof.Bytecode.GroupByWordPartsT
import Rv64mc.Proof.Transcript.Bytes

namespace Rv64mc.Proof.Bytecode.GroupByWordT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (BufT)
open Rv64mc.Proof.Bytecode.MembersReprT (ElemT MembersT)

variable {env : Env}

/-- The group at `e` has the same three header words in `X` as in `M`. -/
def ElemEq (M X : MachineState) (e : Word) : Prop :=
  X.getMem (e + 8#64) = M.getMem (e + 8#64) ∧ X.getMem (e + 16#64) = M.getMem (e + 16#64) ∧
    X.getMem (e + 24#64) = M.getMem (e + 24#64)

theorem innerT_keep {m M X : MachineState} {B C e : Word} (h : InnerT env m M B C e) (he : ElemEq M X e)
    (hn : (env.next M).toNat ≤ (env.next X).toNat) : InnerT env m X B C e := by
  unfold InnerT at h ⊢
  rw [he.1, he.2.1]
  rcases h with h | ⟨h1, h2, h3⟩
  · exact .inl h
  · exact .inr ⟨h1, by omega, h3⟩

/-- A group moved from `e` to `e'`, its three header words copied, after `NEXT` grew. -/
theorem elemT_move {M X : MachineState} {e e' : Word} (h : ElemT env M e)
    (h8 : X.getMem (e' + 8#64) = M.getMem (e + 8#64)) (h16 : X.getMem (e' + 16#64) = M.getMem (e + 16#64))
    (h24 : X.getMem (e' + 24#64) = M.getMem (e + 24#64)) (hn : (env.next M).toNat ≤ (env.next X).toNat) :
    ElemT env X e' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨by rw [h8, h16]; exact h1.mono hn, by rw [h8]; exact h2, by rw [h8, h24]; exact h3, by rw [h16]; exact h4⟩

theorem elemT_keep {M X : MachineState} {e : Word} (h : ElemT env M e) (he : ElemEq M X e)
    (hn : (env.next M).toNat ≤ (env.next X).toNat) : ElemT env X e :=
  h.keep he.1 he.2.1 he.2.2 hn

/-- **The groups kept, but one**: the groups other than `jx` keep their words, and group `jx`, if there is one, is
    still `ElemT` and `InnerT` in `X`; `NEXT` does not go down. -/
theorem grp_set {m M X : MachineState} {B C n : Word} {jx : Nat} (h : Grp env m M B C n)
    (hagree : ∀ j, j < n.toNat → j ≠ jx → ElemEq M X (B + BitVec.ofNat 64 (32 * j)))
    (hel : jx < n.toNat → ElemT env X (B + BitVec.ofNat 64 (32 * jx)))
    (hin : jx < n.toNat → InnerT env m X B C (B + BitVec.ofNat 64 (32 * jx)))
    (hn : (env.next M).toNat ≤ (env.next X).toNat) : Grp env m X B C n := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, h2, h3.mono hn, ?_, fun j hj => ?_, fun j hj => ?_⟩
  · rcases h4 with h | ⟨f1, f2⟩
    · exact .inl h
    · exact .inr ⟨f1, by omega⟩
  · by_cases hjx : j = jx
    · subst hjx; exact hel hj
    · exact elemT_keep (h5 j hj) (hagree j hj hjx) hn
  · by_cases hjx : j = jx
    · subst hjx; exact hin hj
    · exact innerT_keep (h6 j hj) (hagree j hj hjx) hn

/-- **The groups kept** when every group keeps its words. -/
theorem grp_keep {m M X : MachineState} {B C n : Word} (h : Grp env m M B C n)
    (hagree : ∀ j, j < n.toNat → ElemEq M X (B + BitVec.ofNat 64 (32 * j)))
    (hn : (env.next M).toNat ≤ (env.next X).toNat) : Grp env m X B C n :=
  grp_set (jx := n.toNat) h (fun j hj _ => hagree j hj) (fun h => absurd h (Nat.lt_irrefl _))
    (fun h => absurd h (Nat.lt_irrefl _)) hn

/-- **A group pushed with room**, at `B + 32 n`, `ElemT` and `InnerT`; the others keep their words. -/
theorem grp_push {m M X : MachineState} {B C n n' : Word} (h : Grp env m M B C n) (hlt : n.toNat < C.toNat)
    (hn' : n'.toNat = n.toNat + 1)
    (hagree : ∀ j, j < n.toNat → ElemEq M X (B + BitVec.ofNat 64 (32 * j)))
    (hel : ElemT env X (B + BitVec.ofNat 64 (32 * n.toNat)))
    (hin : InnerT env m X B C (B + BitVec.ofNat 64 (32 * n.toNat)))
    (hn : (env.next M).toNat ≤ (env.next X).toNat) : Grp env m X B C n' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := grp_keep h hagree hn
  refine ⟨by omega, h2, h3, h4, fun j hj => ?_, fun j hj => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp (hn' ▸ hj) with hj | rfl
    · exact h5 j hj
    · exact hel
  · rcases Nat.lt_succ_iff_lt_or_eq.mp (hn' ▸ hj) with hj | rfl
    · exact h6 j hj
    · exact hin

/-- A doubleword moved by a grow of a buffer of `size`-byte elements: the new block at `P1` holds the old block's
    bytes at `P`. -/
theorem word_moved {M X : MachineState} {P P1 : Word} {N o : Nat}
    (hb : ∀ k, k < N → X.getByte (P1 + BitVec.ofNat 64 k) = M.getByte (P + BitVec.ofNat 64 k))
    (hP8 : P.toNat % 8 = 0) (hP18 : P1.toNat % 8 = 0) (hP : P.toNat + N < 2 ^ 64) (hP1 : P1.toNat + N < 2 ^ 64)
    (ho : o + 8 ≤ N) (ho8 : o % 8 = 0) :
    X.getMem (P1 + BitVec.ofNat 64 o) = M.getMem (P + BitVec.ofNat 64 o) := by
  have e : (P + BitVec.ofNat 64 o).toNat = P.toNat + o := toNat_add_ofNat (by omega)
  have e' : (P1 + BitVec.ofNat 64 o).toNat = P1.toNat + o := toNat_add_ofNat (by omega)
  refine Proof.Transcript.getMem_of_bytes (by omega) (by omega) fun k hk => ?_
  have := hb (o + k) (by omega)
  rwa [BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc] at this

/-- Word `o` of group `j` at `B`, as an offset from `B`. -/
theorem elem_word {B : Word} {j o : Nat} :
    B + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 o = B + BitVec.ofNat 64 (32 * j + o) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **The groups moved by a grow** of their buffer from `B` (capacity `C`, full) to the fresh `B1` (capacity
    `C1 > C`), whose first `32 C` bytes are `B`'s. -/
theorem grp_grown {m M X : MachineState} {B C n B1 C1 : Word} (h : Grp env m M B C n) (hnC : n.toNat = C.toNat)
    (hC1 : C.toNat + 1 ≤ C1.toNat) (hC163 : C1.toNat * 32 < 2 ^ 63) (hge : 0x10000000 ≤ (env.next m).toNat)
    (hfr : env.Fresh M X B1 (C1.toNat * 32)) (hB18 : B1.toNat % 8 = 0)
    (hb : ∀ k, k < C.toNat * 32 → X.getByte (B1 + BitVec.ofNat 64 k) = M.getByte (B + BitVec.ofNat 64 k))
    (hn : (env.next M).toNat ≤ (env.next X).toNat) (hnm : (env.next m).toNat ≤ (env.next M).toNat) :
    Grp env m X B1 C1 n := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hB1 : B1.toNat + C1.toNat * 32 ≤ (env.next X).toNat := hfr.2
  have hB0 : (env.next M).toNat ≤ B1.toNat := hfr.1
  have hBq : ∀ j, j < n.toNat → ∀ o, o < 32 → o % 8 = 0 →
      X.getMem (B1 + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 o) =
        M.getMem (B + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 o) := fun j hj o ho ho8 => by
    have hC0 : C.toNat ≠ 0 := by omega
    obtain ⟨-, hB2, hB8⟩ := h3.resolve_left hC0
    unfold Env.Live at hB2
    rw [elem_word, elem_word]
    exact word_moved (N := C.toNat * 32) hb hB8 hB18 (by omega) (by omega) (by omega) (by omega)
  have heq : ∀ j, j < n.toNat → ∀ o, o < 32 → o % 8 = 0 → o ≠ 0 →
      X.getMem (B1 + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 o) =
        M.getMem (B + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 o) := fun j hj o ho ho8 _ => hBq j hj o ho ho8
  refine ⟨by omega, hC163, .inr ⟨by omega, by unfold Env.Live; omega, hB18⟩, .inr ⟨by omega, hB1⟩,
    fun j hj => ?_, fun j hj => ?_⟩
  · have e := h5 j hj
    exact elemT_move e (heq j hj 8 (by omega) rfl (by omega)) (heq j hj 16 (by omega) rfl (by omega))
      (heq j hj 24 (by omega) rfl (by omega)) hn
  · have i := h6 j hj
    unfold InnerT at i ⊢
    have q8 := heq j hj 8 (by omega) rfl (by omega)
    have q16 := heq j hj 16 (by omega) rfl (by omega)
    change X.getMem (B1 + BitVec.ofNat 64 (32 * j) + 8#64) = M.getMem (B + BitVec.ofNat 64 (32 * j) + 8#64) at q8
    change X.getMem (B1 + BitVec.ofNat 64 (32 * j) + 16#64) = M.getMem (B + BitVec.ofNat 64 (32 * j) + 16#64) at q16
    rw [q8, q16]
    rcases i with i | ⟨i1, i2, -⟩
    · exact .inl i
    · exact .inr ⟨i1, by omega, .inl (by omega)⟩

end Rv64mc.Proof.Bytecode.GroupByWordT
