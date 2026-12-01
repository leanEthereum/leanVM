/-
  Rv64mc.Proof.Bytecode.GroupByWordT

  `group_by_word(block)` is total (`total`): called with the result's slot (`a0`) and the block (`a1`, `a2` words), it
  returns a `Vec<(K, Vec<u16>)>` (`MembersReprT.MembersVecT`) whose buffer is fresh unless empty, or the run ends with
  the guest's abort (`AbortStop`) where `alloc`, `do_reserve_and_handle`, a `grow_one`, a `counting_sort` or
  `handle_error` does. A safety-only contract (no partial spec): the groups' words and positions are not stated.

  The parts up to the grouping loop are `GroupByWordPartsT`'s. The grouping loop (`loopC`, from instruction 266, with
  the pairs left as the measure) pushes each pair's position onto the last group's `Vec<u16>` when its word is the
  last group's (`RawVec<u16>::grow_one` on that group's header, inside the groups' buffer, when full), or pushes a new
  group (`alloc(2)` for its positions, `RawVec<(K, Vec<u16>)>::grow_one` on the groups' header when full, whose
  copied bytes carry the groups, `members_grown`). Each group's positions' buffer stays fresh since the entry and
  apart from the groups' buffer (`InnerT`), which is what keeps the groups' headers across a position's store.

  The loop's body runs to one of two continuations: a position's store into the last group (`same302`, from
  instruction 302, `InvSame`) or a new group's positions' buffer (`new324`, from instruction 324, `InvNew`); every
  halfword store is rewritten into its doubleword's (`setHalfword_eq`, `setHalfword_aligned`) before the executor goes
  on. The return copies the groups' header to the result's slot (`retPart`, `ret_post`).

  ## Main definitions

  * `InvSame`, `InvNew`

  ## Main results

  * `pos_win`, `elem_win`, `last_len`, `grp_len`, `push_ok`, `tail_grp`, `growOut_inner`, `elemEq_of_keep`
  * `ret_post`, `retPart`, `same302`, `new324`, `loopC`, `total`
-/

import Rv64mc.Proof.Bytecode.GroupByWordGrpT

namespace Rv64mc.Proof.Bytecode.GroupByWordT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Runtime.AllocT (AllocSpecT)
open Rv64mc.Proof.Runtime.GrowOneT (GrowOneSpecT)
open Rv64mc.Proof.Runtime.DoReserveT (DoReserveSpecT)
open Rv64mc.Proof.Bytecode.MembersReprT (ElemT MembersT MembersVecT)
open Rv64mc.Proof.Bytecode.CountingSortUsizeT (Slots saved saved_ok slots_keep store_ok out_store hdr3)
open Rv64mc.Gen.Verifier.Bytecode.GroupByWord (Link tmpl)

/-- **The result**: the groups' header `(C, B, n)` stored at the result's slot `s`, a caller's 24 bytes in a window,
    over memory `M` holding the groups. -/
theorem ret_post {env : Env} {m M : MachineState} {top s B n C : Word} {regs r' : Reg → Word}
    (hs : regs .x10 = s) (hown : env.Owned m top s 24) (hwin : InWin env s 24) (hal : s.toNat % 8 = 0)
    (hlim : env.stackLimit.toNat ≤ top.toNat) (hnM : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hnm : (env.next m).toNat ≤ (env.next M).toNat) (hge : 0x10000000 ≤ (env.next m).toNat)
    (hnC : n.toNat ≤ C.toNat) (hC63 : C.toNat * 32 < 2 ^ 63) (hBC : BufT env M C B 32)
    (hfr : C.toNat = 0 ∨ env.Fresh m M B (C.toNat * 32)) (hmem : MembersT env M B n.toNat) :
    PostT env regs m r' (((M.setMem s C).setMem (s + 8#64) B).setMem (s + 16#64) n) := by
  have hlay := env.layout
  have s24 := hown.2
  have e8 : (s + 8#64).toNat = s.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (s + 16#64).toNat = s.toNat + 16 := toNat_add_ofNat (by omega)
  have hsw : 0x10000000 ≤ s.toNat := by unfold InWin at hwin; omega
  have hne : ∀ a : Word, a.toNat = s.toNat ∨ a.toNat = s.toNat + 8 ∨ a.toNat = s.toNat + 16 →
      a ≠ env.nextAddr := fun a ha he => by rw [he] at ha; unfold InWin at hwin; omega
  have hnx : env.next (((M.setMem s C).setMem (s + 8#64) B).setMem (s + 16#64) n) = env.next M := by
    rw [Tactic.next_setMem (hne _ (.inr (.inr e16))), Tactic.next_setMem (hne _ (.inr (.inl e8))),
      Tactic.next_setMem (hne _ (.inl rfl))]
  have r0 : MachineState.getMem (((M.setMem s C).setMem (s + 8#64) B).setMem (s + 16#64) n) s = C := by
    rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_ne (ne_of_toNat (by omega)),
      MachineState.getMem_setMem_eq]
  have r8 : MachineState.getMem (((M.setMem s C).setMem (s + 8#64) B).setMem (s + 16#64) n) (s + 8#64) = B := by
    rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
  have r16 : MachineState.getMem (((M.setMem s C).setMem (s + 8#64) B).setMem (s + 16#64) n) (s + 16#64) = n :=
    MachineState.getMem_setMem_eq
  obtain ⟨c1, c2, c3, c4, c5⟩ : rvCapAt s = s ∧ rvPtrAt s = s + 8#64 ∧ vecCap
      (((M.setMem s C).setMem (s + 8#64) B).setMem (s + 16#64) n) s = C ∧ vecPtr
      (((M.setMem s C).setMem (s + 8#64) B).setMem (s + 16#64) n) s = B ∧ vecLen
      (((M.setMem s C).setMem (s + 8#64) B).setMem (s + 16#64) n) s = n :=
    ⟨BitVec.add_zero _, rfl, (congrArg (MachineState.getMem _) (BitVec.add_zero s)).trans r0, r8, r16⟩
  have hn' : (env.next M).toNat ≤ (env.next (((M.setMem s C).setMem (s + 8#64) B).setMem (s + 16#64) n)).toNat := by
    rw [hnx]
  unfold PostT
  rw [hs]
  refine ⟨⟨⟨hwin, ⟨Runtime.MemsetT.InWin.sub hwin (by omega)
    (by simp only [Layouts.RawVecInner.byteSize]; omega),
    hal, by rw [c1, c2, r0, r8]; exact hBC.mono hn', by rw [c1, r0]; exact hC63⟩, by rw [c3, c5]; exact hnC⟩, ?_⟩,
    by rw [c3, c4]; rcases hfr with h | ⟨h1, h2⟩ <;> [exact .inl h; exact .inr ⟨h1, by rw [hnx]; exact h2⟩]⟩
  rw [c4, c5]
  refine hmem.keep (fun b hb => ?_) ?_ hn'
  · unfold InRange at hb
    have hC0 : C.toNat ≠ 0 := by omega
    obtain ⟨hB1, hB2, -⟩ := hBC.resolve_left hC0
    obtain ⟨hf1, -⟩ := hfr.resolve_left hC0
    unfold Env.Live at hB2
    have hsep : s.toNat + 24 ≤ b.toNat ∨ b.toNat + 8 ≤ s.toNat := by rcases hown.1 with h | h <;> omega
    rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_ne (ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (ne_of_toNat (by omega))]
  · rcases Nat.eq_zero_or_pos n.toNat with h0 | h0
    · rw [h0]; have := B.isLt; omega
    · obtain ⟨-, hB2, -⟩ := hBC.resolve_left (by omega)
      unfold Env.Live at hB2; omega

/-- A position's store at `p + 2 l`, in a buffer of `c > l` positions from the input and heap window's start,
    aligned. -/
theorem pos_win {env : Env} {p l : Word} {c : Nat} (hp1 : 0x10000000 ≤ p.toNat)
    (hp2 : p.toNat + c * 2 ≤ env.heapEnd.toNat) (hend : env.heapEnd.toNat ≤ 0x78000000) (hp8 : p.toNat % 8 = 0)
    (hl : l.toNat < c) :
    (p + l <<< 1).toNat = p.toNat + 2 * l.toNat ∧ inWindow (p + l <<< 1) 2 = true ∧
      (p + l <<< 1).toNat % 2 = 0 := by
  have hsh : (l <<< 1).toNat = 2 * l.toNat := by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have e : (p + l <<< 1).toNat = p.toNat + 2 * l.toNat := by rw [BitVec.toNat_add, hsh]; omega
  exact ⟨e, by rw [inWindow_iff]; omega, by omega⟩

/-- After a position's store into the last group (instruction 302), `k + 1` pairs left: `x9` past the last group
    (`B + 32 n`), `x23` its new length `l1`, at most its capacity; the groups' header and the groups as at the head. -/
def InvSame (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  Common env m top ret regs R M ∧ R .x19 = 1#64 ∧ R .x9 = R .x22 + R .x18 <<< 5 ∧
    (R .x20).toNat + 16 * (k + 1) = (R .x21).toNat ∧ 0x10000000 ≤ (R .x20).toNat ∧
    (R .x21).toNat ≤ (env.next M).toNat ∧ (R .x20).toNat % 8 = 0 ∧ 0 < (R .x18).toNat ∧
    (R .x23).toNat ≤ (M.getMem (R .x22 + BitVec.ofNat 64 (32 * ((R .x18).toNat - 1)) + 8#64)).toNat ∧
    GroupsHdr env m top (R .x22) (R .x18) M

/-- A new group's positions' buffer `blk` (instruction 324), `k + 1` pairs left: `x9` holds it, `x10` the groups'
    capacity `C`, `x25` the groups' length times `32`; `blk` fresh since the entry, aligned, past the groups' buffer
    unless that is empty; the groups' header and the groups as at the head. -/
def InvNew (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  Common env m top ret regs R M ∧ R .x19 = 1#64 ∧ R .x25 = R .x18 <<< 5 ∧
    (R .x20).toNat + 16 * (k + 1) = (R .x21).toNat ∧ 0x10000000 ≤ (R .x20).toNat ∧
    (R .x21).toNat ≤ (env.next M).toNat ∧ (R .x20).toNat % 8 = 0 ∧
    (env.next m).toNat ≤ (R .x9).toNat ∧ (R .x9).toNat + 2 ≤ (env.next M).toNat ∧ (R .x9).toNat % 8 = 0 ∧
    ∃ C : Word, R .x10 = C ∧ M.getMem (top + 18446744073709551504#64) = C ∧
      M.getMem (top + 18446744073709551512#64) = R .x22 ∧ M.getMem (top + 18446744073709551520#64) = R .x18 ∧
      Grp env m M (R .x22) C (R .x18) ∧ (C.toNat = 0 ∨ (R .x22).toNat + C.toNat * 32 ≤ (R .x9).toNat)

/-- The last group's length word, as the code addresses it. -/
theorem last_len {B n : Word} (h0 : 0 < n.toNat) (hB : B.toNat + 32 * n.toNat < 2 ^ 64) :
    B + n <<< 5 + 18446744073709551608#64 = B + BitVec.ofNat 64 (32 * (n.toNat - 1)) + 24#64 := by
  have hsh : (n <<< 5).toNat = 32 * n.toNat := by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have e1 : (B + n <<< 5).toNat = B.toNat + 32 * n.toNat := by rw [BitVec.toNat_add, hsh]; omega
  have e2 : (B + BitVec.ofNat 64 (32 * (n.toNat - 1))).toNat = B.toNat + 32 * (n.toNat - 1) :=
    toNat_add_ofNat (by omega)
  have e3 : (B + BitVec.ofNat 64 (32 * (n.toNat - 1)) + 24#64).toNat = B.toNat + 32 * (n.toNat - 1) + 24 := by
    rw [toNat_add_ofNat (by omega), e2]
  apply BitVec.eq_of_toNat_eq
  rw [e3, BitVec.toNat_add, e1]
  simp only [BitVec.toNat_ofNat]
  omega

/-- **The last group's length** `l1`, at most its capacity, stored: the groups kept. -/
theorem grp_len {env : Env} {m M : MachineState} {B C n l1 : Word} (h : Grp env m M B C n) (h0 : 0 < n.toNat)
    (hl : l1.toNat ≤ (M.getMem (B + BitVec.ofNat 64 (32 * (n.toNat - 1)) + 8#64)).toNat)
    (hne : B + BitVec.ofNat 64 (32 * (n.toNat - 1)) + 24#64 ≠ env.nextAddr) :
    Grp env m (M.setMem (B + BitVec.ofNat 64 (32 * (n.toNat - 1)) + 24#64) l1) B C n := by
  obtain ⟨hn1, -, hb, -, hm, hi⟩ := id h
  have hC0 : C.toNat ≠ 0 := by omega
  obtain ⟨-, hB2, -⟩ := hb.resolve_left hC0
  unfold Env.Live at hB2
  have ea : ∀ j, j < n.toNat → ∀ o, o < 32 → (B + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 o).toNat =
      B.toNat + 32 * j + o := fun j hj o ho => by
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  have hnx : env.next (M.setMem (B + BitVec.ofNat 64 (32 * (n.toNat - 1)) + 24#64) l1) = env.next M :=
    Tactic.next_setMem hne
  have e24 := ea (n.toNat - 1) (by omega) 24 (by omega)
  have e8 := ea (n.toNat - 1) (by omega) 8 (by omega)
  have e16 := ea (n.toNat - 1) (by omega) 16 (by omega)
  have r8 : (M.setMem (B + BitVec.ofNat 64 (32 * (n.toNat - 1)) + 24#64) l1).getMem
      (B + BitVec.ofNat 64 (32 * (n.toNat - 1)) + 8#64) = M.getMem (B + BitVec.ofNat 64 (32 * (n.toNat - 1)) + 8#64) :=
    MachineState.getMem_setMem_ne (ne_of_toNat (by omega))
  have r16 : (M.setMem (B + BitVec.ofNat 64 (32 * (n.toNat - 1)) + 24#64) l1).getMem
      (B + BitVec.ofNat 64 (32 * (n.toNat - 1)) + 16#64) =
        M.getMem (B + BitVec.ofNat 64 (32 * (n.toNat - 1)) + 16#64) :=
    MachineState.getMem_setMem_ne (ne_of_toNat (by omega))
  refine grp_set (jx := n.toNat - 1) h (fun j hj hjx => ?_) (fun _ => ?_) (fun _ => ?_) (by rw [hnx])
  · have f8 := ea j hj 8 (by omega)
    have f16 := ea j hj 16 (by omega)
    have f24 := ea j hj 24 (by omega)
    exact ⟨MachineState.getMem_setMem_ne (ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_ne (ne_of_toNat (by omega))⟩
  · obtain ⟨k1, k2, -, k4⟩ := hm (n.toNat - 1) (by omega)
    refine ⟨by rw [r8, r16]; exact k1.mono (by rw [hnx]), by rw [r8]; exact k2, ?_, by rw [r16]; exact k4⟩
    rw [r8, MachineState.getMem_setMem_eq]; exact hl
  · have i := hi (n.toNat - 1) (by omega)
    unfold InnerT at i ⊢
    rw [r8, r16, hnx]
    exact i

/-- A group's four stores at `X + 32 n + o`, in a buffer of `c > n` groups from the input and heap window's start,
    aligned. -/
theorem elem_win {env : Env} {X n : Word} {c : Nat} (hX1 : 0x10000000 ≤ X.toNat)
    (hX2 : X.toNat + c * 32 ≤ env.heapEnd.toNat) (hend : env.heapEnd.toNat ≤ 0x78000000) (hX8 : X.toNat % 8 = 0)
    (hn : n.toNat < c) :
    X + n <<< 5 = X + BitVec.ofNat 64 (32 * n.toNat) ∧ (X + n <<< 5).toNat = X.toNat + 32 * n.toNat ∧
      ∀ o : Nat, o < 32 → o % 8 = 0 → inWindow (X + n <<< 5 + BitVec.ofNat 64 o) 8 = true ∧
        (X + n <<< 5 + BitVec.ofNat 64 o).toNat % 8 = 0 := by
  have hsh : (n <<< 5).toNat = 32 * n.toNat := by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have e : (X + n <<< 5).toNat = X.toNat + 32 * n.toNat := by rw [BitVec.toNat_add, hsh]; omega
  refine ⟨BitVec.eq_of_toNat_eq (by rw [e, toNat_add_ofNat (by omega)]), e, fun o ho ho8 => ?_⟩
  have e' : (X + n <<< 5 + BitVec.ofNat 64 o).toNat = X.toNat + 32 * n.toNat + o := by
    rw [toNat_add_ofNat (by omega), e]
  exact ⟨by rw [inWindow_iff]; omega, by omega⟩

/-- **A new group pushed with room** at `e = B + 32 n`: its word, capacity `1`, the positions' buffer `blk`, length
    `1`; `blk` fresh since the entry and apart from the groups' buffer. -/
theorem push_ok {env : Env} {m Y : MachineState} {B C n blk w : Word} (h : Grp env m Y B C n)
    (hlt : n.toNat < C.toNat) (hk1 : (env.next m).toNat ≤ blk.toNat) (hk2 : blk.toNat + 2 ≤ (env.next Y).toNat)
    (hk8 : blk.toNat % 8 = 0) (hge : 0x10000000 ≤ (env.next m).toNat)
    (hap : blk.toNat + 2 ≤ B.toNat ∨ B.toNat + C.toNat * 32 ≤ blk.toNat)
    (hne : ∀ o : Nat, o < 32 → B + BitVec.ofNat 64 (32 * n.toNat) + BitVec.ofNat 64 o ≠ env.nextAddr) :
    Grp env m ((((Y.setMem (B + BitVec.ofNat 64 (32 * n.toNat)) w).setMem
      (B + BitVec.ofNat 64 (32 * n.toNat) + 8#64) 1#64).setMem (B + BitVec.ofNat 64 (32 * n.toNat) + 16#64) blk).setMem
      (B + BitVec.ofNat 64 (32 * n.toNat) + 24#64) 1#64) B C (n + 1#64) := by
  obtain ⟨hn1, hC63, hb, -, -, -⟩ := id h
  obtain ⟨-, hB2, -⟩ := hb.resolve_left (by omega)
  unfold Env.Live at hB2
  have ea : ∀ j, j ≤ n.toNat → ∀ o, o < 32 → (B + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 o).toNat =
      B.toNat + 32 * j + o := fun j hj o ho => by
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  have e0 : (B + BitVec.ofNat 64 (32 * n.toNat)).toNat = B.toNat + 32 * n.toNat := toNat_add_ofNat (by omega)
  have e8 := ea n.toNat le_rfl 8 (by omega)
  have e16 := ea n.toNat le_rfl 16 (by omega)
  have e24 := ea n.toNat le_rfl 24 (by omega)
  have hnx : env.next ((((Y.setMem (B + BitVec.ofNat 64 (32 * n.toNat)) w).setMem
      (B + BitVec.ofNat 64 (32 * n.toNat) + 8#64) 1#64).setMem (B + BitVec.ofNat 64 (32 * n.toNat) + 16#64) blk).setMem
      (B + BitVec.ofNat 64 (32 * n.toNat) + 24#64) 1#64) = env.next Y := by
    rw [Tactic.next_setMem (hne 24 (by omega)), Tactic.next_setMem (hne 16 (by omega)),
      Tactic.next_setMem (hne 8 (by omega)), Tactic.next_setMem (by simpa using hne 0 (by omega))]
  have r8 : MachineState.getMem ((((Y.setMem (B + BitVec.ofNat 64 (32 * n.toNat)) w).setMem
      (B + BitVec.ofNat 64 (32 * n.toNat) + 8#64) 1#64).setMem (B + BitVec.ofNat 64 (32 * n.toNat) + 16#64) blk).setMem
      (B + BitVec.ofNat 64 (32 * n.toNat) + 24#64) 1#64) (B + BitVec.ofNat 64 (32 * n.toNat) + 8#64) = 1#64 := by
    rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_ne (ne_of_toNat (by omega)),
      MachineState.getMem_setMem_eq]
  have r16 : MachineState.getMem ((((Y.setMem (B + BitVec.ofNat 64 (32 * n.toNat)) w).setMem
      (B + BitVec.ofNat 64 (32 * n.toNat) + 8#64) 1#64).setMem (B + BitVec.ofNat 64 (32 * n.toNat) + 16#64) blk).setMem
      (B + BitVec.ofNat 64 (32 * n.toNat) + 24#64) 1#64) (B + BitVec.ofNat 64 (32 * n.toNat) + 16#64) = blk := by
    rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
  have r24 : MachineState.getMem ((((Y.setMem (B + BitVec.ofNat 64 (32 * n.toNat)) w).setMem
      (B + BitVec.ofNat 64 (32 * n.toNat) + 8#64) 1#64).setMem (B + BitVec.ofNat 64 (32 * n.toNat) + 16#64) blk).setMem
      (B + BitVec.ofNat 64 (32 * n.toNat) + 24#64) 1#64) (B + BitVec.ofNat 64 (32 * n.toNat) + 24#64) = 1#64 :=
    MachineState.getMem_setMem_eq
  have one : (1#64 : Word).toNat = 1 := rfl
  refine grp_push h hlt (by rw [BitVec.toNat_add]; simp only [one]; omega) (fun j hj => ?_) ?_ ?_ (by rw [hnx])
  · have f8 := ea j (by omega) 8 (by omega)
    have f16 := ea j (by omega) 16 (by omega)
    have f24 := ea j (by omega) 24 (by omega)
    refine ⟨?_, ?_, ?_⟩ <;>
      rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_ne (ne_of_toNat (by omega))]
  · refine ⟨by rw [r8, r16]; exact .inr ⟨by omega, by unfold Env.Live; rw [hnx, one]; omega, hk8⟩,
      by rw [r8, one]; omega, by rw [r8, r24], by rw [r16]; omega⟩
  · unfold InnerT
    rw [r8, r16, hnx, one]
    exact .inr ⟨hk1, by omega, hap⟩

/-- **A new group pushed with room, and the groups' length stored** at `top - 96`: the groups, their header and
    `NEXT` after the five stores. -/
theorem tail_grp {env : Env} {m Y : MachineState} {top X C n blk w : Word} (h : Grp env m Y X C n)
    (hlt : n.toNat < C.toNat) (hk1 : (env.next m).toNat ≤ blk.toNat) (hk2 : blk.toNat + 2 ≤ (env.next Y).toNat)
    (hk8 : blk.toNat % 8 = 0) (hge : 0x10000000 ≤ (env.next m).toNat)
    (hap : blk.toNat + 2 ≤ X.toNat ∨ X.toNat + C.toNat * 32 ≤ blk.toNat)
    (hnY : (env.next Y).toNat ≤ env.heapEnd.toNat) (hlim : env.stackLimit.toNat + 112 ≤ top.toNat)
    (hY0 : Y.getMem (top + 18446744073709551504#64) = C) (hY8 : Y.getMem (top + 18446744073709551512#64) = X) :
    let F := (((((Y.setMem (X + BitVec.ofNat 64 (32 * n.toNat)) w).setMem
      (X + BitVec.ofNat 64 (32 * n.toNat) + 8#64) 1#64).setMem (X + BitVec.ofNat 64 (32 * n.toNat) + 16#64) blk).setMem
      (X + BitVec.ofNat 64 (32 * n.toNat) + 24#64) 1#64).setMem (top + 18446744073709551520#64) (n + 1#64))
    F.getMem (top + 18446744073709551504#64) = C ∧ F.getMem (top + 18446744073709551512#64) = X ∧
      F.getMem (top + 18446744073709551520#64) = n + 1#64 ∧ Grp env m F X C (n + 1#64) ∧
      env.next F = env.next Y := by
  intro F
  have hlay := env.layout
  obtain ⟨hn1, hC63, hb, -, -, -⟩ := id h
  obtain ⟨hX1, hX2, -⟩ := hb.resolve_left (by omega)
  unfold Env.Live at hX2
  have t112 := toNat_neg (t := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
  have t104 := toNat_neg (t := top) (c := 18446744073709551512#64) (k := 104) rfl (by omega)
  have t96 := toNat_neg (t := top) (c := 18446744073709551520#64) (k := 96) rfl (by omega)
  have ea : ∀ j, j ≤ n.toNat → ∀ o, o < 32 → (X + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 o).toNat =
      X.toNat + 32 * j + o := fun j hj o ho => by
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  have e0 : (X + BitVec.ofNat 64 (32 * n.toNat)).toNat = X.toNat + 32 * n.toNat := toNat_add_ofNat (by omega)
  have e8 := ea n.toNat le_rfl 8 (by omega)
  have e16 := ea n.toNat le_rfl 16 (by omega)
  have e24 := ea n.toNat le_rfl 24 (by omega)
  have hne : ∀ o : Nat, o < 32 → X + BitVec.ofNat 64 (32 * n.toNat) + BitVec.ofNat 64 o ≠ env.nextAddr :=
    fun o ho => ne_of_toNat (by rw [ea n.toNat le_rfl o ho]; omega)
  have hp := push_ok (w := w) h hlt hk1 hk2 hk8 hge hap hne
  have hn96 : top + 18446744073709551520#64 ≠ env.nextAddr := ne_of_toNat (by omega)
  have hnx4 : env.next ((((Y.setMem (X + BitVec.ofNat 64 (32 * n.toNat)) w).setMem
      (X + BitVec.ofNat 64 (32 * n.toNat) + 8#64) 1#64).setMem (X + BitVec.ofNat 64 (32 * n.toNat) + 16#64) blk).setMem
      (X + BitVec.ofNat 64 (32 * n.toNat) + 24#64) 1#64) = env.next Y := by
    rw [Tactic.next_setMem (hne 24 (by omega)), Tactic.next_setMem (hne 16 (by omega)),
      Tactic.next_setMem (hne 8 (by omega)), Tactic.next_setMem (by simpa using hne 0 (by omega))]
  have hnxF : env.next F = env.next Y := by
    show env.next (MachineState.setMem _ _ _) = _
    rw [Tactic.next_setMem hn96, hnx4]
  have rd : ∀ a : Word, a.toNat + 8 ≤ top.toNat - 88 → top.toNat - 112 ≤ a.toNat →
      a ≠ top + 18446744073709551520#64 → F.getMem a = Y.getMem a := fun a h1 h2 h3 => by
    show MachineState.getMem (MachineState.setMem _ _ _) a = _
    rw [MachineState.getMem_setMem_ne h3, MachineState.getMem_setMem_ne (ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_ne (ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (ne_of_toNat (by omega))]
  refine ⟨by rw [rd _ (by omega) (by omega) (ne_of_toNat (by omega)), hY0],
    by rw [rd _ (by omega) (by omega) (ne_of_toNat (by omega)), hY8], MachineState.getMem_setMem_eq, ?_, hnxF⟩
  have one : (1#64 : Word).toNat = 1 := rfl
  have hn' : (n + 1#64).toNat = n.toNat + 1 := by rw [BitVec.toNat_add, one]; omega
  refine grp_keep hp (fun j hj => ?_) (by rw [hnxF, hnx4])
  rw [hn'] at hj
  have f8 := ea j (by omega) 8 (by omega)
  have f16 := ea j (by omega) 16 (by omega)
  have f24 := ea j (by omega) 24 (by omega)
  exact ⟨MachineState.getMem_setMem_ne (ne_of_toNat (by omega)),
    MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_ne (ne_of_toNat (by omega))⟩

/-- A halfword store, as its doubleword's. -/
theorem setHalfword_eq {M : MachineState} {a : Word} {h : BitVec 16} :
    M.setHalfword a h = M.setMem (alignToDword a) (replaceHalfword (M.getMem (alignToDword a)) (byteOffset a / 2) h) :=
  rfl

/-- What an inner group's `grow_one` writes: the header's two words at `E + 8`. -/
theorem growOut_inner {R' : Reg → Word} {M : MachineState} {E a : Word} (hE : E.toNat + 24 < 2 ^ 64)
    (hx : R' .x10 = E + 8#64) (h : GrowOut R' M a) : a.toNat = E.toNat + 8 ∨ a.toNat = E.toNat + 16 := by
  unfold GrowOut at h
  rw [hx] at h
  have e8 : (E + 8#64).toNat = E.toNat + 8 := toNat_add_ofNat (by omega)
  rcases h with h | h
  · left; rw [h, show rvCapAt (E + 8#64) = E + 8#64 from BitVec.add_zero _, e8]
  · right; rw [h, show rvPtrAt (E + 8#64) = E + 8#64 + 8#64 from rfl, toNat_add_ofNat (by omega), e8]

/-- The groups' words kept by a memory that keeps their bytes. -/
theorem elemEq_of_keep {M X : MachineState} {B : Word} {n : Nat} (hB : B.toNat + 32 * n < 2 ^ 64)
    (hk : ∀ a : Word, B.toNat ≤ a.toNat → a.toNat < B.toNat + 32 * n → X.getMem a = M.getMem a) :
    ∀ j, j < n → ElemEq M X (B + BitVec.ofNat 64 (32 * j)) := fun j hj => by
  have ea : ∀ o, o < 32 → (B + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 o).toNat = B.toNat + 32 * j + o :=
    fun o ho => by rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  have f8 := ea 8 (by omega)
  have f16 := ea 16 (by omega)
  have f24 := ea 24 (by omega)
  exact ⟨hk _ (by omega) (by omega), hk _ (by omega) (by omega), hk _ (by omega) (by omega)⟩

attribute [local irreducible] PostT in
set_option rv_sym.heap true in
/-- **The return**, from instruction 336: the groups' header copied to the result's slot. -/
theorem retPart {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {need : Nat} (hn : 112 ≤ need)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostT env) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hown : env.Owned m top (regs .x10) 24) (hwin : InWin env (regs .x10) 24) (hal : (regs .x10).toNat % 8 = 0) :
    ∀ R M, InvRet env m top ret regs R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 336, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hlay := env.layout
  obtain ⟨⟨-, -, -, -, hsl, hF, hSt, hcode⟩, B, n, C, hC0, hC8, hC16, hnC, hC63, hBC, hfr, hmem, -⟩ := id hI
  obtain ⟨hcom, -⟩ := hI
  rv_introT hcom
  rv_symT hp stop [372] with [_hL]
  subst hC0 hC8 hC16
  have hP := fun r' => ret_post (r' := r') rfl hown hwin hal (by omega) hF.2.1 hF.1 hW.next_ge hnC hC63 hBC hfr hmem
  rv_symT hp with [_hL]
  · have s24 := hown.2
    have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
    have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
    have hne : ∀ a : Word, (regs .x10).toNat ≤ a.toNat → a.toNat < (regs .x10).toNat + 24 →
        a ≠ env.nextAddr := fun a h1 h2 he => by
      rw [he] at h1 h2; have := hW.nextAddr_ge; unfold InWin at hwin; omega
    refine Tactic.frame_out (Tactic.frame_out (Tactic.frame_out hF ?_ (hne _ (by omega) (by omega))) ?_
      (hne _ (by omega) (by omega))) ?_ (hne _ (by omega) (by omega)) <;>
      exact ⟨by omega, by simp only [Layouts.Vec.byteSize]; omega⟩
  · exact hP _

set_option rv_sym.heap true in
/-- **The last group's length stored** (from instruction 302), then the next pair or the return. -/
theorem same302 {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {need : Nat} (hn : 112 ≤ need) {k : Nat}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (ih : ∀ k' R M, k' < k → LInvC env m top ret regs k' R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 266, ret, top⟩ :: rest, R, M⟩)
    (h336 : ∀ R M, InvRet env m top ret regs R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 336, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, InvSame env m top ret regs k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 302, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hlay := env.layout
  obtain ⟨hcom, h19, h9, hcur, hx20, hx21, hx20a, hn0, hl1, C, hC0, hC8, hC16, hG⟩ := hI
  obtain ⟨-, -, -, -, hsl, hF, hSt, hcode⟩ := id hcom
  have hnM := hF.2.1
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hnm := hF.1
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := id hG
  obtain ⟨hB1, hB2, hB8⟩ := g3.resolve_left (by omega)
  obtain ⟨hf1, hf2⟩ := g4.resolve_left (by omega)
  unfold Env.Live at hB2
  have hsh : (R .x18 <<< 5).toNat = 32 * (R .x18).toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have hw24 : (R .x22 + R .x18 <<< 5 + 18446744073709551608#64).toNat = (R .x22).toNat + 32 * (R .x18).toNat - 8 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, hsh]; simp only [BitVec.toNat_ofNat]; omega
  have hL24 := last_len (B := R .x22) hn0 (by omega)
  have hI := And.intro hcom (And.intro h19 (And.intro h9 (And.intro hC0 (And.intro hC8 hC16))))
  rv_introT hI
  rv_symT hp stop [266, 336] with [_hL]
  all_goals rw [hL24] at hw24 ⊢
  all_goals
    have hne : R .x22 + BitVec.ofNat 64 (32 * ((R .x18).toNat - 1)) + 24#64 ≠ env.nextAddr :=
      ne_of_toNat (by omega)
    have hgrp := grp_len hG hn0 hl1 hne
    have t112 := toNat_neg (t := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
    have t104 := toNat_neg (t := top) (c := 18446744073709551512#64) (k := 104) rfl (by omega)
    have t96 := toNat_neg (t := top) (c := 18446744073709551520#64) (k := 96) rfl (by omega)
    have rd : ∀ c : Word, ∀ q, c.toNat = 2 ^ 64 - q → q ≤ 112 → MachineState.getMem
        (M.setMem (R .x22 + BitVec.ofNat 64 (32 * ((R .x18).toNat - 1)) + 24#64) (R .x23)) (top + c) =
        M.getMem (top + c) := fun c q hc hq => MachineState.getMem_setMem_ne (ne_of_toNat (by
          rw [toNat_neg (t := top) (c := c) (k := q) (by omega) (by omega)]; omega))
    have hnx' : env.next (M.setMem (R .x22 + BitVec.ofNat 64 (32 * ((R .x18).toNat - 1)) + 24#64) (R .x23)) =
        env.next M := Tactic.next_setMem hne
  · -- the next pair
    have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega)]; omega))
    refine ih (k - 1) _ _ (by omega) ⟨?_, rfl, ?_, ?_, ?_, ?_, C, by rw [rd _ 112 rfl (by omega), hC0],
      by rw [rd _ 104 rfl (by omega), hC8]; rfl, by rw [rd _ 96 rfl (by omega), hC16]; rfl, hgrp⟩
    · unfold Common
      rv_closeT
    · show (R .x20 + 16#64).toNat + 16 * (k - 1 + 1) = (R .x21).toNat
      rw [toNat_add_ofNat (by omega)]; omega
    · show _ ≤ (R .x20 + 16#64).toNat
      rw [toNat_add_ofNat (by omega)]; omega
    · show (R .x21).toNat ≤ _
      rw [hnx']; omega
    · show (R .x20 + 16#64).toNat % 8 = 0
      rw [toNat_add_ofNat (by omega)]; omega
  · -- the last pair: the return
    refine h336 _ _ ⟨?_, R .x22, R .x18, C, by rw [rd _ 112 rfl (by omega), hC0],
      by rw [rd _ 104 rfl (by omega), hC8], by rw [rd _ 96 rfl (by omega), hC16], hgrp⟩
    unfold Common
    rv_closeT

set_option hygiene false in
/-- After the groups' `grow_one` in `new324`: the new buffer's facts and the group's stores' windows. -/
local macro "grow_setup" : tactic => `(tactic| (
  have hn1 := hret1_14.2.1
  have hnC : (R .x18).toNat = C.toNat := by
    first | exact congrArg BitVec.toNat hc | exact congrArg BitVec.toNat hc_1
  have hC1 : C.toNat + 1 ≤ (MachineState.getMem m1 (top + 18446744073709551504#64)).toNat := by
    rw [← hC0]; exact hret1_16
  obtain ⟨hX1, hX2, hX8⟩ := hret1_21.resolve_left (by omega)
  unfold Env.Live at hX2
  have hw := elem_win (X := MachineState.getMem m1 (top + 18446744073709551512#64)) (n := R .x18)
    (c := (MachineState.getMem m1 (top + 18446744073709551504#64)).toNat) hX1 (by omega) hW1 hX8 (by omega)))

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
-- Both paths (with room, after `grow_one`), each with five stores and the groups carried, exceed the default
-- budget.
set_option maxHeartbeats 1500000 in
set_option rv_sym.heap true in
/-- **A new group** (from instruction 324): the groups' buffer grown when full, the group stored, then the next pair
    or the return. -/
theorem new324 {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needK : Nat} (hn : 112 ≤ need) (hnK : 112 + needK ≤ need)
    (hgk : GrowOneSpecT env Layouts.KVecU16.byteAlign Layouts.KVecU16.byteSize p L.rawVecTKVecU16E_GrowOne.idx needK)
    {k : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (ih : ∀ k' R M, k' < k → LInvC env m top ret regs k' R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 266, ret, top⟩ :: rest, R, M⟩)
    (h336 : ∀ R M, InvRet env m top ret regs R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 336, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, InvNew env m top ret regs k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 324, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hlay := env.layout
  obtain ⟨hcom, h19, h25, hcur, hx20, hx21, hx20a, hk1, hk2, hk8, C, h10, hC0, hC8, hC16, hG, hap⟩ := hI
  obtain ⟨-, -, -, -, hsl, hF, hSt, hcode⟩ := id hcom
  have hnM := hF.2.1
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hnm := hF.1
  have t112 := toNat_neg (t := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
  have t104 := toNat_neg (t := top) (c := 18446744073709551512#64) (k := 104) rfl (by omega)
  have t96 := toNat_neg (t := top) (c := 18446744073709551520#64) (k := 96) rfl (by omega)
  have hcap : rvCapAt (top + 18446744073709551504#64) = top + 18446744073709551504#64 :=
    (Runtime.SavedT.hdr_at top _ M).1
  have hptr : rvPtrAt (top + 18446744073709551504#64) = top + 18446744073709551512#64 :=
    (Runtime.SavedT.hdr_at top _ M).2.1
  have hI := And.intro hcom (And.intro h19 (And.intro h25 (And.intro h10 (And.intro hC0 (And.intro hC8 hC16)))))
  rv_introT hI
  have hbs : Layouts.KVecU16.byteSize = 32 := rfl
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := id hG
  rv_symT hp stop [266, 336] through [248] with [hL] using [hgk]
  all_goals simp only [hcap, hptr, hbs] at *
  -- the group's four stores' windows, with room
  all_goals try (
    have hlt : (R .x18).toNat < C.toNat := Nat.lt_of_le_of_ne g1 fun h => hc (BitVec.eq_of_toNat_eq h)
    obtain ⟨hB1, hB2, hB8⟩ := g3.resolve_left (by omega)
    unfold Env.Live at hB2
    have hw := elem_win (X := R .x22) (c := C.toNat) hB1 (by omega) hW1 hB8 hlt
    first
      | simpa using (hw.2.2 0 (by omega) rfl).1 | simpa using (hw.2.2 0 (by omega) rfl).2
      | exact (hw.2.2 8 (by omega) rfl).1 | exact (hw.2.2 8 (by omega) rfl).2
      | exact (hw.2.2 16 (by omega) rfl).1 | exact (hw.2.2 16 (by omega) rfl).2
      | exact (hw.2.2 24 (by omega) rfl).1 | exact (hw.2.2 24 (by omega) rfl).2)
  -- the group stored with room
  iterate 2
    have hlt : (R .x18).toNat < C.toNat := Nat.lt_of_le_of_ne g1 fun h => hc_1 (BitVec.eq_of_toNat_eq h)
    obtain ⟨hB1, hB2, hB8⟩ := g3.resolve_left (by omega)
    unfold Env.Live at hB2
    have hw := elem_win (X := R .x22) (c := C.toNat) hB1 (by omega) hW1 hB8 hlt
    rw [hw.1]
    obtain ⟨f0, f8, f16, fg, fn⟩ := tail_grp (w := R .x23) (blk := R .x9) hG hlt hk1 hk2 hk8 hge
      (.inr (hap.resolve_left (by omega))) hnM (by omega) hC0 hC8
    rotate_left
  -- `grow_one`'s precondition, the groups full
  · rw [hC0, hC8]; rcases g3 with h | ⟨-, h2, -⟩ <;> [exact .inl h; exact .inr h2]
  · rw [hC0]; exact g2
  · rw [hC0, hC8]; exact g3
  · rw [hC0]; exact g2
  -- after `grow_one`: the groups moved
  iterate 8
    grow_setup
    first
      | simpa using (hw.2.2 0 (by omega) rfl).1 | simpa using (hw.2.2 0 (by omega) rfl).2
      | exact (hw.2.2 8 (by omega) rfl).1 | exact (hw.2.2 8 (by omega) rfl).2
      | exact (hw.2.2 16 (by omega) rfl).1 | exact (hw.2.2 16 (by omega) rfl).2
      | exact (hw.2.2 24 (by omega) rfl).1 | exact (hw.2.2 24 (by omega) rfl).2
  iterate 2
    grow_setup
    have hMm1 := hret1_14.1
    rw [hC0, hC8] at hret1_18
    have hg1 := grp_grown hG hnC hC1 hret1_22 hge hret1_17 hX8 hret1_18 hret1_14.1 hnm
    have hgo : ∀ a, GrowOut (updReg (Tactic.rf (R .x0) L.s12.hi (top + 18446744073709551504#64) (R .x3) (R .x4)
        (R .x5) (R .x6) (R .x7) (regs .x10) (R .x9) (top + 18446744073709551504#64) (R .x11) (R .x12) (R .x13)
        (R .x14) (R .x15) (R .x16) (R .x17) (R .x18) 1#64 (R .x20) (R .x21) (R .x22) (R .x23) (R .x24)
        (R .x18 <<< 5) (regs .x26) (regs .x27) (R .x28) (R .x29) (R .x30) (R .x31)) .x1 (L.base + 664#64)) M a →
        a.toNat = top.toNat - 112 ∨ a.toNat = top.toNat - 104 := fun a ha => by
      rcases growOut_hdr rfl ha with e | e <;> rw [e] <;> omega
    have hF1 : env.Frame top (SretVecOut regs m) m m1 :=
      hF.trans hret1_14 (by omega) fun a ha => Or.inl (by rcases hgo a ha with e | e <;> omega)
    have hsl1 : Slots m1 top ret regs := slots_keep (by omega) (fun a h1 h2 => keep1_1 a
      (BitVec.le_def.2 (by omega)) fun hg => by rcases hgo a hg with e | e <;> omega) hsl
    rw [hw.1]
    obtain ⟨f0, f8, f16, fg, fn⟩ := tail_grp (w := R .x23) (blk := R .x9) hg1 (by omega) hk1
      (by have := hret1_14.1; omega) hk8 hge (.inl (by have := hret1_17.1; omega)) hn1 (by omega) rfl rfl
    rotate_left
  -- the group stored: the next pair, or the return
  all_goals
    have hn' : (R .x18 + 1#64).toNat = (R .x18).toNat + 1 := toNat_add_ofNat (by omega)
  all_goals first
    | (refine h336 _ _ ⟨?_, _, _, _, f0, f8, f16, fg⟩
       unfold Common
       rv_closeT)
    | (have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega)]; omega))
       refine ih (k - 1) _ _ (by omega) ⟨?_, rfl, ?_, ?_, ?_, ?_, _, f0, f8, f16, fg⟩
       · unfold Common
         rv_closeT
       · show (R .x20 + 16#64).toNat + 16 * (k - 1 + 1) = (R .x21).toNat
         rw [toNat_add_ofNat (by omega)]; omega
       · show _ ≤ (R .x20 + 16#64).toNat
         rw [toNat_add_ofNat (by omega)]; omega
       · show (R .x21).toNat ≤ _
         rw [fn]; omega
       · show (R .x20 + 16#64).toNat % 8 = 0
         rw [toNat_add_ofNat (by omega)]; omega)

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
-- The body's paths to the two continuations, each re-establishing the groups, exceed the default budget.
set_option maxHeartbeats 1000000 in
set_option rv_sym.heap true in
/-- **The grouping loop**, from its head (instruction 266) with `k + 1` pairs left. -/
theorem loopC {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needU needK needF : Nat} (hn : 112 ≤ need) (hnA : 112 + needA ≤ need)
    (hnU : 112 + needU ≤ need) (hnK : 112 + needK ≤ need) (hnF : 112 + needF ≤ need)
    (hal : AllocSpecT env p L.alloc.idx needA) (hgu : GrowOneSpecT env 2 2 p L.rawVecU16_GrowOne.idx needU)
    (hgk : GrowOneSpecT env Layouts.KVecU16.byteAlign Layouts.KVecU16.byteSize p L.rawVecTKVecU16E_GrowOne.idx needK)
    (hpf : Aborts env p L.panicNounwindFmt.idx needF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h336 : ∀ R M, InvRet env m top ret regs R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 336, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, LInvC env m top ret regs k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 266, ret, top⟩ :: rest, R, M⟩ := by
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  refine Total.loop (I := rvIsa) (LInvC env m top ret regs) fun k R M hI ih => ?_
  have hlay := env.layout
  obtain ⟨hcom, h19, hcur, hx20, hx21, hx20a, C, hC0, hC8, hC16, hG⟩ := hI
  obtain ⟨-, -, -, -, hsl, hF, hSt, hcode⟩ := id hcom
  have hnM := hF.2.1
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hnm := hF.1
  have t112 := toNat_neg (t := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
  have t104 := toNat_neg (t := top) (c := 18446744073709551512#64) (k := 104) rfl (by omega)
  have t96 := toNat_neg (t := top) (c := 18446744073709551520#64) (k := 96) rfl (by omega)
  have hI := And.intro hcom (And.intro h19 (And.intro hC0 (And.intro hC8 hC16)))
  rcases Nat.eq_zero_or_pos (R .x18).toNat with hn0 | hn0
  · -- no group yet: a new one
    have hz : R .x18 = 0#64 := BitVec.eq_of_toNat_eq hn0
    have hI := And.intro hz hI
    rv_introT hI
    rv_symT hp stop [266, 302, 324, 336] with [hL] using [hal', hgu, hgk, hpf]
    have e2 : (2#64 : Word).toNat = 2 := rfl
    have hF1 : env.Frame top (SretVecOut regs m) m m1 := Tactic.frame_callF hF hret1_14 (by omega)
    have hsl1 : Slots m1 top ret regs :=
      slots_keep (by omega) (fun a h1 h2 => keep1_1 a (BitVec.le_def.2 (by omega))) hsl
    rw [setHalfword_aligned hret1_17]
    refine new324 hp hL hn hnK hgk hstop hstk hnx hW h16 ih h336 _ _ ?_
    unfold InvNew Common
    rv_closeT
    · have hn1 := hret1_14.2.1
      refine slots_keep (by omega) (fun a h1 h2 => ?_) hsl1
      rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega))]
    · have hn1 := hret1_14.2.1
      have hn1' := hret1_14.1
      have rd : ∀ c : Word, ∀ q, c.toNat = 2 ^ 64 - q → q ≤ 112 → MachineState.getMem (MachineState.setMem m1
          (r1 .x10) (replaceHalfword (MachineState.getMem m1 (r1 .x10)) 0 (BitVec.truncate 16
            (BitVec.zeroExtend 64 (MachineState.getHalfword M (R .x20 + 8#64)))))) (top + c) =
          M.getMem (top + c) := fun c q hc hq => by
        have := toNat_neg (t := top) (c := c) (k := q) (by omega) (by omega)
        rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), keep1_1 _ (BitVec.le_def.2 (by omega))]
      have hnx1 : env.next (MachineState.setMem m1 (r1 .x10) (replaceHalfword (MachineState.getMem m1 (r1 .x10)) 0
          (BitVec.truncate 16 (BitVec.zeroExtend 64 (MachineState.getHalfword M (R .x20 + 8#64)))))) =
          env.next m1 := Tactic.next_setMem (ne_of_toNat (by omega))
      rw [hz] at hG hC16
      refine ⟨C, hC0, by rw [rd _ 112 rfl (by omega), hC0], by rw [rd _ 104 rfl (by omega), hC8],
        by rw [rd _ 96 rfl (by omega), hC16], grp_keep hG (fun j hj => absurd hj (by simp)) (by rw [hnx1]; omega),
        ?_⟩
      rcases Nat.eq_zero_or_pos C.toNat with h0 | h0
      · exact .inl h0
      · obtain ⟨-, hB2, -⟩ := hG.2.2.1.resolve_left (by omega)
        unfold Env.Live at hB2
        exact .inr (by omega)
  · -- the last group's word and positions, at `E`
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := id hG
    obtain ⟨hB1, hB2, hB8⟩ := g3.resolve_left (by omega)
    unfold Env.Live at hB2
    have hsh : (R .x18 <<< 5).toNat = 32 * (R .x18).toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    have he : (R .x22 + BitVec.ofNat 64 (32 * ((R .x18).toNat - 1))).toNat =
        (R .x22).toNat + 32 * ((R .x18).toNat - 1) := toNat_add_ofNat (by omega)
    have wq : ∀ c : Word, ∀ o : Nat, o < 32 → c.toNat = 2 ^ 64 - 32 + o →
        R .x22 + R .x18 <<< 5 + c = R .x22 + BitVec.ofNat 64 (32 * ((R .x18).toNat - 1)) + BitVec.ofNat 64 o :=
      fun c o ho hc => by
        apply BitVec.eq_of_toNat_eq
        rw [toNat_add_ofNat (by omega), he, BitVec.toNat_add, BitVec.toNat_add, hsh, hc]
        omega
    have w0 := wq 18446744073709551584#64 0 (by omega) rfl
    have w8 := wq 18446744073709551592#64 8 (by omega) rfl
    have w16 := wq 18446744073709551600#64 16 (by omega) rfl
    have w24 := wq 18446744073709551608#64 24 (by omega) rfl
    rw [BitVec.add_zero] at w0
    have hEl := g5 _ (Nat.sub_lt hn0 Nat.one_pos)
    have hIn := g6 _ (Nat.sub_lt hn0 Nat.one_pos)
    generalize hE : R .x22 + BitVec.ofNat 64 (32 * ((R .x18).toNat - 1)) = E at w0 w8 w16 w24 he hEl hIn
    have hE24 : (E + 24#64).toNat = E.toNat + 24 := toNat_add_ofNat (by omega)
    have hE16 : (E + 16#64).toNat = E.toNat + 16 := toNat_add_ofNat (by omega)
    have hE8 : (E + 8#64).toNat = E.toNat + 8 := toNat_add_ofNat (by omega)
    have hcapE : rvCapAt (E + 8#64) = E + 8#64 := BitVec.add_zero _
    have hptrE : rvPtrAt (E + 8#64) = E + 16#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [show rvPtrAt (E + 8#64) = E + 8#64 + 8#64 from rfl, toNat_add_ofNat (by omega), hE8, hE16]
    obtain ⟨hb, hc63, hlc, hp2⟩ := hEl
    have hC0' : C.toNat ≠ 0 := by have := g1; omega
    obtain ⟨hf1, hf2⟩ := g4.resolve_left hC0'
    rv_introT hI
    rv_symT hp stop [266, 302, 324, 336] with [hL] using [hal', hgu, hgk, hpf]
    all_goals simp only [w0, w8, w16, w24, hcapE, hptrE] at *
    · exact absurd (congrArg BitVec.toNat hc_1) (by rw [show (0#64 : Word).toNat = 0 from rfl]; omega)
    · -- a new group: its positions' buffer
      have e2 : (2#64 : Word).toNat = 2 := rfl
      have hn1 := hret3_14.2.1
      have hn1' := hret3_14.1
      have hF1 : env.Frame top (SretVecOut regs m) m m3 := Tactic.frame_callF hF hret3_14 (by omega)
      have hsl1 : Slots m3 top ret regs :=
        slots_keep (by omega) (fun a h1 h2 => keep3_1 a (BitVec.le_def.2 (by omega))) hsl
      rw [setHalfword_aligned hret3_17]
      refine new324 hp hL hn hnK hgk hstop hstk hnx hW h16 ih h336 _ _ ?_
      have rd : ∀ c : Word, ∀ q, c.toNat = 2 ^ 64 - q → q ≤ 112 → MachineState.getMem (MachineState.setMem m3
          (r3 .x10) (replaceHalfword (MachineState.getMem m3 (r3 .x10)) 0 (BitVec.truncate 16
            (BitVec.zeroExtend 64 (MachineState.getHalfword M (R .x20 + 8#64)))))) (top + c) =
          M.getMem (top + c) := fun c q hc hq => by
        have := toNat_neg (t := top) (c := c) (k := q) (by omega) (by omega)
        rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), keep3_1 _ (BitVec.le_def.2 (by omega))]
      have hnx1 : env.next (MachineState.setMem m3 (r3 .x10) (replaceHalfword (MachineState.getMem m3 (r3 .x10)) 0
          (BitVec.truncate 16 (BitVec.zeroExtend 64 (MachineState.getHalfword M (R .x20 + 8#64)))))) =
          env.next m3 := Tactic.next_setMem (ne_of_toNat (by omega))
      have hgk' := grp_keep hG (elemEq_of_keep (by omega) fun a h1 h2 => by
        rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), keep3_2 _ (.inl (by omega))])
        (X := MachineState.setMem m3 (r3 .x10) (replaceHalfword (MachineState.getMem m3 (r3 .x10)) 0
          (BitVec.truncate 16 (BitVec.zeroExtend 64 (MachineState.getHalfword M (R .x20 + 8#64))))))
        (by rw [hnx1]; omega)
      unfold InvNew Common
      rv_closeT
      all_goals first
        | (refine slots_keep (by omega) (fun a h1 h2 => ?_) hsl1
           rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega))])
        | (refine ⟨C, hC0, ?_, ?_, ?_, hgk', .inr (by omega)⟩
           · first | (rw [rd _ 112 rfl (by omega)]; exact hC0) | exact hC0
           · first | (rw [rd _ 104 rfl (by omega)]; exact hC8) | exact hC8
           · first | (rw [rd _ 96 rfl (by omega)]; exact hC16) | exact hC16)
    -- the position's store with room
    all_goals try (
      have hlt : (MachineState.getMem M (E + 24#64)).toNat < (MachineState.getMem M (E + 8#64)).toNat :=
        Nat.lt_of_le_of_ne hlc fun h => hc (BitVec.eq_of_toNat_eq h)
      obtain ⟨hp1, hpl, -⟩ := hIn.resolve_left (by omega)
      obtain ⟨-, -, hp8⟩ := hb.resolve_left (by omega)
      have hw := pos_win (p := MachineState.getMem M (E + 16#64)) (l := MachineState.getMem M (E + 24#64))
        (by omega) (by omega) hW1 hp8 hlt
      first | exact hw.2.1 | exact hw.2.2)
    · -- the position stored with room
      have hlt : (MachineState.getMem M (E + 24#64)).toNat < (MachineState.getMem M (E + 8#64)).toNat :=
        Nat.lt_of_le_of_ne hlc fun h => hc (BitVec.eq_of_toNat_eq h)
      obtain ⟨hp1, hpl, hap⟩ := hIn.resolve_left (by omega)
      obtain ⟨-, -, hp8⟩ := hb.resolve_left (by omega)
      have hw := pos_win (p := MachineState.getMem M (E + 16#64)) (l := MachineState.getMem M (E + 24#64))
        (by omega) (by omega) hW1 hp8 hlt
      have hwa := toNat_alignToDword (MachineState.getMem M (E + 16#64) + MachineState.getMem M (E + 24#64) <<< 1)
      rw [setHalfword_eq]
      generalize alignToDword (MachineState.getMem M (E + 16#64) + MachineState.getMem M (E + 24#64) <<< 1) = wa
        at hwa ⊢
      generalize replaceHalfword _ _ _ = v
      have hwa1 : (env.next m).toNat ≤ wa.toNat := by omega
      have hwa2 : wa.toNat < (env.next M).toNat := by omega
      have hwB : wa.toNat + 8 ≤ (R .x22).toNat ∨ (R .x22).toNat + C.toNat * 32 ≤ wa.toNat := by omega
      have hnw : env.next (M.setMem wa v) = env.next M := Tactic.next_setMem (ne_of_toNat (by omega))
      have t112 := toNat_neg (t := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
      have t104 := toNat_neg (t := top) (c := 18446744073709551512#64) (k := 104) rfl (by omega)
      have t96 := toNat_neg (t := top) (c := 18446744073709551520#64) (k := 96) rfl (by omega)
      have one : (1#64 : Word).toNat = 1 := rfl
      refine same302 hp hL hn hstk hnx hW h16 ih h336 _ _ ⟨?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, C, ?_, ?_, ?_, ?_⟩
      · unfold Common
        rv_closeT
      all_goals try simp only [Tactic.rf]
      · exact hcur
      · exact hx20
      · rw [hnw]; exact hx21
      · exact hx20a
      · exact hn0
      · rw [hE, MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), toNat_add_ofNat (by omega)]
        omega
      · rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), hC0]
      · rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), hC8]
      · rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), hC16]
      · exact grp_keep hG (elemEq_of_keep (by omega) fun a h1 h2 =>
          MachineState.getMem_setMem_ne (ne_of_toNat (by omega))) (by rw [hnw])
    -- the last group full: `grow_one` on its positions
    · rcases hIn with h | ⟨-, h2, -⟩
      · exact .inl h
      · exact .inr h2
    · rw [show ∀ X : Word, rvCapAt X = X from fun X => BitVec.add_zero X]
      show (MachineState.getMem M (E + 8#64)).toNat * 2 < 2 ^ 63
      exact hc63
    · exact hb
    · rw [show ∀ X : Word, rvCapAt X = X from fun X => BitVec.add_zero X]
      show (MachineState.getMem M (E + 8#64)).toNat * 2 < 2 ^ 63
      exact hc63
    all_goals
      have hn5 := hret5_14.2.1
      have hM5 := hret5_14.1
      obtain ⟨hp5a, hp5b⟩ := hret5_17
      have hlc' : (MachineState.getMem M (E + 24#64)).toNat < (MachineState.getMem m5 (E + 8#64)).toNat := by
        have := congrArg BitVec.toNat hc; omega
      obtain ⟨hq1, hq2, hq8⟩ := hret5_21.resolve_left (by omega)
      unfold Env.Live at hq2
      have hw := pos_win (p := MachineState.getMem m5 (E + 16#64)) (l := MachineState.getMem M (E + 24#64))
        (c := (MachineState.getMem m5 (E + 8#64)).toNat) hq1 (by omega) hW1 hq8 hlc'
    · exact hw.2.1
    · exact hw.2.2
    · -- the position stored after `grow_one`
      have hgo : ∀ a, GrowOut (updReg (Tactic.rf (R .x0) L.s10.hi (top + 18446744073709551504#64) (R .x3) (R .x4)
          (R .x5) (R .x6) (R .x7) (regs .x10) (R .x22 + R .x18 <<< 5) (E + 8#64) (R .x11) (R .x12) (R .x13)
          (R .x14) (R .x15) (R .x16) (R .x17) (R .x18) 1#64 (R .x20) (R .x21) (R .x22)
          (MachineState.getMem M (E + 24#64))
          (BitVec.zeroExtend 64 (MachineState.getHalfword M (R .x20 + 8#64))) (R .x18 <<< 5) (regs .x26) (regs .x27)
          (R .x28) (R .x29) (R .x30) (R .x31)) .x1 (L.base + 584#64)) M a →
          a.toNat = E.toNat + 8 ∨ a.toNat = E.toNat + 16 := fun a ha => growOut_inner (by omega) rfl ha
      have hF5 : env.Frame top (SretVecOut regs m) m m5 :=
        hF.trans hret5_14 (by omega) fun a ha => Or.inr (Or.inl (by rcases hgo a ha with e | e <;> omega))
      have hsl5 : Slots m5 top ret regs := slots_keep (by omega) (fun a h1 h2 => keep5_1 a
        (BitVec.le_def.2 (by omega)) fun hg => by rcases hgo a hg with e | e <;> omega) hsl
      have k24 : MachineState.getMem m5 (E + 24#64) = M.getMem (E + 24#64) :=
        keep5_2 _ (.inl (by omega)) fun hg => by rcases hgo _ hg with e | e <;> omega
      have hG5 : Grp env m m5 (R .x22) C (R .x18) := by
        refine grp_set (jx := (R .x18).toNat - 1) hG (fun j hj hjx => ?_) (fun _ => ?_) (fun _ => ?_) hM5
        · have ea : ∀ o, o < 32 → (R .x22 + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 o).toNat =
              (R .x22).toNat + 32 * j + o := fun o ho => by
            rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
          have f8 := ea 8 (by omega)
          have f16 := ea 16 (by omega)
          have f24 := ea 24 (by omega)
          exact ⟨keep5_2 _ (.inl (by omega)) fun hg => by rcases hgo _ hg with e | e <;> omega,
            keep5_2 _ (.inl (by omega)) fun hg => by rcases hgo _ hg with e | e <;> omega,
            keep5_2 _ (.inl (by omega)) fun hg => by rcases hgo _ hg with e | e <;> omega⟩
        · rw [hE]
          exact ⟨hret5_21, hret5_22, by rw [k24]; omega, by omega⟩
        · rw [hE]
          exact .inr ⟨by omega, by omega, .inr (by omega)⟩
      have hwa := toNat_alignToDword (MachineState.getMem m5 (E + 16#64) + MachineState.getMem M (E + 24#64) <<< 1)
      rw [setHalfword_eq]
      generalize alignToDword (MachineState.getMem m5 (E + 16#64) + MachineState.getMem M (E + 24#64) <<< 1) = wa
        at hwa ⊢
      generalize replaceHalfword _ _ _ = v
      have hwa1 : (env.next M).toNat ≤ wa.toNat := by omega
      have hwa2 : wa.toNat < (env.next m5).toNat := by omega
      have hnw : env.next (m5.setMem wa v) = env.next m5 := Tactic.next_setMem (ne_of_toNat (by omega))
      have t112 := toNat_neg (t := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
      have t104 := toNat_neg (t := top) (c := 18446744073709551512#64) (k := 104) rfl (by omega)
      have t96 := toNat_neg (t := top) (c := 18446744073709551520#64) (k := 96) rfl (by omega)
      have rd5 : ∀ c : Word, ∀ q, c.toNat = 2 ^ 64 - q → q ≤ 112 → q ≥ 96 → m5.getMem (top + c) = M.getMem (top + c) :=
        fun c q hc hq hq' => by
          have := toNat_neg (t := top) (c := c) (k := q) (by omega) (by omega)
          exact keep5_1 _ (BitVec.le_def.2 (by omega)) fun hg => by rcases hgo _ hg with e | e <;> omega
      refine same302 hp hL hn hstk hnx hW h16 ih h336 _ _ ⟨?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, C, ?_, ?_, ?_, ?_⟩
      · unfold Common
        rv_closeT
      all_goals try simp only [Tactic.rf]
      · exact hcur
      · exact hx20
      · rw [hnw]; omega
      · exact hx20a
      · exact hn0
      · rw [hE, MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), toNat_add_ofNat (by omega)]
        omega
      · rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), rd5 _ 112 rfl (by omega) (by omega), hC0]
      · rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), rd5 _ 104 rfl (by omega) (by omega), hC8]
      · rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), rd5 _ 96 rfl (by omega) (by omega), hC16]
      · exact grp_keep hG5 (elemEq_of_keep (by omega) fun a h1 h2 =>
          MachineState.getMem_setMem_ne (ne_of_toNat (by omega))) (by rw [hnw])

set_option rv_sym.heap true in
/-- **`group_by_word` is total**, with 112 bytes of stack beyond its callees'. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needR needS needU needK needF needH : Nat} (hn : 112 ≤ need) (hnA : 112 + needA ≤ need)
    (hnR : 112 + needR ≤ need) (hnS : 112 + needS ≤ need) (hnU : 112 + needU ≤ need) (hnK : 112 + needK ≤ need)
    (hnF : 112 + needF ≤ need) (hnH : 112 + needH ≤ need)
    (hal : AllocSpecT env p L.alloc.idx needA) (hdr : DoReserveSpecT env p L.doReserveAndHandleGlobal.idx needR)
    (hcs : CountingSortPairsT.SpecT env p L.countingSortTU64U16EGroupByWordClosure2.idx needS)
    (hgu : GrowOneSpecT env 2 2 p L.rawVecU16_GrowOne.idx needU)
    (hgk : GrowOneSpecT env Layouts.KVecU16.byteAlign Layouts.KVecU16.byteSize p L.rawVecTKVecU16E_GrowOne.idx needK)
    (hpf : Aborts env p L.panicNounwindFmt.idx needF) (hhe : Aborts env p L.handleError.idx needH) :
    SpecT env p i need := by
  rv_autoT hp stop [34] with [hL]
  have hlay := env.layout
  have hown : env.Owned m top (regs .x10) 24 := ⟨by rw [← hpre_2]; exact hpre_6, hpre_7⟩
  have hB : Blk env m regs := by
    rcases hpre_10 with h | ⟨h1, h2, h3⟩
    · exact .inl h
    · unfold Env.Live at h2; exact .inr ⟨h1, by omega, h3⟩
  have h336 := retPart hp hL hn hk hpre_3 hpre_12 hpre_11 hown hpre_8 hpre_9
  have h266 := loopC hp hL hn hnA hnU hnK hnF hal hgu hgk hpf hstop hpre_3 hpre_5 hpre_12 hpre_11 h336
  have hAS := afterSorts hp hL hn hpre_3 hpre_5 hpre_12 hpre_11 h266 h336
  have hS2 := sorts2 hp hL hn hnS hcs hstop hpre_3 hpre_5 hpre_12 hpre_11 hAS
  have hS1 := sorts1 hp hL hn hnS hcs hstop hpre_3 hpre_5 hpre_12 hpre_11 hS2
  have hLB := loopB hp hL hn hnR hdr hstop hpre_3 hpre_5 hpre_12 hpre_11 hB hS1
  have hLA := loopA hp hL hn hnA hnH hal hhe hstop hpre_3 hpre_5 hpre_12 hpre_11 hB hS1 hLB
  obtain ⟨hF0, hS0, hn0, hsl0, hc0⟩ := saved_ok (out := SretVecOut regs m) (top := top) (ret := ret) (regs := regs)
    (by omega) hpre_5 hpre_4
  simp only [saved] at hF0 hS0 hn0 hsl0 hc0
  have h8 : regs .x12 <<< 3 = BitVec.ofNat 64 (8 * (regs .x12).toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
    rcases hB with h | ⟨-, h2, -⟩ <;> omega
  refine hLA (regs .x12).toNat _ _ ⟨⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩, rfl, rfl, h8, rfl, le_rfl⟩
  · exact hsl0
  · exact hF0
  · exact hS0
  · exact hc0

end Rv64mc.Proof.Bytecode.GroupByWordT

/-- info: 'Rv64mc.Proof.Bytecode.GroupByWordT.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bytecode.GroupByWordT.total
