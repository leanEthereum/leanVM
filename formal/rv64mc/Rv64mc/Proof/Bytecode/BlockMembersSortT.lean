/-
  Rv64mc.Proof.Bytecode.BlockMembersSortT

  `block_members`' sort and the result's allocation (`part46`, from instruction 92, label 46): the order sorted by
  `counting_sort::<usize, block_members::{closure#0}>` (its result over the order's header in the frame), the
  result's size checked, its block allocated, then the placing loop (`BlockMembersPartsT.loop83`) or, with no groups,
  the empty result (`retPart`).

  ## Main results

  * `part46`
-/

import Rv64mc.Proof.Bytecode.BlockMembersPartsT

namespace Rv64mc.Proof.Bytecode.BlockMembersT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Runtime.AllocT (AllocSpecT)
open Rv64mc.Proof.Runtime.CloneT (ClonePostT)
open Rv64mc.Proof.Runtime.SavedT (SlotsIn slots_le)
open Rv64mc.Proof.Bytecode.MembersReprT (ElemT MembersT MembersVecT)
open Rv64mc.Proof.Bytecode.GroupByWordT (PostT ne_of_toNat toNat_neg)
open Rv64mc.Gen.Verifier.Bytecode.BlockMembers (Link tmpl)

set_option rv_sym.heap true in
/-- **The sort and the result's block**, from instruction 92 (label 46) to the placing loop or the return. -/
theorem part46 {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needS needH : Nat} (hn : 128 ≤ need) (hnA : 128 + needA ≤ need)
    (hnS : 128 + needS ≤ need) (hnH : 128 + needH ≤ need)
    (hal : AllocSpecT env p L.alloc.idx needA)
    (hcs : CountingSortUsizeT.SpecT env p L.countingSortUsizeBlockMembersClosure0.idx needS)
    (hhe : Aborts env p L.handleError.idx needH)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hblk : (regs .x12).toNat < 2 ^ 58) {B N O0 : Word}
    (h166 : ∀ k R M, LInv83 env m top ret regs B N (M.getMem (top + 18446744073709551520#64))
      (R .x10) k R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 166, ret, top⟩ :: rest, R, M⟩)
    (h206 : ∀ R M, Common env m top ret regs R M → R .x12 = 0#64 → R .x13 = 0#64 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 206, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, Common env m top ret regs R M → R .x9 = N → R .x19 = regs .x12 → R .x11 = O0 → R .x12 = N →
      M.getMem (top + 18446744073709551496#64) = B → BufT env M N O0 8 → N.toNat * 32 < 2 ^ 63 →
      (N.toNat = 0 ∨ ((env.next m).toNat ≤ B.toNat ∧ B.toNat % 8 = 0 ∧
        B.toNat + 32 * N.toNat ≤ (env.next M).toNat)) → MembersT env M B N.toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 92, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hcom h9 h19 h11 h12 hB hO hN63 hBf hmB
  have hlay := env.layout
  obtain ⟨-, -, -, -, -, -, -, -, hMem⟩ := id hcom
  have hnM := hMem.1.2.1
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hnm := hMem.1.1
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  have hI := And.intro hcom (And.intro h9 (And.intro h19 (And.intro h11 (And.intro h12 hB))))
  rv_introT hI
  rv_symT hp stop [166, 206] with [hL] using [hcs, hal', hhe]
  all_goals
    have t128 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := toNat_neg rfl (by omega)
    have t104 : (top + 18446744073709551512#64).toNat = top.toNat - 104 := toNat_neg rfl (by omega)
    obtain ⟨hM1, -⟩ := hMem.call_at (K := 56) (F := 128) slots (by omega) (by omega) t128 hret1_14
      (fun a ha => by
        change (top + 18446744073709551512#64).toNat ≤ a.toNat ∧
          a.toNat < (top + 18446744073709551512#64).toNat + 24 at ha
        omega)
      keep1_1 hret1_24 hret1_15
    have hlen : MachineState.getMem m1 (top + 18446744073709551528#64) = N := by
      rw [← hret1_22, (Runtime.SavedT.hdr_at _ _ _).2.2.2.2]; rfl
    have hsh : (N <<< 5).toNat = 32 * N.toNat := by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    have hmB1 : MembersT env m1 B N.toNat := hmB.keep (fun a ha => keep1_2 a (.inl (by
        unfold InRange at ha; rcases hBf with h | h <;> omega)) (fun ho => by
        change (top + 18446744073709551512#64).toNat ≤ a.toNat ∧
          a.toNat < (top + 18446744073709551512#64).toNat + 24 at ho
        unfold InRange at ha; rcases hBf with h | h <;> omega))
      (by rcases hBf with h | h <;> omega) hret1_14.1
  · -- no groups: the empty result
    exact h206 _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM1⟩ rfl rfl
  · -- the size `0` with a group: impossible
    rw [hlen] at hc hc_2
    exact absurd (by rw [← hsh, hc_2]; rfl : 32 * N.toNat = 0) (fun h => hc (BitVec.eq_of_toNat_eq (by simp; omega)))
  · rw [hlen, hsh]; omega
  all_goals
    obtain ⟨hM2, -⟩ := hM1.call_below (K := 56) (F := 128) slots (by omega) (by omega) t128 hret2_14 keep2_1
      hret2_19 hret2_15
  · -- the placing loop from its first item
    rw [hlen] at hc hret2_18
    rw [hsh] at hret2_18
    have hN0 : N.toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq (by simp; omega))
    obtain ⟨hB0, hB8, hBn⟩ := hBf.resolve_left hN0
    obtain ⟨c1, c2, c3, c4, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551512#64 m1
    have e520 : (18446744073709551512#64 + 8#64 : Word) = 18446744073709551520#64 := rfl
    rw [c1, c2, e520] at hret1_19
    rw [c3, hret1_22] at hret1_21
    have hOf := hret1_23.resolve_left hN0
    rw [c4, e520] at hOf
    obtain ⟨hOf1, hOf2⟩ := hOf
    obtain ⟨-, -, hO8⟩ := hret1_19.resolve_left (by omega)
    have hO1 : MachineState.getMem m2 (top + 18446744073709551520#64) =
        MachineState.getMem m1 (top + 18446744073709551520#64) :=
      keep2_1 _ (BitVec.le_def.2 (by rw [t128, toNat_neg (k := 96) rfl (by omega)]; omega))
    have hmB2 : MembersT env m2 B N.toNat := hmB1.keep (fun a ha => keep2_2 a (.inl (by
        unfold InRange at ha; have := hret1_14.1; omega)))
      (by omega) hret2_14.1
    refine h166 (N.toNat - 1) _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM2⟩, rfl, hB, rfl, hlen, rfl, ?_, hN63,
      hB0, hB8, ?_, ?_, ?_, hret2_17, by show (r2 .x10).toNat + 32 * N.toNat ≤ _; omega, hmB2, 0, by omega, rfl, ?_,
      ?_, MembersT.zero⟩
    · show MachineState.getMem m1 _ <<< 3 = _
      rw [hlen]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; omega
    · rw [hO1]; omega
    · rw [hO1]; exact hO8
    · show _ ≤ (r2 .x10).toNat
      rw [hO1]; omega
    · show (MachineState.getMem m1 _).toNat = _
      rw [hO1]; omega
    · show (r2 .x10 + 8#64).toNat = (r2 .x10).toNat + 8 + 32 * 0
      rw [toNat_add_ofNat (by omega)]
  · -- the empty result, after the allocation
    rw [hlen] at hc
    exact h206 _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM2⟩ (by show MachineState.getMem m1 _ = _; rw [hlen, hc])
      rfl

/-- The order's head (instruction 82, label 41) with `k + 1` indices left, `j` written: `x10` at the order's word `j`,
    `x13` holding `j`; the groups (`B`, `N` of them) and the order's block (`O0`, `N` words, fresh since the entry)
    one after the other below `NEXT`. -/
def LInv41 (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (B N O0 : Word) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  Common env m top ret regs R M ∧ R .x9 = N ∧ R .x19 = regs .x12 ∧ R .x11 = O0 ∧ R .x12 = N ∧
    M.getMem (top + 18446744073709551496#64) = B ∧ N.toNat * 32 < 2 ^ 63 ∧ (env.next m).toNat ≤ B.toNat ∧
    B.toNat % 8 = 0 ∧ B.toNat + 32 * N.toNat ≤ O0.toNat ∧ O0.toNat % 8 = 0 ∧
    O0.toNat + 8 * N.toNat ≤ (env.next M).toNat ∧ MembersT env M B N.toNat ∧
    ∃ j, j + k + 1 = N.toNat ∧ (R .x13).toNat = j ∧ (R .x10).toNat = O0.toNat + 8 * j

set_option rv_sym.heap true in
/-- **The order's indices** `0, 1, …` written, from the head to instruction 92 (label 46). -/
theorem loop41 {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {need : Nat} (hn : 128 ≤ need)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) {B N O0 : Word}
    (h92 : ∀ R M, Common env m top ret regs R M → R .x9 = N → R .x19 = regs .x12 → R .x11 = O0 → R .x12 = N →
      M.getMem (top + 18446744073709551496#64) = B → BufT env M N O0 8 → N.toNat * 32 < 2 ^ 63 →
      (N.toNat = 0 ∨ ((env.next m).toNat ≤ B.toNat ∧ B.toNat % 8 = 0 ∧
        B.toNat + 32 * N.toNat ≤ (env.next M).toNat)) → MembersT env M B N.toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 92, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, LInv41 env m top ret regs B N O0 k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 82, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (LInv41 env m top ret regs B N O0) fun k R M hI ih => ?_
  have hlay := env.layout
  obtain ⟨hcom, h9, h19, h11, h12, hB, hN63, hB0, hB8, hBO, hO8, hOn, hmB, j, hj, hx13, hx10⟩ := id hI
  obtain ⟨-, -, -, -, -, -, -, -, hMem⟩ := id hcom
  have hnM := hMem.1.2.1
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hnm := hMem.1.1
  obtain ⟨hM', hnx⟩ := hMem.fresh (a := R .x10) (v := R .x13) slots (by omega) (by omega) (by omega)
  have hmB' : MembersT env (M.setMem (R .x10) (R .x13)) B N.toNat :=
    hmB.keep (Keeps.setMem fun h => by unfold InRange at h; omega) (by omega) (by rw [hnx])
  have hI' := And.intro hcom (And.intro h9 (And.intro h19 (And.intro h11 (And.intro h12 hB))))
  clear hI
  rv_introT hI'
  rv_symT hp stop [82, 92] with [_hL]
  · -- back to the head
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact hc (BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega)]; omega))
    refine ih (k - 1) _ _ (by omega) ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM'⟩, rfl, rfl, rfl, rfl, ?_, hN63,
      hB0, hB8, hBO, hO8, by rw [hnx]; exact hOn, hmB', j + 1, by omega, ?_, ?_⟩
    · rw [MachineState.getMem_setMem_ne (ne_of_toNat (by rw [toNat_neg (k := 120) rfl (by omega)]; omega))]; exact hB
    · show (R .x13 + 1#64).toNat = j + 1
      rw [toNat_add_ofNat (by omega)]; omega
    · show (R .x10 + 8#64).toNat = _
      rw [toNat_add_ofNat (by omega)]; omega
  · -- past the last index
    exact h92 _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM'⟩ rfl rfl rfl rfl
      (by rw [MachineState.getMem_setMem_ne (ne_of_toNat (by rw [toNat_neg (k := 120) rfl (by omega)]; omega))]
          exact hB)
      (.inr ⟨by omega, by unfold Env.Live; rw [hnx]; omega, hO8⟩) hN63 (.inr ⟨hB0, hB8, by rw [hnx]; omega⟩) hmB'

end Rv64mc.Proof.Bytecode.BlockMembersT
