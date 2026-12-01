/-
  Rv64mc.Proof.Bytecode.BlockMembersT

  `block_members(block)` is total (`total`): called with the result's slot (`a0`) and the block (`a1`, `a2` words), it
  returns a `Vec<(K, Vec<u16>)>` (`MembersReprT.MembersVecT`) whose buffer is fresh unless empty
  (`GroupByWordT.PostT`), or the run ends with the guest's abort (`AbortStop`) where `group_by_word`, `alloc`,
  `Vec<usize>::reserve`, `counting_sort`, a bounds check or `handle_error` does. A safety-only contract (no partial
  spec): the groups' order is not stated.

  The entry groups the block (`group_by_word`, its result in the frame), allocates the order's block and reserves it
  (`(0..members.len()).collect()`), then writes the indices (`BlockMembersSortT.loop41`); the sort, the result's block
  and the placing loop are `BlockMembersSortT.part46` and `BlockMembersPartsT`'s.

  ## Main results

  * `total`
-/

import Rv64mc.Proof.Bytecode.BlockMembersSortT

namespace Rv64mc.Proof.Bytecode.BlockMembersT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Runtime.AllocT (AllocSpecT)
open Rv64mc.Proof.Runtime.ReserveT (ReserveSpecT)
open Rv64mc.Proof.Runtime.SavedT (SlotsIn slots_le)
open Rv64mc.Proof.Bytecode.MembersReprT (ElemT MembersT MembersVecT)
open Rv64mc.Proof.Bytecode.GroupByWordT (PostT ne_of_toNat toNat_neg)
open Rv64mc.Gen.Verifier.Bytecode.BlockMembers (Link tmpl)

/-- The prologue's seven saved words over `m`. -/
def saved7 (m : MachineState) (top ret : Word) (regs : Reg → Word) : MachineState :=
  ((((((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64) (regs .x8)).setMem
    (top + 18446744073709551592#64) (regs .x9)).setMem (top + 18446744073709551584#64) (regs .x18)).setMem
    (top + 18446744073709551576#64) (regs .x19)).setMem (top + 18446744073709551568#64) (regs .x20)).setMem
    (top + 18446744073709551560#64) (regs .x21)

/-- The prologue's stores: `Mem` from the entry, `NEXT` kept. -/
theorem saved7_ok {env : Env} {m : MachineState} {top ret : Word} {regs : Reg → Word}
    (hlim : env.stackLimit.toNat + 128 ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hS : env.Static m) :
    Mem env ret top regs m (saved7 m top ret regs) ∧ env.next (saved7 m top ret regs) = env.next m := by
  have es : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → k ≤ 128 → (top + c).toNat = top.toNat - k :=
    fun c k hc hk => toNat_neg hc (by omega)
  have e1 := es 18446744073709551608#64 8 rfl (by omega)
  have e2 := es 18446744073709551600#64 16 rfl (by omega)
  have e3 := es 18446744073709551592#64 24 rfl (by omega)
  have e4 := es 18446744073709551584#64 32 rfl (by omega)
  have e5 := es 18446744073709551576#64 40 rfl (by omega)
  have e6 := es 18446744073709551568#64 48 rfl (by omega)
  have e7 := es 18446744073709551560#64 56 rfl (by omega)
  refine ⟨⟨?_, by simp only [saved7, MachineState.code_setMem], ?_, ?_⟩, ?_⟩
  · simp only [saved7]
    repeat (first | exact Env.Frame.refl hnx | refine Tactic.frame_slot ?_ (by omega) (by omega))
  · simp only [saved7]
    repeat (first | exact hS | refine Env.static_setMem_stack ?_ (by omega))
  · simp only [saved7, Runtime.SavedT.Saved]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;>
      repeat (first | rw [MachineState.getMem_setMem_eq] | rw [MachineState.getMem_setMem_ne (fun h => by
        have h' := congrArg BitVec.toNat h
        simp only [e1, e2, e3, e4, e5, e6, e7] at h'; omega)])
  · simp only [saved7]
    repeat rw [Env.next_setMem_stack (by omega)]

/-- **The order's header `(C, P, 0)` stored at `top - 104`**: `Mem` and `NEXT` kept, the header read back, every
    other word kept. -/
theorem hdr_ok {env : Env} {m X : MachineState} {top ret C P : Word} {regs : Reg → Word}
    (hM : Mem env ret top regs m X) (hlim : env.stackLimit.toNat + 128 ≤ top.toNat) :
    Mem env ret top regs m (((X.setMem (top + 18446744073709551512#64) C).setMem (top + 18446744073709551520#64)
      P).setMem (top + 18446744073709551528#64) 0#64) ∧
    env.next (((X.setMem (top + 18446744073709551512#64) C).setMem (top + 18446744073709551520#64) P).setMem
      (top + 18446744073709551528#64) 0#64) = env.next X ∧
    MachineState.getMem (((X.setMem (top + 18446744073709551512#64) C).setMem (top + 18446744073709551520#64)
      P).setMem (top + 18446744073709551528#64) 0#64) (rvCapAt (top + 18446744073709551512#64)) = C ∧
    MachineState.getMem (((X.setMem (top + 18446744073709551512#64) C).setMem (top + 18446744073709551520#64)
      P).setMem (top + 18446744073709551528#64) 0#64) (rvPtrAt (top + 18446744073709551512#64)) = P ∧
    vecLen (((X.setMem (top + 18446744073709551512#64) C).setMem (top + 18446744073709551520#64) P).setMem
      (top + 18446744073709551528#64) 0#64) (top + 18446744073709551512#64) = 0#64 ∧
    ∀ a : Word, a.toNat < top.toNat - 104 ∨ top.toNat - 80 ≤ a.toNat →
      MachineState.getMem (((X.setMem (top + 18446744073709551512#64) C).setMem (top + 18446744073709551520#64)
        P).setMem (top + 18446744073709551528#64) 0#64) a = X.getMem a := by
  have t104 := toNat_neg (t := top) (c := 18446744073709551512#64) (k := 104) rfl (by omega)
  have t96 := toNat_neg (t := top) (c := 18446744073709551520#64) (k := 96) rfl (by omega)
  have t88 := toNat_neg (t := top) (c := 18446744073709551528#64) (k := 88) rfl (by omega)
  obtain ⟨M1, n1⟩ := hM.slot (K := 56) (F := 128) (a := top + 18446744073709551512#64) (v := C) slots hlim
    (by omega) (by omega)
  obtain ⟨M2, n2⟩ := M1.slot (K := 56) (F := 128) (a := top + 18446744073709551520#64) (v := P) slots hlim
    (by omega) (by omega)
  obtain ⟨M3, n3⟩ := M2.slot (K := 56) (F := 128) (a := top + 18446744073709551528#64) (v := 0#64) slots hlim
    (by omega) (by omega)
  obtain ⟨c1, c2, -, -, c5⟩ := Runtime.SavedT.hdr_at top 18446744073709551512#64
    (((X.setMem (top + 18446744073709551512#64) C).setMem (top + 18446744073709551520#64) P).setMem
      (top + 18446744073709551528#64) 0#64)
  have e8 : (18446744073709551512#64 + 8#64 : Word) = 18446744073709551520#64 := rfl
  have e16 : (18446744073709551512#64 + 16#64 : Word) = 18446744073709551528#64 := rfl
  refine ⟨M3, by rw [n3, n2, n1], ?_, ?_, by rw [c5, e16]; exact MachineState.getMem_setMem_eq, fun a ha => ?_⟩
  · rw [c1, MachineState.getMem_setMem_ne (ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
  · rw [c2, e8, MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_ne (ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (ne_of_toNat (by omega))]

set_option rv_sym.heap true in
/-- **`block_members` is total**, with 128 bytes of stack beyond its callees'. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needG needA needR needS needP needH : Nat} (hn : 128 ≤ need) (hnG : 128 + needG ≤ need)
    (hnA : 128 + needA ≤ need) (hnR : 128 + needR ≤ need) (hnS : 128 + needS ≤ need) (hnP : 128 + needP ≤ need)
    (hnH : 128 + needH ≤ need)
    (hgw : GroupByWordT.SpecT env p L.groupByWord.idx needG) (hal : AllocSpecT env p L.alloc.idx needA)
    (hrs : ReserveSpecT env 8 8 p L.reserve.idx needR)
    (hcs : CountingSortUsizeT.SpecT env p L.countingSortUsizeBlockMembersClosure0.idx needS)
    (hpb : Aborts env p L.panicBoundsCheck.idx needP) (hhe : Aborts env p L.handleError.idx needH) :
    SpecT env p i need := by
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  rv_autoT hp stop [82, 92] with [hL] using [hgw, hal', hhe, hrs]
  all_goals
    have hlay := env.layout
    have hlim : env.stackLimit.toNat + 128 ≤ top.toNat := by omega
    obtain ⟨hM0, hn0⟩ := saved7_ok (ret := ret) (regs := regs) hlim hpre_5 hpre_4
    simp only [saved7] at hM0 hn0
    have t128 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := toNat_neg rfl (by omega)
    obtain ⟨hM1, -⟩ := hM0.call_at (K := 56) (F := 128) slots (by omega) hlim t128 hret1_14
      (fun a ha => by
        change (top + 18446744073709551488#64).toNat ≤ a.toNat ∧
          a.toNat < (top + 18446744073709551488#64).toNat + 24 at ha
        omega)
      keep1_1 hret1_24 hret1_15
    obtain ⟨c1, c2, c3, c4, c5⟩ := Runtime.SavedT.hdr_at top 18446744073709551488#64 m1
    have e8 : (18446744073709551488#64 + 8#64 : Word) = 18446744073709551496#64 := rfl
    have e16 : (18446744073709551488#64 + 16#64 : Word) = 18446744073709551504#64 := rfl
    simp only [c1, c2, c3, c4, c5, e8, e16] at hret1_19 hret1_21 hret1_22 hret1_23
    have hge := hpre_12.next_ge
    have hW1 := hpre_12.heapEnd_le
    have hnm1 : (env.next m).toNat ≤ (env.next m1).toNat := by rw [← hn0]; exact hret1_14.1
    have hN63 : (MachineState.getMem m1 (top + 18446744073709551504#64)).toNat * 32 < 2 ^ 63 := by
      simp only [c1] at hret1_20; omega
    have hBf : (MachineState.getMem m1 (top + 18446744073709551504#64)).toNat = 0 ∨
        ((env.next m).toNat ≤ (MachineState.getMem m1 (top + 18446744073709551496#64)).toNat ∧
          (MachineState.getMem m1 (top + 18446744073709551496#64)).toNat % 8 = 0 ∧
          (MachineState.getMem m1 (top + 18446744073709551496#64)).toNat +
            32 * (MachineState.getMem m1 (top + 18446744073709551504#64)).toNat ≤ (env.next m1).toNat) := by
      rcases Nat.eq_zero_or_pos (MachineState.getMem m1 (top + 18446744073709551504#64)).toNat with h | h
      · exact .inl h
      · obtain ⟨-, -, h8⟩ := hret1_19.resolve_left (by omega)
        obtain ⟨f1, f2⟩ := hret1_23.resolve_left (by omega)
        exact .inr ⟨by rw [← hn0]; exact f1, h8, by omega⟩
    have hmB1 : MembersT env m1 (MachineState.getMem m1 (top + 18446744073709551496#64))
        (MachineState.getMem m1 (top + 18446744073709551504#64)).toNat := hret1_22
    have hblk : (regs .x12).toNat < 2 ^ 58 := by
      rcases hpre_10 with h | ⟨-, h, -⟩
      · omega
      · unfold Env.Live at h; omega
    have hown : env.Owned m top (regs .x10) 24 := ⟨by rw [← hpre_2]; exact hpre_6, hpre_7⟩
    have h206 := fun R M (hc : Common env m top ret regs R M) (h12 : R .x12 = 0#64) (h13 : R .x13 = 0#64) =>
      retPart hp hL hn hk hpre_3 hpre_12 hpre_11 hown hpre_8 hpre_9 R M hc h12 rfl h13 (le_refl _) (by simp)
        (.inl rfl) (.inl rfl) MembersT.zero
    have h166 := fun (B N : Word) k R M (h : LInv83 env m top ret regs B N
        (M.getMem (top + 18446744073709551520#64)) (R .x10) k R M) =>
      loop83 (B := B) (N := N) hp hL hn hnP hpb hstop hpre_3 hpre_12 hpre_11
        (fun R' M' hc h12 h10 h13 hmem h63 hP0 hP8 hPn =>
          retPart hp hL hn hk hpre_3 hpre_12 hpre_11 hown hpre_8 hpre_9 R' M' hc h12 h10 h13 (le_refl _) h63
            (.inr ⟨by omega, by unfold Env.Live; omega, hP8⟩) (.inr ⟨hP0, by omega⟩) hmem) k R M h
    have h92 := fun (B N O0 : Word) => part46 (B := B) (N := N) (O0 := O0) hp hL hn hnA hnS hnH hal hcs hhe hstop
      hpre_3 hpre_12 hpre_11 hblk (h166 B N) h206
    have h82 := fun (B N O0 : Word) => loop41 (B := B) (N := N) (O0 := O0) hp hL hn hpre_3 hpre_12 (h92 B N O0)
  -- no groups: the order's header `(0, 8, 0)`
  all_goals
    have hcY := (hdr_ok (X := m1) (C := 0#64) (P := 8#64) hM1 hlim).2.2.1
  · simp only [Tactic.rf_set_x1, Tactic.rf_get_x10, hcY]; exact .inl rfl
  · simp only [Tactic.rf_set_x1, Tactic.rf_get_x10, hcY]; simp
  · simp only [Tactic.rf_set_x1, Tactic.rf_get_x10, hcY]; exact .inl rfl
  · simp only [Tactic.rf_set_x1, Tactic.rf_get_x10, hcY]; simp
  all_goals
    have t104 := toNat_neg (t := top) (c := 18446744073709551512#64) (k := 104) rfl (by omega)
    have t120 := toNat_neg (t := top) (c := 18446744073709551496#64) (k := 120) rfl (by omega)
    have g := Runtime.SavedT.hdr_at top 18446744073709551512#64
    have g1 := (g m1).1
    have g2 := (g m1).2.1
    have g96 : (top + (18446744073709551512#64 + 8#64)).toNat = top.toNat - 96 :=
      toNat_neg (t := top) (c := 18446744073709551520#64) (k := 96) rfl (by omega)
    have hgo : ∀ a : Word, (a = rvCapAt (top + 18446744073709551512#64) ∨
        a = rvPtrAt (top + 18446744073709551512#64)) → a.toNat = top.toNat - 104 ∨ a.toNat = top.toNat - 96 := by
      rintro a (rfl | rfl)
      · rw [g1]; exact .inl t104
      · rw [g2]; exact .inr g96
  · -- no groups: the sort
    obtain ⟨hMY, hnY, hcY, hpY, hlY, hkY⟩ := hdr_ok (X := m1) (C := 0#64) (P := 8#64) hM1 hlim
    obtain ⟨hM2, -⟩ := hMY.call_at (K := 56) (F := 128) slots (by omega) hlim t128 hret2_14
      (fun a ha => by
        simp only [GrowOut, Tactic.rf_set_x1, Tactic.rf_get_x10] at ha
        have := hgo a ha; omega)
      keep2_1 hret2_25 hret2_15
    have hl2 : MachineState.getMem m2 (top + 18446744073709551528#64) = 0#64 := by
      rw [← hlY, ← hret2_16, (g m2).2.2.2.2]; rfl
    have hB2 : MachineState.getMem m2 (top + 18446744073709551496#64) =
        MachineState.getMem m1 (top + 18446744073709551496#64) := by
      rw [keep2_1 _ (BitVec.le_def.2 (by omega)) (fun ha => by
        simp only [GrowOut, Tactic.rf_set_x1, Tactic.rf_get_x10] at ha
        have := hgo _ ha; omega), hkY _ (.inl (by omega))]
    exact h92 _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM2⟩ rfl rfl rfl
      (by
        show MachineState.getMem m2 (top + 18446744073709551528#64) =
          MachineState.getMem m1 (top + 18446744073709551504#64)
        rw [hl2, hc]) hB2 (.inl (by rw [hc]; rfl)) hN63
      (.inl (by rw [hc]; rfl)) (by rw [hc]; exact MembersT.zero)
  · exact absurd hc_1 hc
  -- groups: the order's block
  all_goals
    have hsh : (MachineState.getMem m1 (top + 18446744073709551504#64) <<< 3).toNat =
        8 * (MachineState.getMem m1 (top + 18446744073709551504#64)).toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  · rw [hsh]; omega
  all_goals
    obtain ⟨hM3, -⟩ := hM1.call_below (K := 56) (F := 128) slots (by omega) hlim t128 hret3_14 keep3_1 hret3_19
      hret3_15
    obtain ⟨hMY, hnY, hcY, hpY, hlY, hkY⟩ := hdr_ok (X := m3) (C := MachineState.getMem m1
      (top + 18446744073709551504#64)) (P := r3 .x10) hM3 hlim
    have hP1 := hret3_16
    have hP2 := hret3_18
    rw [hsh] at hP2
  · simp only [Tactic.rf_set_x1, Tactic.rf_get_x10, hcY, hpY]
    exact .inr (by unfold Env.Live; rw [hnY]; omega)
  · simp only [Tactic.rf_set_x1, Tactic.rf_get_x10, hcY]; omega
  · simp only [Tactic.rf_set_x1, Tactic.rf_get_x10, hcY, hpY]
    exact .inr ⟨by omega, by unfold Env.Live; rw [hnY]; omega, hret3_17⟩
  · simp only [Tactic.rf_set_x1, Tactic.rf_get_x10, hcY]; omega
  · exact absurd hc hc_1
  · -- the order's indices
    have hN0 : (MachineState.getMem m1 (top + 18446744073709551504#64)).toNat ≠ 0 :=
      fun h => hc (BitVec.eq_of_toNat_eq h)
    obtain ⟨hB0, hB8, hBn⟩ := hBf.resolve_left hN0
    obtain ⟨hM4, -⟩ := hMY.call_at (K := 56) (F := 128) slots (by omega) hlim t128 hret4_14
      (fun a ha => by
        simp only [GrowOut, Tactic.rf_set_x1, Tactic.rf_get_x10] at ha
        have := hgo a ha; omega)
      keep4_1 hret4_25 hret4_15
    rw [g1] at hcY
    rw [g2] at hpY
    rw [(g _).2.2.1, hcY, hlY] at hret4_17
    obtain ⟨-, hp4⟩ := hret4_17 (by simp)
    rw [(g m4).2.2.2.1, (g _).2.2.2.1, hpY] at hp4
    rw [hlY, (g m4).2.2.2.2] at hret4_16
    have nGO : ∀ a : Word, ¬ (a.toNat = top.toNat - 104 ∨ a.toNat = top.toNat - 96) →
        ¬ GrowOut (updReg (Tactic.rf (r3 .x0) L.s3.hi (top + 18446744073709551488#64) (r3 .x3) (r3 .x4) (r3 .x5)
          (r3 .x6) (r3 .x7) (regs .x10) (MachineState.getMem m1 (top + 18446744073709551504#64))
          (top + 18446744073709551512#64) (MachineState.getMem m1 (top + 18446744073709551504#64)) (r3 .x12)
          (r3 .x13) (r3 .x14) (r3 .x15) (r3 .x16) (r3 .x17)
          (MachineState.getMem m1 (top + 18446744073709551504#64) <<< 3) (regs .x12) (regs .x20) (regs .x21)
          (regs .x22) (regs .x23) (regs .x24) (regs .x25) (regs .x26) (regs .x27) (r3 .x28) (r3 .x29) (r3 .x30)
          (r3 .x31)) .x1 (L.base + 136#64)) (((MachineState.setMem m3 (top + 18446744073709551512#64)
          (MachineState.getMem m1 (top + 18446744073709551504#64))).setMem (top + 18446744073709551520#64)
          (r3 .x10)).setMem (top + 18446744073709551528#64) 0#64) a := fun a h ha => by
      simp only [GrowOut, Tactic.rf_set_x1, Tactic.rf_get_x10] at ha
      exact h (hgo a ha)
    have hnm3 := hret3_14.1
    have hnm4 := hret4_14.1
    rw [hnY] at hnm4
    have hB4 : MachineState.getMem m4 (top + 18446744073709551496#64) =
        MachineState.getMem m1 (top + 18446744073709551496#64) := by
      rw [keep4_1 (top + 18446744073709551496#64) (BitVec.le_def.2 (by omega)) (nGO _ (by omega)),
        hkY _ (.inl (by omega)), keep3_1 (top + 18446744073709551496#64) (BitVec.le_def.2 (by omega))]
    have hmB4 : MembersT env m4 (MachineState.getMem m1 (top + 18446744073709551496#64))
        (MachineState.getMem m1 (top + 18446744073709551504#64)).toNat :=
      hmB1.keep (fun b hb => by
        unfold InRange at hb
        have := hret1_14.2.1
        rw [keep4_2 b (.inl (by rw [hnY]; omega)) (nGO _ (by omega)), hkY _ (.inl (by omega)),
          keep3_2 b (.inl (by omega))]) (by omega) (by omega)
    refine h82 (MachineState.getMem m1 (top + 18446744073709551496#64))
      (MachineState.getMem m1 (top + 18446744073709551504#64)) (r3 .x10)
      ((MachineState.getMem m1 (top + 18446744073709551504#64)).toNat - 1) _ _
      ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM4⟩, rfl, rfl, hp4, ?_, hB4, hN63, hB0, hB8, by omega, hret3_17,
        by omega, hmB4, 0, by omega, rfl, ?_⟩
    · show MachineState.getMem m1 _ + MachineState.getMem m4 (top + 18446744073709551528#64) = _
      rw [show MachineState.getMem m4 (top + 18446744073709551528#64) = 0#64 from hret4_16, BitVec.add_zero]
    · show (MachineState.getMem m4 (top + 18446744073709551520#64) +
        MachineState.getMem m4 (top + 18446744073709551528#64) <<< 3).toNat = _
      rw [show MachineState.getMem m4 (top + 18446744073709551528#64) = 0#64 from hret4_16,
        show MachineState.getMem m4 (top + 18446744073709551520#64) = r3 .x10 from hp4]
      simp

end Rv64mc.Proof.Bytecode.BlockMembersT

/-- info: 'Rv64mc.Proof.Bytecode.BlockMembersT.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bytecode.BlockMembersT.total
