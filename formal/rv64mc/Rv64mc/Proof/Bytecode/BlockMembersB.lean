/-
  Rv64mc.Proof.Bytecode.BlockMembersB

  `block_members(block)` never aborts (`total`, `SpecB`), under `PreB` (`Fits` of `bmBudget`, the block at most
  `2^14` words), chained from the entry as `BlockMembersT.total` chains its parts: `group_by_word` under its `PreB`
  with its groups fresh and nonempty (`GroupByWordB.PostF`), the order's block (`alloc` under `Fits`) and `reserve`
  (no grow: the capacity is the length asked), the order's indices (`loop41B`), then `part46B`. Its precondition at a
  lower heap end (`preB_lower`) gives the heap use (`HoldsT.within`).

  ## Main results

  * `total`, `preB_lower`
-/

import Rv64mc.Proof.Bytecode.BlockMembersSortB
import Rv64mc.Proof.Runtime.ReserveB

namespace Rv64mc.Proof.Bytecode.BlockMembersB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Runtime.AllocB (allocBudget)
open Rv64mc.Proof.Runtime.SavedT (SlotsIn slots_le)
open Rv64mc.Proof.Bytecode.MembersReprT (ElemT MembersT MembersVecT)
open Rv64mc.Proof.Bytecode.GroupByWordT (PostT ne_of_toNat toNat_neg)
open Rv64mc.Proof.Bytecode.BlockMembersT (PreT Mem Common slots LInv83 LInv41 saved7 saved7_ok hdr_ok)
open Rv64mc.Gen.Verifier.Bytecode.BlockMembers (Link tmpl)

/-- The heap left after `group_by_word`: `bmBudget` less `gbBudget`. -/
theorem rem_fit {a b c n : Nat} (h1 : b ≤ a + (2000 * n + 25000)) (h2 : a + (2100 * n + 25200) ≤ c) :
    b + (100 * n + 200) ≤ c :=
  calc b + (100 * n + 200) ≤ a + (2000 * n + 25000) + (100 * n + 200) := Nat.add_le_add_right h1 _
    _ = a + (2100 * n + 25200) := by ring
    _ ≤ c := h2

-- Every path with the positions and the heap carried exceeds the default budget.
set_option maxHeartbeats 400000 in
set_option rv_sym.heap true in
/-- **`block_members` never aborts**, with 128 bytes of stack beyond its callees'. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needG needA needR needS needP needH : Nat} (hn : 128 ≤ need) (hnG : 128 + needG ≤ need)
    (hnA : 128 + needA ≤ need) (hnR : 128 + needR ≤ need) (hnS : 128 + needS ≤ need) (hnP : 128 + needP ≤ need)
    (hnH : 128 + needH ≤ need)
    (hgw : HoldsT env p L.groupByWord.idx needG (GroupByWordB.PreB env)
      (fun r m r' m' => GroupByWordB.PostF env r m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + GroupByWordB.gbBudget r m) SretVecOut)
    (hal : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hrs : Runtime.ReserveB.ReserveSpecBW env 8 8 p L.reserve.idx needR)
    (hcs : HoldsT env p L.countingSortUsizeBlockMembersClosure0.idx needS (CountingSortUsizeB.PreB env)
      (fun r m r' m' => CountingSortUsizeB.PostE env r m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + CountingSortUsizeB.csuBudget r m) SretVecOut)
    (hpb : Aborts env p L.panicBoundsCheck.idx needP) (hhe : Aborts env p L.handleError.idx needH) :
    SpecB env p i need := by
  unfold Runtime.ReserveB.ReserveSpecBW at hrs
  rv_autoT hp stop [82, 92] with [hL] using [hgw, hal, hhe, hrs]
  -- `group_by_word`'s `Fits`
  · obtain ⟨-, hn0⟩ := saved7_ok (top := top) (ret := ret) (regs := regs) (by have := env.layout; omega) hpre_5
      hpre_4
    simp only [saved7] at hn0
    have key : (env.next m).toNat + (2000 * (regs .x12).toNat + 25000) ≤ env.heapEnd.toNat := by
      have h := hpre_12; unfold bmBudget at h
      exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add (Nat.mul_le_mul_right _ (by decide)) (by decide)) _) h
    unfold Fits
    simp only [GroupByWordB.gbBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    rw [hn0]; exact key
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
      keep1_1 hret1_29 hret1_15
    obtain ⟨c1, c2, c3, c4, c5⟩ := Runtime.SavedT.hdr_at top 18446744073709551488#64 m1
    have e8 : (18446744073709551488#64 + 8#64 : Word) = 18446744073709551496#64 := rfl
    have e16 : (18446744073709551488#64 + 16#64 : Word) = 18446744073709551504#64 := rfl
    simp only [c1, c2, c3, c4, c5, e8, e16] at hret1_19 hret1_21 hret1_22 hret1_23
    simp only [c3, c4, c5, e8, e16] at hret1_24 hret1_25 hret1_26 hret1_27
    simp only [GroupByWordB.gbBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hret1_28
    have hge := hpre_14.next_ge
    have hW1 := hpre_14.heapEnd_le
    have hrem : (env.next m1).toNat + (100 * (regs .x12).toNat + 200) ≤ env.heapEnd.toNat :=
      rem_fit hret1_28 (by have h := hpre_12; unfold bmBudget at h; exact h)
    clear hret1_28 hpre_12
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
    have hpe1 : PEs env m m1 (regs .x12).toNat (MachineState.getMem m1 (top + 18446744073709551496#64))
        (MachineState.getMem m1 (top + 18446744073709551504#64)) m1
        (MachineState.getMem m1 (top + 18446744073709551496#64))
        (MachineState.getMem m1 (top + 18446744073709551504#64)).toNat :=
      pes_init hn0 hret1_21 hmB1 hret1_24 hret1_25 hret1_27
    have hblk : (regs .x12).toNat < 2 ^ 58 := by omega
    have hown : env.Owned m top (regs .x10) 24 := ⟨by rw [← hpre_2]; exact hpre_6, hpre_7⟩
    have h206 := fun (M1 : MachineState) (Bg G : Word) R M (hc : Common env m top ret regs R M)
        (h12 : R .x12 = 0#64) (h13 : R .x13 = 0#64) (hkp : KeepPos env m M1 Bg G M)
        (hN : (env.next M1).toNat ≤ (env.next M).toNat) =>
      retPartB hp hL hn hk hpre_3 hpre_14 hpre_13 hown hpre_8 hpre_9 R M hc h12 rfl h13 (le_refl _) (by simp)
        (.inl rfl) (.inl rfl) MembersT.zero PEs.zero hkp hN
    have h166 := fun (M1 : MachineState) (B N : Word) k R M (h : LInv83B env m M1 top ret regs B N
        (M.getMem (top + 18446744073709551520#64)) (R .x10) k R M) =>
      loop83B (M1 := M1) (B := B) (N := N) hp hL hn hnP hpb hstop hpre_3 hpre_14 hpre_13
        (fun R' M' hc h12 h10 h13 hmem h63 hP0 hP8 hPn hpe hkp hNB =>
          retPartB hp hL hn hk hpre_3 hpre_14 hpre_13 hown hpre_8 hpre_9 R' M' hc h12 h10 h13 (le_refl _) h63
            (.inr ⟨by omega, by unfold Env.Live; omega, hP8⟩) (.inr ⟨hP0, by omega⟩) hmem hpe hkp hNB) k R M h
    have h92 := fun (B N O0 : Word) => part46B (M1 := m1) (B := B) (N := N) (O0 := O0) hp hL hn hnA hnS hnH hal hcs
      hhe hstop hpre_3 hpre_14 hpre_13 hblk (h166 m1 B N) (h206 m1 B N)
    have h82 := fun (B N O0 : Word) => loop41B (M1 := m1) (B := B) (N := N) (O0 := O0) hp hL hn hpre_3 hpre_14
      (h92 B N O0)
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
  · -- `reserve`'s `Fits`, no groups
    obtain ⟨-, -, hcY, -, hlY, -⟩ := hdr_ok (X := m1) (C := 0#64) (P := 8#64) hM1 hlim
    rw [g1] at hcY
    simp only [Runtime.ReserveB.reserveBudget, Tactic.rf_set_x1, Tactic.rf_get_x10, Tactic.rf_get_x11]
    rw [(g _).2.2.1, hcY, hlY, hc, show (0#64 : Word).toNat = 0 from rfl]
    have := hrem
    omega
  · -- no groups: the sort
    obtain ⟨hMY, hnY, hcY, hpY, hlY, hkY⟩ := hdr_ok (X := m1) (C := 0#64) (P := 8#64) hM1 hlim
    obtain ⟨hM2, -⟩ := hMY.call_at (K := 56) (F := 128) slots (by omega) hlim t128 hret2_14
      (fun a ha => by
        simp only [GrowOut, Tactic.rf_set_x1, Tactic.rf_get_x10] at ha
        have := hgo a ha; omega)
      keep2_1 hret2_27 hret2_15
    have hl2 : MachineState.getMem m2 (top + 18446744073709551528#64) = 0#64 := by
      rw [← hlY, ← hret2_16, (g m2).2.2.2.2]; rfl
    have hB2 : MachineState.getMem m2 (top + 18446744073709551496#64) =
        MachineState.getMem m1 (top + 18446744073709551496#64) := by
      rw [keep2_1 _ (BitVec.le_def.2 (by omega)) (fun ha => by
        simp only [GrowOut, Tactic.rf_set_x1, Tactic.rf_get_x10] at ha
        have := hgo _ ha; omega), hkY _ (.inl (by omega))]
    rw [g1] at hcY
    simp only [Runtime.ReserveB.reserveBudget, Tactic.rf_set_x1, Tactic.rf_get_x10, Tactic.rf_get_x11] at hret2_26
    rw [(g _).2.2.1, hcY, hlY, hc, show (0#64 : Word).toNat = 0 from rfl] at hret2_26
    have hk2 : ∀ w, InPos env m m1 (MachineState.getMem m1 (top + 18446744073709551496#64))
        (MachineState.getMem m1 (top + 18446744073709551504#64)) w →
        MachineState.getMem m2 w = MachineState.getMem m1 w := fun w ⟨_, _, hw3, _⟩ => by
      rw [keep2_2 w (.inl (by rw [hnY]; omega)) (fun ha => by
        simp only [GrowOut, Tactic.rf_set_x1, Tactic.rf_get_x10] at ha
        have := hgo _ ha; omega), hkY _ (.inl (by omega))]
    exact h92 _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM2⟩ rfl rfl rfl
      (by
        show MachineState.getMem m2 (top + 18446744073709551528#64) =
          MachineState.getMem m1 (top + 18446744073709551504#64)
        rw [hl2, hc]) hB2 (.inl (by rw [hc]; rfl)) hN63
      (.inl (by rw [hc]; rfl)) (by rw [hc]; exact MembersT.zero)
      ⟨KeepPos.refl.trans hk2, by rw [hc]; exact PEs.zero, by have := hret2_14.1; rw [hnY] at this; omega,
        fun j hj => absurd hj (by rw [hc]; exact Nat.not_lt_zero _), by rw [hc]; exact Nat.zero_le _,
        by have := hrem; omega⟩
  · exact absurd hc_1 hc
  -- groups: the order's block
  all_goals
    have hsh : (MachineState.getMem m1 (top + 18446744073709551504#64) <<< 3).toNat =
        8 * (MachineState.getMem m1 (top + 18446744073709551504#64)).toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  · rw [hsh]; omega
  · -- `alloc`'s `Fits`
    simp only [allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    rw [hsh]
    have := hrem
    omega
  all_goals
    obtain ⟨hM3, -⟩ := hM1.call_below (K := 56) (F := 128) slots (by omega) hlim t128 hret3_14 keep3_1 hret3_20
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
  · -- `reserve`'s capacity bound
    simp only [show (0#64 : Word).toNat = 0 from rfl]
    omega
  · -- `reserve`'s `Fits`
    rw [g1] at hcY
    simp only [Runtime.ReserveB.reserveBudget, Tactic.rf_set_x1, Tactic.rf_get_x10, Tactic.rf_get_x11]
    rw [(g _).2.2.1, hcY, hlY, show (0#64 : Word).toNat = 0 from rfl]
    simp only [allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hret3_19
    rw [hsh] at hret3_19
    have := hrem
    omega
  · exact absurd hc hc_1
  · -- the order's indices
    have hN0 : (MachineState.getMem m1 (top + 18446744073709551504#64)).toNat ≠ 0 :=
      fun h => hc (BitVec.eq_of_toNat_eq h)
    obtain ⟨hB0, hB8, hBn⟩ := hBf.resolve_left hN0
    obtain ⟨hM4, -⟩ := hMY.call_at (K := 56) (F := 128) slots (by omega) hlim t128 hret4_14
      (fun a ha => by
        simp only [GrowOut, Tactic.rf_set_x1, Tactic.rf_get_x10] at ha
        have := hgo a ha; omega)
      keep4_1 hret4_27 hret4_15
    rw [g1] at hcY
    rw [g2] at hpY
    simp only [Runtime.ReserveB.reserveBudget, Tactic.rf_set_x1, Tactic.rf_get_x10, Tactic.rf_get_x11] at hret4_26
    rw [(g _).2.2.1, hcY, hlY, show (0#64 : Word).toNat = 0 from rfl] at hret4_26
    simp only [allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hret3_19
    rw [hsh] at hret3_19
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
    have hkB : Keeps m1 m4 (MachineState.getMem m1 (top + 18446744073709551496#64))
        (32 * (MachineState.getMem m1 (top + 18446744073709551504#64)).toNat) := fun b hb => by
      unfold InRange at hb
      have := hret1_14.2.1
      rw [keep4_2 b (.inl (by rw [hnY]; omega)) (nGO _ (by omega)), hkY _ (.inl (by omega)),
        keep3_2 b (.inl (by omega))]
    have hmB4 : MembersT env m4 (MachineState.getMem m1 (top + 18446744073709551496#64))
        (MachineState.getMem m1 (top + 18446744073709551504#64)).toNat := hmB1.keep hkB (by omega) (by omega)
    have hk4 : ∀ w, InPos env m m1 (MachineState.getMem m1 (top + 18446744073709551496#64))
        (MachineState.getMem m1 (top + 18446744073709551504#64)) w →
        MachineState.getMem m4 w = MachineState.getMem m1 w := fun w ⟨_, _, hw3, _⟩ => by
      have := hret1_14.2.1
      rw [keep4_2 w (.inl (by rw [hnY]; omega)) (nGO _ (by omega)), hkY _ (.inl (by omega)),
        keep3_2 w (.inl (by omega))]
    refine h82 (MachineState.getMem m1 (top + 18446744073709551496#64))
      (MachineState.getMem m1 (top + 18446744073709551504#64)) (r3 .x10)
      ((MachineState.getMem m1 (top + 18446744073709551504#64)).toNat - 1) _ _
      ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM4⟩, rfl, rfl, hp4, ?_, hB4, hN63, hB0, hB8, by omega, hret3_17,
        by omega, hmB4, 0, by omega, rfl, ?_⟩,
        hP1, KeepPos.refl.trans hk4, hpe1.keep hkB (by omega), fun j hj => absurd hj (by omega), hret1_26,
        by have := hrem; omega⟩
    · show MachineState.getMem m1 _ + MachineState.getMem m4 (top + 18446744073709551528#64) = _
      rw [show MachineState.getMem m4 (top + 18446744073709551528#64) = 0#64 from hret4_16, BitVec.add_zero]
    · show (MachineState.getMem m4 (top + 18446744073709551520#64) +
        MachineState.getMem m4 (top + 18446744073709551528#64) <<< 3).toNat = _
      rw [show MachineState.getMem m4 (top + 18446744073709551528#64) = 0#64 from hret4_16,
        show MachineState.getMem m4 (top + 18446744073709551520#64) = r3 .x10 from hp4]
      simp

/-- `PreB` at the heap end `hE = NEXT + bmBudget`: the result's slot a caller's (below `NEXT` or above the stack
    pointer), so `Placed`. -/
theorem preB_lower {env : Env} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m)
    (hle : (env.next m).toNat + bmBudget regs m = hE.toNat) : PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨hp, hw, ha, hb⟩, hN, hf⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hpl : Runtime.WinB.Placed env m (regs .x10) 24 := by
    rcases hp.1 with h1 | h1
    · exact .inl (by simpa [Layouts.Vec.byteSize] using h1)
    · exact .inr (by rw [ht] at h1; omega)
  refine ⟨⟨hp, Runtime.WinB.InWin.lower hw hpl hn (by omega), ha, hb⟩, hN, ?_⟩
  unfold Fits
  rw [Env.lowerHeap_heapEnd hhE]
  exact Nat.le_of_eq hle

end Rv64mc.Proof.Bytecode.BlockMembersB

/-- info: 'Rv64mc.Proof.Bytecode.BlockMembersB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bytecode.BlockMembersB.total
