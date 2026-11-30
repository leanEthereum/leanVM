/-
  Rv64mc.Proof.Bytecode.BlockMembersW.Total

  `block_members(block)` returns `Model.blockMembersRust block` (`total`, `FnT`), chained from the entry as
  `BlockMembersB.total` chains its parts, over the callees' total contracts: `group_by_word`'s functional contract
  (restated with the block read from memory at the call, `gwRead`) gives the groups `Model.groupByWordRust block`
  (`GroupByWordW.MembersF`) and their positions' buffers fresh (`PEs`, `BlockMembersB.pes_init`), then the order's
  block and `reserve`, the order's indices (`loop41W`), the sort and the result's block (`part46W`), the placing loop
  (`loop83W`) and the return (`retPartW`).

  ## Main definitions

  * `readWords`, `GwPre`, `GwPost`

  ## Main results

  * `gwRead`, `readWords_eq`, `total`
-/

import Rv64mc.Proof.Bytecode.BlockMembersW.Sort

namespace Rv64mc.Proof.Bytecode.BlockMembersW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Runtime.AllocT (AllocSpecT)
open Rv64mc.Proof.Runtime.ReserveT (ReserveSpecT)
open Rv64mc.Proof.Runtime.SavedT (SlotsIn slots_le)
open Rv64mc.Proof.Bytecode.MembersReprT (ElemT MembersT MembersVecT)
open Rv64mc.Proof.Bytecode.GroupByWordT (PostT ne_of_toNat toNat_neg)
open Rv64mc.Proof.Bytecode.GroupByWordB (lenG)
open Rv64mc.Proof.Bytecode.BlockMembersT (Mem Common slots LInv83 LInv41 saved7 saved7_ok hdr_ok)
open Rv64mc.Proof.Bytecode.BlockMembersB (PE PEs KeepPos InPos pes_init PEs.zero KeepPos.refl)
open Rv64mc.Gen.Verifier.Bytecode.BlockMembers (Link tmpl)

/-- The `n` words from `a`. -/
def readWords (m : MachineState) (a : Word) (n : Nat) : List Word :=
  (List.range n).map fun k => m.getMem (a + BitVec.ofNat 64 (8 * k))

/-- `group_by_word`'s precondition without its block. -/
def GwPre (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  GroupByWordT.PreT env regs m ∧ (regs .x2).toNat ≤ (regs .x10).toNat

/-- `group_by_word`'s postcondition on the block read at the call. -/
def GwPost (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  GroupByWordW.PostF env (readWords m (regs .x11) (regs .x12).toNat) regs m r' m'

/-- **`group_by_word`'s functional contract on the block read at the call.** -/
theorem gwRead {env : Env} {p : Lprog (Op Reg) Reg} {f need : Nat} (h : GroupByWordW.FnT env p f need) :
    HoldsT env p f need (GwPre env) (GwPost env) SretVecOut (Stop := AbortStop) :=
  fun Q ret top rest regs m hpre hstop hk => by
    obtain ⟨⟨h1, h2, h3, h4, ⟨hP, hx⟩, h6⟩, hw⟩ := hpre
    have b := buf_lt hP.2.2.2
    have l1 : (regs .x12).toNat = (readWords m (regs .x11) (regs .x12).toNat).length := by simp [readWords]
    have l2 : (regs .x11).toNat + 8 * (readWords m (regs .x11) (regs .x12).toNat).length < 2 ^ 64 := by
      simp only [readWords, List.length_map, List.length_range]; omega
    have l3 : WordsAt m (regs .x11) (readWords m (regs .x11) (regs .x12).toNat) :=
      ⟨l2, fun k hk => by simp only [readWords, List.getElem_map, List.getElem_range]⟩
    have hP' : GroupByWordW.PreF env (readWords m (regs .x11) (regs .x12).toNat) regs m := ⟨hP, hx, l1, l3⟩
    refine h (readWords m (regs .x11) (regs .x12).toNat) Q ret top rest regs m ⟨⟨h1, h2, h3, h4, hP', h6⟩, hw⟩ hstop
      fun r' m' hpost => ?_
    obtain ⟨⟨a1, a2, a3, a4⟩, a5⟩ := hpost
    exact hk r' m' ⟨⟨a1, a2, a3, a4⟩, a5⟩

/-- The block's words read back. -/
theorem readWords_eq {M : MachineState} {a : Word} {block : List Word}
    (h : ∀ j (hj : j < block.length), M.getMem (a + BitVec.ofNat 64 (8 * j)) = block[j]) :
    readWords M a block.length = block := by
  apply List.ext_getElem (by simp [readWords])
  intro c h1 h2
  simp only [readWords, List.getElem_map, List.getElem_range]
  exact h c h2

theorem MemsAt.of_length {M1 M : MachineState} {B : Word} {gs : List (Word × List (BitVec 16))}
    (h : gs.length = 0) : MemsAt M1 M B gs := fun _ hj => absurd hj (by omega)

-- Every path with the groups and their positions carried exceeds the default budget.
set_option maxHeartbeats 475000 in
set_option rv_sym.heap true in
/-- **`block_members` returns `Model.blockMembersRust block`**, with 128 bytes of stack beyond its callees'. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needG needA needR needS needP needH : Nat} (hn : 128 ≤ need) (hnG : 128 + needG ≤ need)
    (hnA : 128 + needA ≤ need) (hnR : 128 + needR ≤ need) (hnS : 128 + needS ≤ need) (hnP : 128 + needP ≤ need)
    (hnH : 128 + needH ≤ need)
    (hgw : GroupByWordW.FnT env p L.groupByWord.idx needG) (hal : AllocSpecT env p L.alloc.idx needA)
    (hrs : ReserveSpecT env 8 8 p L.reserve.idx needR)
    (hcs : CountingSortUsizeW.FnT env p L.countingSortUsizeBlockMembersClosure0.idx needS)
    (hpb : Aborts env p L.panicBoundsCheck.idx needP) (hhe : Aborts env p L.handleError.idx needH) :
    FnT env p i need := by
  intro block
  have hgw' := gwRead hgw
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  rv_autoT hp stop [82, 92] with [hL] using [hgw', hal', hhe, hrs]
  all_goals
    have hlay := env.layout
    have hlim : env.stackLimit.toNat + 128 ≤ top.toNat := by omega
    obtain ⟨hM0, hn0⟩ := saved7_ok (ret := ret) (regs := regs) hlim hpre_5 hpre_4
    have hrw : readWords (saved7 m top ret regs) (regs .x11) (regs .x12).toNat = block := by
      rw [hpre_12]
      exact readWords_eq fun j hj => GroupByWordW.blk_word hM0.1 hpre_5 (by omega) (by rw [← hpre_2]; exact hpre_11)
        hpre_10 hpre_12 hpre_13 hj
    simp only [saved7] at hM0 hn0 hrw
    simp only [hrw] at hret1_24 hret1_25
    have t128 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := toNat_neg rfl (by omega)
    obtain ⟨hM1, -⟩ := hM0.call_at (K := 56) (F := 128) slots (by omega) hlim t128 hret1_14
      (fun a ha => by
        change (top + 18446744073709551488#64).toNat ≤ a.toNat ∧
          a.toNat < (top + 18446744073709551488#64).toNat + 24 at ha
        omega)
      keep1_1 hret1_27 hret1_15
    obtain ⟨c1, c2, c3, c4, c5⟩ := Runtime.SavedT.hdr_at top 18446744073709551488#64 m1
    have e8 : (18446744073709551488#64 + 8#64 : Word) = 18446744073709551496#64 := rfl
    have e16 : (18446744073709551488#64 + 16#64 : Word) = 18446744073709551504#64 := rfl
    simp only [c1, c2, c3, c4, c5, e8, e16] at hret1_19 hret1_21 hret1_22 hret1_23
    simp only [c3, c4, c5, e8, e16] at hret1_24 hret1_25 hret1_26
    have hge := hpre_15.next_ge
    have hW1 := hpre_15.heapEnd_le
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
    have hgl : (Model.groupByWordRust block).length =
        (MachineState.getMem m1 (top + 18446744073709551504#64)).toNat := hret1_24.symm
    have hA1 : MemsAt m1 m1 (MachineState.getMem m1 (top + 18446744073709551496#64))
        (Model.groupByWordRust block) := hret1_25
    have hpe1 : PEs env m m1 (2 ^ 64) (MachineState.getMem m1 (top + 18446744073709551496#64))
        (MachineState.getMem m1 (top + 18446744073709551504#64)) m1
        (MachineState.getMem m1 (top + 18446744073709551496#64))
        (MachineState.getMem m1 (top + 18446744073709551504#64)).toNat :=
      pes_init hn0 hret1_21 hmB1 (fun _ _ => Nat.le_of_lt (BitVec.isLt _))
        (fun _ _ _ _ => Nat.lt_trans (BitVec.isLt _) (by norm_num)) fun e he => ⟨by
          have := (hA1 e (by omega)).2.1
          unfold lenG at this
          rw [this]; exact grp_pos (List.getElem_mem _), hret1_26 e he⟩
    have hgs : ∀ j (h : j < (Model.groupByWordRust block).length),
        (Model.groupByWordRust block)[j].2.length ≤ (regs .x12).toNat := fun j h => by
      rw [hpre_12]; exact grp_le (List.getElem_mem h)
    have hbm : Model.blockMembersRust block = (acc (Model.groupByWordRust block)
        (sortOrder (Model.groupByWordRust block) regs)
        (MachineState.getMem m1 (top + 18446744073709551504#64)).toNat).1 := by
      rw [bm_eq, orderOf_length, orderOf_eq, ← hgl]
      unfold sortOrder
      rw [hpre_12]
    have hbml : (MachineState.getMem m1 (top + 18446744073709551504#64)).toNat =
        (Model.blockMembersRust block).length := by rw [bm_length, hgl]
    have hblk : (regs .x12).toNat < 2 ^ 58 := by
      rcases hpre_10 with h | ⟨-, h, -⟩
      · omega
      · unfold Env.Live at h; omega
    have hown : env.Owned m top (regs .x10) 24 := ⟨by rw [← hpre_2]; exact hpre_6, hpre_7⟩
    have h206 := fun R M (hc : Common env m top ret regs R M) (h12 : R .x12 = 0#64) (h13 : R .x13 = 0#64)
        (hN0 : (MachineState.getMem m1 (top + 18446744073709551504#64)).toNat = 0)
        (hkp : KeepPos env m m1 (MachineState.getMem m1 (top + 18446744073709551496#64))
          (MachineState.getMem m1 (top + 18446744073709551504#64)) M)
        (hN : (env.next m1).toNat ≤ (env.next M).toNat) =>
      retPartW (block := block) (Lb := 2 ^ 64) hp hL hn hk hpre_3 hpre_15 hpre_14 hown hpre_8 hpre_9 R M hc h12 rfl h13
        (le_refl _) (by simp) (.inl rfl) (.inl rfl) MembersT.zero PEs.zero hkp hN (by rw [← hbml, hN0]; rfl)
        (MemsAt.of_length (by rw [← hbml, hN0]))
    have h166 := fun k R M (h : LInv83W env m m1 top ret regs (Model.groupByWordRust block)
        (sortOrder (Model.groupByWordRust block) regs) (MachineState.getMem m1 (top + 18446744073709551496#64))
        (MachineState.getMem m1 (top + 18446744073709551504#64)) (M.getMem (top + 18446744073709551520#64))
        (R .x10) k R M) =>
      loop83W hp hL hn hnP hpb hstop hpre_3 hpre_15 hpre_14
        (fun R' M' hc h12 h10 h13 hmem h63 hP0 hP8 hPn hpe hkp hNB hA =>
          retPartW (block := block) hp hL hn hk hpre_3 hpre_15 hpre_14 hown hpre_8 hpre_9 R' M' hc h12 h10 h13
            (le_refl _) h63 (.inr ⟨by omega, by unfold Env.Live; omega, hP8⟩) (.inr ⟨hP0, by omega⟩) hmem hpe hkp
            hNB hbml (by rw [hbm]; exact hA)) k R M h
    have h92 := fun (O0 : Word) => part46W (M1 := m1) (B := MachineState.getMem m1 (top + 18446744073709551496#64))
      (N := MachineState.getMem m1 (top + 18446744073709551504#64)) (O0 := O0) hp hL hn hnA hnS hnH hal hcs hhe
      hstop hpre_3 hpre_15 hpre_14 hblk hgl hgs h166 h206
    have h82 := fun (O0 : Word) => loop41W (M1 := m1) (O0 := O0) hp hL hn hpre_3 hpre_15 hgl (h92 O0)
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
    have hk2 : ∀ w, InPos env m m1 (MachineState.getMem m1 (top + 18446744073709551496#64))
        (MachineState.getMem m1 (top + 18446744073709551504#64)) w →
        MachineState.getMem m2 w = MachineState.getMem m1 w := fun w hw => by
      obtain ⟨-, -, hw3, -⟩ := hw
      have := hret1_14.2.1
      rw [keep2_2 w (.inl (by rw [hnY]; exact hw3)) (fun ha => by
        simp only [GrowOut, Tactic.rf_set_x1, Tactic.rf_get_x10] at ha
        have := hgo _ ha; omega), hkY _ (.inl (by omega))]
    exact h92 _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM2⟩ rfl rfl rfl
      (by
        show MachineState.getMem m2 (top + 18446744073709551528#64) =
          MachineState.getMem m1 (top + 18446744073709551504#64)
        rw [hl2, hc]) hB2 (.inl (by rw [hc]; rfl)) hN63
      (.inl (by rw [hc]; rfl)) (by rw [hc]; exact MembersT.zero)
      ⟨KeepPos.refl.trans hk2, by rw [hc]; exact PEs.zero, by have := hret2_14.1; rw [hnY] at this; omega,
        fun j hj => absurd hj (by rw [hc]; exact Nat.not_lt_zero _),
        MemsAt.of_length (by rw [hgl, hc]; rfl)⟩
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
        MachineState.getMem m4 w = MachineState.getMem m1 w := fun w hw => by
      obtain ⟨-, -, hw3, -⟩ := hw
      have := hret1_14.2.1
      rw [keep4_2 w (.inl (by rw [hnY]; omega)) (nGO _ (by omega)), hkY _ (.inl (by omega)),
        keep3_2 w (.inl (by omega))]
    have hA4 : MemsAt m1 m4 (MachineState.getMem m1 (top + 18446744073709551496#64))
        (Model.groupByWordRust block) :=
      hA1.keep (by rw [hgl]; omega) fun b h1 h2 => hkB b ⟨h1, by rw [hgl] at h2; omega⟩
    refine h82 (r3 .x10) ((MachineState.getMem m1 (top + 18446744073709551504#64)).toNat - 1) _ _
      ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM4⟩, rfl, rfl, hp4, ?_, hB4, hN63, hB0, hB8, by omega, hret3_17,
        by omega, hmB4, 0, by omega, rfl, ?_⟩,
        hP1, KeepPos.refl.trans hk4, hpe1.keep hkB (by omega), fun j hj => absurd hj (by omega), hA4⟩
    · show MachineState.getMem m1 _ + MachineState.getMem m4 (top + 18446744073709551528#64) = _
      rw [show MachineState.getMem m4 (top + 18446744073709551528#64) = 0#64 from hret4_16, BitVec.add_zero]
    · show (MachineState.getMem m4 (top + 18446744073709551520#64) +
        MachineState.getMem m4 (top + 18446744073709551528#64) <<< 3).toNat = _
      rw [show MachineState.getMem m4 (top + 18446744073709551528#64) = 0#64 from hret4_16,
        show MachineState.getMem m4 (top + 18446744073709551520#64) = r3 .x10 from hp4]
      simp

end Rv64mc.Proof.Bytecode.BlockMembersW

/-- info: 'Rv64mc.Proof.Bytecode.BlockMembersW.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bytecode.BlockMembersW.total
