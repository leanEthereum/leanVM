/-
  Rv64mcFaithful.ProofF.Whir.DeriveConfig.Exit

  `derive_config`'s exit (labels 152 to 174): the ladder's length `c + 2` equals the slice's (`entry_facts`, so the
  `Err` at label 175 is unreachable), then `Ok(WhirConfig { log_inv_rates, folds, queries })` into the slot and the
  epilogue's entry, with the contract's postcondition: the Model's value (`config_some`), the two vectors' blocks
  fresh, the slice in the static data.

  ## Main results

  * `ratesL_length`, `foldsL_length`, `ratesL_get`, `foldsL_get`, `entry_facts`, `config_some`, `exitP`
-/

import Rv64mcFaithful.ProofF.Whir.DeriveConfig.Grow1

namespace Rv64mc.ProofF.Whir.DeriveConfig

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.GenF.Verifier.Whir.DeriveConfig (Link tmpl)
open Rv64mc.ProofF.Drop.VecVecForm (allocAt_above)

theorem ratesL_length (r n : Nat) : (ratesL r n).length = n := by simp [ratesL]

theorem foldsL_length {n : Nat} (h : 1 ≤ n) : (foldsL n).length = n := by simp [foldsL]; omega

theorem ratesL_get {r n k : Nat} (h : k < (ratesL r n).length) : (ratesL r n)[k] = r + 3 * k := by
  simp [ratesL]

theorem foldsL_get {n k : Nat} (h : k < (foldsL n).length) : (foldsL n)[k] = if k = 0 then 6 else 4 := by
  rcases k with _ | k
  · simp [foldsL]
  · simp [foldsL]

/-- **The table's entry `(b, a)`** as `entryOk_all` checks it. -/
theorem entry_facts {b a : Nat} (hb : b < 4) (ha : a < 15) :
    ∃ qs, Model.whirQueriesRust (a + 16) (b + 1) = some qs ∧ qw (2 * (15 * b + a) + 1) = BitVec.ofNat 64 qs.length ∧
      qs.length = (a + 4) / 4 + 2 ∧ 0xa0000bb8 ≤ (qw (2 * (15 * b + a))).toNat ∧
      (qw (2 * (15 * b + a))).toNat + 8 * qs.length ≤ 0xa0001928 ∧ (∀ q ∈ qs, q < 2 ^ 64) ∧
      ∀ k < qs.length, (qw (2 * (15 * b + a)) + BitVec.ofNat 64 (8 * k), BitVec.ofNat 64 (qs.getD k 0)) ∈ data := by
  have h := entryOk_all b hb a ha
  unfold entryOk at h
  rcases hq : Model.whirQueriesRust (a + 16) (b + 1) with _ | qs
  · rw [hq] at h; cases h
  · rw [hq] at h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      List.contains_iff_mem] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    exact ⟨qs, rfl, h1, h2, h3, h4, h5, h6⟩

/-- **`derive_config`'s Model on the window**: `Ok` of the closed forms. -/
theorem config_some {b a : Nat} {qs : List Nat} (hb : b < 4) (ha : a < 15)
    (hq : Model.whirQueriesRust (a + 16) (b + 1) = some qs) :
    Model.deriveConfigRust (a + 16) (b + 1) = some ⟨ratesL (b + 1) ((a + 4) / 4 + 2), foldsL ((a + 4) / 4 + 2),
        qs⟩ := by
  have h := configOk_all b hb a ha
  unfold configOk at h
  rw [beq_iff_eq, hq] at h
  exact h

set_option maxHeartbeats 820000 in -- one executor run: 22 instructions, fourteen stores, the `WhirConfig` read back
set_option rv_sym.heap true in
/-- **Label 152 to label 26**: the `Ok`. -/
theorem exitP {env : EnvH} {p : Lprog (Op Reg) Reg} {i needG : Nat} {L : Link} {live : List Hole} {τ : Nat}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (E : Ent env p i needG L live τ Q ret top rest regs m) {b a : Nat} {R : Reg → Word} {M : MachineState}
    (hS : LS env live τ top ret regs m b a ((a + 4) / 4 + 2) R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 304, ret, top⟩ :: rest, R, M⟩ := by
  have hp := E.hp
  have hL := E.hL
  have hw := E.win
  have hstk := E.stk
  obtain ⟨h2, h8, h10, h20, h21, h22, h23, h25, h26, h27, hn2, hnc, ⟨hb, ha4, hrb, hra⟩, hK,
    ⟨s0, s8, s10, s18, s20, s28, s30⟩, hF, hRt, hF8, hR8, g, lv, hA, hlv, hbuf, hτ⟩ := hS
  have hK' : True → Kp env live top ret regs m M := fun _ => hK
  obtain ⟨hsv, hfr, hst, hcd⟩ := hK
  clear hsv
  have hR := And.intro h2 (And.intro h10 (And.intro h20 (And.intro h21 h22)))
  rv_introT hR
  obtain ⟨qs, hq, hql, hqn, hqlo, hqhi, hq64, hqd⟩ := entry_facts hb ha4
  have hc2 : qw (2 * (15 * b + a) + 1) = BitVec.ofNat 64 ((a + 4) / 4) + 2#64 := by
    rw [hql, hqn, BitVec.ofNat_add_ofNat]
  rv_symTH hp stop [52, 350] with [hL]
  · exact absurd hc2 hc
  · clear hc
    refine fin E _ _ ?_
    have hlay := env.layout
    have hsl := hw.stackLimit_ge
    have htop := hw.top_le
    have hhe := hw.heapEnd_le
    obtain ⟨-, -, hs1, hs2⟩ := E.pre
    rw [E.sp] at hs1
    simp only [GenF.Layouts.ResultWhirConfig.byteSize] at hs2
    have hs8 : (regs .x10).toNat % 8 = 0 := by obtain ⟨-, h, -, -⟩ := E.pre; exact h
    set c := (a + 4) / 4 with hcdef
    have hc4 : c ≤ 4 := by omega
    set s := regs .x10 with hsdef
    have tx : ∀ k, k < 64 → (s + BitVec.ofNat 64 k).toNat = s.toNat + k := fun k hk => toNat_add_ofNat (by omega)
    have t208 : (top + 18446744073709551408#64).toNat = top.toNat - 208 := toNat_neg rfl (by omega)
    have t200 : (top + 18446744073709551416#64).toNat = top.toNat - 200 := toNat_neg rfl (by omega)
    have t192 : (top + 18446744073709551424#64).toNat = top.toNat - 192 := toNat_neg rfl (by omega)
    have t184 : (top + 18446744073709551432#64).toNat = top.toNat - 184 := toNat_neg rfl (by omega)
    have t176 : (top + 18446744073709551440#64).toNat = top.toNat - 176 := toNat_neg rfl (by omega)
    have t168 : (top + 18446744073709551448#64).toNat = top.toNat - 168 := toNat_neg rfl (by omega)
    have t160 : (top + 18446744073709551456#64).toNat = top.toNat - 160 := toNat_neg rfl (by omega)
    have t152 : (top + 18446744073709551464#64).toNat = top.toNat - 152 := toNat_neg rfl (by omega)
    have t144 : (top + 18446744073709551472#64).toNat = top.toNat - 144 := toNat_neg rfl (by omega)
    have t136 : (top + 18446744073709551480#64).toNat = top.toNat - 136 := toNat_neg rfl (by omega)
    have t128 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := toNat_neg rfl (by omega)
    have t120 : (top + 18446744073709551496#64).toNat = top.toNat - 120 := toNat_neg rfl (by omega)
    have t112 : (top + 18446744073709551504#64).toNat = top.toNat - 112 := toNat_neg rfl (by omega)
    have x8 := tx 8 (by omega)
    have x16 := tx 16 (by omega)
    have x24 := tx 24 (by omega)
    have x32 := tx 32 (by omega)
    have x40 := tx 40 (by omega)
    have x48 := tx 48 (by omega)
    have x56 := tx 56 (by omega)
    have hbR : (⟨(R .x24).toNat, alignSize (8 * capOf (c + 2))⟩ : Hole) ∈ lv := hlv.mem_iff.2 (List.mem_cons_self ..)
    have hbF : (⟨(R .x9).toNat, alignSize (8 * capOf (c + 2))⟩ : Hole) ∈ lv :=
      hlv.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hRk := hA.1.2.2.1.block _ hbR
    rw [hA.1.1, hA.1.2.1] at hRk
    dsimp only [Hole.stop] at hRk
    have hFk := hA.1.2.2.1.block _ hbF
    rw [hA.1.1, hA.1.2.1] at hFk
    dsimp only [Hole.stop] at hFk
    have hal : 8 * capOf (c + 2) ≤ alignSize (8 * capOf (c + 2)) := by unfold capOf; split <;> decide
    have hcc : c + 2 ≤ capOf (c + 2) := by unfold capOf; split <;> omega
    have hsp : spent (capOf (c + 2)) + spent (capOf (c + 2)) ≤ 256 := by unfold capOf spent; split <;> simp
    have hz : s + BitVec.ofNat 64 0 = s := by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    have hW : ∀ x : Word, (env.stackLimit.toNat ≤ x.toNat ∧ x.toNat + 104 < top.toNat) ∨
        (s.toNat ≤ x.toNat ∧ x.toNat < s.toNat + 64) → Wp env live top s x := fun x h => by
      rcases h with h | h
      · exact Wp.stk h.1 h.2
      · exact Wp.slot h.1 h.2
    have hFW : FrameW (Wp env live top s) M
        (((((((((((((((M.setMem (top + 18446744073709551464#64) (M.getMem (top + 18446744073709551440#64))).setMem
          (top + 18446744073709551472#64) (M.getMem (top + 18446744073709551448#64))).setMem
          (top + 18446744073709551480#64) (M.getMem (top + 18446744073709551456#64))).setMem
          (top + 18446744073709551488#64) (M.getMem (top + 18446744073709551416#64))).setMem
          (top + 18446744073709551496#64) (M.getMem (top + 18446744073709551424#64))).setMem
          (top + 18446744073709551504#64) (M.getMem (top + 18446744073709551432#64))).setMem
          s (M.getMem (top + 18446744073709551440#64))).setMem
          (s + 8#64) (M.getMem (top + 18446744073709551448#64))).setMem
          (s + 16#64) (M.getMem (top + 18446744073709551456#64))).setMem
          (s + 24#64) (M.getMem (top + 18446744073709551416#64))).setMem
          (s + 32#64) (M.getMem (top + 18446744073709551424#64))).setMem
          (s + 40#64) (M.getMem (top + 18446744073709551432#64))).setMem
          (s + 48#64) (M.getMem (top + 18446744073709551408#64))).setMem
          (s + 56#64) (qw (2 * (15 * b + a) + 1)))) := by
      repeat (first | exact FrameW.refl _ _ | refine FrameW.setMem ?_ (hW _ ?_))
      all_goals first
        | (left; simp only [t152, t144, t136, t128, t120, t112]; omega)
        | (right; omega)
    have hK2 := (hK' trivial).step hFW (by simp only [MachineState.code_setMem]) E.sp (by omega) hs1
    refine ⟨rfl, hK2, g, lv, allocAt_above hA (fun x hx => ?_), ⟨fun d hd _ => hlv.mem_iff.2
      (List.mem_append_right _ hd), fun d hd hdl => ?_⟩, ?_⟩
    · simp (disch := (apply Tactic.ne_of_toNat; first | omega |
        (simp only [t152, t144, t136, t128, t120, t112, x8, x16, x24, x32, x40, x48, x56]; omega)))
        only [MachineState.getMem_setMem_ne]
    · rcases List.mem_append.1 (hlv.mem_iff.1 hd) with h | h
      · have := (hbuf d h).2; simp only [configP]; omega
      · exact absurd h hdl
    · simp only [ConfigPost]
      rw [hra, hrb, config_some hb ha4 hq]
      have hn2c : 1 ≤ c + 2 := by omega
      have hlo := E.hlo
      have hhi := E.hhi
      refine ⟨[⟨(R .x24).toNat, alignSize (8 * capOf (c + 2))⟩, ⟨(R .x9).toNat, alignSize (8 * capOf (c + 2))⟩],
        ⟨⟨[⟨(R .x24).toNat, alignSize (8 * capOf (c + 2))⟩], [⟨(R .x9).toNat, alignSize (8 * capOf (c + 2))⟩],
          ⟨capOf (c + 2), R .x24, [⟨(R .x24).toNat, alignSize (8 * capOf (c + 2))⟩], List.replicate (c + 2) [],
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
          ⟨capOf (c + 2), R .x9, [⟨(R .x9).toNat, alignSize (8 * capOf (c + 2))⟩], List.replicate (c + 2) [],
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩, ?_, ?_⟩, hlv, fun d hd => (hbuf d hd).1⟩
      all_goals try simp only [← hsdef, GenF.Layouts.ResultWhirConfig.Ok.f0, GenF.Layouts.WhirConfig.log_inv_rates,
        GenF.Layouts.WhirConfig.folds, GenF.Layouts.WhirConfig.queries, GenF.Layouts.SliceE.len,
        GenF.Layouts.SliceE.ptr, usizeBytes, GenF.Layouts.RawVecInner.ptr, Rv64mc.Layouts.Vec.cap,
        Rv64mc.Layouts.Vec.ptr, Rv64mc.Layouts.Vec.len, BitVec.add_assoc, BitVec.ofNat_add_ofNat, hz, Nat.add_zero]
      all_goals try simp only [← hcdef]
      all_goals try simp (disch := (apply Tactic.ne_of_toNat; first | omega |
        (simp only [t152, t144, t136, t128, t120, t112, t208, t200, t192, t184, t176, t168, t160, x8, x16, x24, x32,
          x40, x48, x56]; omega)))
        only [MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq]
      · exact s20
      · exact s28
      · rw [ratesL_length]; exact s30
      · rw [ratesL_length]; exact hcc
      · unfold capOf; split <;> decide
      · omega
      · exact .inr ⟨by unfold capOf; split <;> decide, _, rfl, rfl, rfl⟩
      · simp [ratesL_length]
      · intro k hk _
        rw [ratesL_length] at hk
        have tk : (R .x24 + BitVec.ofNat 64 (8 * k)).toNat = (R .x24).toNat + 8 * k := toNat_add_ofNat (by omega)
        refine ⟨⟨by rw [ratesL_get]; omega, ?_⟩, by simp⟩
        rw [ratesL_get]
        simp (disch := (apply Tactic.ne_of_toNat; first | omega |
          (simp only [tk, t152, t144, t136, t128, t120, t112, x8, x16, x24, x32, x40, x48, x56]; omega)))
          only [MachineState.getMem_setMem_ne]
        exact hRt k hk
      · simp
      · exact s8
      · exact s10
      · rw [foldsL_length hn2c]; exact s18
      · rw [foldsL_length hn2c]; exact hcc
      · unfold capOf; split <;> decide
      · omega
      · exact .inr ⟨by unfold capOf; split <;> decide, _, rfl, rfl, rfl⟩
      · simp [foldsL_length hn2c]
      · intro k hk _
        rw [foldsL_length hn2c] at hk
        have tk : (R .x9 + BitVec.ofNat 64 (8 * k)).toNat = (R .x9).toNat + 8 * k := toNat_add_ofNat (by omega)
        refine ⟨⟨by rw [foldsL_get]; split <;> omega, ?_⟩, by simp⟩
        rw [foldsL_get]
        simp (disch := (apply Tactic.ne_of_toNat; first | omega |
          (simp only [tk, t152, t144, t136, t128, t120, t112, x8, x16, x24, x32, x40, x48, x56]; omega)))
          only [MachineState.getMem_setMem_ne]
        exact hF k hk
      · simp
      · exact hql
      · rw [s0]
        refine ⟨by omega, by omega, fun k hk => ?_⟩
        have tq : (qw (2 * (15 * b + a)) + BitVec.ofNat 64 (8 * k)).toNat = (qw (2 * (15 * b + a))).toNat + 8 * k :=
          toNat_add_ofNat (by omega)
        simp (disch := (apply Tactic.ne_of_toNat; first | (rw [tq]; omega) |
          (simp only [tq, t152, t144, t136, t128, t120, t112, x8, x16, x24, x32, x40, x48, x56]; omega)))
          only [MachineState.getMem_setMem_ne]
        have := env.static_data _ hst _ (E.hdata _ (hqd k hk))
        rw [List.getD_eq_getElem] at this
        exact this

end Rv64mc.ProofF.Whir.DeriveConfig
