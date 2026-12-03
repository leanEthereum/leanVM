/-
  Rv64mcFaithful.ProofF.Whir.DeriveConfig.LoopC

  `derive_config`'s loop from label 119 to the next head (label 127) or the exit's test (label 152): the level's
  fold `4` pushed onto `folds`, the cursor and the count stepped, `n + 1 - c` compared with `2`.

  ## Main results

  * `loopC`
-/

import Rv64mcFaithful.ProofF.Whir.DeriveConfig.LoopB

namespace Rv64mc.ProofF.Whir.DeriveConfig

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.GenF.Verifier.Whir.DeriveConfig (Link tmpl)

private theorem step_all : ∀ n < 6, ∀ c < 5,
    (0#64 - BitVec.ofNat 64 c + (BitVec.ofNat 64 n + 1#64) = 2#64) = decide (n + 1 = c + 2) := by
  decide +kernel

/-- The loop's exit test, `n + 1 - c = 2`. -/
theorem step_eq {n c : Nat} (hn : n < 6) (hc : c < 5) :
    0#64 - BitVec.ofNat 64 c + (BitVec.ofNat 64 n + 1#64) = 2#64 ↔ n + 1 = c + 2 := by
  rw [step_all n hn c hc]; simp

set_option rv_sym.heap true in
/-- **Label 119 to label 127 or 152**: the level's fold, then the next level or the exit. -/
theorem loopC {env : EnvH} {p : Lprog (Op Reg) Reg} {i needG : Nat} {L : Link} {live : List Hole} {τ : Nat}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (E : Ent env p i needG L live τ Q ret top rest regs m) {b a n : Nat}
    (hk1 : ∀ R M, LS env live τ top ret regs m b a (n + 1) R M → n + 1 < (a + 4) / 4 + 2 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 254, ret, top⟩ :: rest, R, M⟩)
    (hk2 : ∀ R M, LS env live τ top ret regs m b a ((a + 4) / 4 + 2) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 304, ret, top⟩ :: rest, R, M⟩) {R : Reg → Word} {M : MachineState}
    (hS : L1 env live τ top ret regs m b a n R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 238, ret, top⟩ :: rest, R, M⟩ := by
  have hp := E.hp
  have hL := E.hL
  have hw := E.win
  have hstk := E.stk
  obtain ⟨h2, h8, h19, h10, h20, h21, h22, h23, h25, h26, h27, hn2, hnc, ⟨hb, ha4, hrb, hra⟩, hK, pF,
    ⟨s0, s8, s10, s18, s20, s28, s30⟩, hF, hRt, hF8, hR8, g, lv, hA, hlv, hbuf, hτ⟩ := hS
  have hK' : True → Kp env live top ret regs m M := fun _ => hK
  obtain ⟨hsv, hfr, hst, hcd⟩ := hK
  clear hsv
  have hlay := env.layout
  have hsl := hw.stackLimit_ge
  have htop := hw.top_le
  have hhe := hw.heapEnd_le
  have hbF : (⟨pF.toNat, alignSize (8 * capOf (n + 1))⟩ : Hole) ∈ lv :=
    hlv.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hFk := hA.1.2.2.1.block _ hbF
  rw [hA.1.1, hA.1.2.1] at hFk
  dsimp only [Hole.stop] at hFk
  have hn5 : n ≤ 5 := by omega
  have hlt := cap_lt hn5
  have hal : 8 * capOf (n + 1) ≤ alignSize (8 * capOf (n + 1)) := by unfold capOf; split <;> decide
  have eS := cur16 (p := pF) hn2 (by omega)
  have tS : (pF + BitVec.ofNat 64 (8 * n)).toNat = pF.toNat + 8 * n := toNat_add_ofNat (by omega)
  have hR := And.intro h2 (And.intro h8 (And.intro h19 (And.intro h10 (And.intro h20 (And.intro h21 (And.intro h22
    (And.intro h23 (And.intro h25 (And.intro h26 h27)))))))))
  rv_introT hR
  rv_symTH hp stop [254, 304] with [hL]
  all_goals rw [s10]
  all_goals rw [eS] at *
  · exact hw.heap (by rw [tS]; omega) (by rw [tS]; omega)
  · rw [tS]; have := Nat.mod_eq_zero_of_dvd hFk.2.1; omega
  · refine WindowsH.noCodeAt_of_code hw (by simp only [MachineState.code_setMem, hcd]) ?_ (by decide)
    exact hw.heap (by rw [tS]; omega) (by rw [tS]; omega)
  on_goal 1 =>
    have he := (step_eq (by omega) (by omega)).1 hc
    have h2' := hk2; rw [← he] at h2'; apply h2'
  on_goal 2 =>
    have hne : n + 1 < (a + 4) / 4 + 2 := by
      have := mt (step_eq (n := n) (c := (a + 4) / 4) (by omega) (by omega)).2 hc; omega
    refine hk1 _ _ ?_ hne
  all_goals
    clear hk1 hk2
    have e1 : BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := BitVec.ofNat_add_ofNat ..
    have e25 : BitVec.ofNat 64 (8 * (n - 2)) + 8#64 = BitVec.ofNat 64 (8 * (n + 1 - 2)) := by
      rw [BitVec.ofNat_add_ofNat]; congr 1; omega
    have t208 : (top + 18446744073709551408#64).toNat = top.toNat - 208 := toNat_neg rfl (by omega)
    have t200 : (top + 18446744073709551416#64).toNat = top.toNat - 200 := toNat_neg rfl (by omega)
    have t192 : (top + 18446744073709551424#64).toNat = top.toNat - 192 := toNat_neg rfl (by omega)
    have t184 : (top + 18446744073709551432#64).toNat = top.toNat - 184 := toNat_neg rfl (by omega)
    have t176 : (top + 18446744073709551440#64).toNat = top.toNat - 176 := toNat_neg rfl (by omega)
    have t168 : (top + 18446744073709551448#64).toNat = top.toNat - 168 := toNat_neg rfl (by omega)
    have t160 : (top + 18446744073709551456#64).toNat = top.toNat - 160 := toNat_neg rfl (by omega)
    have hbR : (⟨(R .x24).toNat, alignSize (8 * capOf (n + 1))⟩ : Hole) ∈ lv := hlv.mem_iff.2 (List.mem_cons_self ..)
    have hRk := hA.1.2.2.1.block _ hbR
    rw [hA.1.1, hA.1.2.1] at hRk
    dsimp only [Hole.stop] at hRk
    have hnd := hlv.nodup_iff.1 (canon_nodup hA.1.2.2.1)
    have hRF : (⟨(R .x24).toNat, alignSize (8 * capOf (n + 1))⟩ : Hole) ≠ ⟨pF.toNat, alignSize (8 * capOf (n +
        1))⟩ := by
      intro h; rw [h] at hnd; simp at hnd
    have hap : pF.toNat + alignSize (8 * capOf (n + 1)) ≤ (R .x24).toNat ∨
        (R .x24).toNat + alignSize (8 * capOf (n + 1)) ≤ pF.toNat := by
      rcases Nat.lt_or_ge pF.toNat (R .x24).toNat with h | h
      · left; by_contra hc
        exact hRF (hA.1.2.2.1.eq_of_mem (List.mem_append_right _ hbR) (List.mem_append_right _ hbF)
          (x := (R .x24).toNat) (by simp only [Hole.Mem, Hole.stop]; omega) (by simp only [Hole.Mem, Hole.stop]; omega))
      · right; by_contra hc
        exact hRF (hA.1.2.2.1.eq_of_mem (List.mem_append_right _ hbR) (List.mem_append_right _ hbF)
          (x := pF.toNat) (by simp only [Hole.Mem, Hole.stop]; omega) (by simp only [Hole.Mem, Hole.stop]; omega))
    have hmS : (⟨pF.toNat, alignSize (8 * capOf (n + 1))⟩ : Hole).Mem (pF + BitVec.ofNat 64 (8 * n)).toNat := by
      rw [tS]; simp only [Hole.Mem, Hole.stop]; omega
    have hHS : HS env live τ (spent (capOf (n + 1)) + spent (capOf (n + 1))) M
        [⟨(R .x24).toNat, alignSize (8 * capOf (n + 1))⟩, ⟨pF.toNat, alignSize (8 * capOf (n + 1))⟩] :=
      ⟨g, lv, hA, hlv, hbuf, hτ⟩
    have hsl1 : (top.toNat ≤ (regs .x10).toNat) := by obtain ⟨-, -, h, -⟩ := E.pre; rw [E.sp] at h; exact h
    have hM : ∀ x : Word, x ≠ top + 18446744073709551432#64 → x ≠ pF + BitVec.ofNat 64 (8 * n) →
        ((M.setMem (top + 18446744073709551432#64) (BitVec.ofNat 64 n + 1#64)).setMem (pF + BitVec.ofNat 64 (8 * n))
          4#64).getMem x = M.getMem x := fun x h1 h2 => by
      rw [MachineState.getMem_setMem_ne h2, MachineState.getMem_setMem_ne h1]
    refine ⟨rfl, e1, rfl, rfl, rfl, rfl, rfl, e25, rfl, rfl, by omega, by omega, ⟨hb, ha4, hrb, hra⟩,
      (hK' trivial).step (((FrameW.refl _ M).setMem (Wp.stk (by rw [t184]; omega) (by rw [t184]; omega))).setMem
        (HS.wp hHS (List.mem_cons_of_mem _ (List.mem_cons_self ..)) hmS))
        (by simp only [MachineState.code_setMem]) E.sp (by omega) hsl1,
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, hF8, hR8,
      ((hHS.setMem (.inl (by rw [t184]; omega))).setMem (.inr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..),
        hmS⟩)).mono le_rfl⟩
    · rw [hM _ (Tactic.ne_of_toNat (by rw [t208, t184]; omega)) (Tactic.ne_of_toNat (by rw [t208, tS]; omega))]
      exact s0
    · rw [hM _ (Tactic.ne_of_toNat (by rw [t200, t184]; omega)) (Tactic.ne_of_toNat (by rw [t200, tS]; omega))]
      exact s8
    · rw [hM _ (Tactic.ne_of_toNat (by rw [t192, t184]; omega)) (Tactic.ne_of_toNat (by rw [t192, tS]; omega))]
      exact s10
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [t184, tS]; omega)), MachineState.getMem_setMem_eq,
        e1]
    · rw [hM _ (Tactic.ne_of_toNat (by rw [t176, t184]; omega)) (Tactic.ne_of_toNat (by rw [t176, tS]; omega))]
      exact s20
    · rw [hM _ (Tactic.ne_of_toNat (by rw [t168, t184]; omega)) (Tactic.ne_of_toNat (by rw [t168, tS]; omega))]
      exact s28
    · rw [hM _ (Tactic.ne_of_toNat (by rw [t160, t184]; omega)) (Tactic.ne_of_toNat (by rw [t160, tS]; omega)), s30]
    · simp only [Tactic.rf_get_x9]
      intro k hk
      have tk : (pF + BitVec.ofNat 64 (8 * k)).toNat = pF.toNat + 8 * k := toNat_add_ofNat (by omega)
      rcases Nat.lt_or_ge k n with h | h
      · rw [hM _ (Tactic.ne_of_toNat (by rw [tk, t184]; omega)) (Tactic.ne_of_toNat (by rw [tk, tS]; omega))]
        exact hF k h
      · obtain rfl : k = n := by omega
        rw [MachineState.getMem_setMem_eq]; simp [show k ≠ 0 by omega]
    · simp only [Tactic.rf_get_x24]
      intro k hk
      have tk : (R .x24 + BitVec.ofNat 64 (8 * k)).toNat = (R .x24).toNat + 8 * k := toNat_add_ofNat (by omega)
      rw [hM _ (Tactic.ne_of_toNat (by rw [tk, t184]; omega)) (Tactic.ne_of_toNat (by rw [tk, tS]; omega))]
      exact hRt k hk

end Rv64mc.ProofF.Whir.DeriveConfig
