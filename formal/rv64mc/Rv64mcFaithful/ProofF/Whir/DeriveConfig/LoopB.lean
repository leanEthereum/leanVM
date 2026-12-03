/-
  Rv64mcFaithful.ProofF.Whir.DeriveConfig.LoopB

  `derive_config`'s loop from label 133 to label 119: the level's rate `r + 3 n` pushed onto `log_inv_rates`, then
  `folds` grown where full (`grow_one`, capacity 4 to 8, at `n = 4`), to `L1 n`.

  ## Main definitions

  * `L1`

  ## Main results

  * `cur16`, `loopB`
-/

import Rv64mcFaithful.ProofF.Whir.DeriveConfig.LoopA

namespace Rv64mc.ProofF.Whir.DeriveConfig

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.GenF.Verifier.Whir.DeriveConfig (Link tmpl)

/-- **Label 119** (program counter 238): `n + 1` rates, `n` folds, both of capacity `capOf (n + 1)`; `n + 1` in
`s3`. -/
def L1 (env : EnvH) (live : List Hole) (τ : Nat) (top ret : Word) (regs : Reg → Word) (m : MachineState)
    (b a n : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 0xffffffffffffff30#64 ∧ R .x8 = BitVec.ofNat 64 n ∧ R .x19 = BitVec.ofNat 64 n + 1#64 ∧
    R .x10 = regs .x10 ∧ R .x20 = qw (2 * (15 * b + a) + 1) ∧ R .x21 = regs .x10 ∧
    R .x22 = BitVec.ofNat 64 ((a + 4) / 4) + 2#64 ∧ R .x23 = 2#64 ∧ R .x25 = BitVec.ofNat 64 (8 * (n - 2)) ∧
    R .x26 = 4#64 ∧ R .x27 = 0#64 - BitVec.ofNat 64 ((a + 4) / 4) ∧ 2 ≤ n ∧ n < (a + 4) / 4 + 2 ∧ Ix b a regs ∧
    Kp env live top ret regs m M ∧
    ∃ pF, Hd M top (qw (2 * (15 * b + a))) (BitVec.ofNat 64 (capOf (n + 1))) pF (BitVec.ofNat 64 n)
      (BitVec.ofNat 64 (capOf (n + 1))) (R .x24) (BitVec.ofNat 64 (n + 1)) ∧
    Vs env live τ (spent (capOf (n + 1)) + spent (capOf (n + 1))) M (b + 1) pF (R .x24) (capOf (n + 1))
      (capOf (n + 1)) n (n + 1)

/-- The loop's cursor `8 (n - 2)` and its `+ 16`: word `n`. -/
theorem cur16 {p : Word} {n : Nat} (h2 : 2 ≤ n) (hp : p.toNat + 8 * n + 8 < 2 ^ 64) :
    p + BitVec.ofNat 64 (8 * (n - 2)) + 16#64 = p + BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega),
    toNat_add_ofNat (by omega)]
  omega

theorem cap_lt {n : Nat} (hn : n ≤ 5) : n < capOf (n + 1) := by
  unfold capOf; split <;> omega

set_option maxHeartbeats 740000 in -- one executor run: two paths, a grow on one, the folds copied, the rates kept
set_option rv_sym.heap true in
/-- **Label 133 to label 119**: the level's rate, then `folds` grown where full. -/
theorem loopB {env : EnvH} {p : Lprog (Op Reg) Reg} {i needG : Nat} {L : Link} {live : List Hole} {τ : Nat}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (E : Ent env p i needG L live τ Q ret top rest regs m) {b a n : Nat}
    (hk : ∀ R M, L1 env live τ top ret regs m b a n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 238, ret, top⟩ :: rest, R, M⟩) {R : Reg → Word} {M : MachineState}
    (hS : LM env live τ top ret regs m b a n R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 266, ret, top⟩ :: rest, R, M⟩ := by
  have hp := E.hp
  have hL := E.hL
  have hw := E.win
  have hstk := E.stk
  have hae := E.hae
  obtain ⟨h2, h8, h9, h19, h10, h20, h21, h22, h23, h25, h26, h27, hn2, hnc, ⟨hb, ha4, hrb, hra⟩, hK, pF,
    ⟨s0, s8, s10, s18, s20, s28, s30⟩, hF, hRt, hF8, hR8, g, lv, hA, hlv, hbuf, hτ⟩ := hS
  have hK' : True → Kp env live top ret regs m M := fun _ => hK
  obtain ⟨hsv, hfr, hst, hcd⟩ := hK
  clear hsv
  have hlay := env.layout
  have hsl := hw.stackLimit_ge
  have htop := hw.top_le
  have hhe := hw.heapEnd_le
  have hbR : (⟨(R .x24).toNat, alignSize (8 * capOf (n + 1))⟩ : Hole) ∈ lv := hlv.mem_iff.2 (List.mem_cons_self ..)
  have hbF : (⟨pF.toNat, alignSize (8 * capOf n)⟩ : Hole) ∈ lv :=
    hlv.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hRk := hA.1.2.2.1.block _ hbR
  rw [hA.1.1, hA.1.2.1] at hRk
  dsimp only [Hole.stop] at hRk
  have hFk := hA.1.2.2.1.block _ hbF
  rw [hA.1.1, hA.1.2.1] at hFk
  dsimp only [Hole.stop] at hFk
  have hG := GrowSpecT.contractTH E.hgrow hae lv [⟨pF.toNat, alignSize (8 * capOf n)⟩]
    (τ + (spent (capOf n) + spent (capOf (n + 1))))
  have hR := And.intro h2 (And.intro h8 (And.intro h9 (And.intro h19 (And.intro h10 (And.intro h20 (And.intro h21
    (And.intro h22 (And.intro h23 (And.intro h25 (And.intro h26 h27))))))))))
  rv_introT hR
  have hn5 : n ≤ 5 := by omega
  have hlt := cap_lt hn5
  have hal : 8 * capOf (n + 1) ≤ alignSize (8 * capOf (n + 1)) := by unfold capOf; split <;> decide
  have halF : 8 * capOf n ≤ alignSize (8 * capOf n) := by unfold capOf; split <;> decide
  have hnF : n ≤ capOf n := by unfold capOf; split <;> omega
  have eS := cur16 (p := R .x24) hn2 (by omega)
  have tS : (R .x24 + BitVec.ofNat 64 (8 * n)).toNat = (R .x24).toNat + 8 * n := toNat_add_ofNat (by omega)
  have hR8' := Nat.mod_eq_zero_of_dvd hRk.2.1
  have hmS : (⟨(R .x24).toNat, alignSize (8 * capOf (n + 1))⟩ : Hole).Mem (R .x24 + BitVec.ofNat 64 (8 * n)).toNat := by
    rw [tS]; simp only [Hole.Mem, Hole.stop]; omega
  have vS : BitVec.ofNat 64 (b + 1 + 3 * (n - 1)) + 3#64 = BitVec.ofNat 64 (b + 1 + 3 * n) := by
    rw [BitVec.ofNat_add_ofNat]; congr 1; omega
  have t208 : (top + 18446744073709551408#64).toNat = top.toNat - 208 := toNat_neg rfl (by omega)
  have t200 : (top + 18446744073709551416#64).toNat = top.toNat - 200 := toNat_neg rfl (by omega)
  have t192 : (top + 18446744073709551424#64).toNat = top.toNat - 192 := toNat_neg rfl (by omega)
  have t184 : (top + 18446744073709551432#64).toNat = top.toNat - 184 := toNat_neg rfl (by omega)
  have t176 : (top + 18446744073709551440#64).toNat = top.toNat - 176 := toNat_neg rfl (by omega)
  have t168 : (top + 18446744073709551448#64).toNat = top.toNat - 168 := toNat_neg rfl (by omega)
  have t160 : (top + 18446744073709551456#64).toNat = top.toNat - 160 := toNat_neg rfl (by omega)
  -- `folds` and `log_inv_rates` apart
  have hnd := hlv.nodup_iff.1 (canon_nodup hA.1.2.2.1)
  have hRF : (⟨(R .x24).toNat, alignSize (8 * capOf (n + 1))⟩ : Hole) ≠ ⟨pF.toNat, alignSize (8 * capOf n)⟩ := by
    intro h; rw [h] at hnd; simp at hnd
  have hap : pF.toNat + alignSize (8 * capOf n) ≤ (R .x24).toNat ∨
      (R .x24).toNat + alignSize (8 * capOf (n + 1)) ≤ pF.toNat := by
    rcases Nat.lt_or_ge pF.toNat (R .x24).toNat with h | h
    · left; by_contra hc
      exact hRF (hA.1.2.2.1.eq_of_mem (List.mem_append_right _ hbR) (List.mem_append_right _ hbF)
        (x := (R .x24).toNat) (by simp only [Hole.Mem, Hole.stop]; omega) (by simp only [Hole.Mem, Hole.stop]; omega))
    · right; by_contra hc
      exact hRF (hA.1.2.2.1.eq_of_mem (List.mem_append_right _ hbR) (List.mem_append_right _ hbF)
        (x := pF.toNat) (by simp only [Hole.Mem, Hole.stop]; omega) (by simp only [Hole.Mem, Hole.stop]; omega))
  have hM1 : ∀ x : Word, x ≠ R .x24 + BitVec.ofNat 64 (8 * n) → x ≠ top + 18446744073709551456#64 →
      ((M.setMem (R .x24 + BitVec.ofNat 64 (8 * n)) (BitVec.ofNat 64 (b + 1 + 3 * n))).setMem
        (top + 18446744073709551456#64) (BitVec.ofNat 64 n + 1#64)).getMem x = M.getMem x := fun x h1 h2 => by
    rw [MachineState.getMem_setMem_ne h2, MachineState.getMem_setMem_ne h1]
  have hHS1 : HS env live τ (spent (capOf n) + spent (capOf (n + 1)))
      ((M.setMem (R .x24 + BitVec.ofNat 64 (8 * n)) (BitVec.ofNat 64 (b + 1 + 3 * n))).setMem
        (top + 18446744073709551456#64) (BitVec.ofNat 64 n + 1#64))
      [⟨(R .x24).toNat, alignSize (8 * capOf (n + 1))⟩, ⟨pF.toNat, alignSize (8 * capOf n)⟩] :=
    (HS.setMem ⟨g, lv, hA, hlv, hbuf, hτ⟩ (.inr ⟨_, List.mem_cons_self .., hmS⟩)).setMem (.inl (by rw [t160]; omega))
  have hWp1 : FrameW (Wp env live top (regs .x10)) M
      ((M.setMem (R .x24 + BitVec.ofNat 64 (8 * n)) (BitVec.ofNat 64 (b + 1 + 3 * n))).setMem
        (top + 18446744073709551456#64) (BitVec.ofNat 64 n + 1#64)) :=
    ((FrameW.refl _ M).setMem (HS.wp ⟨g, lv, hA, hlv, hbuf, hτ⟩ (List.mem_cons_self ..) hmS)).setMem
      (Wp.stk (by rw [t160]; omega) (by rw [t160]; omega))
  have hR1 : ∀ k < n + 1, ((M.setMem (R .x24 + BitVec.ofNat 64 (8 * n)) (BitVec.ofNat 64 (b + 1 + 3 * n))).setMem
      (top + 18446744073709551456#64) (BitVec.ofNat 64 n + 1#64)).getMem (R .x24 + BitVec.ofNat 64 (8 * k)) =
        BitVec.ofNat 64 (b + 1 + 3 * k) := fun k hk => by
    have tk : (R .x24 + BitVec.ofNat 64 (8 * k)).toNat = (R .x24).toNat + 8 * k := toNat_add_ofNat (by omega)
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [tk, t160]; omega))]
    rcases Nat.lt_or_ge k n with h | h
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [tk, tS]; omega))]; exact hRt k h
    · obtain rfl : k = n := by omega
      rw [MachineState.getMem_setMem_eq]
  have hF1 : ∀ k < n, ((M.setMem (R .x24 + BitVec.ofNat 64 (8 * n)) (BitVec.ofNat 64 (b + 1 + 3 * n))).setMem
      (top + 18446744073709551456#64) (BitVec.ofNat 64 n + 1#64)).getMem (pF + BitVec.ofNat 64 (8 * k)) =
        BitVec.ofNat 64 (if k = 0 then 6 else 4) := fun k hk => by
    have tk : (pF + BitVec.ofNat 64 (8 * k)).toNat = pF.toNat + 8 * k := toNat_add_ofNat (by omega)
    rw [hM1 _ (Tactic.ne_of_toNat (by rw [tk, tS]; omega)) (Tactic.ne_of_toNat (by rw [tk, t160]; omega))]
    exact hF k hk
  have hA1 : AllocAt env.alloc ((M.setMem (R .x24 + BitVec.ofNat 64 (8 * n)) (BitVec.ofNat 64 (b + 1 + 3 * n))).setMem
      (top + 18446744073709551456#64) (BitVec.ofNat 64 n + 1#64)) g lv :=
    allocAt_store (allocAt_blk hA hbR hmS) (by rw [t160]; omega)
  have hsl1 : (top.toNat ≤ (regs .x10).toNat) := by obtain ⟨-, -, h, -⟩ := E.pre; rw [E.sp] at h; exact h
  rv_symTH hp stop [238] with [hL] using [hG]
  all_goals rw [eS] at *
  all_goals rw [vS] at *
  all_goals rw [s8] at hc
  · -- no grow
    have hcc := cap_ne hn5 hc
    rw [hcc] at s20 hHS1
    refine hk _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hn2, hnc, ⟨hb, ha4, hrb, hra⟩,
      (hK' trivial).step hWp1 (by simp only [MachineState.code_setMem]) E.sp (by omega) hsl1, pF,
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [hM1 _ (Tactic.ne_of_toNat (by rw [tS, t208]; omega)) (Tactic.ne_of_toNat (by rw [t208, t160]; omega))]
      exact s0
    · rw [hM1 _ (Tactic.ne_of_toNat (by rw [tS, t200]; omega)) (Tactic.ne_of_toNat (by rw [t200, t160]; omega)),
        hcc]
      exact s8
    · rw [hM1 _ (Tactic.ne_of_toNat (by rw [tS, t192]; omega)) (Tactic.ne_of_toNat (by rw [t192, t160]; omega))]
      exact s10
    · rw [hM1 _ (Tactic.ne_of_toNat (by rw [tS, t184]; omega)) (Tactic.ne_of_toNat (by rw [t184, t160]; omega))]
      exact s18
    · rw [hM1 _ (Tactic.ne_of_toNat (by rw [tS, t176]; omega)) (Tactic.ne_of_toNat (by rw [t176, t160]; omega)),
        hcc]
      exact s20
    · rw [hM1 _ (Tactic.ne_of_toNat (by rw [tS, t168]; omega)) (Tactic.ne_of_toNat (by rw [t168, t160]; omega))]
      exact s28
    · rw [MachineState.getMem_setMem_eq, BitVec.ofNat_add_ofNat]
    · rw [hcc]
      exact ⟨hF1, hR1, hF8, hR8, hHS1.mono le_rfl⟩
  · exact ⟨1, rfl⟩
  · exact .inl ⟨by rw [t208, t200]; omega, by rw [t200]; omega⟩
  all_goals try simp only [hdrCap, hdrPtr, Tactic.rf_set_x1, Tactic.rf_get_x10]
  all_goals try rw [memNat_word rfl, hM1 _ (Tactic.ne_of_toNat (by rw [tS, t200]; omega))
    (Tactic.ne_of_toNat (by rw [t200, t160]; omega)), s8]
  all_goals try rw [memNat_word (a := top + 18446744073709551424#64) (by rw [t192, t200]; omega),
    hM1 _ (Tactic.ne_of_toNat (by rw [tS, t192]; omega)) (Tactic.ne_of_toNat (by rw [t192, t160]; omega)), s10]
  · have hn4 := cap_eq hn5 hc; subst hn4
    simp only [show (4#64 : Word).toNat = 4 from rfl, oldBlocks, show capOf 4 = 4 from rfl,
      show ((4 : Nat) = 0) = False by decide, ite_false]
    exact fun c hc => by rw [List.mem_singleton] at hc; rw [hc]; exact hbF
  · have hn4 := cap_eq hn5 hc; subst hn4
    simp only [show (4#64 : Word).toNat = 4 from rfl, oldBlocks, show capOf 4 = 4 from rfl,
      show ((4 : Nat) = 0) = False by decide, ite_false]
    exact fun c hc => hc
  · exact ⟨g, hA1, fun c hc => by rw [List.mem_singleton.1 hc]; exact hbF, hτ⟩
  · have hn4 := cap_eq hn5 hc; subst hn4
    intro fr st r' m' hs hacc
    refine E.hstop fr st r' m' (HeapStop.mono hs ?_) hacc
    simp only [configP]
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left (by decide) τ
  · have hn4 := cap_eq hn5 hc; subst hn4
    obtain ⟨q, hcp, hqp, hq8, hqb, hqt, hHS, hcopy⟩ := grow_step
      (bufs' := fun q => [⟨(R .x24).toNat, alignSize (8 * capOf (4 + 1))⟩, ⟨q, alignSize (8 * max (2 * capOf 4) 4)⟩])
      hA1 hτ hlv hbuf (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (by decide)
      (by simp only [hdrCap, Tactic.rf_set_x1, Tactic.rf_get_x10]
          rw [memNat_word rfl, hM1 _ (Tactic.ne_of_toNat (by rw [tS, t200]; omega))
            (Tactic.ne_of_toNat (by rw [t200, t160]; omega)), s8]; rfl)
      (by simp only [hdrPtr, Tactic.rf_set_x1, Tactic.rf_get_x10]
          rw [memNat_word (a := top + 18446744073709551424#64) (by rw [t192, t200]; omega),
            hM1 _ (Tactic.ne_of_toNat (by rw [tS, t192]; omega)) (Tactic.ne_of_toNat (by rw [t192, t160]; omega)),
            s10])
      hret1_16 (fun q => by rw [erase_pair hRF]; exact .swap _ _ _)
    simp only [Tactic.rf_set_x1, Tactic.rf_get_x10] at hcp hqp
    have e8 : max (2 * capOf 4) 4 = 8 := rfl
    have a64 : alignSize (8 * 8) = 64 := by decide
    rw [e8] at hcp hHS hqt
    rw [a64] at hqt
    have hqn : (BitVec.ofNat 64 q).toNat = q := by rw [BitVec.toNat_ofNat]; omega
    have e424 : top + 18446744073709551416#64 + 8 = top + 18446744073709551424#64 := by
      rw [BitVec.add_assoc]; rfl
    have hkp : ∀ x : Word, top.toNat - 208 ≤ x.toNat → x.toNat ≠ top.toNat - 200 → x.toNat ≠ top.toNat - 192 →
        m1.getMem x = ((M.setMem (R .x24 + BitVec.ofNat 64 (8 * 4)) (BitVec.ofNat 64 (b + 1 + 3 * 4))).setMem
          (top + 18446744073709551456#64) (BitVec.ofNat 64 4 + 1#64)).getMem x := fun x h1 h2 h3 =>
      grow_keep_stk hret1_14 (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2]; rw [t208]; omega)
        (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2]; rw [t208]; exact h1)
        (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10]; exact Tactic.ne_of_toNat (by rw [t200]; exact h2))
        (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10]; rw [e424]
            exact Tactic.ne_of_toNat (by rw [t192]; exact h3))
    have hS8 : m1.getMem (top + 18446744073709551416#64) = BitVec.ofNat 64 8 := word_of_memNat hcp (by decide)
    have hS10 : m1.getMem (top + 18446744073709551424#64) = BitVec.ofNat 64 q :=
      word_of_memNat (by rw [t192, show top.toNat - 192 = (top + 18446744073709551416#64).toNat + 8 by
        rw [t200]; omega]; exact hqp) (by omega)
    have hRF' : (⟨(R .x24).toNat, alignSize (8 * capOf (4 + 1))⟩ : Hole) ∉ [⟨pF.toNat, alignSize (8 * capOf 4)⟩] := by
      rw [List.mem_singleton]; exact hRF
    have hlvs : ∀ c ∈ live, c ∈ lv ∧ c ∉ [⟨pF.toNat, alignSize (8 * capOf 4)⟩] := fun c hc =>
      ⟨hlv.mem_iff.2 (List.mem_append_right _ hc), fun h => (hbuf _ (List.mem_cons_of_mem _
        (List.mem_cons_self ..))).1 (by rw [List.mem_singleton] at h; exact h ▸ hc)⟩
    have hOut : ∀ x : Word, x.toNat < env.stackLimit.toNat → ¬ (x = top + 18446744073709551416#64 ∨
        x = top + 18446744073709551416#64 + 8) := by
      intro x hx
      rintro (h | h)
      · rw [h, t200] at hx; omega
      · rw [h, e424, t192] at hx; omega
    refine hk _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hn2, hnc, ⟨hb, ha4, hrb, hra⟩,
      (hK' trivial).step (hWp1.trans hret1_14 fun x hx => Wp.of_heapW hx hlvs
        (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2]; rw [t208]; omega)
        (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10]
            rintro (h | h) <;> subst h
            · rw [t200]; omega
            · rw [e424, t192]; omega)) (by rw [hret1_17]; simp only [MachineState.code_setMem]) E.sp
        (by omega) hsl1,
      BitVec.ofNat 64 q, ⟨?_, hS8, hS10, ?_, ?_, ?_, ?_⟩, ?_, ?_, by rw [hqn]; exact hq8, hR8, ?_⟩
    · rw [hkp _ (by rw [t208]) (by rw [t208]; omega) (by rw [t208]; omega),
        hM1 _ (Tactic.ne_of_toNat (by rw [tS, t208]; omega)) (Tactic.ne_of_toNat (by rw [t208, t160]; omega))]
      exact s0
    · rw [hkp _ (by rw [t184]; omega) (by rw [t184]; omega) (by rw [t184]; omega),
        hM1 _ (Tactic.ne_of_toNat (by rw [tS, t184]; omega)) (Tactic.ne_of_toNat (by rw [t184, t160]; omega))]
      exact s18
    · rw [hkp _ (by rw [t176]; omega) (by rw [t176]; omega) (by rw [t176]; omega),
        hM1 _ (Tactic.ne_of_toNat (by rw [tS, t176]; omega)) (Tactic.ne_of_toNat (by rw [t176, t160]; omega))]
      exact s20
    · rw [hkp _ (by rw [t168]; omega) (by rw [t168]; omega) (by rw [t168]; omega),
        hM1 _ (Tactic.ne_of_toNat (by rw [tS, t168]; omega)) (Tactic.ne_of_toNat (by rw [t168, t160]; omega))]
      exact s28
    · rw [hkp _ (by rw [t160]; omega) (by rw [t160]; omega) (by rw [t160]; omega), MachineState.getMem_setMem_eq,
        BitVec.ofNat_add_ofNat]
    · intro k hk
      have hcw := copied_word (n := 8 * capOf 4) (k := k) (by rw [hqn]; exact hcopy) hF8 (by rw [hqn]; exact hq8)
        (by show _ + 32 < _; omega) (by rw [hqn]; show _ + 32 < _; omega) (by show 8 * k + 8 ≤ 32; omega)
      rw [hcw]
      exact hF1 k hk
    · simp only [Tactic.rf_get_x24]
      intro k hk
      have tk : (R .x24 + BitVec.ofNat 64 (8 * k)).toNat = (R .x24).toNat + 8 * k := toNat_add_ofNat (by omega)
      rw [heapW_keep hA1 hret1_14 hbR hRF' (by rw [tk]; simp only [Hole.Mem, Hole.stop]; omega)
        (hOut _ (by rw [tk]; omega))]
      exact hR1 k hk
    · rw [hqn]; exact hHS.mono (by decide)

end Rv64mc.ProofF.Whir.DeriveConfig
