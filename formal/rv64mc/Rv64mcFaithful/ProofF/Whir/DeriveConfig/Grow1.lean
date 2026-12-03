/-
  Rv64mcFaithful.ProofF.Whir.DeriveConfig.Grow1

  `derive_config` from label 103 to the loop's head (label 127): the first level's rate stored
  (`log_inv_rates = [r, r + 3]`), then `folds`' `grow_one` (capacity 1 to 4, the `6` copied) and the first level's
  fold `4` stored (`folds = [6, 4]`), the loop's registers set: `LS 2`.

  ## Main definitions

  * `LS`

  ## Main results

  * `grow1`
-/

import Rv64mcFaithful.ProofF.Whir.DeriveConfig.Grow0

namespace Rv64mc.ProofF.Whir.DeriveConfig

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.GenF.Verifier.Whir.DeriveConfig (Link tmpl)

/-- **The loop's head** (label 127, and the exit's test at label 152) with `n` levels built, `2 ≤ n ≤ c + 2`
(`c = (a + 4) / 4`): both vectors of length `n` and capacity `capOf n`, `folds` at `s1`, `log_inv_rates` at `s8`;
`n` in `s0`, `8 (n - 2)` in `s9`, `c + 2` in `s6`, `-c` in `s11`, `2` in `s7`, `4` in `s10`. -/
def LS (env : EnvH) (live : List Hole) (τ : Nat) (top ret : Word) (regs : Reg → Word) (m : MachineState)
    (b a n : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 0xffffffffffffff30#64 ∧ R .x8 = BitVec.ofNat 64 n ∧ R .x10 = regs .x10 ∧
    R .x20 = qw (2 * (15 * b + a) + 1) ∧ R .x21 = regs .x10 ∧ R .x22 = BitVec.ofNat 64 ((a + 4) / 4) + 2#64 ∧
    R .x23 = 2#64 ∧ R .x25 = BitVec.ofNat 64 (8 * (n - 2)) ∧ R .x26 = 4#64 ∧
    R .x27 = 0#64 - BitVec.ofNat 64 ((a + 4) / 4) ∧ 2 ≤ n ∧ n ≤ (a + 4) / 4 + 2 ∧ Ix b a regs ∧
    Kp env live top ret regs m M ∧
    Hd M top (qw (2 * (15 * b + a))) (BitVec.ofNat 64 (capOf n)) (R .x9) (BitVec.ofNat 64 n)
      (BitVec.ofNat 64 (capOf n)) (R .x24) (BitVec.ofNat 64 n) ∧
    Vs env live τ (spent (capOf n) + spent (capOf n)) M (b + 1) (R .x9) (R .x24) (capOf n) (capOf n) n n

/-- The second of two distinct blocks erased. -/
theorem erase_pair {x y : Hole} (h : x ≠ y) : [x, y].erase y = [x] := by
  simp [h]

set_option maxHeartbeats 550000 in -- one executor run: 15 instructions, a grow, two stores into the vectors
set_option rv_sym.heap true in
/-- **Label 103 to the loop's head**: `folds`' first grow, the first level. -/
theorem grow1 {env : EnvH} {p : Lprog (Op Reg) Reg} {i needG : Nat} {L : Link} {live : List Hole} {τ : Nat}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (E : Ent env p i needG L live τ Q ret top rest regs m) {b a : Nat}
    (hk : ∀ R M, LS env live τ top ret regs m b a 2 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 254, ret, top⟩ :: rest, R, M⟩) {R : Reg → Word} {M : MachineState}
    (hS : G1 env live τ top ret regs m b a R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 206, ret, top⟩ :: rest, R, M⟩ := by
  have hp := E.hp
  have hL := E.hL
  have hw := E.win
  have hstk := E.stk
  have hae := E.hae
  obtain ⟨h2, h8, h9, h20, h21, h22, ⟨hb, ha4, hrb, hra⟩, hK, pF, pR, ⟨s0, s8, s10, s18, s20, s28, s30⟩,
    hF, hRt, hF8, hR8, g, lv, hA, hlv, hbuf, hτ⟩ := hS
  have hK' : True → Kp env live top ret regs m M := fun _ => hK
  obtain ⟨hsv, hfr, hst, hcd⟩ := hK
  clear hsv
  have hlay := env.layout
  have hsl := hw.stackLimit_ge
  have hbR : (⟨pR.toNat, alignSize (8 * 4)⟩ : Hole) ∈ lv := hlv.mem_iff.2 (List.mem_cons_self ..)
  have hbF : (⟨pF.toNat, alignSize (8 * 1)⟩ : Hole) ∈ lv :=
    hlv.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hRk := hA.1.2.2.1.block _ hbR
  rw [hA.1.1, hA.1.2.1] at hRk
  dsimp only [Hole.stop] at hRk
  have hG := GrowSpecT.contractTH E.hgrow hae lv [⟨pF.toNat, alignSize (8 * 1)⟩] (τ + (spent 1 + spent 4))
  have hR := And.intro h2 (And.intro h8 (And.intro h9 (And.intro h20 (And.intro h21 h22))))
  rv_introT hR
  have htop := hw.top_le
  have hhe := hw.heapEnd_le
  have hss := env.stat_le_stack
  have t208 : (top + 18446744073709551408#64).toNat = top.toNat - 208 := toNat_neg rfl (by omega)
  have t200 : (top + 18446744073709551416#64).toNat = top.toNat - 200 := toNat_neg rfl (by omega)
  have t192 : (top + 18446744073709551424#64).toNat = top.toNat - 192 := toNat_neg rfl (by omega)
  have t184 : (top + 18446744073709551432#64).toNat = top.toNat - 184 := toNat_neg rfl (by omega)
  have t176 : (top + 18446744073709551440#64).toNat = top.toNat - 176 := toNat_neg rfl (by omega)
  have t168 : (top + 18446744073709551448#64).toNat = top.toNat - 168 := toNat_neg rfl (by omega)
  have t160 : (top + 18446744073709551456#64).toNat = top.toNat - 160 := toNat_neg rfl (by omega)
  have a32 : alignSize (8 * 4) = 32 := by decide
  have a16 : alignSize (8 * 1) = 16 := by decide
  rw [a32] at hRk
  have hp8 : (pR + 8#64).toNat = pR.toNat + 8 := toNat_add_ofNat (by omega)
  have hm8 : (⟨pR.toNat, alignSize (8 * 4)⟩ : Hole).Mem (pR + 8#64).toNat := by
    rw [hp8, a32]; simp only [Hole.Mem, Hole.stop]; omega
  have hFk := hA.1.2.2.1.block _ hbF
  rw [hA.1.1, hA.1.2.1, a16] at hFk
  dsimp only [Hole.stop] at hFk
  have hnd := hlv.nodup_iff.1 (canon_nodup hA.1.2.2.1)
  have hRF : (⟨pR.toNat, alignSize (8 * 4)⟩ : Hole) ≠ ⟨pF.toNat, alignSize (8 * 1)⟩ := by
    intro h; rw [h] at hnd; simp at hnd
  -- the memory at the call, `log_inv_rates[1]` and its length stored
  have hA1 : AllocAt env.alloc ((M.setMem (pR + 8#64) (regs .x12 + 3#64)).setMem (top + 18446744073709551456#64)
      2#64) g lv := allocAt_store (allocAt_blk hA hbR hm8) (by rw [t160]; omega)
  have hM1 : ∀ x : Word, x ≠ pR + 8#64 → x ≠ top + 18446744073709551456#64 →
      ((M.setMem (pR + 8#64) (regs .x12 + 3#64)).setMem (top + 18446744073709551456#64) 2#64).getMem x =
        M.getMem x := fun x h1 h2 => by
    rw [MachineState.getMem_setMem_ne h2, MachineState.getMem_setMem_ne h1]
  rv_symTH hp stop [254] with [hL] using [hG]
  all_goals try rw [s28]
  all_goals try simp only [s28] at hret1_14 hret1_16
  all_goals try simp only [hdrCap, hdrPtr, Tactic.rf_set_x1, Tactic.rf_get_x10]
  all_goals try rw [memNat_word rfl, hM1 _ (Tactic.ne_of_toNat (by rw [t200, hp8]; omega))
    (Tactic.ne_of_toNat (by rw [t200, t160]; omega)), s8]
  all_goals try rw [memNat_word (a := top + 18446744073709551424#64) (by rw [t192, t200]; omega),
    hM1 _ (Tactic.ne_of_toNat (by rw [t192, hp8]; omega)) (Tactic.ne_of_toNat (by rw [t192, t160]; omega)), s10]
  all_goals try simp only [show (1#64 : Word).toNat = 1 from rfl, oldBlocks, one_ne_zero, ↓reduceIte,
    List.mem_singleton, forall_eq]
  · exact ⟨1, rfl⟩
  · exact .inl ⟨by rw [t208, t200]; omega, by rw [t200]; omega⟩
  · exact hbF
  · exact ⟨g, hA1, hbF, hτ⟩
  · intro fr st r' m' hs hacc
    refine E.hstop fr st r' m' (HeapStop.mono hs ?_) hacc
    rw [show alignSize (8 * max (2 * 1) 4) = 32 by decide]
    have hsp : spent 1 + spent 4 = 64 := by decide
    simp only [configP]
    omega
  all_goals
    obtain ⟨q, hcp, hqp, hq8, hqb, hqt, hHS, hcopy⟩ := grow_step
      (bufs' := fun q => [⟨pR.toNat, alignSize (8 * 4)⟩, ⟨q, alignSize (8 * max (2 * 1) 4)⟩])
      hA1 hτ hlv hbuf (List.mem_cons_of_mem _ (List.mem_cons_self ..)) one_ne_zero
      (by simp only [hdrCap, Tactic.rf_set_x1, Tactic.rf_get_x10]
          rw [memNat_word rfl, hM1 _ (Tactic.ne_of_toNat (by rw [t200, hp8]; omega))
            (Tactic.ne_of_toNat (by rw [t200, t160]; omega)), s8]; rfl)
      (by simp only [hdrPtr, Tactic.rf_set_x1, Tactic.rf_get_x10]
          rw [memNat_word (a := top + 18446744073709551424#64) (by rw [t192, t200]; omega),
            hM1 _ (Tactic.ne_of_toNat (by rw [t192, hp8]; omega)) (Tactic.ne_of_toNat (by rw [t192, t160]; omega)),
            s10])
      hret1_16 (fun q => by rw [erase_pair hRF]; exact .swap _ _ _)
    simp only [Tactic.rf_set_x1, Tactic.rf_get_x10] at hcp hqp
    have e4 : max (2 * 1) 4 = 4 := rfl
    rw [e4] at hcp hHS hqt
    rw [a32] at hqt
    have hqn : (BitVec.ofNat 64 q).toNat = q := by rw [BitVec.toNat_ofNat]; omega
    have hS10 : m1.getMem (top + 18446744073709551424#64) = BitVec.ofNat 64 q :=
      word_of_memNat (by rw [t192, show top.toNat - 192 = (top + 18446744073709551416#64).toNat + 8 by
        rw [t200]; omega]; exact hqp) (by omega)
    have hq8' : (BitVec.ofNat 64 q + 8#64).toNat = q + 8 := by rw [toNat_add_ofNat (by rw [hqn]; omega), hqn]
  · rw [hS10]; exact hw.heap (by rw [hq8']; omega) (by rw [hq8']; omega)
  · rw [hS10, hq8']; omega
  · refine WindowsH.noCodeAt_of_code hw ?_ ?_ (by decide)
    · simp only [MachineState.code_setMem, hret1_17, hcd]
    · rw [hS10]; exact hw.heap (by rw [hq8']; omega) (by rw [hq8']; omega)
  · rw [hS10]
    have e448 : top + 18446744073709551416#64 + 8 = top + 18446744073709551424#64 := by
      rw [BitVec.add_assoc]; rfl
    have hkp : ∀ x : Word, top.toNat - 208 ≤ x.toNat → x.toNat ≠ top.toNat - 200 → x.toNat ≠ top.toNat - 192 →
        m1.getMem x = ((M.setMem (pR + 8#64) (regs .x12 + 3#64)).setMem (top + 18446744073709551456#64)
          2#64).getMem x := fun x h1 h2 h3 =>
      grow_keep_stk hret1_14 (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2]; rw [t208]; omega)
        (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2]; rw [t208]; exact h1)
        (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10]; exact Tactic.ne_of_toNat (by rw [t200]; exact h2))
        (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10]; rw [e448]
            exact Tactic.ne_of_toNat (by rw [t192]; exact h3))
    have hS8 : m1.getMem (top + 18446744073709551416#64) = 4#64 := word_of_memNat hcp (by decide)
    have hbRF : (⟨pR.toNat, alignSize (8 * 4)⟩ : Hole) ∉ [⟨pF.toNat, alignSize (8 * 1)⟩] := by
      rw [List.mem_singleton]; exact hRF
    have hOut : ∀ x : Word, env.stackLimit.toNat > x.toNat → ¬ (fun regs (_ : MachineState) a =>
        a = regs Reg.x10 ∨ a = regs Reg.x10 + 8) (updReg (Tactic.rf (R Reg.x0) L.s3.hi (top + 18446744073709551408#64)
          (R Reg.x3) (R Reg.x4) (R Reg.x5) (R Reg.x6) (R Reg.x7) (BitVec.ofNat 64 ((a + 4) / 4)) (regs Reg.x12 + 3#64)
          (top + 18446744073709551416#64) (R Reg.x11) (R Reg.x12) (R Reg.x13) (R Reg.x14) (R Reg.x15) (R Reg.x16)
          (R Reg.x17) (R Reg.x18) (R Reg.x19) (qw (2 * (15 * b + a) + 1)) (regs Reg.x10)
          (BitVec.ofNat 64 ((a + 4) / 4) + 2#64) (2#64) pR (R Reg.x25) (R Reg.x26) (R Reg.x27) (R Reg.x28) (R Reg.x29)
          (R Reg.x30) (R Reg.x31)) Reg.x1 (L.base + 440#64))
        ((M.setMem (pR + 8#64) (regs Reg.x12 + 3#64)).setMem (top + 18446744073709551456#64) 2#64) x := by
      intro x hx
      simp only [Tactic.rf_set_x1, Tactic.rf_get_x10]
      rintro (h | h)
      · rw [h, t200] at hx; omega
      · rw [h, e448, t192] at hx; omega
    have hqn8 : (BitVec.ofNat 64 q + 8#64).toNat = q + 8 := hq8'
    have hs12 : regs .x12 = BitVec.ofNat 64 (b + 1) := by
      apply BitVec.eq_of_toNat_eq; rw [hrb, BitVec.toNat_ofNat]; omega
    have hlvs : ∀ c ∈ live, c ∈ lv ∧ c ∉ [⟨pF.toNat, alignSize (8 * 1)⟩] := fun c hc =>
      ⟨hlv.mem_iff.2 (List.mem_append_right _ hc), fun h => (hbuf _ (List.mem_cons_of_mem _
        (List.mem_cons_self ..))).1 (by rw [List.mem_singleton] at h; exact h ▸ hc)⟩
    have hqm : (⟨q, alignSize (8 * 4)⟩ : Hole).Mem (BitVec.ofNat 64 q + 8#64).toNat := by
      rw [hqn8, a32]; simp only [Hole.Mem, Hole.stop]; omega
    have hWp1 : FrameW (Wp env live top (regs .x10)) M
        ((M.setMem (pR + 8#64) (regs .x12 + 3#64)).setMem (top + 18446744073709551456#64) 2#64) :=
      ((FrameW.refl _ M).setMem (Wp.blk hA hbR (hbuf _ (List.mem_cons_self ..)).1
        (fun c hc => (hlvs c hc).1) hm8)).setMem (Wp.stk (by rw [t160]; omega) (by rw [t160]; omega))
    refine hk _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, le_refl _, by omega, ⟨hb, ha4, hrb, hra⟩,
      (hK' trivial).step (((hWp1.trans hret1_14 fun x hx => Wp.of_heapW hx hlvs
        (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2]; rw [t208]; omega)
        (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10]
            rintro (h | h) <;> subst h
            · rw [t200]; omega
            · rw [e448, t192]; omega)).setMem (Wp.stk (by rw [t184]; omega) (by rw [t184]; omega))).setMem
          (HS.wp hHS (List.mem_cons_of_mem _ (List.mem_cons_self ..)) hqm))
        (by simp only [MachineState.code_setMem, hret1_17]) E.sp (by omega)
        (by obtain ⟨-, -, h, -⟩ := E.pre; rw [E.sp] at h; exact h), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, by show (BitVec.ofNat 64 q).toNat % 8 = 0; rw [hqn]; exact hq8, hR8, ?_⟩⟩
    all_goals try simp only [Tactic.rf_get_x9, Tactic.rf_get_x24]
    all_goals try rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [hqn8]; first
      | rw [t208]; omega | rw [t200]; omega | rw [t192]; omega | rw [t184]; omega | rw [t176]; omega
      | rw [t168]; omega | rw [t160]; omega))]
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [t208, t184]; omega)),
        hkp _ (by rw [t208]) (by rw [t208]; omega) (by rw [t208]; omega),
        hM1 _ (Tactic.ne_of_toNat (by rw [t208, hp8]; omega)) (Tactic.ne_of_toNat (by rw [t208, t160]; omega)), s0]
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [t200, t184]; omega)), hS8]; rfl
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [t192, t184]; omega)), hS10]
    · rw [MachineState.getMem_setMem_eq]
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [t176, t184]; omega)),
        hkp _ (by rw [t176]; omega) (by rw [t176]; omega) (by rw [t176]; omega),
        hM1 _ (Tactic.ne_of_toNat (by rw [t176, hp8]; omega)) (Tactic.ne_of_toNat (by rw [t176, t160]; omega)), s20]
      rfl
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [t168, t184]; omega)),
        hkp _ (by rw [t168]; omega) (by rw [t168]; omega) (by rw [t168]; omega),
        hM1 _ (Tactic.ne_of_toNat (by rw [t168, hp8]; omega)) (Tactic.ne_of_toNat (by rw [t168, t160]; omega)), s28]
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [t160, t184]; omega)),
        hkp _ (by rw [t160]; omega) (by rw [t160]; omega) (by rw [t160]; omega), MachineState.getMem_setMem_eq]
    · intro k hk
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · have e0 : BitVec.ofNat 64 q + BitVec.ofNat 64 (8 * 0) = BitVec.ofNat 64 q := by simp
        rw [e0, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [hqn8, hqn]; omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [hqn, t184]; omega))]
        have hc0 := copied_word (k := 0) (by rw [hqn]; exact hcopy) hF8 (by rw [hqn]; exact hq8) (by omega)
          (by rw [hqn]; omega) (by omega)
        rw [e0] at hc0
        rw [hc0, show pF + BitVec.ofNat 64 (8 * 0) = pF by simp]
        have hpF8 : pF.toNat + 16 ≤ pR.toNat ∨ pR.toNat + 32 ≤ pF.toNat := by
          rcases Nat.lt_or_ge pF.toNat pR.toNat with h | h
          · left
            by_contra hc
            have := hA.1.2.2.1.eq_of_mem (List.mem_append_right _ hbR) (List.mem_append_right _ hbF)
              (x := pR.toNat) (by rw [a32]; simp only [Hole.Mem, Hole.stop]; omega)
              (by rw [a16]; simp only [Hole.Mem, Hole.stop]; omega)
            exact hRF this
          · right
            by_contra hc
            have := hA.1.2.2.1.eq_of_mem (List.mem_append_right _ hbR) (List.mem_append_right _ hbF)
              (x := pF.toNat) (by rw [a32]; simp only [Hole.Mem, Hole.stop]; omega)
              (by rw [a16]; simp only [Hole.Mem, Hole.stop]; omega)
            exact hRF this
        rw [hM1 _ (Tactic.ne_of_toNat (by rw [hp8]; omega)) (Tactic.ne_of_toNat (by rw [t160]; omega))]
        have := hF 0 (by omega)
        rwa [show pF + BitVec.ofNat 64 (8 * 0) = pF by simp] at this
      · show MachineState.getMem _ (_ + BitVec.ofNat 64 8) = BitVec.ofNat 64 4
        rw [show BitVec.ofNat 64 8 = 8#64 from rfl, MachineState.getMem_setMem_eq]
    · have hqR : q + 32 ≤ pR.toNat ∨ pR.toNat + 32 ≤ q := by
        obtain ⟨g2, lv2, hA2, hp2, -, -⟩ := hHS
        have hnd2 := hp2.nodup_iff.1 (canon_nodup hA2.1.2.2.1)
        have hm1 : (⟨pR.toNat, alignSize (8 * 4)⟩ : Hole) ∈ lv2 := hp2.mem_iff.2 (List.mem_cons_self ..)
        have hm2 : (⟨q, alignSize (8 * 4)⟩ : Hole) ∈ lv2 :=
          hp2.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have hne : (⟨pR.toNat, alignSize (8 * 4)⟩ : Hole) ≠ ⟨q, alignSize (8 * 4)⟩ := by
          intro h; rw [h] at hnd2; simp at hnd2
        rcases Nat.lt_or_ge q pR.toNat with h | h
        · left
          by_contra hc
          exact hne (hA2.1.2.2.1.eq_of_mem (List.mem_append_right _ hm1) (List.mem_append_right _ hm2)
            (x := pR.toNat) (by rw [a32]; simp only [Hole.Mem, Hole.stop]; omega)
            (by rw [a32]; simp only [Hole.Mem, Hole.stop]; omega))
        · right
          by_contra hc
          exact hne (hA2.1.2.2.1.eq_of_mem (List.mem_append_right _ hm1) (List.mem_append_right _ hm2)
            (x := q) (by rw [a32]; simp only [Hole.Mem, Hole.stop]; omega)
            (by rw [a32]; simp only [Hole.Mem, Hole.stop]; omega))
      intro k hk
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · rw [show pR + BitVec.ofNat 64 (8 * 0) = pR by simp,
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [hqn8]; omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [t184]; omega)),
          heapW_keep hA1 hret1_14 hbR hbRF (by rw [a32]; simp only [Hole.Mem, Hole.stop]; omega)
            (hOut _ (by omega)),
          hM1 _ (Tactic.ne_of_toNat (by rw [hp8]; omega)) (Tactic.ne_of_toNat (by rw [t160]; omega))]
        have := hRt 0 (by omega)
        rwa [show pR + BitVec.ofNat 64 (8 * 0) = pR by simp] at this
      · show MachineState.getMem _ (pR + BitVec.ofNat 64 8) = BitVec.ofNat 64 (b + 1 + 3 * 1)
        rw [show BitVec.ofNat 64 8 = 8#64 from rfl,
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [hqn8, hp8]; omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [hp8, t184]; omega)),
          heapW_keep hA1 hret1_14 hbR hbRF (by rw [hp8, a32]; simp only [Hole.Mem, Hole.stop]; omega)
            (hOut _ (by rw [hp8]; omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [hp8, t160]; omega)),
          MachineState.getMem_setMem_eq, hs12, BitVec.ofNat_add_ofNat]
    · rw [hqn, show capOf 2 = 4 from rfl]
      exact ((hHS.setMem (.inl (by rw [t184]; omega))).setMem
        (.inr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), hqm⟩)).mono (by decide)

end Rv64mc.ProofF.Whir.DeriveConfig
