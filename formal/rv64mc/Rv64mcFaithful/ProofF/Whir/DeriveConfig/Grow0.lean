/-
  Rv64mcFaithful.ProofF.Whir.DeriveConfig.Grow0

  `derive_config` from label 95 to label 103: the first level's rate `r + 6 - 3` computed, the count of four-folds
  `c = (log_n - 12) / 4` and the ladder's length `c + 2`, then `log_inv_rates`' `grow_one` (capacity 1 to 4, the
  rate copied).

  ## Main definitions

  * `G1`

  ## Main results

  * `grow0`
-/

import Rv64mcFaithful.ProofF.Whir.DeriveConfig.Grow

namespace Rv64mc.ProofF.Whir.DeriveConfig

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.GenF.Verifier.Whir.DeriveConfig (Link tmpl)

/-- **Label 103** (program counter 206): `log_inv_rates` grown to capacity 4 (still `[r]`), `folds = [6]`; `c` in
`s0`, `r + 3` in `s1`, `c + 2` in `s6`. -/
def G1 (env : EnvH) (live : List Hole) (τ : Nat) (top ret : Word) (regs : Reg → Word) (m : MachineState)
    (b a : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 0xffffffffffffff30#64 ∧ R .x8 = BitVec.ofNat 64 ((a + 4) / 4) ∧ R .x9 = regs .x12 + 3#64 ∧
    R .x20 = qw (2 * (15 * b + a) + 1) ∧ R .x21 = regs .x10 ∧ R .x22 = BitVec.ofNat 64 ((a + 4) / 4) + 2#64 ∧
    Ix b a regs ∧ Kp env live top ret regs m M ∧
    ∃ pF pR, Hd M top (qw (2 * (15 * b + a))) 1#64 pF 1#64 4#64 pR 1#64 ∧
      Vs env live τ (spent 1 + spent 4) M (b + 1) pF pR 1 4 1 1

set_option rv_sym.heap true in
/-- **Label 95 to label 103**: `log_inv_rates`' first grow. -/
theorem grow0 {env : EnvH} {p : Lprog (Op Reg) Reg} {i needG : Nat} {L : Link} {live : List Hole} {τ : Nat}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (E : Ent env p i needG L live τ Q ret top rest regs m) {b a : Nat}
    (hk : ∀ R M, G1 env live τ top ret regs m b a R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 206, ret, top⟩ :: rest, R, M⟩) {R : Reg → Word} {M : MachineState}
    (hS : SC env live τ top ret regs m b a R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 190, ret, top⟩ :: rest, R, M⟩ := by
  have hp := E.hp
  have hL := E.hL
  have hw := E.win
  have hstk := E.stk
  have hae := E.hae
  obtain ⟨h2, h9, h10, h20, h21, h22, ⟨hb, ha4, hrb, hra⟩, hK, pF, pR, ⟨s0, s8, s10, s18, s20, s28, s30⟩,
    hF, hRt, hF8, hR8, g, lv, hA, hlv, hbuf, hτ⟩ := hS
  have hK' : True → Kp env live top ret regs m M := fun _ => hK
  obtain ⟨hsv, hfr, hst, hcd⟩ := hK
  clear hsv
  have hlay := env.layout
  have hsl := hw.stackLimit_ge
  have t208 : (top + 18446744073709551408#64).toNat = top.toNat - 208 := toNat_neg rfl (by omega)
  have t176 : (top + 18446744073709551440#64).toNat = top.toNat - 176 := toNat_neg rfl (by omega)
  have t168 : (top + 18446744073709551448#64).toNat = top.toNat - 168 := toNat_neg rfl (by omega)
  have hbR : (⟨pR.toNat, alignSize (8 * 1)⟩ : Hole) ∈ lv := hlv.mem_iff.2 (List.mem_cons_self ..)
  have hbF : (⟨pF.toNat, alignSize (8 * 1)⟩ : Hole) ∈ lv :=
    hlv.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hτ' : g.list.hi ≤ τ + (spent 1 + spent 1) := hτ
  have hG := GrowSpecT.contractTH E.hgrow hae lv [⟨pR.toNat, alignSize (8 * 1)⟩] (τ + (spent 1 + spent 1))
  have hR := And.intro h2 (And.intro h9 (And.intro h10 (And.intro h20 (And.intro h21 h22))))
  rv_introT hR
  rv_symTH hp stop [206] with [hL] using [hG]
  all_goals try simp only [hdrCap, hdrPtr, Tactic.rf_set_x1, Tactic.rf_get_x10]
  all_goals try rw [memNat_word rfl, s20]
  all_goals try rw [memNat_word (a := top + 18446744073709551448#64) (by rw [t168, t176]; omega), s28]
  all_goals try simp only [show (1#64 : Word).toNat = 1 from rfl, oldBlocks, one_ne_zero, ↓reduceIte,
    List.mem_singleton, forall_eq]
  · exact ⟨1, rfl⟩
  · have htop := hw.top_le
    exact .inl ⟨by rw [t208, t176]; omega, by rw [t176]; omega⟩
  · exact hbR
  · exact ⟨g, hA, hbR, hτ'⟩
  · intro fr st r' m' hs hacc
    refine E.hstop fr st r' m' (HeapStop.mono hs ?_) hacc
    rw [show alignSize (8 * max (2 * 1) 4) = 32 by decide]
    simp only [configP, spent, ↓reduceIte]
    omega
  · obtain ⟨q, hcp, hqp, hq8, hqb, hqt, hHS, hcopy⟩ := grow_step
      (bufs' := fun q => [⟨q, alignSize (8 * max (2 * 1) 4)⟩, ⟨pF.toNat, alignSize (8 * 1)⟩])
      hA hτ' hlv hbuf (List.mem_cons_self ..) one_ne_zero
      (by simp only [hdrCap, Tactic.rf_set_x1, Tactic.rf_get_x10]; rw [memNat_word rfl, s20]; rfl)
      (by simp only [hdrPtr, Tactic.rf_set_x1, Tactic.rf_get_x10]
          rw [memNat_word (a := top + 18446744073709551448#64) (by rw [t168, t176]; omega), s28])
      hret1_16 (fun q => by rw [List.erase_cons_head])
    simp only [Tactic.rf_set_x1, Tactic.rf_get_x10] at hcp hqp
    have e4 : max (2 * 1) 4 = 4 := rfl
    rw [e4] at hcp hHS hqt
    have hhe := hw.heapEnd_le
    have hqn : (BitVec.ofNat 64 q).toNat = q := by rw [BitVec.toNat_ofNat]; omega
    have e448 : top + 18446744073709551440#64 + 8 = top + 18446744073709551448#64 := by
      rw [BitVec.add_assoc]; rfl
    have t200 : (top + 18446744073709551416#64).toNat = top.toNat - 200 := toNat_neg rfl (by omega)
    have t192 : (top + 18446744073709551424#64).toNat = top.toNat - 192 := toNat_neg rfl (by omega)
    have t184 : (top + 18446744073709551432#64).toNat = top.toNat - 184 := toNat_neg rfl (by omega)
    have t160 : (top + 18446744073709551456#64).toNat = top.toNat - 160 := toNat_neg rfl (by omega)
    have hkp : ∀ x : Word, top.toNat - 208 ≤ x.toNat → x.toNat ≠ top.toNat - 176 → x.toNat ≠ top.toNat - 168 →
        m1.getMem x = M.getMem x := fun x h1 h2 h3 =>
      grow_keep_stk hret1_14 (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2]; rw [t208]; omega)
        (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2]; rw [t208]; exact h1)
        (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10]; exact Tactic.ne_of_toNat (by rw [t176]; exact h2))
        (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10]; rw [e448]
            exact Tactic.ne_of_toNat (by rw [t168]; exact h3))
    have hS20 : m1.getMem (top + 18446744073709551440#64) = 4#64 := word_of_memNat hcp (by decide)
    have hS28 : m1.getMem (top + 18446744073709551448#64) = BitVec.ofNat 64 q :=
      word_of_memNat (by rw [t168, show top.toNat - 168 = (top + 18446744073709551440#64).toNat + 8 by
        rw [t176]; omega]; exact hqp) (by omega)
    have hnd := hlv.nodup_iff.1 (canon_nodup hA.1.2.2.1)
    have hRF : (⟨pF.toNat, alignSize (8 * 1)⟩ : Hole) ∉ [⟨pR.toNat, alignSize (8 * 1)⟩] := by
      intro h
      rw [List.mem_singleton] at h
      rw [h] at hnd
      simp at hnd
    have hFk := hA.1.2.2.1.block _ hbF
    rw [hA.1.1, hA.1.2.1] at hFk
    dsimp only [Hole.stop] at hFk
    have hRk := hA.1.2.2.1.block _ hbR
    rw [hA.1.1, hA.1.2.1] at hRk
    dsimp only [Hole.stop] at hRk
    have a8 : alignSize (8 * 1) = 16 := by decide
    rw [a8] at hFk hRk
    have hlvs : ∀ c ∈ live, c ∈ lv ∧ c ∉ [⟨pR.toNat, alignSize (8 * 1)⟩] := fun c hc =>
      ⟨hlv.mem_iff.2 (List.mem_append_right _ hc), fun h => (hbuf _ (List.mem_cons_self ..)).1
        (by rw [List.mem_singleton] at h; exact h ▸ hc)⟩
    refine hk _ _ ⟨rfl, shr_c hra, rfl, rfl, rfl, by show _ + 2#64 = _; rw [shr_c hra], ⟨hb, ha4, hrb, hra⟩,
      (hK' trivial).step (FrameW.mono hret1_14 fun x hx => Wp.of_heapW hx hlvs
        (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2]; rw [t208]; omega)
        (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10]
            rintro (h | h) <;> subst h
            · rw [t176]; omega
            · rw [e448,
                t168]; omega)) hret1_17 E.sp (by omega) (by obtain ⟨-, -, h, -⟩ := E.pre; rw [E.sp] at h; exact h),
      pF, BitVec.ofNat 64 q, ⟨?_, ?_, ?_, ?_, hS20, hS28, ?_⟩, ?_, ?_, hF8, by rw [hqn]; exact hq8, ?_⟩
    · rw [hkp _ (by rw [t208]) (by rw [t208]; omega) (by rw [t208]; omega)]; exact s0
    · rw [hkp _ (by rw [t200]; omega) (by rw [t200]; omega) (by rw [t200]; omega)]; exact s8
    · rw [hkp _ (by rw [t192]; omega) (by rw [t192]; omega) (by rw [t192]; omega)]; exact s10
    · rw [hkp _ (by rw [t184]; omega) (by rw [t184]; omega) (by rw [t184]; omega)]; exact s18
    · rw [hkp _ (by rw [t160]; omega) (by rw [t160]; omega) (by rw [t160]; omega)]; exact s30
    · intro k hk
      obtain rfl : k = 0 := by omega
      have e0 : pF + BitVec.ofNat 64 (8 * 0) = pF := by simp
      rw [e0, heapW_keep hA hret1_14 hbF hRF (by simp only [Hole.Mem, Hole.stop]; omega) ?_]
      · have := hF 0 (by omega)
        rwa [e0] at this
      · simp only [Tactic.rf_set_x1, Tactic.rf_get_x10]
        rintro (h | h)
        · have := congrArg BitVec.toNat h; rw [t176] at this; omega
        · rw [e448] at h; have := congrArg BitVec.toNat h; rw [t168] at this; omega
    · intro k hk
      obtain rfl : k = 0 := by omega
      rw [copied_word (n := 8 * 1) (by rw [hqn]; exact hcopy) hR8 (by rw [hqn]; exact hq8) (by omega)
        (by rw [hqn]; omega) (by omega)]
      exact hRt 0 (by omega)
    · rw [hqn]
      exact hHS.mono (by simp only [spent, ↓reduceIte]; decide)

end Rv64mc.ProofF.Whir.DeriveConfig
