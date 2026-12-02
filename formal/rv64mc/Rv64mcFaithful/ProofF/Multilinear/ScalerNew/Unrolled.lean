/-
  Rv64mcFaithful.ProofF.Multilinear.ScalerNew.Unrolled

  **A table's first 32 entries** (labels 57 to 226): from `I57`, the code computes the table's powers `x^b p`
  (`b < 5`, then `x^5 p`) inline and stores entries 1 to 31 (bits 0 to 4 unrolled; entry 0 is read, zero), to the
  inner loop's head (label 227, `I227` with `low = 0`).

  ## Main definitions

  * `W57`

  ## Main results

  * `cellW_blk`, `tab57`, `post57`, `unrolled`
-/

import Rv64mcFaithful.ProofF.Multilinear.ScalerNew.Cut

namespace Rv64mc.ProofF.Multilinear.ScalerNew

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.Model (Limbs eZero eAdd timesX ltimesX)
open Rv64mc.GenF.Verifier.Multilinear.Scaler.New (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needM : Nat} {top : Word}
  {m0 : MachineState} {live : List Hole} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}

/-- What labels 57 to 226 write: `sp + 0x48` and the table's first 32 entries. -/
def W57 (top A : Word) (a : Word) : Prop :=
  a = top + 0xffffffffffffff78#64 ∨ (A.toNat ≤ a.toNat ∧ a.toNat < A.toNat + 512)

/-- Doubleword `n` of the 32 entries from `K`. -/
theorem cellW_blk (r : Limbs) (K : Nat) {n : Nat} (hn : n < 64) :
    cellW r (K + 32) (2 * K + n) =
      if n % 2 = 0 then (tabVal r (K + n / 2)).1 else (tabVal r (K + n / 2)).2 := by
  unfold cellW cellV
  rw [show (2 * K + n) % 2 = n % 2 by omega, show (2 * K + n) / 2 = K + n / 2 by omega]
  simp only [show K + n / 2 < K + 32 by omega, ↓reduceIte]

/-- Entry `m` of table `11 t + j` from the table's first power. -/
theorem tab57 (r : Limbs) {t j m : Nat} (hj : j < 11) (hm : m < 64) :
    tabVal r (64 * (11 * t + j) + m) = bsum m (fun b => ltimesX^[b] (pw r t (6 * j))) 6 := by
  rw [tabVal_lo r hm, show (11 * t + j) / 11 = t by omega, show (11 * t + j) % 11 = j by omega]

/-- A store inside the first 32 entries is in `W57`. -/
theorem w57_blk {top A : Word} (hA : A.toNat + 1024 < 2 ^ 64) {c : Word} (hc : c.toNat < 512) :
    W57 top A (A + c) := by
  right
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  omega

theorem iter1 (f : Word → Word) (x : Word) : f^[1] x = f x := rfl
theorem iter2 (f : Word → Word) (x : Word) : f^[2] x = f (f x) := rfl
theorem iter3 (f : Word → Word) (x : Word) : f^[3] x = f (f (f x)) := rfl
theorem iter4 (f : Word → Word) (x : Word) : f^[4] x = f (f (f (f x))) := rfl
theorem iter5 (f : Word → Word) (x : Word) : f^[5] x = f (f (f (f (f x)))) := rfl

/-- **The state at label 227 from the part's writes.** -/
theorem post57 (F : Fx env p i L needM top m0) {regs : Reg → Word} {τ P : Nat} {r : Limbs} {t j : Nat}
    {R R' : Reg → Word} {M M' : MachineState} {A : Word} (hI : I57 env top live τ regs m0 P r t j R M)
    (h2 : regs .x2 = top) (hA : R .x14 = A) (hF : FrameW (W57 top A) M M') (hc : M'.code = M.code) (hs : env.Static M')
    (hin : ∀ n < 64, M'.getMem (A + BitVec.ofNat 64 (8 * n)) =
      cellW r (64 * (11 * t + j) + 32) (2 * (64 * (11 * t + j)) + n))
    (r2 : R' .x2 = top + 0xffffffffffffff30#64) (r14 : R' .x14 = A) (r15 : R' .x15 = R .x15)
    (r13 : R' .x13 = R .x15) (r17 : R' .x17 = 0#64) (r10 : R' .x10 = (pw r t (6 * j + 5)).1)
    (r11 : R' .x11 = (pw r t (6 * j + 5)).2) (r24 : R' .x24 = (pw r t (6 * j + 4)).1 <<< 1)
    (r22 : R' .x22 = (pw r t (6 * j + 4)).2 <<< 1) (r12 : R' .x12 = 32#64) :
    I227 env top live τ regs m0 P r t j 0 R' M' := by
  obtain ⟨ht, hj, hB, hS, h14, h15, -, -, -, l40, l38, l30, l28, l20, hT⟩ := hI
  rw [hA] at h14
  have hwf := F.win.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  obtain ⟨hB0, hB1, hB2, -⟩ := id hB
  have hK : 64 * (11 * t + j) + 32 ≤ 1408 := by omega
  have e136 : (top + 0xffffffffffffff78#64).toNat = top.toNat - 136 := toNat_neg rfl (by omega)
  have kp : ∀ (c : Word) (k : Nat), c.toNat + k = 2 ^ 64 → 104 < k → k ≤ 208 → k ≠ 136 →
      M'.getMem (top + c) = M.getMem (top + c) := fun c k hc h1 h2 h3 => hF _ fun hx => by
    have ec := toNat_neg (t := top) hc (by omega)
    rcases hx with hx | hx
    · have := congrArg BitVec.toNat hx
      rw [ec, e136] at this
      omega
    · rw [ec] at hx; omega
  refine ⟨ht, hj, by omega, hB, ?_, by rw [r14]; exact h14, by rw [r15]; exact h15, by rw [r13]; simpa using h15,
    r17, r10, r11, r24, r22, r12, by rw [kp _ 144 rfl (by omega) (by omega) (by omega)]; exact l40,
    by rw [kp _ 152 rfl (by omega) (by omega) (by omega)]; exact l38,
    by rw [kp _ 160 rfl (by omega) (by omega) (by omega)]; exact l30,
    by rw [kp _ 168 rfl (by omega) (by omega) (by omega)]; exact l28,
    by rw [kp _ 176 rfl (by omega) (by omega) (by omega)]; exact l20, ?_⟩
  · refine hS.keep hB F.win (by omega) h2 hF (fun a hx => ?_) hc hs r2
      (by rw [kp _ 208 rfl (by omega) (by omega) (by omega)]; exact hS.2.2.1)
      (by rw [kp _ 184 rfl (by omega) (by omega) (by omega)]; exact hS.2.2.2.1)
      (by rw [kp _ 192 rfl (by omega) (by omega) (by omega)]; exact hS.2.2.2.2.1)
      (by rw [kp _ 200 rfl (by omega) (by omega) (by omega)]; exact hS.2.2.2.2.2.1)
    rcases hx with hx | hx
    · subst hx
      left
      rw [e136]
      omega
    · right; omega
  · refine hT.block (fun k hk1 hk2 w hw => ?_) fun w hw1 hw2 hw3 => hF w fun hx => ?_
    · obtain ⟨n, rfl⟩ : ∃ n, k = 2 * (64 * (11 * t + j)) + n := ⟨k - 2 * (64 * (11 * t + j)), by omega⟩
      have e : w = A + BitVec.ofNat 64 (8 * n) := BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_add, h14, BitVec.toNat_ofNat]; omega)
      rw [e, hin n (by omega)]
    · rcases hx with hx | hx
      · subst hx
        rw [e136] at hw2 hw3
        omega
      · omega

set_option rv_sym.heap true in
set_option maxHeartbeats 1400000 in -- one executor run: 170 instructions, 62 stores, 64 cells read back
/-- **Labels 57 to 226.** -/
theorem unrolled (F : Fx env p i L needM top m0) {regs : Reg → Word} {τ P : Nat} {r : Limbs} {t j : Nat}
    (h2r : regs .x2 = top)
    (hk : ∀ R' M', I227 env top live τ regs m0 P r t j 0 R' M' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 454, ret, top⟩ :: rest, R', M'⟩)
    (R : Reg → Word) (M : MachineState) (hI : I57 env top live τ regs m0 P r t j R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 114, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hW := F.win
  have hI' := hI
  obtain ⟨ht, hj, hB, hS, h14, h15, h19, h18, h12, -, -, -, -, -, hT⟩ := hI'
  obtain ⟨hB0, hB1, hB2, -⟩ := id hB
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hSt : env.Static M := hS.2.2.2.2.2.2.2.1
  generalize hA : R .x14 = A at h14 hI
  generalize hA5 : R .x15 = A5 at h15
  have hR := And.intro hS.1 (And.intro hA (And.intro hA5 (And.intro h19 (And.intro h18 h12))))
  have hA1 : A.toNat + 1024 ≤ 0x78000000 := by omega
  have hA0 : 0x10000000 ≤ A.toNat := by omega
  have ht1 : 0xa0000000 + 208 ≤ top.toNat := by omega
  have ht2 : top.toNat ≤ 0xc0000000 := by omega
  have hWM : WindowsH env top M := hW.after hS.2.2.2.2.2.2.2.2.1
  have hK : 64 * (11 * t + j) < 1408 := by omega
  have e8A : (A + 8#64).toNat = A.toNat + 8 := by rw [BitVec.toNat_add]; simp; omega
  have hz : M.getMem A = 0#64 := by
    rw [hT (2 * (64 * (11 * t + j))) (by omega) A (by omega)]
    simp [cellW, cellV, eZero]
  have hz8 : M.getMem (A + 8#64) = 0#64 := by
    rw [hT (2 * (64 * (11 * t + j)) + 1) (by omega) (A + 8#64) (by omega)]
    simp [cellW, cellV, eZero, show (2 * (64 * (11 * t + j)) + 1) / 2 = 64 * (11 * t + j) by omega]
  have e136 : (top + 0xffffffffffffff78#64).toNat = top.toNat - 136 := toNat_neg rfl (by omega)
  rv_introT hR
  rv_symTH hp
  simp only [hz, hz8, BitVec.xor_zero, BitVec.zero_xor, tx0, tx1, tx1']
  refine hk _ _ (post57 F hI h2r hA ?_ ?_ ?_ ?_ rfl ?_ ?_ ?_ rfl ?_ ?_ ?_ ?_ ?_)
  · rv_frameTH
    all_goals unfold W57
    all_goals first
      | (left; with_reducible rfl)
      | (right; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  · simp only [MachineState.code_setMem]
  · rv_staticTH
  · intro n hn
    rw [cellW_blk r _ hn]
    have hs0 : ∀ v, (M.setMem (top + 0xffffffffffffff78#64) v).getMem (A + 0#64) = 0#64 := fun v => by
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [BitVec.add_zero, e136]; omega)),
        BitVec.add_zero, hz]
    have hs8 : ∀ v, (M.setMem (top + 0xffffffffffffff78#64) v).getMem (A + 8#64) = 0#64 := fun v => by
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e8A, e136]; omega)), hz8]
    interval_cases n <;>
    · simp (disch := decide) only [Nat.reduceMul, gsn, MachineState.getMem_setMem_eq, hs0, hs8, Nat.reduceMod,
        Nat.reduceDiv, ↓reduceIte, Nat.add_zero, Nat.reduceEqDiff, tabVal_base, eZero]
      first
      | done
      | rw [tab57 r hj (by omega)]
        simp only [bsum, Nat.testBit_eq_decide_div_mod_eq, Nat.reducePow, Nat.reduceDiv, Nat.reduceMod, decide_true,
          decide_false, Nat.reduceEqDiff, ↓reduceIte, Bool.false_eq_true, eAdd, eZero, ltimesX_iter,
          Function.iterate_zero, id_eq, iter1, iter2, iter3, iter4, BitVec.zero_xor]
        first | done | ac_rfl
  all_goals first
    | rfl
    | (rw [Tactic.rf_get_x10, pw_iter]; rfl)
    | (rw [Tactic.rf_get_x11, pw_iter]; rfl)
    | (rw [Tactic.rf_get_x24, pw_iter]; rfl)
    | (rw [Tactic.rf_get_x22, pw_iter]; rfl)
    | (rw [Tactic.rf_get_x13]; exact hA5.symm)
    | (rw [Tactic.rf_get_x15]; exact hA5.symm)

end Rv64mc.ProofF.Multilinear.ScalerNew
