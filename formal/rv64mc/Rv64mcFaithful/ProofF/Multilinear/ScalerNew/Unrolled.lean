/-
  Rv64mcFaithful.ProofF.Multilinear.ScalerNew.Unrolled

  **A table's first 32 entries** (labels 57 to 226): from `I57`, the code computes the table's powers `x^b p`
  (`b < 5`, then `x^5 p`) inline and stores entries 1 to 31 (bits 0 to 4 unrolled; entry 0 is read, zero), to the
  inner loop's head (label 227, `I227` with `low = 0`). The run is cut at label 137 (`C137`) and at label 180
  (`C180`), where the live registers hold entries and powers in their Model form.

  ## Main definitions

  * `W57`, `C137`, `C180`

  ## Main results

  * `cellW_blk`, `tab57`, `post57`, `part57`, `part137`, `part180`, `unrolled`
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

/-- An entry's limb, `(tabVal r (64 q + m)).k`, as the sum of its powers of the table's first power. -/
local macro "entry_val" : tactic => `(tactic| (
  rw [tab57 _ ‹_ < 11› (by omega)]
  simp only [bsum, Nat.testBit_eq_decide_div_mod_eq, Nat.reducePow, Nat.reduceDiv, Nat.reduceMod, decide_true,
    decide_false, Nat.reduceEqDiff, ↓reduceIte, Bool.false_eq_true, eAdd, eZero, ltimesX_iter,
    Function.iterate_zero, id_eq, iter1, iter2, iter3, iter4, BitVec.zero_xor, Tactic.rf]
  first | done | ac_rfl))

/-- **Label 137, entries 17 to 23 stored**, from label 57's memory `M` (table `K = 64 q` at `A`, its first power
`p = pw r t (6 j)`): entries 1 to 8 and 24 in the registers, `x^3 p` and `x^4 p`, `x^3 p` shifted left (its second
limb in `s4`, its first at `sp + 0x48`); entry 0 and entries 17 to 23 in memory. -/
def C137 (env : EnvH) (top : Word) (r : Limbs) (t j K : Nat) (A A5 : Word) (M : MachineState) (R : Reg → Word)
    (M' : MachineState) : Prop :=
  FrameW (W57 top A) M M' ∧ M'.code = M.code ∧ env.Static M' ∧
    (∀ n < 64, n < 2 ∨ 34 ≤ n ∧ n < 48 →
      M'.getMem (A + BitVec.ofNat 64 (8 * n)) = cellW r (K + 32) (2 * K + n)) ∧
    M'.getMem (top + 0xffffffffffffff78#64) = (pw r t (6 * j + 3)).1 <<< 1 ∧
    R .x2 = top + 0xffffffffffffff30#64 ∧ R .x14 = A ∧ R .x15 = A5 ∧ R .x17 = 0#64 ∧ R .x12 = 32#64 ∧
    R .x5 = 0#64 ∧ R .x6 = 0#64 ∧
    R .x23 = (tabVal r (K + 1)).1 ∧ R .x21 = (tabVal r (K + 2)).1 ∧ R .x26 = (tabVal r (K + 3)).1 ∧
    R .x19 = (tabVal r (K + 4)).1 ∧ R .x11 = (tabVal r (K + 5)).1 ∧ R .x18 = (tabVal r (K + 6)).1 ∧
    R .x9 = (tabVal r (K + 7)).1 ∧ R .x13 = (tabVal r (K + 8)).1 ∧ R .x16 = (tabVal r (K + 24)).1 ∧
    R .x7 = (tabVal r (K + 1)).2 ∧ R .x28 = (tabVal r (K + 2)).2 ∧ R .x29 = (tabVal r (K + 3)).2 ∧
    R .x25 = (tabVal r (K + 4)).2 ∧ R .x27 = (tabVal r (K + 5)).2 ∧ R .x1 = (tabVal r (K + 6)).2 ∧
    R .x8 = (tabVal r (K + 7)).2 ∧
    R .x30 = (pw r t (6 * j + 3)).1 ∧ R .x31 = (pw r t (6 * j + 3)).2 ∧ R .x24 = (pw r t (6 * j + 4)).1 ∧
    R .x22 = (pw r t (6 * j + 4)).2 ∧ R .x20 = (pw r t (6 * j + 3)).2 <<< 1

/-- **Label 180, entries 0 to 10 and 17 to 25 stored** (doublewords below 22 and from 34 to 51), as `C137`: entries
10 (its second limb), 11 to 15 and 26 (its first limb) in the registers, `x^4 p`, and `x^3 p` shifted left (in `s4`
and at `sp + 0x48`). -/
def C180 (env : EnvH) (top : Word) (r : Limbs) (t j K : Nat) (A A5 : Word) (M : MachineState) (R : Reg → Word)
    (M' : MachineState) : Prop :=
  FrameW (W57 top A) M M' ∧ M'.code = M.code ∧ env.Static M' ∧
    (∀ n < 64, n < 22 ∨ 34 ≤ n ∧ n < 52 →
      M'.getMem (A + BitVec.ofNat 64 (8 * n)) = cellW r (K + 32) (2 * K + n)) ∧
    M'.getMem (top + 0xffffffffffffff78#64) = (pw r t (6 * j + 3)).1 <<< 1 ∧
    R .x2 = top + 0xffffffffffffff30#64 ∧ R .x14 = A ∧ R .x15 = A5 ∧ R .x17 = 0#64 ∧ R .x12 = 32#64 ∧
    R .x5 = 0#64 ∧ R .x6 = 0#64 ∧
    R .x23 = (tabVal r (K + 11)).1 ∧ R .x26 = (tabVal r (K + 12)).1 ∧ R .x19 = (tabVal r (K + 13)).1 ∧
    R .x18 = (tabVal r (K + 14)).1 ∧ R .x11 = (tabVal r (K + 15)).1 ∧ R .x13 = (tabVal r (K + 26)).1 ∧
    R .x28 = (tabVal r (K + 10)).2 ∧ R .x29 = (tabVal r (K + 11)).2 ∧ R .x21 = (tabVal r (K + 12)).2 ∧
    R .x25 = (tabVal r (K + 13)).2 ∧ R .x27 = (tabVal r (K + 14)).2 ∧ R .x7 = (tabVal r (K + 15)).2 ∧
    R .x24 = (pw r t (6 * j + 4)).1 ∧ R .x22 = (pw r t (6 * j + 4)).2 ∧ R .x20 = (pw r t (6 * j + 3)).2 <<< 1

set_option rv_sym.heap true in
set_option maxHeartbeats 280000 in -- an executor run over a third of the block, its stored cells read back
/-- **Labels 57 to 136.** -/
theorem part57 (F : Fx env p i L needM top m0) {regs : Reg → Word} {τ P : Nat} {r : Limbs} {t j : Nat}
    (R : Reg → Word) (M : MachineState) (hI : I57 env top live τ regs m0 P r t j R M)
    (hk : ∀ R' M', C137 env top r t j (64 * (11 * t + j)) (R .x14) (R .x15) M R' M' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 274, ret, top⟩ :: rest, R', M'⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 114, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hW := F.win
  obtain ⟨ht, hj, hB, hS, h14, h15, h19, h18, h12, -, -, -, -, -, hT⟩ := hI
  obtain ⟨hB0, hB1, hB2, -⟩ := id hB
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hSt : env.Static M := hS.2.2.2.2.2.2.2.1
  generalize hA : R .x14 = A at h14 hk
  generalize hA5 : R .x15 = A5 at h15 hk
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
  rv_symTH hp stop [274]
  simp only [hz, hz8, BitVec.xor_zero, BitVec.zero_xor, tx0, tx1, tx1']
  refine hk _ _ ?_
  refine ⟨?_, by simp only [MachineState.code_setMem], ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rv_frameTH
    all_goals unfold W57
    all_goals first
      | (left; with_reducible rfl)
      | (right; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  · rv_staticTH
  · intro n hn hr
    rw [cellW_blk r _ hn]
    have hs0 : ∀ v, (M.setMem (top + 0xffffffffffffff78#64) v).getMem (A + 0#64) = 0#64 := fun v => by
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [BitVec.add_zero, e136]; omega)),
        BitVec.add_zero, hz]
    have hs8 : ∀ v, (M.setMem (top + 0xffffffffffffff78#64) v).getMem (A + 8#64) = 0#64 := fun v => by
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e8A, e136]; omega)), hz8]
    rcases hr with hr | ⟨hr1, hr2⟩ <;> interval_cases n <;>
    · simp (disch := decide) only [Nat.reduceMul, gsn, MachineState.getMem_setMem_eq, hs0, hs8, Nat.reduceMod,
        Nat.reduceDiv, ↓reduceIte, Nat.add_zero, Nat.reduceEqDiff, tabVal_base, eZero]
      first | done | entry_val
  · rv_mem
    rw [pw_iter]; rfl
  all_goals first
    | (rw [pw_iter]; rfl)
    | entry_val

set_option rv_sym.heap true in
set_option maxHeartbeats 670000 in -- an executor run over a third of the block, its stored cells read back
/-- **Labels 137 to 179.** -/
theorem part137 (F : Fx env p i L needM top m0) {regs : Reg → Word} {τ P : Nat} {r : Limbs} {t j : Nat}
    (R : Reg → Word) (M : MachineState) (hI : I57 env top live τ regs m0 P r t j R M) (R' : Reg → Word)
    (M' : MachineState) (hC : C137 env top r t j (64 * (11 * t + j)) (R .x14) (R .x15) M R' M')
    (hk : ∀ R'' M'', C180 env top r t j (64 * (11 * t + j)) (R .x14) (R .x15) M R'' M'' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 360, ret, top⟩ :: rest, R'', M''⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 274, ret, top⟩ :: rest, R', M'⟩ := by
  have hp := F.hp
  have hW := F.win
  obtain ⟨ht, hj, hB, hS, h14, h15, -, -, -, -, -, -, -, -, -⟩ := hI
  obtain ⟨hB0, hB1, hB2, -⟩ := id hB
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  generalize hA : R .x14 = A at h14 hC hk
  generalize hA5 : R .x15 = A5 at h15 hC hk
  obtain ⟨hF, hc, hs, hcell, hsl, r2, r14, r15, r17, r12, r5, r6, r23, r21, r26, r19, r11, r18, r9, r13, r16,
    r7, r28, r29, r25, r27, r1, r8, r30, r31, r24, r22, r20⟩ := hC
  have hWM : WindowsH env top M' := hW.after (hc.trans hS.2.2.2.2.2.2.2.2.1)
  clear hS
  have hA1 : A.toNat + 1024 ≤ 0x78000000 := by omega
  have hA0 : 0x10000000 ≤ A.toNat := by omega
  have ht1 : 0xa0000000 + 208 ≤ top.toNat := by omega
  have ht2 : top.toNat ≤ 0xc0000000 := by omega
  have hK : 64 * (11 * t + j) < 1408 := by omega
  have e136 : (top + 0xffffffffffffff78#64).toNat = top.toNat - 136 := toNat_neg rfl (by omega)
  simp (disch := omega) only [tab57 r hj, bsum, Nat.testBit_eq_decide_div_mod_eq, Nat.reducePow, Nat.reduceDiv,
    Nat.reduceMod, decide_true, decide_false, Nat.reduceEqDiff, ↓reduceIte, Bool.false_eq_true, eAdd, eZero,
    ltimesX_iter, Function.iterate_zero, id_eq, iter1, iter2, BitVec.zero_xor]
    at r23 r21 r26 r19 r11 r18 r9 r13 r16 r7 r28 r29 r25 r27 r1 r8
  rw [pw_iter] at r30 r31 r24 r22 r20
  simp only [iter3, iter4] at r30 r31 r24 r22 r20
  have hR := And.intro r2 (And.intro r14 (And.intro r15 (And.intro r17 (And.intro r12 (And.intro r5 (And.intro r6
    (And.intro r23 (And.intro r21 (And.intro r26 (And.intro r19 (And.intro r11 (And.intro r18 (And.intro r9
    (And.intro r13 (And.intro r16 (And.intro r7 (And.intro r28 (And.intro r29 (And.intro r25 (And.intro r27
    (And.intro r1 (And.intro r8 (And.intro r30 (And.intro r31 (And.intro r24 (And.intro r22
    r20))))))))))))))))))))))))))
  rv_introT hR
  rv_symTH hp stop [360]
  simp only [BitVec.xor_zero]
  refine hk _ _ ?_
  refine ⟨?_, by simp only [MachineState.code_setMem]; exact hc, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rv_frameTH
    all_goals unfold W57
    all_goals right; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · rv_staticTH
  · intro n hn hr
    rw [cellW_blk r _ hn]
    by_cases ho : n < 2 ∨ 34 ≤ n ∧ n < 48
    · have h := hcell n hn ho
      rw [cellW_blk r _ hn] at h
      rcases ho with ho | ⟨ho1, ho2⟩ <;> interval_cases n <;>
      · simp (disch := decide) only [Nat.reduceMul, gsn, Nat.reduceMod, Nat.reduceDiv, ↓reduceIte,
          Nat.reduceEqDiff] at h ⊢
        exact h
    · interval_cases n <;> first | (exfalso; omega) |
      · simp (disch := decide) only [Nat.reduceMul, gsn, MachineState.getMem_setMem_eq, Nat.reduceMod,
          Nat.reduceDiv, ↓reduceIte, Nat.reduceEqDiff]
        entry_val
  · rv_mem
    rw [hsl, pw_iter]
  all_goals first
    | (rw [pw_iter]; rfl)
    | entry_val

set_option rv_sym.heap true in
set_option maxHeartbeats 630000 in -- an executor run over a third of the block, every cell read back
/-- **Labels 180 to 226.** -/
theorem part180 (F : Fx env p i L needM top m0) {regs : Reg → Word} {τ P : Nat} {r : Limbs} {t j : Nat}
    (h2r : regs .x2 = top)
    (hk : ∀ R' M', I227 env top live τ regs m0 P r t j 0 R' M' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 454, ret, top⟩ :: rest, R', M'⟩)
    (R : Reg → Word) (M : MachineState) (hI : I57 env top live τ regs m0 P r t j R M) (R' : Reg → Word)
    (M' : MachineState) (hC : C180 env top r t j (64 * (11 * t + j)) (R .x14) (R .x15) M R' M') :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 360, ret, top⟩ :: rest, R', M'⟩ := by
  have hp := F.hp
  have hW := F.win
  have hI' := hI
  obtain ⟨ht, hj, hB, hS, h14, h15, -, -, -, -, -, -, -, -, -⟩ := hI'
  obtain ⟨hB0, hB1, hB2, -⟩ := id hB
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  generalize hA : R .x14 = A at h14 hI hC
  generalize hA5 : R .x15 = A5 at h15 hC
  obtain ⟨hF, hc, hs, hcell, hsl, r2, r14, r15, r17, r12, r5, r6, r23, r26, r19, r18, r11, r13, r28, r29, r21, r25,
    r27, r7, r24, r22, r20⟩ := hC
  have hWM : WindowsH env top M' := hW.after (hc.trans hS.2.2.2.2.2.2.2.2.1)
  clear hS
  have hA1 : A.toNat + 1024 ≤ 0x78000000 := by omega
  have hA0 : 0x10000000 ≤ A.toNat := by omega
  have ht1 : 0xa0000000 + 208 ≤ top.toNat := by omega
  have ht2 : top.toNat ≤ 0xc0000000 := by omega
  have hK : 64 * (11 * t + j) < 1408 := by omega
  have e136 : (top + 0xffffffffffffff78#64).toNat = top.toNat - 136 := toNat_neg rfl (by omega)
  simp (disch := omega) only [tab57 r hj, bsum, Nat.testBit_eq_decide_div_mod_eq, Nat.reducePow, Nat.reduceDiv,
    Nat.reduceMod, decide_true, decide_false, Nat.reduceEqDiff, ↓reduceIte, Bool.false_eq_true, eAdd, eZero,
    ltimesX_iter, Function.iterate_zero, id_eq, iter1, iter2, iter3, iter4, BitVec.zero_xor]
    at r23 r26 r19 r18 r11 r13 r28 r29 r21 r25 r27 r7
  rw [pw_iter] at r24 r22 r20 hsl
  simp only [iter3, iter4] at r24 r22 r20 hsl
  have hR := And.intro r2 (And.intro r14 (And.intro r15 (And.intro r17 (And.intro r12 (And.intro r5 (And.intro r6
    (And.intro r23 (And.intro r26 (And.intro r19 (And.intro r18 (And.intro r11 (And.intro r13 (And.intro r28
    (And.intro r29 (And.intro r21 (And.intro r25 (And.intro r27 (And.intro r7 (And.intro r24 (And.intro r22
    r20))))))))))))))))))))
  -- `I57` stays out of the context while the executor runs: it slows every step
  have hpost := fun R'' M'' => post57 (R' := R'') (M' := M'') F hI h2r hA
  clear hI
  rv_introT hR
  rv_symTH hp
  simp only [hsl, BitVec.xor_zero, tx1']
  refine hk _ _ (hpost _ _ ?_ ?_ ?_ ?_ rfl ?_ ?_ ?_ rfl ?_ ?_ ?_ ?_ ?_)
  · rv_frameTH
    all_goals unfold W57
    all_goals right; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · simp only [MachineState.code_setMem]; exact hc
  · rv_staticTH
  · intro n hn
    rw [cellW_blk r _ hn]
    by_cases ho : n < 22 ∨ 34 ≤ n ∧ n < 52
    · have h := hcell n hn ho
      rw [cellW_blk r _ hn] at h
      rcases ho with ho | ⟨ho1, ho2⟩ <;> interval_cases n <;>
      · simp (disch := decide) only [Nat.reduceMul, gsn, Nat.reduceMod, Nat.reduceDiv, ↓reduceIte,
          Nat.reduceEqDiff] at h ⊢
        exact h
    · interval_cases n <;> first | (exfalso; omega) |
      · simp (disch := decide) only [Nat.reduceMul, gsn, MachineState.getMem_setMem_eq, Nat.reduceMod,
          Nat.reduceDiv, ↓reduceIte, Nat.reduceEqDiff]
        entry_val
  all_goals first
    | rfl
    | (rw [Tactic.rf_get_x10, pw_iter]; rfl)
    | (rw [Tactic.rf_get_x11, pw_iter]; rfl)
    | (rw [Tactic.rf_get_x24, pw_iter]; rfl)
    | (rw [Tactic.rf_get_x22, pw_iter]; rfl)
    | (rw [Tactic.rf_get_x13]; exact hA5.symm)
    | (rw [Tactic.rf_get_x15]; exact hA5.symm)

/-- **Labels 57 to 226.** -/
theorem unrolled (F : Fx env p i L needM top m0) {regs : Reg → Word} {τ P : Nat} {r : Limbs} {t j : Nat}
    (h2r : regs .x2 = top)
    (hk : ∀ R' M', I227 env top live τ regs m0 P r t j 0 R' M' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 454, ret, top⟩ :: rest, R', M'⟩)
    (R : Reg → Word) (M : MachineState) (hI : I57 env top live τ regs m0 P r t j R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 114, ret, top⟩ :: rest, R, M⟩ :=
  part57 F R M hI fun _ _ h1 => part137 F R M hI _ _ h1 fun _ _ h2 => part180 F h2r hk R M hI _ _ h2

end Rv64mc.ProofF.Multilinear.ScalerNew
