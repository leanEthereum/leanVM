/-
  Rv64mc.Proof.Field.ScaledNewW.Inner

  `Scaled::new`'s two inner loops with values: `ScaledNewT.inner1` and `inner2` re-run, each invariant
  (`I1InvW`, `I2InvW`) the total one with the buffer filled to the entry the loop writes next (`Tab`), the chunk's
  monomial (`Mono`) and the powers the loop and its exit read. The first loop writes entry `16 + low` of the window as
  entry `low` plus power `4`, the second entry `32 + low` as entry `low` plus power `5` (`T_addB`); their exits
  compute powers `5` and `6` from the two before (`step2a`, `step2b`).

  ## Main definitions

  * `P`, `BaseW`, `I1InvW`, `I2InvW`, `CInvW`, `FinInvW`

  ## Main results

  * `inner1W`, `inner2W`
-/

import Rv64mc.Proof.Field.ScaledNewW.Vals

namespace Rv64mc.Proof.Field.ScaledNewW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Model
open Rv64mc.Proof.Field.ScaledNewT (Frm Base I1Inv I2Inv CInv FinInv or256 or512)
open Rv64mc.Gen.Verifier.Field.Scaled.New (Link tmpl)

/-- Power `b` of the window: `c` chunks and `k` blocks left. -/
abbrev P (r : Limbs) (c k b : ℕ) : Limbs := pw r (2 - c) (6 * (11 - k) + b)

/-- The blocks' loop head with values: the window's entries before it filled, the monomial, power `0` in
    `x9`, `x29`. -/
def BaseW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (cp q : Word) (r : Limbs) (c k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  Base env ret top regs m cp q c k R M ∧ Tab r q (bs c k) M ∧ Mono r (2 - c) top M ∧
    R .x9 = (P r c k 0).1 ∧ R .x29 = (P r c k 0).2

/-- The first inner loop's head with values: the window filled to entry `16 + (16 - j)`, the monomial, power `4` in
    `x30`, `x29`, power `3` shifted in `x7`, `x28`. -/
def I1InvW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (cp q : Word) (r : Limbs)
    (c k j : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  I1Inv env ret top regs m cp q c k j R M ∧ Tab r q (bs c k + 16 + (16 - j)) M ∧ Mono r (2 - c) top M ∧
    R .x30 = (P r c k 4).1 ∧ R .x29 = (P r c k 4).2 ∧ R .x7 = (P r c k 3).1 <<< 1 ∧ R .x28 = (P r c k 3).2 <<< 1

/-- The second inner loop's head with values: the window filled to entry `32 + (32 - j)`, the monomial, power `5` in
    `x7`, `x6`, power `4` shifted in `x30`, `x29`. -/
def I2InvW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (cp q : Word) (r : Limbs)
    (c k j : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  I2Inv env ret top regs m cp q c k j R M ∧ Tab r q (bs c k + 32 + (32 - j)) M ∧ Mono r (2 - c) top M ∧
    R .x7 = (P r c k 5).1 ∧ R .x6 = (P r c k 5).2 ∧ R .x30 = (P r c k 4).1 <<< 1 ∧ R .x29 = (P r c k 4).2 <<< 1

/-- The chunks' loop head with values: the limbs before it filled, the monomial `r y^(2 - c)` in `x9`, `x12`. -/
def CInvW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (cp q : Word) (r : Limbs) (c : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  CInv env ret top regs m cp q c R M ∧ Tab r q ((2 - c) * 704) M ∧ R .x9 = (pw r (2 - c) 0).1 ∧
    R .x12 = (pw r (2 - c) 0).2

/-- The exit with values: the whole run filled. -/
def FinInvW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (cp q : Word) (r : Limbs)
    (R : Reg → Word) (M : MachineState) : Prop :=
  FinInv env ret top regs m cp q R M ∧ Tab r q 1408 M

set_option hygiene false in
/-- `Frm` through a chain of `n` stores into the tables' buffer (`ScaledNewT`'s). -/
local macro "frm_chain " n:num : tactic => `(tactic| (
  try simp only [Tactic.rf]
  iterate $n apply ScaledNewT.Frm.store hlim
  · exact hF
  all_goals first | omega | (rw [toNat_add_ofNat (by omega)]; omega)))

set_option hygiene false in
/-- `Mono` through a chain of `n` stores into the tables' buffer. -/
local macro "mono_chain " n:num : tactic => `(tactic| (
  try simp only [Tactic.rf]
  iterate $n apply Mono.heap hlim
  · exact (hX trivial).2.1
  all_goals first | omega | (rw [toNat_add_ofNat (by omega)]; omega)))

-- `ScaledNewT.inner1`'s run with the entry's value and the buffer's bookkeeping added.
set_option maxHeartbeats 400000 in
set_option rv_sym.heap true in
/-- **The first inner loop with values**: entry `16 + (16 - j)` of the window written as entry `16 - j` plus power
    `4`; back to the head, or on to the second inner loop with power `5`. -/
theorem inner1W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 176 ≤ need) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) {cp q : Word} {r : Limbs} {c k : Nat}
    (h2 : ∀ j R M, I2InvW env ret top regs m cp q r c k j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 328, ret, top⟩ :: rest, R, M⟩) :
    ∀ j R M, I1InvW env ret top regs m cp q r c k j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 282, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (I1InvW env ret top regs m cp q r c k) fun j R M hIW ih => ?_
  obtain ⟨hI, hT, hMo, h30, h29, h7, h28⟩ := hIW
  have hlay := env.layout
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  obtain ⟨⟨-, -, -, -, h11, h16, h17, hc1, hc2, hk1, hk11, hF⟩, h5, h6, h31, hj1, hj16⟩ := id hI
  obtain ⟨⟨-, -, -, -, -, hcp1, hcp2, hp1, hp2, hpn, hpm⟩, hM, -⟩ := id hF
  have hhe := hW.heapEnd_le
  have hnM := hM.1.2.1
  have ho := or256 (x := R .x6) (by omega)
  have hx8 : (R .x5 + (R .x6 <<< 4 ||| 256#64)).toNat = (R .x5).toNat + 16 * (R .x6).toNat + 256 := by
    rw [BitVec.toNat_add, ho]; omega
  have hx8' : (R .x5 + (R .x6 <<< 4 ||| 256#64) + 8#64).toNat = (R .x5).toNat + 16 * (R .x6).toNat + 264 := by
    rw [toNat_add_ofNat (by omega), hx8]
  have hbs : bs c k = (2 - c) * 704 + (11 - k) * 64 := by unfold bs; ring
  have hrd := tab_read hT (i := bs c k + (16 - j)) (by omega) (by omega) (a := R .x31 + 18446744073709551608#64)
    (b := R .x31) (by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega) (by omega)
  have hX : True → _ := fun _ => And.intro hT (And.intro hMo hrd)
  clear hT hMo hrd
  rv_introT hI
  rv_symT hp stop [282, 328] with [hlim]
  -- back to the head
  · have hj2 : 2 ≤ j := Nat.le_of_not_lt fun h => hc (BitVec.eq_of_toNat_eq (by
      rw [toNat_add_ofNat (by omega)]; simp only [BitVec.toNat_ofNat]; omega))
    refine ih (j - 1) _ _ (by omega) ⟨⟨⟨rfl, rfl, rfl, rfl, h11, h16, h17, hc1, hc2, hk1, hk11, ?_⟩, h5, ?_, ?_,
      by omega, by omega⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · frm_chain 2
    all_goals try simp only [Tactic.rf]
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [show bs c k + 16 + (16 - (j - 1)) = bs c k + 16 + (16 - j) + 1 by omega]
      refine tab_store2 (hX trivial).1 (by omega) (by rw [hx8', hx8]) ?_ ?_
      all_goals
        rw [show bs c k + 16 + (16 - j) = bs c k + 2 ^ 4 + (16 - j) by rfl, T_addB r hk1 (by decide) (by omega)]
        simp only [eAdd, (hX trivial).2.2.1, (hX trivial).2.2.2, h30, h29]
    · mono_chain 2
    all_goals assumption
  -- on to the second inner loop
  · have hj : j = 1 := by
      have := congrArg BitVec.toNat hc
      rw [toNat_add_ofNat (by omega)] at this; simp only [BitVec.toNat_ofNat] at this; omega
    refine h2 32 _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, h11, h16, h17, hc1, hc2, hk1, hk11, ?_⟩, h5, ?_, ?_, by omega,
      by omega⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · frm_chain 2
    all_goals try simp only [Tactic.rf]
    · rfl
    · omega
    · rw [show bs c k + 32 + (32 - 32) = bs c k + 16 + (16 - j) + 1 by omega]
      refine tab_store2 (hX trivial).1 (by omega) (by rw [hx8', hx8]) ?_ ?_
      all_goals
        rw [show bs c k + 16 + (16 - j) = bs c k + 2 ^ 4 + (16 - j) by rfl, T_addB r hk1 (by decide) (by omega)]
        simp only [eAdd, (hX trivial).2.2.1, (hX trivial).2.2.2, h30, h29]
    · mono_chain 2
    · rw [h7, h30]; exact step2a r (2 - c) (6 * (11 - k) + 3)
    · rw [h28, h29]; exact step2b r (2 - c) (6 * (11 - k) + 3)
    · rw [h30]
    · rw [h29]

-- `ScaledNewT.inner2`'s run with the entry's value and the buffer's bookkeeping added.
set_option maxHeartbeats 800000 in
set_option rv_sym.heap true in
/-- **The second inner loop with values**: entry `32 + (32 - j)` of the window written as entry `32 - j` plus power
    `5`; back to the head, or after the window on to the next (power `6` its power `0`), the next chunk (the monomial
    times `y`) or the exit. -/
theorem inner2W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 176 ≤ need) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) {cp q : Word} {r : Limbs} {c k : Nat}
    (hfin : ∀ R M, FinInvW env ret top regs m cp q r R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 400, ret, top⟩ :: rest, R, M⟩)
    (hch : ∀ R M, 2 ≤ c → CInvW env ret top regs m cp q r (c - 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩)
    (hmid : ∀ R M, 2 ≤ k → BaseW env ret top regs m cp q r c (k - 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 88, ret, top⟩ :: rest, R, M⟩) :
    ∀ j R M, I2InvW env ret top regs m cp q r c k j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 328, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (I2InvW env ret top regs m cp q r c k) fun j R M hIW ih => ?_
  obtain ⟨hI, hT, hMo, h7, h6, h30, h29⟩ := hIW
  have hlay := env.layout
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  obtain ⟨⟨-, -, -, -, h11, h16, h17, hc1, hc2, hk1, hk11, hF⟩, h5, h31, h28, hj1, hj32⟩ := id hI
  obtain ⟨⟨-, h160, -, -, -, hcp1, hcp2, hp1, hp2, hpn, hpm⟩, hM, h152⟩ := id hF
  have hhe := hW.heapEnd_le
  have hnM := hM.1.2.1
  have ho := or512 (x := R .x31) (by omega)
  have hx8 : (R .x5 + (R .x31 <<< 4 ||| 512#64)).toNat = (R .x5).toNat + 16 * (R .x31).toNat + 512 := by
    rw [BitVec.toNat_add, ho]; omega
  have hx8' : (R .x5 + (R .x31 <<< 4 ||| 512#64) + 8#64).toNat = (R .x5).toNat + 16 * (R .x31).toNat + 520 := by
    rw [toNat_add_ofNat (by omega), hx8]
  have hbs : bs c k = (2 - c) * 704 + (11 - k) * 64 := by unfold bs; ring
  have hrd := tab_read hT (i := bs c k + (32 - j)) (by omega) (by omega) (a := R .x28 + 18446744073709551608#64)
    (b := R .x28) (by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega) (by omega)
  have hX : True → _ := fun _ => And.intro hT (And.intro hMo hrd)
  clear hT hMo hrd
  rv_introT hI
  rv_symT hp stop [328, 88, 78, 400] with [hlim]
  -- back to the head
  · have hj2 : 2 ≤ j := Nat.le_of_not_lt fun h => hc (BitVec.eq_of_toNat_eq (by
      rw [toNat_add_ofNat (by omega)]; simp only [BitVec.toNat_ofNat]; omega))
    refine ih (j - 1) _ _ (by omega) ⟨⟨⟨rfl, rfl, rfl, rfl, h11, h16, h17, hc1, hc2, hk1, hk11, ?_⟩, h5, ?_, ?_,
      by omega, by omega⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · frm_chain 2
    all_goals try simp only [Tactic.rf]
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [show bs c k + 32 + (32 - (j - 1)) = bs c k + 32 + (32 - j) + 1 by omega]
      refine tab_store2 (hX trivial).1 (by omega) (by rw [hx8', hx8]) ?_ ?_
      all_goals
        rw [show bs c k + 32 + (32 - j) = bs c k + 2 ^ 5 + (32 - j) by rfl, T_addB r hk1 (by decide) (by omega)]
        simp only [eAdd, (hX trivial).2.2.1, (hX trivial).2.2.2, h7, h6]
    · mono_chain 2
    all_goals assumption
  -- the next block
  · have hk2 : 2 ≤ k := Nat.le_of_not_lt fun h => hc (BitVec.eq_of_toNat_eq (by
      rw [toNat_add_ofNat (by omega)]; simp only [BitVec.toNat_ofNat]; omega))
    have hj : j = 1 := by
      have := congrArg BitVec.toNat hc_1
      rw [toNat_add_ofNat (by omega)] at this; simp only [BitVec.toNat_ofNat] at this; omega
    refine hmid _ _ hk2 ⟨⟨rfl, rfl, rfl, rfl, h11, ?_, ?_, hc1, hc2, by omega, by omega, ?_⟩, ?_, ?_, ?_, ?_⟩
    · simp only [Tactic.rf]; rw [toNat_add_ofNat (by omega)]; omega
    · simp only [Tactic.rf]; rw [toNat_add_ofNat (by omega)]; omega
    · frm_chain 2
    · rw [show bs c (k - 1) = bs c k + 32 + (32 - j) + 1 by unfold bs; omega]
      refine tab_store2 (hX trivial).1 (by omega) (by rw [hx8', hx8]) ?_ ?_
      all_goals
        rw [show bs c k + 32 + (32 - j) = bs c k + 2 ^ 5 + (32 - j) by rfl, T_addB r hk1 (by decide) (by omega)]
        simp only [eAdd, (hX trivial).2.2.1, (hX trivial).2.2.2, h7, h6]
    · mono_chain 2
    all_goals simp only [Tactic.rf]
    · rw [h30, h7, show P r c (k - 1) 0 = pw r (2 - c) (6 * (11 - k) + 4 + 2) from
        congrArg (pw r (2 - c)) (show 6 * (11 - (k - 1)) + 0 = 6 * (11 - k) + 4 + 2 by omega)]
      exact step2a r (2 - c) (6 * (11 - k) + 4)
    · rw [h29, h6, show P r c (k - 1) 0 = pw r (2 - c) (6 * (11 - k) + 4 + 2) from
        congrArg (pw r (2 - c)) (show 6 * (11 - (k - 1)) + 0 = 6 * (11 - k) + 4 + 2 by omega)]
      exact step2b r (2 - c) (6 * (11 - k) + 4)
  -- the next chunk
  · have hk : k = 1 := by
      have := congrArg BitVec.toNat hc_2
      rw [toNat_add_ofNat (by omega)] at this; simp only [BitVec.toNat_ofNat] at this; omega
    have hc2' : 2 ≤ c := Nat.le_of_not_lt fun h => hc (BitVec.eq_of_toNat_eq (by
      rw [toNat_add_ofNat (by omega), h160]; omega))
    refine hch _ _ hc2' ⟨⟨rfl, rfl, rfl, rfl, ?_, ?_, by omega, by omega, (R .x11).toNat + 8, ?_⟩, ?_, ?_, ?_⟩
    · simp only [Tactic.rf]; rw [toNat_add_ofNat (by omega)]; omega
    · simp only [Tactic.rf]; rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)]; omega
    · frm_chain 2
    · have hj : j = 1 := by
        have := congrArg BitVec.toNat hc_1
        rw [toNat_add_ofNat (by omega)] at this; simp only [BitVec.toNat_ofNat] at this; omega
      rw [show (2 - (c - 1)) * 704 = bs c k + 32 + (32 - j) + 1 by unfold bs; omega]
      refine tab_store2 (hX trivial).1 (by omega) (by rw [hx8', hx8]) ?_ ?_
      all_goals
        rw [show bs c k + 32 + (32 - j) = bs c k + 2 ^ 5 + (32 - j) by rfl, T_addB r hk1 (by decide) (by omega)]
        simp only [eAdd, (hX trivial).2.2.1, (hX trivial).2.2.2, h7, h6]
    all_goals simp only [Tactic.rf]
    all_goals rw [show 2 - (c - 1) = 2 - c + 1 by omega, pw_limb]
    · exact (hX trivial).2.1.2
    · rw [(hX trivial).2.1.1, (hX trivial).2.1.2, ytimes]; rfl
  -- the exit
  · have hk : k = 1 := by
      have := congrArg BitVec.toNat hc_2
      rw [toNat_add_ofNat (by omega)] at this; simp only [BitVec.toNat_ofNat] at this; omega
    have hc1' : c = 1 := by
      have := congrArg BitVec.toNat hc
      rw [toNat_add_ofNat (by omega), h160] at this; omega
    have hj : j = 1 := by
      have := congrArg BitVec.toNat hc_1
      rw [toNat_add_ofNat (by omega)] at this; simp only [BitVec.toNat_ofNat] at this; omega
    refine hfin _ _ ⟨⟨rfl, (R .x11).toNat + 8, by frm_chain 2⟩, ?_⟩
    rw [show 1408 = bs c k + 32 + (32 - j) + 1 by unfold bs; omega]
    refine tab_store2 (hX trivial).1 (by omega) (by rw [hx8', hx8]) ?_ ?_
    all_goals
      rw [show bs c k + 32 + (32 - j) = bs c k + 2 ^ 5 + (32 - j) by rfl, T_addB r hk1 (by decide) (by omega)]
      simp only [eAdd, (hX trivial).2.2.1, (hX trivial).2.2.2, h7, h6]

end Rv64mc.Proof.Field.ScaledNewW
