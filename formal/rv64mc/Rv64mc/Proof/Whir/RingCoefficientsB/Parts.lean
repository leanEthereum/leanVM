/-
  Rv64mc.Proof.Whir.RingCoefficientsB.Parts

  The parts of `ring_coefficients`' no-abort proof that run after a pass's `reserve`: the products' loop (`prodsB`)
  and the powers' loop (`frobsB`), `RingCoefficientsT`'s `prods` and `frobs` with one more conjunct carried, `Nx`:
  the heap after `NEXT` holds the passes left (`pass` bytes each, a `reserve(g.len)` at a capacity of at most
  `64 + 2 len`), and the coefficients' capacity is at most `64` plus twice the length after the pass. `E::mul` and
  `frobenius_8` keep `NEXT` (`MulW`, `FrobW`: their total contracts with their heap use, budget `0`).

  ## Main definitions

  * `pass`, `Nx`, `MulW`, `FrobW`

  ## Main results

  * `frobsB`, `prodsB`
-/

import Rv64mc.Proof.Whir.RingCoefficientsT
import Rv64mc.Core.HoldsB

namespace Rv64mc.Proof.Whir.RingCoefficientsB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Whir
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Whir.RingCoefficientsT
open Rv64mc.Gen.Verifier.RingSwitch.RingCoefficients (Link tmpl)

/-- One pass's heap: `reserve(n)`'s stated budget at a length of at most `7 n` and a capacity of at most
    `64 + 2 len`. -/
def pass (n : Nat) : Nat := 576 * n + 2183

/-- The heap after `NEXT` holds `k` passes of `g.len = n`, and the coefficients' capacity (at `top - 128`) is at most
    `64 + 2 c`. -/
def Nx (env : Env) (top : Word) (n k c : Nat) (M : MachineState) : Prop :=
  (env.next M).toNat + k * pass n ≤ env.heapEnd.toNat ∧
    (M.getMem (top + 18446744073709551488#64)).toNat ≤ 64 + 2 * c

/-- `E::mul` with its heap use (`NEXT` kept). -/
def MulW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (fun _ _ => True)
    (fun regs m r' m' => Rv64mc.Spec.Field.EMul.Post regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)

/-- `frobenius_8`'s safety with its heap use (`NEXT` kept). -/
def FrobW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (fun regs _ => 8 * (regs .x12).toNat < 2 ^ 64)
    (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option rv_sym.heap true in
/-- **The powers' loop with no abort**: `frobs` with `Nx` carried. -/
theorem frobsB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needF : Nat} (hnF : 144 + needF ≤ need) (hfr : FrobW env p L.frobenius8.idx needF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    {q : Word} {k : Nat} (hn16 : 16 * (regs .x13).toNat < 2 ^ 32)
    (hfin : ∀ R M, FinInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 172, ret, top⟩ :: rest, R, M⟩)
    (hloop : ∀ R M, 2 ≤ k → OInv env ret top regs m q (k - 1) R M ∧
        Nx env top (regs .x13).toNat (k - 1) ((8 - (k - 1)) * (regs .x13).toNat) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 96, ret, top⟩ :: rest, R, M⟩) :
    ∀ j R M, FInv env ret top regs m q k j R M ∧ Nx env top (regs .x13).toNat (k - 1) ((9 - k) * (regs .x13).toNat) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 152, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (fun j R M => FInv env ret top regs m q k j R M ∧
    Nx env top (regs .x13).toNat (k - 1) ((9 - k) * (regs .x13).toNat) M) fun j R M hI ih => ?_
  have hlay := env.layout
  obtain ⟨⟨-, -, -, -, h22, h23, h25, -, hk1, hk8, h480, h504, hP, hM, hB, hj1, hjn, h8⟩, hx1, hx2⟩ := id hI
  obtain ⟨hq1, hq2, hq3, hq4⟩ := hP.resolve_left (by omega)
  have hnM := hM.1.2.1
  have hlim : env.stackLimit.toNat + 144 ≤ top.toNat := by omega
  rv_introT hI
  rv_symT hp stop [152, 96, 172] through [92] with [hL, hlim] using [hfr]
  all_goals
    obtain ⟨hM1, hB1, hP1, rd1⟩ := call_ok hlim hM hB hP hret1_14 keep1_1 hret1_17 hret1_15
    have hn1 := hret1_14.1
    have e8 : (R .x8 + 8#64).toNat = (R .x8).toNat + 8 := toNat_add_ofNat (by omega)
    obtain ⟨hM2, hB2, hP2, hn2, rd2⟩ := heap_ok (a := R .x8) hlim hM1 hB1 hP1 (by omega) (by omega) (r1 .x10)
    obtain ⟨hM3, hB3, hP3, hn3, rd3⟩ := heap_ok (a := R .x8 + 8#64) hlim hM2 hB2 hP2 (by omega)
      (by rw [hn2]; omega) (r1 .x11)
    have r : ∀ c : Word, ∀ d, c.toNat + d = 2 ^ 64 → d ≤ 144 →
        ((m1.setMem (R .x8) (r1 .x10)).setMem (R .x8 + 8#64) (r1 .x11)).getMem (top + c) = M.getMem (top + c) :=
      fun c d hc' hd => by
        have e : (top + c).toNat = top.toNat - d := by rw [BitVec.toNat_add]; omega
        rw [rd3 c (by omega), rd2 c (by omega), rd1 c (by omega)]
    have hx : ∀ c', (9 - k) * (regs .x13).toNat ≤ c' → ∀ k', k' ≤ k - 1 →
        Nx env top (regs .x13).toNat k' c' ((m1.setMem (R .x8) (r1 .x10)).setMem (R .x8 + 8#64) (r1 .x11)) :=
      fun c' hc' k' hk' => by
        have := hret1_16
        have hmk := Nat.mul_le_mul_right (pass (regs .x13).toNat) hk'
        refine ⟨by rw [hn3, hn2]; omega, ?_⟩
        rw [r _ 128 rfl (by omega)]; omega
  -- back to the head
  · have hj2 : 2 ≤ j := Nat.le_of_not_lt fun h => hc (BitVec.eq_of_toNat_eq (by
      rw [toNat_add_ofNat (by omega)]; omega))
    refine ih (j - 1) _ _ (by omega) ⟨⟨rfl, rfl, rfl, rfl, h22, h23, h25, rfl, hk1, hk8, ?_, ?_, hP3, hM3, hB3,
      by omega, by omega, ?_⟩, hx _ (Nat.le_refl _) _ (Nat.le_refl _)⟩
    all_goals try simp only [Tactic.rf]
    · rw [r _ 136 rfl (by omega)]; exact h480
    · rw [r _ 112 rfl (by omega)]; exact h504
    · rw [toNat_add_ofNat (by omega)]; omega
  -- the last pass: the exit
  · have h := congrArg BitVec.toNat hc
    rw [toNat_add_ofNat (by omega), BitVec.toNat_ofNat] at h
    refine hfin _ _ ⟨rfl, ?_, ?_, hM3, hB3⟩
    · rw [r _ 136 rfl (by omega)]; exact h480
    · rw [r _ 112 rfl (by omega), h504]
      have : k = 1 := by omega
      subst this; rfl
  -- the passes' head, one pass fewer
  · have hk2 : 2 ≤ k := Nat.le_of_not_lt fun h => hc (BitVec.eq_of_toNat_eq (by
      rw [toNat_add_ofNat (by omega), BitVec.toNat_ofNat]; omega))
    refine hloop _ _ hk2 ⟨⟨rfl, rfl, rfl, rfl, ?_, h23, h25, rfl, by omega, by omega, ?_, ?_, hP3, hM3, hB3⟩,
      hx _ (by rw [show 8 - (k - 1) = 9 - k by omega]) _ (Nat.le_refl _)⟩
    all_goals try simp only [Tactic.rf]
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [r _ 136 rfl (by omega)]; exact h480
    · rw [r _ 112 rfl (by omega), h504]
      congr 1; omega

set_option rv_sym.heap true in
/-- **The products' loop with no abort**: `prods` with `Nx` carried. -/
theorem prodsB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needU : Nat} (hnU : 144 + needU ≤ need) (hmul : MulW env p L.mul.idx needU)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    {q : Word} {k : Nat} (hn16 : 16 * (regs .x13).toNat < 2 ^ 32)
    (hfr : ∀ j R M, FInv env ret top regs m q k j R M ∧
        Nx env top (regs .x13).toNat (k - 1) ((9 - k) * (regs .x13).toNat) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 152, ret, top⟩ :: rest, R, M⟩) :
    ∀ j R M, MInv env ret top regs m q k j R M ∧ Nx env top (regs .x13).toNat (k - 1) ((9 - k) * (regs .x13).toNat) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 126, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (fun j R M => MInv env ret top regs m q k j R M ∧
    Nx env top (regs .x13).toNat (k - 1) ((9 - k) * (regs .x13).toNat) M) fun j R M hI ih => ?_
  have hlay := env.layout
  obtain ⟨⟨⟨-, -, -, -, h22, h23, h25, -, hk1, hk8, h480, h504, hP, hM, hB⟩, h27, hj1, hjn, h24, h8, hroom⟩,
    hx1, hx2⟩ := id hI
  obtain ⟨hq1, hq2, hq3, hq4⟩ := hP.resolve_left (by omega)
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩ := id hB
  have hnM := hM.1.2.1
  have hlim : env.stackLimit.toNat + 144 ≤ top.toNat := by omega
  rv_introT hI
  have hrn : (regs .x13).toNat ≤ (9 - k) * (regs .x13).toNat := Nat.le_mul_of_pos_left _ (by omega)
  rv_symT hp stop [126, 152] with [hL, hlim] using [hmul]
  all_goals
    have hhe := hW.heapEnd_le
    have e8 : (R .x8 + 18446744073709551608#64).toNat = (R .x8).toNat - 8 := by tn
  all_goals
    rw [← hret1_16, ← hret1_17]
    obtain ⟨hM1, hB1, hP1, rd1⟩ := call_ok hlim hM hB hP hret1_14 keep1_1 hret1_19 hret1_15
    have hn1 := hret1_14.1
    have hn1' := hret1_18
    have g496 := rd1 18446744073709551496#64 (by tn)
    obtain ⟨hM2, hB2, hP2, hn2, rd2⟩ := heap_ok (a := R .x8 + 18446744073709551608#64) hlim hM1 hB1 hP1
      (by rw [e8]; omega) (by rw [e8]; omega) (r1 .x10)
    obtain ⟨hM3, hB3, hP3, hn3, rd3⟩ := heap_ok (a := R .x8) hlim hM2 hB2 hP2 (by omega)
      (by rw [hn2]; omega) (r1 .x11)
    have r : ∀ c : Word, ∀ d, c.toNat + d = 2 ^ 64 → d ≤ 144 →
        ((m1.setMem (R .x8 + 18446744073709551608#64) (r1 .x10)).setMem (R .x8) (r1 .x11)).getMem (top + c) =
          M.getMem (top + c) :=
      fun c d hc' hd => by
        have e : (top + c).toNat = top.toNat - d := by rw [BitVec.toNat_add]; omega
        rw [rd3 c (by omega), rd2 c (by omega), rd1 c (by omega)]
    have hx : Nx env top (regs .x13).toNat (k - 1) ((9 - k) * (regs .x13).toNat)
        ((m1.setMem (R .x8 + 18446744073709551608#64) (r1 .x10)).setMem (R .x8) (r1 .x11)) :=
      ⟨by rw [hn3, hn2]; omega, by rw [r _ 128 rfl (by omega)]; exact hx2⟩
  -- back to the head
  · have hj2 : 2 ≤ j := Nat.le_of_not_lt fun h => hc (BitVec.eq_of_toNat_eq (by
      rw [toNat_add_ofNat (by omega)]; omega))
    refine ih (j - 1) _ _ (by omega) ⟨⟨⟨rfl, rfl, rfl, rfl, h22, h23, h25, rfl, hk1, hk8, ?_, ?_, hP3, hM3, hB3⟩,
      h27, by omega, by omega, ?_, ?_, ?_⟩, hx⟩
    all_goals try simp only [Tactic.rf]
    · rw [r _ 136 rfl (by omega)]; exact h480
    · rw [r _ 112 rfl (by omega)]; exact h504
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [toNat_add_ofNat (by omega), r _ 120 rfl (by omega)]; omega
    · rw [r _ 128 rfl (by omega)]; exact hroom
  -- the products done: the length stored, on to the powers' loop
  · have hjj : j = 1 := Nat.le_antisymm (Nat.le_of_not_lt fun h => by
      have := congrArg BitVec.toNat hc; rw [toNat_add_ofNat (by omega)] at this; omega) hj1
    subst hjj
    obtain ⟨hM4, hB4, hP4, hn4, rd4⟩ := len_ok (v := R .x27) hlim hM3 hB3 hP3
      (by rw [r _ 128 rfl (by omega)]; omega)
    refine hfr (regs .x13).toNat _ _ ⟨⟨rfl, rfl, rfl, rfl, h22, h23, h25, rfl, hk1, hk8, ?_, ?_, hP4, hM4, hB4,
      by omega, Nat.le_refl _, ?_⟩, ⟨by rw [hn4]; exact hx.1, by rw [rd4 _ (by decide)]; exact hx.2⟩⟩
    all_goals try simp only [Tactic.rf]
    · rw [rd4 _ (by decide), r _ 136 rfl (by omega)]; exact h480
    · rw [MachineState.getMem_setMem_eq]; exact h27

end Rv64mc.Proof.Whir.RingCoefficientsB
