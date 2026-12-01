/-
  Rv64mc.Proof.Layout.TablesT.Loop

  The loop of `tables` (function 175, labels 47 to 54): 25 passes, each storing a word of the copied state and a zero
  into the `from_elem` buffer at `P + 640 + 16 j`, then leaving at label 55. `LInv` is its invariant at the head
  (label 47, pc 94), with `k + 1` in the counter `x12`; `loop` is `Total.loop` over `k`.

  ## Main definitions

  * `LInv`

  ## Main results

  * `loop`
-/

import Rv64mc.Proof.Layout.TablesT.Head

namespace Rv64mc.Proof.Layout.TablesT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Layout.TablesBaseT
open Rv64mc.Gen.Verifier.Layout.Tables (Link tmpl)

variable {env : Env}

/-- **The loop's head** with `k` passes left after this one: the registers, `H29`, the buffer's pointer `P` at or above
    `N` with its first 1472 bytes allocated, the store cursor `x11` and the load cursor `x9` at pass `25 - k`. -/
def LInv (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  ∃ N P, R .x2 = top + 18446744073709550688#64 ∧ R .x8 = regs .x10 ∧ Hi regs R ∧ H29 env top ret regs m N M ∧
    k ≤ 25 ∧ R .x12 = BitVec.ofNat 64 (k + 1) ∧ R .x10 = P + 1472#64 ∧
    (R .x11).toNat = P.toNat + 640 + 16 * (25 - k) ∧ (R .x9).toNat + 616 = top.toNat + 8 * (25 - k) ∧
    N ≤ P.toNat ∧ P.toNat + 1472 ≤ (env.next M).toNat ∧ P.toNat % 8 = 0

set_option rv_sym.heap true in
/-- **The loop**, from its head to label 55. -/
theorem loop {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 928 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (h55 : ∀ R M N, R .x2 = top + 18446744073709550688#64 → R .x8 = regs .x10 → Hi regs R →
      H29 env top ret regs m N M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 111, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, LInv env top ret regs m k R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 94, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (LInv env top ret regs m) fun k R M hI ih => ?_
  obtain ⟨N, P, r2, r8, hH, hI, hk, r12, r10, r11, r9, hNP, hPn, hP8⟩ := hI
  have hlay := env.layout
  have htl := hW.top_le
  have hmN := hI.2.2.2.2.2.2
  have hN := hI.2.1.2.2
  have hx := hI.1.1.2.1
  have hge := hW.next_ge
  have hhe := hW.heapEnd_le
  have b1 : 0x10000000 ≤ (R .x11).toNat := by omega
  have b2 : (R .x11).toNat + 16 ≤ 0x78000000 := by omega
  have b3 : (R .x11).toNat % 8 = 0 := by omega
  have hWM : Windows env top M := hW.after (hI.1.2.1) hI.1.1.1
  replace hI : True → H29 env top ret regs m N M := fun _ => hI
  replace hH : True → Hi regs R := fun _ => hH
  rv_introT r2
  rv_symT hp stop [94, 111]
  all_goals
    obtain ⟨k20, k21, k22, k23, k24, k25, k26, k27⟩ := hH trivial
    have hH' : ∀ (a1 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a28 a29 a30 a31 : Word),
        Hi regs (Tactic.rf (R .x0) a1 (top + 18446744073709550688#64) a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
          a16 a17 a18 a19 (R .x20) (R .x21) (R .x22) (R .x23) (R .x24) (R .x25) (R .x26) (R .x27) a28 a29 a30 a31) :=
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        ⟨by rw [Tactic.rf_get_x20]; exact k20, by rw [Tactic.rf_get_x21]; exact k21,
        by rw [Tactic.rf_get_x22]; exact k22, by rw [Tactic.rf_get_x23]; exact k23,
        by rw [Tactic.rf_get_x24]; exact k24, by rw [Tactic.rf_get_x25]; exact k25,
        by rw [Tactic.rf_get_x26]; exact k26, by rw [Tactic.rf_get_x27]; exact k27⟩
  · refine h55 _ _ N ?_ ?_ (hH' ..) (hI trivial)
    · rw [Tactic.rf_get_x2]
    · rw [Tactic.rf_get_x8]; exact r8
  all_goals
    have e1 : env.next (M.setMem (R .x11) (M.getMem (R .x9))) = env.next M :=
      Tactic.next_setMem (Tactic.ne_of_toNat (by omega))
    have H1 := fs_ok (a := R .x11) (v := M.getMem (R .x9)) hW hlim h16 (hI trivial) (by omega) (by omega)
    have e8 : (R .x11 + 8#64).toNat = (R .x11).toNat + 8 := toNat_add_ofNat (by omega)
    have H2 := fs_ok (a := R .x11 + 8#64) (v := 0#64) hW hlim h16 H1 (by omega) (by rw [e1]; omega)
  · have hk0 : k ≠ 0 := fun h0 => hc_1 (by rw [r12, h0]; rfl)
    have e2 : env.next ((M.setMem (R .x11) (M.getMem (R .x9))).setMem (R .x11 + 8#64) 0#64) = env.next M := by
      rw [Tactic.next_setMem (Tactic.ne_of_toNat (by omega)), e1]
    refine ih (k - 1) _ _ (by omega) ?_
    refine ⟨N, P, ?_, ?_, hH' .., H2, by omega, ?_, ?_, ?_, ?_, hNP, by rw [e2]; exact hPn, hP8⟩
    · rw [Tactic.rf_get_x2]
    · rw [Tactic.rf_get_x8]; exact r8
    · rw [Tactic.rf_get_x12, r12, ← BitVec.ofNat_add_ofNat, BitVec.add_assoc,
        show (BitVec.ofNat 64 1 + 18446744073709551615#64 : Word) = 0#64 from rfl, BitVec.add_zero,
        show k - 1 + 1 = k by omega]
    · rw [Tactic.rf_get_x10]; exact r10
    · rw [Tactic.rf_get_x11, toNat_add_ofNat (by omega), r11]; omega
    · rw [Tactic.rf_get_x9, toNat_add_ofNat (by omega)]; omega
  · refine h55 _ _ N ?_ ?_ (hH' ..) H2
    · rw [Tactic.rf_get_x2]
    · rw [Tactic.rf_get_x8]; exact r8

end Rv64mc.Proof.Layout.TablesT
