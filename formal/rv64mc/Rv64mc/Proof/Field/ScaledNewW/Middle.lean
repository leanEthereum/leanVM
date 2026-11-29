/-
  Rv64mc.Proof.Field.ScaledNewW.Middle

  `Scaled::new`'s blocks' loop with values: `ScaledNewT.middle` re-run from `BaseW`. The window's first entry is zero
  (`T_base`, the buffer's zero, `tab_zero`); the code then writes entries `1` to `15` from registers, each entry `m`
  plus a power (`ent1` to `ent15`), the powers `1` to `4` each the code's product by `x` of the one before (`cx`,
  `cx2`), and enters the first inner loop with power `4` and power `3` shifted.

  ## Main results

  * `middleW`
-/

import Rv64mc.Proof.Field.ScaledNewW.Inner

namespace Rv64mc.Proof.Field.ScaledNewW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Model
open Rv64mc.Proof.Field.ScaledNewT (Frm Base I1Inv)
open Rv64mc.Gen.Verifier.Field.Scaled.New (Link tmpl)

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

set_option hygiene false in
/-- A stored or computed value against the window's entries and powers, read from power `0` in `x9`, `x29`. -/
local macro "val_close" : tactic => `(tactic| (
  simp (disch := omega) only [bs, T_blk, ent1, ent2, ent3, ent4, ent5, ent6, ent7, ent8, ent9, ent10, ent11,
    ent12, ent13, ent14, ent15, ent_zero, eAdd, eZero, P, pw1a, pw2a, pw3a, pw4a, pw1b, pw2b, pw3b, pw4b,
    Nat.add_zero, ← h9, ← h29, (hX trivial).2.2.1, (hX trivial).2.2.2, cx, cx2, BitVec.zero_xor]))

-- `ScaledNewT.middle`'s run with the fifteen entries' values and the buffer's bookkeeping added.
set_option maxHeartbeats 1600000 in
set_option rv_sym.heap true in
/-- **The blocks' loop with values**, from its head: the window's first sixteen entries written, then the first
    inner loop; one window fewer left after each. -/
theorem middleW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 176 ≤ need) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) {cp q : Word} {r : Limbs} {c : Nat}
    (hin : ∀ k, (∀ R M, 2 ≤ k → BaseW env ret top regs m cp q r c (k - 1) R M →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 88, ret, top⟩ :: rest, R, M⟩) →
      ∀ j R M, I1InvW env ret top regs m cp q r c k j R M →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 282, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, BaseW env ret top regs m cp q r c k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 88, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (BaseW env ret top regs m cp q r c) fun k R M hIW ih => ?_
  obtain ⟨hI, hT, hMo, h9', h29'⟩ := hIW
  have hlay := env.layout
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  obtain ⟨-, -, -, -, h11, h16, h17, hc1, hc2, hk1, hk11, hF⟩ := id hI
  obtain ⟨⟨-, -, -, -, -, hcp1, hcp2, hp1, hp2, hpn, hpm⟩, hM, -⟩ := id hF
  have hhe := hW.heapEnd_le
  have hnM := hM.1.2.1
  have h5 : (R .x11 + R .x16).toNat = (R .x11).toNat + (R .x16).toNat := by rw [BitVec.toNat_add]; omega
  have hbs : bs c k = (2 - c) * 704 + (11 - k) * 64 := by unfold bs; ring
  have hz := tab_zero hT (i := bs c k) (by omega) le_rfl (a := R .x11 + R .x16) (b := R .x11 + R .x16 + 8#64)
    (by omega) (by rw [toNat_add_ofNat (by omega)]; omega)
  have h9 : (pw r (2 - c) (6 * (11 - k))).1 = R .x9 := h9'.symm
  have h29 : (pw r (2 - c) (6 * (11 - k))).2 = R .x29 := h29'.symm
  have hX : True → _ := fun _ => And.intro hT (And.intro hMo hz)
  clear hT hMo hz h9' h29'
  rv_introT hI
  rv_symT hp stop [282] with [hlim]
  refine hin k (fun R' M' _ h => ih (k - 1) R' M' (Nat.sub_lt hk1 Nat.one_pos) h) 16 _ _
    ⟨⟨⟨rfl, rfl, rfl, rfl, h11, h16, h17, hc1, hc2, hk1, hk11, ?_⟩, ?_, ?_, ?_, by omega, Nat.le_refl _⟩, ?_, ?_, ?_,
      ?_, ?_, ?_⟩
  · frm_chain 30
  all_goals try simp only [Tactic.rf]
  · exact h5
  · rfl
  · omega
  · rw [show bs c k + 16 + (16 - 16) = bs c k + 15 + 1 by omega]
    iterate 15 (refine tab_store2 ?_ ?_ ?_ ?_ ?_)
    · have hb0 : T r (bs c k) = eZero := by rw [bs]; exact T_base r _ _ (by omega)
      exact tab_skip (hX trivial).1 hb0
    all_goals first
      | (rw [toNat_add_ofNat (by omega), h5]; omega)
      | (rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)])
      | val_close
  · mono_chain 30
  all_goals val_close

end Rv64mc.Proof.Field.ScaledNewW
