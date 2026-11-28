/-
  Rv64mc.Proof.Field.ESumRcBitsB

  `E::sum` over `(0..64).filter(|z| constant >> z & 1 == 1).map(|z| claim.weights[z])` (`verify_layer`'s iota term,
  31) never aborts on a range ending at most at the weights' length (`SumSafeB`): `ESumRcBitsT.SumSafeT` with no
  stopping set, under `SumPreB`, `ESumRcBitsT.SumPreT`, that bound, and the iterator, `constant`, the claim and the
  weights allocated before the entry or on the stack (`Placed`, for `HoldsT.within`). Every index is below the
  range's end, so `panic_bounds_check` is not reached. The proof is `ESumRcBitsT`'s, the loop's bound carried as a
  hypothesis (`loop_ok`'s `hel`). It does not allocate.

  ## Main definitions

  * `SumPreB`, `SumSafeB`

  ## Main results

  * `loop_ok`, `total`, `preB_lower`
-/

import Rv64mc.Proof.Field.ESumRcBitsT
import Rv64mc.Proof.Runtime.WinB

namespace Rv64mc.Proof.Field.ESumRcBitsB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Field.ESumWinT
open Rv64mc.Proof.Field.ESumRcBitsT (SumPreT ret_ok)
open Rv64mc.Gen.Verifier.Field.E.SumMapFilterRangeUsizeVeHdfe1ff21 (Link tmpl)

/-- The precondition with no abort: `SumPreT`, the range's end at most the weights' length, and the objects it reads
    `Placed`. -/
def SumPreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  SumPreT env regs m ∧
    (m.getMem (regs .x10 + 16#64)).toNat ≤ (m.getMem (m.getMem (regs .x10 + 24#64) + 0x40#64)).toNat ∧
    Placed env m (regs .x10) 32 ∧ Placed env m (m.getMem (regs .x10)) 8 ∧
    Placed env m (m.getMem (regs .x10 + 24#64)) 0x48 ∧
    ((m.getMem (m.getMem (regs .x10 + 24#64) + 0x40#64)).toNat = 0 ∨
      Placed env m (m.getMem (m.getMem (regs .x10 + 24#64) + 0x38#64))
        (16 * (m.getMem (m.getMem (regs .x10 + 24#64) + 0x40#64)).toNat))

/-- **The contract with no abort**: it returns, writing nothing. -/
def SumSafeB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (SumPreB env) (fun _ _ _ _ => True)

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {regs : Reg → Word} {m : MachineState}

/-- `AbiRegs` through writes of registers it does not read. -/
local macro "abi_ok " h:term : tactic =>
  `(tactic| ((repeat rw [AbiRegs.updReg_iff (by decide)]) <;> exact $h))

/-- The loop from its head after index `x10`, below the end `e`, at most the weights' length, `k` indices left after
    the next. -/
theorem loop_ok (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {need : Nat}
    (hpanic : Aborts env p L.panicBoundsCheck.idx need) (hk : Cont env p Q ret top rest regs m)
    (hstop : ∀ fr st r' m', False → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hst : env.Static m) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    {ptr lw e : Word} (ht : TabW env ptr lw) (hel : e.toNat ≤ lw.toNat) :
    ∀ k r M, (M = m ∧ r .x1 = ret ∧ r .x2 = top ∧ AbiRegs top regs r ∧ r .x14 = e ∧ r .x13 = lw ∧
      (r .x10).toNat < e.toNat ∧ e.toNat - (r .x10).toNat - 1 = k ∧ r .x16 = r .x10 <<< 4 + ptr + 8#64) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 30, ret, top⟩ :: rest, r, M⟩ := by
  refine Total.loop (I := rvIsa) _ fun k r M ⟨hM, h1, h2, ha, h14, h13, hlt, hk', h16⟩ ih => ?_
  subst hM
  have hx10 : (r .x10 + 1#64).toNat = (r .x10).toNat + 1 := toNat_add_ofNat (by omega)
  rv_symT hp stop [30, 62] with [hL, h1, h2, h13, h14] using [hpanic]
  -- the bounds check's failure: the index is below the end, at most the length
  on_goal 5 =>
    have hx := BitVec.le_def.1 hc
    rw [h13, hx10] at hx
    have hne : (r .x10).toNat + 1 ≠ e.toNat := fun h => hc_1 (by
      rw [h14]; exact BitVec.eq_of_toNat_eq (by rw [hx10]; exact h.symm))
    omega
  · exact ret_ok hp hk hst hnx (by tnorm; exact h1) (by abi_ok ha)
  -- the bit test's two branches that go round again, the last one first
  rotate_right
  iterate 2
    have hne : (r .x10 + 1#64).toNat ≠ e.toNat := fun h => hc_1 (by rw [h14]; exact BitVec.eq_of_toNat_eq h.symm)
    refine ih (k - 1) _ _ (by omega) ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · tnorm; exact h1
    · tnorm; exact h2
    · abi_ok ha
    · tnorm; exact h14
    · tnorm; exact h13
    · tnorm; omega
    · tnorm; omega
    · tnorm; rw [h16, ← succ_shl8]
  · rw [h2]; omega
  · rw [h2]; omega
  · rw [h16, succ_shl]; exact (ht.entry' hW (h13 ▸ hc)).1.1
  · rw [h16, succ_shl]; exact (ht.entry' hW (h13 ▸ hc)).1.2
  · rw [h16, succ_shl8]; exact (ht.entry' hW (h13 ▸ hc)).2.1
  · rw [h16, succ_shl8]; exact (ht.entry' hW (h13 ▸ hc)).2.2

/-- The steps from the entry, under `SumPreT` and the bound. -/
theorem total_raw (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need : Nat} (hpanic : Aborts env p L.panicBoundsCheck.idx need) :
    HoldsT env p i need (fun regs m => SumPreT env regs m ∧
      (m.getMem (regs .x10 + 16#64)).toNat ≤ (m.getMem (m.getMem (regs .x10 + 24#64) + 0x40#64)).toNat)
      (fun _ _ _ _ => True) := by
  rv_autoT hp with [hL] using [hpanic]
  -- the first index's bounds check: below the end, at most the length
  on_goal 2 =>
    have := BitVec.lt_def.1 hc_1
    have := BitVec.le_def.1 hc
    omega
  any_goals first
    | exact (TabW.entry' hpre_12 hpre_15 hc).1.1
    | exact (TabW.entry' hpre_12 hpre_15 hc).1.2
    | exact (TabW.entry' hpre_12 hpre_15 hc).2.1
    | exact (TabW.entry' hpre_12 hpre_15 hc).2.2
  all_goals
    refine loop_ok (e := m.getMem (regs .x10 + 16#64)) hp hL hpanic hk hstop hpre_4 hpre_5 hpre_3 hpre_14 hpre_15
      hpre_12 hpre_13 ((m.getMem (regs .x10 + 16#64)).toNat - (m.getMem (regs .x10 + 8#64)).toNat - 1) _ _ ?_
    exact ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, hc_1, rfl,
      rfl⟩

/-- **`E::sum` over the round constant's bits never aborts** on a range ending at most at the weights' length. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need : Nat} (hpanic : Aborts env p L.panicBoundsCheck.idx need) : SumSafeB env p i need :=
  Isa.TContract.mono (total_raw env p i L hp hL hpanic)
    (fun _ _ _ _ ⟨⟨h1, h2, h3, h4, ⟨hP, hl, _⟩, h5⟩, hw⟩ =>
      ⟨⟨h1, h2, h3, h4, ⟨hP, hl⟩, h5⟩, hw⟩)
    (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h

/-- `SumPreB` at a heap end no lower than `NEXT`: every object it reads `Placed`. -/
theorem preB_lower {hE : Word} (h : SumPreB env regs m) (hn : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hle : (env.next m).toNat ≤ hE.toNat) : SumPreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, hb, p1, p2, p3, p4⟩ := h
  refine ⟨⟨h1, Runtime.WinB.InWin.lower h2 p1 hn hle, h3, Runtime.WinB.InWin.lower h4 p2 hn hle, h5,
    Runtime.WinB.InWin.lower h6 p3 hn hle, ?_⟩, hb, p1, p2, p3, p4⟩
  rcases h7 with h0 | ⟨hw, ha⟩
  · exact .inl h0
  rcases p4 with h0 | hp
  · exact .inl h0
  · exact .inr ⟨Runtime.WinB.InWin.lower hw hp hn hle, ha⟩

end Rv64mc.Proof.Field.ESumRcBitsB

/-- info: 'Rv64mc.Proof.Field.ESumRcBitsB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Field.ESumRcBitsB.total
