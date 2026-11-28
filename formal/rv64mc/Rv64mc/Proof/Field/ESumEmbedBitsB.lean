/-
  Rv64mc.Proof.Field.ESumEmbedBitsB

  `E::sum` over `(0..EMBED_BITS).filter(|b| e >> b & 1 == 1).map(|b| powers[b])` (`instance_weights`'s sum, 30)
  never aborts on a range ending at most at `24`, `powers`' length (`SumSafeB`): `ESumEmbedBitsT.SumSafeT` with no
  stopping set, under `SumPreB`, `ESumEmbedBitsT.SumPreT`, that bound, and the iterator, `e` and `powers`
  allocated before the entry or on the stack (`Placed`, for `HoldsT.within`). Every index is below the range's end,
  so `panic_bounds_check` is not reached. The proof is `ESumEmbedBitsT`'s, the loop's bound carried as a hypothesis
  (`loop_ok`'s `hel`). It does not allocate.

  ## Main definitions

  * `SumPreB`, `SumSafeB`

  ## Main results

  * `loop_ok`, `total_raw`, `total`, `preB_lower`
-/

import Rv64mc.Proof.Field.ESumEmbedBitsT
import Rv64mc.Proof.Runtime.WinB

namespace Rv64mc.Proof.Field.ESumEmbedBitsB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Field.ESumWinT
open Rv64mc.Proof.Field.ESumEmbedBitsT (SumPreT ret_ok)
open Rv64mc.Gen.Verifier.Field.E.SumMapFilterRangeUsizeInHbf23f0ea (Link tmpl)

/-- The precondition with no abort: `SumPreT`, the range's end at most `24`, and the objects it reads `Placed`. -/
def SumPreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  SumPreT env regs m ∧ (m.getMem (regs .x10 + 16#64)).toNat ≤ 24 ∧
    Placed env m (regs .x10) 32 ∧ Placed env m (m.getMem (regs .x10)) 4 ∧
    Placed env m (m.getMem (regs .x10 + 24#64)) (16 * 24)

/-- **The contract with no abort**: it returns, writing nothing. -/
def SumSafeB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (SumPreB env) (fun _ _ _ _ => True)

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {regs : Reg → Word} {m : MachineState}

/-- `AbiRegs` through writes of registers it does not read. -/
local macro "abi_ok " h:term : tactic =>
  `(tactic| ((repeat rw [AbiRegs.updReg_iff (by decide)]) <;> exact $h))

/-- The loop from its head after index `x10`, below the end `e`, at most the table's length, `k` indices left after
    the next. -/
theorem loop_ok (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {need : Nat}
    (hpanic : Aborts env p L.panicBoundsCheck.idx need) (hk : Cont env p Q ret top rest regs m)
    (hstop : ∀ fr st r' m', False → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hst : env.Static m) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    {ptr lw e : Word} (ht : TabW env ptr lw) (hel : e.toNat ≤ lw.toNat) :
    ∀ k r M, (M = m ∧ r .x1 = ret ∧ r .x2 = top ∧ AbiRegs top regs r ∧ r .x14 = e ∧ r .x16 = lw ∧
      (r .x10).toNat < e.toNat ∧ e.toNat - (r .x10).toNat - 1 = k ∧ r .x15 = r .x10 <<< 4 + ptr + 8#64) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 30, ret, top⟩ :: rest, r, M⟩ := by
  refine Total.loop (I := rvIsa) _ fun k r M ⟨hM, h1, h2, ha, h14, h16, hlt, hk', h15⟩ ih => ?_
  subst hM
  have hx10 : (r .x10 + 1#64).toNat = (r .x10).toNat + 1 := toNat_add_ofNat (by omega)
  rv_symT hp stop [30, 64] with [hL, h1, h2, h16, h14] using [hpanic]
  -- the bounds check's failure: the index is below the end, at most the length
  on_goal 5 =>
    have hx := BitVec.le_def.1 hc
    rw [h16, hx10] at hx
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
    · tnorm; exact h16
    · tnorm; omega
    · tnorm; omega
    · tnorm; rw [h15, ← succ_shl8]
  · rw [h2]; omega
  · rw [h2]; omega
  · rw [h15, succ_shl]; exact (ht.entry' hW (h16 ▸ hc)).1.1
  · rw [h15, succ_shl]; exact (ht.entry' hW (h16 ▸ hc)).1.2
  · rw [h15, succ_shl8]; exact (ht.entry' hW (h16 ▸ hc)).2.1
  · rw [h15, succ_shl8]; exact (ht.entry' hW (h16 ▸ hc)).2.2

/-- The steps from the entry, under `SumPreT` and the bound. -/
theorem total_raw (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need : Nat} (hpanic : Aborts env p L.panicBoundsCheck.idx need) :
    HoldsT env p i need (fun regs m => SumPreT env regs m ∧ (m.getMem (regs .x10 + 16#64)).toNat ≤ 24)
      (fun _ _ _ _ => True) := by
  rv_autoT hp with [hL] using [hpanic]
  -- the first index's bounds check: below the end, at most the length
  on_goal 2 =>
    have := BitVec.lt_def.1 hc_1
    have := BitVec.le_def.1 hc
    simp only [BitVec.toNat_ofNat] at *
    omega
  any_goals first
    | exact (TabW.entry' hpre_10 hpre_13 hc).1.1
    | exact (TabW.entry' hpre_10 hpre_13 hc).1.2
    | exact (TabW.entry' hpre_10 hpre_13 hc).2.1
    | exact (TabW.entry' hpre_10 hpre_13 hc).2.2
  all_goals
    refine loop_ok (e := m.getMem (regs .x10 + 16#64)) hp hL hpanic hk hstop hpre_4 hpre_5 hpre_3 hpre_12 hpre_13
      hpre_10 hpre_11 ((m.getMem (regs .x10 + 16#64)).toNat - (m.getMem (regs .x10 + 8#64)).toNat - 1) _ _ ?_
    exact ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, hc_1, rfl,
      rfl⟩

/-- **`E::sum` over the embedding's bits never aborts** on a range ending at most at `24`. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need : Nat} (hpanic : Aborts env p L.panicBoundsCheck.idx need) : SumSafeB env p i need :=
  Isa.TContract.mono (total_raw env p i L hp hL hpanic)
    (fun _ _ _ _ ⟨⟨h1, h2, h3, h4, ⟨hP, hl, _⟩, h5⟩, hw⟩ =>
      ⟨⟨h1, h2, h3, h4, ⟨hP, hl⟩, h5⟩, hw⟩)
    (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h

/-- `SumPreB` at a heap end no lower than `NEXT`: every object it reads `Placed`. -/
theorem preB_lower {hE : Word} (h : SumPreB env regs m) (hn : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hle : (env.next m).toNat ≤ hE.toNat) : SumPreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, hb, p1, p2, p3⟩ := h
  refine ⟨⟨h1, Runtime.WinB.InWin.lower h2 p1 hn hle, h3, Runtime.WinB.InWin.lower h4 p2 hn hle, ?_⟩, hb, p1, p2,
    p3⟩
  rcases h5 with h0 | ⟨hw, ha⟩
  · exact .inl h0
  · exact .inr ⟨Runtime.WinB.InWin.lower hw p3 hn hle, ha⟩

end Rv64mc.Proof.Field.ESumEmbedBitsB

/-- info: 'Rv64mc.Proof.Field.ESumEmbedBitsB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Field.ESumEmbedBitsB.total
