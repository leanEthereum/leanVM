/-
  Rv64mc.Proof.Field.ESumProjectB

  `E::sum` over `(0..PACK).filter(|&i| RMFE_PROJECT[i] >> c & 1 == 1).map(|i| claim.mu[i])` (`verify_layer`'s
  functional term, 29) never aborts on a range ending at most at `16` and at `mu`'s length (`SumSafeB`):
  `ESumProjectT.SumSafeT` with no stopping set, under `SumPreB`, `ESumProjectT.SumPreT`, those bounds, and the
  iterator, `c`, the claim and `mu` allocated before the entry or on the stack (`Placed`, for `HoldsT.within`). Every
  index is below the range's end, so neither bounds check fails. The proof is `ESumProjectT`'s, the loop's bounds
  carried as hypotheses (`loop_ok`'s `hel`, `he16`), the table's bound `16` throughout. It does not allocate.

  ## Main definitions

  * `SumPreB`, `SumSafeB`

  ## Main results

  * `loop_ok`, `total_raw`, `total`, `preB_lower`
-/

import Rv64mc.Proof.Field.ESumProjectT
import Rv64mc.Proof.Runtime.WinB

namespace Rv64mc.Proof.Field.ESumProjectB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Field.ESumWinT
open Rv64mc.Proof.Field.ESumProjectT (SumPreT Tab ret_ok tbl_win succ_shl3 back8)
open Rv64mc.Gen.Verifier.Field.E.SumMapFilterRangeUsizeVeHf05a01b5 (Link tmpl)

/-- The range's end at most `16` and at `mu`'s length. -/
def Bound (regs : Reg → Word) (m : MachineState) : Prop :=
  (m.getMem (regs .x10 + 16#64)).toNat ≤ 16 ∧
    (m.getMem (regs .x10 + 16#64)).toNat ≤ (m.getMem (m.getMem (regs .x10 + 24#64) + 16#64)).toNat

/-- The precondition with no abort: `SumPreT`, `Bound`, and the objects it reads `Placed`. -/
def SumPreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  SumPreT env regs m ∧ Bound regs m ∧
    Placed env m (regs .x10) 32 ∧ Placed env m (m.getMem (regs .x10)) 8 ∧
    Placed env m (m.getMem (regs .x10 + 24#64)) 24 ∧
    ((m.getMem (m.getMem (regs .x10 + 24#64) + 16#64)).toNat = 0 ∨
      Placed env m (m.getMem (m.getMem (regs .x10 + 24#64) + 8#64))
        (16 * (m.getMem (m.getMem (regs .x10 + 24#64) + 16#64)).toNat))

/-- **The contract with no abort**: it returns, writing nothing. -/
def SumSafeB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (SumPreB env) (fun _ _ _ _ => True)

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {regs : Reg → Word} {m : MachineState}

/-- `AbiRegs` through writes of registers it does not read. -/
local macro "abi_ok " h:term : tactic =>
  `(tactic| ((repeat rw [AbiRegs.updReg_iff (by decide)]) <;> exact $h))

/-- The loop from its head (instruction 28) at index `x10`, below the end `e` (at most `mu`'s length and `16`), `k + 1`
    indices left: the table's bound `b` in `x12` (`16`), `mu`'s cursor `x5` (`8` past its element),
    the table's cursor `x16`. -/
theorem loop_ok (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hd : Tab env L) {need : Nat}
    (hpanic : Aborts env p L.panicBoundsCheck.idx need) (hk : Cont env p Q ret top rest regs m)
    (hstop : ∀ fr st r' m', False → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hst : env.Static m) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    {ptr lw e b : Word} (ht : TabW env ptr lw) (hel : e.toNat ≤ lw.toNat) (he16 : e.toNat ≤ 16) :
    ∀ k r M, (M = m ∧ r .x1 = ret ∧ r .x2 = top ∧ AbiRegs top regs r ∧ r .x15 = e ∧ r .x14 = lw ∧
      r .x12 = b ∧
      (r .x10).toNat < e.toNat ∧ e.toNat - (r .x10).toNat - 1 = k ∧ (r .x10).toNat ≤ b.toNat ∧
      b.toNat = 16 ∧ r .x5 = r .x10 <<< 4 + ptr + 8#64 ∧
      r .x16 = L.d_c128_bf6fc22b.hi + L.d_c128_bf6fc22b.lo + r .x10 <<< 3) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 56, ret, top⟩ :: rest, r, M⟩ := by
  refine Total.loop (I := rvIsa) _ fun k r M ⟨hM, h1, h2, ha, h15, h14, h12, hlt, hk', hb, hb16, h5, h16⟩ ih => ?_
  subst hM
  have hx10 : (r .x10 + 1#64).toNat = (r .x10).toNat + 1 := toNat_add_ofNat (by omega)
  rv_symT hp stop [56, 84] through [48] with [hL, h1, h2, h12, h14, h15] using [hpanic]
  -- the stack at both panics
  any_goals (rw [h2]; omega)
  -- both bounds checks pass: the index is below the end, at most `16` and `mu`'s length
  any_goals
    guard_target = False
    first
      | (rw [h12] at hc; have := congrArg BitVec.toNat hc; omega)
      | (have := BitVec.le_def.1 hc; rw [h14] at this; omega)
  -- the table's word, below `16`
  any_goals
    have h16' : (r .x10).toNat < 16 := by omega
    first
      | rw [h16]; exact (tbl_win hW hd h16').1
      | rw [h16]; exact (tbl_win hW hd h16').2
  -- `mu`'s element
  any_goals first
    | rw [h5, back8]; exact (ht.entry' hW (h14 ▸ hc)).1.1
    | rw [h5, back8]; exact (ht.entry' hW (h14 ▸ hc)).1.2
    | rw [h5]; exact (ht.entry' hW (h14 ▸ hc)).2.1
    | rw [h5]; exact (ht.entry' hW (h14 ▸ hc)).2.2
  -- the returns
  any_goals exact ret_ok hp hk hst hnx (by tnorm; exact h1) (by abi_ok ha)
  -- back to the head, one index fewer
  all_goals
    have hne : (r .x10 + 1#64).toNat ≠ e.toNat := fun h => hc (by rw [h15]; exact BitVec.eq_of_toNat_eq h.symm)
    have hnb : (r .x10).toNat ≠ b.toNat := fun h => hc_1 (by rw [h12]; exact (BitVec.eq_of_toNat_eq h).symm)
    refine ih (k - 1) _ _ (by omega) ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · tnorm; exact h1
    · tnorm; exact h2
    · abi_ok ha
    · tnorm; exact h15
    · tnorm; exact h14
    · tnorm; exact h12
    · tnorm; omega
    · tnorm; omega
    · tnorm; omega
    · exact hb16
    · tnorm; rw [h5, succ_shl8]
    · tnorm; rw [h16, succ_shl3]


/-- The steps from the entry, under `SumPreT` and `Bound`. -/
theorem total_raw (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hd : Tab env L) {need : Nat} (hpanic : Aborts env p L.panicBoundsCheck.idx need) :
    HoldsT env p i need (fun regs m => SumPreT env regs m ∧ Bound regs m) (fun _ _ _ _ => True) := by
  rv_autoT hp stop [56] with [hL] using [hpanic]
  -- the start past the table: refuted, the end is at most `16`
  · exfalso
    have := BitVec.lt_def.1 hc
    have := BitVec.lt_def.1 hc_1
    simp only [BitVec.toNat_ofNat] at *
    omega
  -- the start within the table: the bound is `16`
  · refine loop_ok (e := m.getMem (regs .x10 + 16#64)) hp hL hd hpanic hk hstop hpre_4 hpre_5 hpre_3 hpre_15 hpre_16
      hpre_12 hpre_14 hpre_13 ((m.getMem (regs .x10 + 16#64)).toNat - (m.getMem (regs .x10 + 8#64)).toNat - 1) _ _
      ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, hc_1, rfl,
        hc, rfl, rfl, rfl⟩

/-- **`E::sum` over `RMFE_PROJECT`'s filter never aborts** on a range within `16` and `mu`. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hd : Tab env L) {need : Nat} (hpanic : Aborts env p L.panicBoundsCheck.idx need) :
    SumSafeB env p i need :=
  Isa.TContract.mono (total_raw env p i L hp hL hd hpanic)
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

end Rv64mc.Proof.Field.ESumProjectB

/-- info: 'Rv64mc.Proof.Field.ESumProjectB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Field.ESumProjectB.total
