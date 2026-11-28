/-
  Rv64mc.Proof.Field.ESumU16W

  `E::sum` over `at.iter().map(|&i| low_weights[i as usize])` (`Bytecode::evaluate`'s inner sum, index 26) computes
  its sum: a total contract with the sum in its postcondition (`SumFnT`), from which the windowed partial contract
  follows (`specW`). Beside `ESumU16T`'s safety precondition it asks the `u16`s between the iterator's pointer and
  end to be `us` (`Spec.Walk.HalvesAt`) and the weights `lw` (`EListAt`, their length word `lw.length`). The sum is
  `Model.eSum` of the indexed weights; an index past the weights panics (`panic_bounds_check`). The loop is
  `ESumU16T.loop_ok`'s, its invariant carrying the sum of the first `j` terms.

  ## Main definitions

  * `PreF`, `PostF`, `SumFnT`, `specW`

  ## Main results

  * `getHalfword_eq`, `loop_ok`, `total`, `ofT`
-/

import Rv64mc.Proof.Field.ESumU16T
import Rv64mc.Core.HoldsOfHoldsTStop
import Rv64mc.Spec.Walk.Repr

namespace Rv64mc.Proof.Field.ESumU16W

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Field.ESumWinT
open Rv64mc.Proof.Field.ESumU16T (SumPreT dec_toNat half_sub)
open Rv64mc.Gen.Verifier.Field.E.SumMapIterU16EvaluateCloH33077ef9 (Link tmpl)

/-- The terms: the weight each index names, zero past the weights. -/
def terms (us : List (BitVec 16)) (lw : List Model.Limbs) : List Model.Limbs :=
  us.map fun u => lw.getD u.toNat Model.eZero

/-- The sum of the first `j` terms. -/
def acc (us : List (BitVec 16)) (lw : List Model.Limbs) (j : Nat) : Model.Limbs :=
  ((terms us lw).take j).foldl Model.eAdd Model.eZero

/-- The functional precondition: `ESumU16T`'s, the `u16`s from the pointer `us`, the weights `lw`. -/
def PreF (env : Env) (us : List (BitVec 16)) (lw : List Model.Limbs) (regs : Reg → Word) (m : MachineState) :
    Prop :=
  SumPreT env regs m ∧ Spec.Walk.HalvesAt m (m.getMem (regs .x10)) us ∧
    m.getMem (regs .x10 + 8#64) = m.getMem (regs .x10) + BitVec.ofNat 64 (2 * us.length) ∧
    EListAt m (m.getMem (m.getMem (regs .x10 + 16#64) + 8#64)) lw ∧
    m.getMem (m.getMem (regs .x10 + 16#64) + 16#64) = BitVec.ofNat 64 lw.length

/-- The sum's limbs in `a0`, `a1`. -/
def PostF (us : List (BitVec 16)) (lw : List Model.Limbs) (_regs : Reg → Word) (_m : MachineState)
    (r' : Reg → Word) (_m' : MachineState) : Prop :=
  r' .x10 = (Model.eSum (terms us lw)).1 ∧ r' .x11 = (Model.eSum (terms us lw)).2

/-- **The functional total contract.** -/
def SumFnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ us lw, HoldsT env p i need (PreF env us lw) (PostF us lw) (Stop := AbortStop)

/-- **The windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ us lw, HoldsW env p i need (PreF env us lw) (PostF us lw) (fun _ _ _ => False)

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SumFnT env p i need) : specW env p i need :=
  fun us lw => (h us lw).holds_abort_code

/-- A halfword load at an even address, as its two bytes. -/
theorem getHalfword_eq {M : MachineState} {x : Word} (h : x.toNat % 2 = 0) :
    M.getHalfword x = M.getByte (x + 1#64) ++ M.getByte x := by
  have hx := x.isLt
  have h1 : (x + 1#64).toNat = x.toNat + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have ha : alignToDword (x + 1#64) = alignToDword x := by
    apply BitVec.eq_of_toNat_eq; rw [toNat_alignToDword, toNat_alignToDword, h1]; omega
  have ho : byteOffset (x + 1#64) = byteOffset x + 1 := by
    rw [byteOffset_eq_toNat_mod, byteOffset_eq_toNat_mod, h1]; omega
  have ho2 : byteOffset x % 2 = 0 := by rw [byteOffset_eq_toNat_mod]; omega
  have ho8 : byteOffset x < 8 := by rw [byteOffset_eq_toNat_mod]; omega
  rw [MachineState.getHalfword, MachineState.getByte, MachineState.getByte, ha, ho]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [extractHalfword, extractByte, BitVec.getLsbD_append]
  by_cases hi8 : i < 8
  · simp [hi8, hi, show byteOffset x / 2 * 16 = byteOffset x * 8 by omega]
  · simp [hi8, hi, show byteOffset x / 2 * 16 + i = (byteOffset x + 1) * 8 + (i - 8) by omega,
      show i - 8 < 8 by omega]

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {regs : Reg → Word} {m : MachineState}

/-- The continuation, with the sum. -/
abbrev ContF (env : Env) (p : Lprog (Op Reg) Reg) (Q : State rvIsa → Prop) (us : List (BitVec 16))
    (lw : List Model.Limbs) (ret top : Word) (rest : List Frame) (regs : Reg → Word) (m : MachineState) : Prop :=
  ∀ r' m', HoldsT.post env (PostF us lw) (fun _ _ _ => False) ret top regs m r' m' →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩

/-- `AbiRegs` through writes of registers it does not read. -/
local macro "abi_ok " h:term : tactic =>
  `(tactic| ((repeat rw [AbiRegs.updReg_iff (by decide)]) <;> exact $h))

theorem acc_succ {us : List (BitVec 16)} {lw : List Model.Limbs} {j : Nat} (hj : j < us.length) :
    acc us lw (j + 1) = Model.eAdd (acc us lw j) (lw.getD us[j].toNat Model.eZero) := by
  have hj' : j < (terms us lw).length := by simp [terms, hj]
  rw [acc, List.take_add_one, List.foldl_append, List.getElem?_eq_getElem hj']
  simp [terms, acc]

theorem acc_len (us : List (BitVec 16)) (lw : List Model.Limbs) : acc us lw us.length = Model.eSum (terms us lw) := by
  rw [acc, show us.length = (terms us lw).length by simp [terms], List.take_length]; rfl

/-- The halfword at `q + 2 j` is `us[j]`. -/
theorem half_val {M : MachineState} {q x : Word} {us : List (BitVec 16)} {j : Nat} (hh : Spec.Walk.HalvesAt M q us)
    (hj : j < us.length) (hx : x = q + BitVec.ofNat 64 (2 * j)) (hx2 : x.toNat % 2 = 0) : M.getHalfword x = us[j] := by
  rw [getHalfword_eq hx2, hx, BitVec.add_assoc, show BitVec.ofNat 64 (2 * j) + 1#64 = BitVec.ofNat 64 (2 * j + 1) by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
  exact hh.2 j hj

/-- The weight an index below the length names, both limbs. -/
theorem entry_val {M : MachineState} {ptr : Word} {lw : List Model.Limbs} (he : EListAt M ptr lw) {u : BitVec 16}
    (hu : BitVec.zeroExtend 64 u < BitVec.ofNat 64 lw.length) :
    M.getMem (ptr + BitVec.zeroExtend 64 u <<< 4) = (lw.getD u.toNat Model.eZero).1 ∧
      M.getMem (ptr + BitVec.zeroExtend 64 u <<< 4 + 8#64) = (lw.getD u.toNat Model.eZero).2 := by
  have hb := he.1
  simp only [Layouts.E.byteSize] at hb
  have hu' : u.toNat < lw.length := by
    have := u.isLt
    rw [BitVec.lt_def, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at hu
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hu; exact hu
  have hs : BitVec.zeroExtend 64 u <<< 4 = BitVec.ofNat 64 (Layouts.E.byteSize * u.toNat) := by
    apply BitVec.eq_of_toNat_eq
    have := u.isLt
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      Layouts.E.byteSize]
    rw [Nat.mod_eq_of_lt (by omega : u.toNat < 2 ^ 64)]; omega
  have e := he.2 u.toNat hu'
  simp only [EAt, Layouts.E.c0, Layouts.E.c1] at e
  rw [List.getD_eq_getElem _ _ hu', hs, ← e.1, ← e.2]
  simp

/-- One pass: the next term added to the sum, both limbs. -/
theorem step_val {M : MachineState} {q x ptr : Word} {us : List (BitVec 16)} {lw : List Model.Limbs} {j : Nat}
    (hh : Spec.Walk.HalvesAt M q us) (he : EListAt M ptr lw) (hj : j < us.length)
    (hx : x = q + BitVec.ofNat 64 (2 * j)) (hx2 : x.toNat % 2 = 0)
    (hu : BitVec.zeroExtend 64 (M.getHalfword x) < BitVec.ofNat 64 lw.length) :
    M.getMem (ptr + BitVec.zeroExtend 64 (M.getHalfword x) <<< 4) ^^^ (acc us lw j).1 = (acc us lw (j + 1)).1 ∧
      M.getMem (ptr + BitVec.zeroExtend 64 (M.getHalfword x) <<< 4 + 8#64) ^^^ (acc us lw j).2 =
        (acc us lw (j + 1)).2 := by
  rw [half_val hh hj hx hx2] at hu ⊢
  rw [(entry_val he hu).1, (entry_val he hu).2, acc_succ hj, Model.eAdd]
  exact ⟨BitVec.xor_comm _ _, BitVec.xor_comm _ _⟩

/-- The return after the loop. -/
theorem ret_ok (hp : p[i]? = some (tmpl L)) {us : List (BitVec 16)} {lw : List Model.Limbs}
    (hk : ContF env p Q us lw ret top rest regs m) (hst : env.Static m)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) {r : Reg → Word} (h1 : r .x1 = ret) (ha : AbiRegs top regs r)
    (h10 : r .x10 = (Model.eSum (terms us lw)).1) (h11 : r .x11 = (Model.eSum (terms us lw)).2) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 44, ret, top⟩ :: rest, r, m⟩ := by
  have hx2 := ha.1
  rv_symT hp with [h1, hx2]
  exact hk _ _ ⟨⟨ha, Env.Frame.refl hnx, hst, h10, h11⟩, rfl⟩

/-- The loop from its head with `k` `u16`s left (`x16`), the next at `x14`, the sum of the others in `x10`, `x11`. -/
theorem loop_ok (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {need : Nat}
    (hpanic : Aborts env p L.panicBoundsCheck.idx need) {us : List (BitVec 16)} {lw : List Model.Limbs}
    (hk : ContF env p Q us lw ret top rest regs m)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hst : env.Static m) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hstk : env.stackLimit.toNat + need ≤ top.toNat)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) {ptr lwl q : Word} (ht : TabW env ptr lwl)
    (hh : Spec.Walk.HalvesAt m q us) (he : EListAt m ptr lw) (hlw : lwl = BitVec.ofNat 64 lw.length) :
    ∀ k r M, (M = m ∧ r .x1 = ret ∧ r .x2 = top ∧ AbiRegs top regs r ∧ (r .x16).toNat = k ∧ 0 < k ∧
      (r .x14).toNat % 2 = 0 ∧ InWin env (r .x14) (2 * k) ∧ r .x12 = lwl ∧ r .x15 = ptr ∧ k ≤ us.length ∧
      r .x14 = q + BitVec.ofNat 64 (2 * (us.length - k)) ∧ r .x10 = (acc us lw (us.length - k)).1 ∧
      r .x11 = (acc us lw (us.length - k)).2) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 22, ret, top⟩ :: rest, r, M⟩ := by
  refine Total.loop (I := rvIsa) _ fun k r M ⟨hM, h1, h2, ha, h16, hk0, h14a, hw, h12, h15, hkl, h14, h10, h11⟩ ih => ?_
  subst hM
  have hx14 : (r .x14 + 2#64).toNat = (r .x14).toNat + 2 := toNat_add_ofNat (by unfold InWin at hw; omega)
  rv_symT hp stop [22, 44] with [hL, h1, h2, h12, h15] using [hpanic]
  · rw [h2]; omega
  · rw [h2]; omega
  · rw [h15]; exact (ht.entry hW (h12 ▸ hc)).1.1
  · rw [h15]; exact (ht.entry hW (h12 ▸ hc)).1.2
  · rw [h15]; exact (ht.entry hW (h12 ▸ hc)).2.1
  · rw [h15]; exact (ht.entry hW (h12 ▸ hc)).2.2
  · have hne : (r .x16 + 18446744073709551615#64).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
    rw [dec_toNat (by omega)] at hne
    refine ih (k - 1) _ _ (by omega) ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · tnorm; exact h1
    · tnorm; exact h2
    · abi_ok ha
    · tnorm; rw [dec_toNat (by omega)]; omega
    · omega
    · tnorm; omega
    · unfold InWin at hw ⊢; tnorm; omega
    · tnorm; exact h12
    · tnorm; exact h15
    · omega
    · tnorm; rw [h14, BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · tnorm; rw [h15, h10, show us.length - (k - 1) = us.length - k + 1 by omega]
      exact (step_val hh he (by omega) h14 h14a (hlw ▸ h12 ▸ hc_1)).1
    · tnorm; rw [h15, h11, show us.length - (k - 1) = us.length - k + 1 by omega]
      exact (step_val hh he (by omega) h14 h14a (hlw ▸ h12 ▸ hc_1)).2
  · have hk1 : k = 1 := by
      have := congrArg BitVec.toNat hc; rw [dec_toNat (by omega)] at this; simp at this; omega
    have hs := step_val (j := us.length - k) hh he (by omega) h14 h14a (hlw ▸ h12 ▸ hc_1)
    rw [show us.length - k + 1 = us.length by omega, acc_len, ← h10, ← h11, ← h15] at hs
    exact ret_ok hp hk hst hnx (by tnorm; exact h1) (by abi_ok ha) (by tnorm; exact hs.1) (by tnorm; exact hs.2)

/-- **`E::sum` over the `u16` indices computes its sum**, with no stack. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need : Nat} (hpanic : Aborts env p L.panicBoundsCheck.idx need) : SumFnT env p i need := by
  intro us lw
  rv_autoT hp with [hL] using [hpanic]
  all_goals
    have hend : (m.getMem (regs .x10 + 8#64)).toNat = (m.getMem (regs .x10)).toNat + 2 * us.length := by
      rw [hpre_17, toNat_add_ofNat (by omega)]
  · have h0 : us = [] := List.eq_nil_of_length_eq_zero (by rw [← hc] at hend; omega)
    subst h0; rfl
  · have h0 : us = [] := List.eq_nil_of_length_eq_zero (by rw [← hc] at hend; omega)
    subst h0; rfl
  have hn : ((m.getMem (regs .x10 + 8#64) - m.getMem (regs .x10)) >>> 1).toNat = us.length := by
    rw [half_sub hpre_8]; omega
  have hne : (m.getMem (regs .x10)).toNat ≠ (m.getMem (regs .x10 + 8#64)).toNat := fun h => hc (BitVec.eq_of_toNat_eq h)
  refine loop_ok hp hL hpanic hk hstop hpre_4 hpre_5 hpre_3 hpre_20 hpre_21 hpre_14 ⟨hpre_15, hpre_16⟩ hpre_18 hpre_19
    _ _ _ ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_, ?_, ?_, rfl, rfl,
      ?_, ?_, ?_, ?_⟩
  all_goals dsimp only [Tactic.rf]
  all_goals try rw [hn]
  · omega
  · exact hpre_10
  · rw [show 2 * us.length = (m.getMem (regs .x10 + 8#64)).toNat - (m.getMem (regs .x10)).toNat by omega]
    exact hpre_11.resolve_left (Ne.symm hc)
  all_goals rw [Nat.sub_self]
  · simp
  all_goals rfl

end Rv64mc.Proof.Field.ESumU16W
