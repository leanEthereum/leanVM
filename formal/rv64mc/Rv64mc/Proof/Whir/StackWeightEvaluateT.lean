/-
  Rv64mc.Proof.Whir.StackWeightEvaluateT

  `StackWeight::evaluate(self, x)` is safe (`specT`): from the weight (`a0`, 64 bytes) in a window, aligned and owned,
  the point `x` (`a1`, `a2`) `OwnSlice`, and, by the weight's niche tag, an `Eq` weight's point `OwnSlice`, a `Ring`
  weight's two vectors (at `self + 8`, `self + 32`) or a `Placed` weight's (at `self`, `self + 24`) `VecT`, it
  returns writing nothing outside its stack, or ends the run with `a0 = 2`. Safety only: the partial contract's
  value (`StackWeightEvaluate`) rests on `ring_weight`'s partial contract (`Spec.Whir.RingWeight.spec`), owed.

  ## Main definitions

  * `PreT`, `specT`, `Pro`, `JRegs`, `JInv`

  ## Main results

  * `pro_keep`, `pro_vec`, `pro_own`, `tag_eq`, `own_mono`, `j14`, `total`
-/

import Rv64mc.Proof.Whir.RingWeightEvaluateT
import Rv64mc.Proof.Multilinear.EqAboveSafeT
import Rv64mc.Proof.Field.EMulT
import Rv64mc.Proof.Runtime.HaltT
import Rv64mc.Proof.Runtime.SavedT
import Rv64mc.Proof.Layout.FormReprT
import Rv64mc.Proof.Transcript.Common
import Rv64mc.Gen.Tmpl.Verifier.StackWeight.Evaluate

namespace Rv64mc.Proof.Whir.StackWeightEvaluateT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Whir
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Gen.Verifier.StackWeight.Evaluate (Link tmpl)

/-- The total precondition: the weight (`a0`, 64 bytes) in a window, 8-byte aligned, owned; the point (`a1`, `a2`)
    `OwnSlice`; by the weight's first word: `2^63` (`Eq`) its point (`self + 16`, `self + 24`) `OwnSlice`;
    `2^63 + 1` (`Ring`) its vectors at `self + 8` and `self + 32` `VecT`; otherwise (`Placed`) its vectors at `self`
    and `self + 24` `VecT`. -/
def PreT (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  InWin env (regs .x10) 64 ∧ (regs .x10).toNat % 8 = 0 ∧ env.Owned m (regs .x2) (regs .x10) 64 ∧
    OwnSlice env m (regs .x2) (regs .x11) (regs .x12).toNat ∧
    (m.getMem (regs .x10) = 0x8000000000000000#64 →
      OwnSlice env m (regs .x2) (m.getMem (regs .x10 + 16#64)) (m.getMem (regs .x10 + 24#64)).toNat) ∧
    (m.getMem (regs .x10) = 0x8000000000000001#64 →
      VecT env m (regs .x10 + 8#64) 16 ∧ VecT env m (regs .x10 + 32#64) 16) ∧
    (m.getMem (regs .x10) ≠ 0x8000000000000000#64 → m.getMem (regs .x10) ≠ 0x8000000000000001#64 →
      VecT env m (regs .x10) 16 ∧ VecT env m (regs .x10 + 24#64) 16)

/-- **The total contract of `StackWeight::evaluate`**: from `PreT` it returns, writing nothing outside its stack, or
    ends the run with `a0 = 2`. -/
def specT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) (fun _ _ _ _ => True) (Stop := AbortStop)

/-- The prologue's seven stores, into the slots `top - 8` to `top - 56`. -/
abbrev Pro (m : MachineState) (top v1 v2 v3 v4 v5 v6 v7 : Word) : MachineState :=
  ((((((m.setMem (top + 18446744073709551608#64) v1).setMem (top + 18446744073709551600#64) v2).setMem
    (top + 18446744073709551592#64) v3).setMem (top + 18446744073709551584#64) v4).setMem
    (top + 18446744073709551576#64) v5).setMem (top + 18446744073709551568#64) v6).setMem
    (top + 18446744073709551560#64) v7

/-- **The prologue's stores keep `NEXT` and every word owned by the caller.** -/
theorem pro_keep {env : Env} {m : MachineState} {top v1 v2 v3 v4 v5 v6 v7 : Word}
    (hlim : env.stackLimit.toNat + 64 ≤ top.toNat) :
    env.next (Pro m top v1 v2 v3 v4 v5 v6 v7) = env.next m ∧
      ∀ b : Word, (b.toNat < env.heapEnd.toNat ∨ top.toNat ≤ b.toNat) →
        (Pro m top v1 v2 v3 v4 v5 v6 v7).getMem b = m.getMem b := by
  have hlay := env.layout
  have e : ∀ c : Word, 2 ^ 64 - 64 ≤ c.toNat → (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := fun c hc => by
    have := c.isLt; rw [BitVec.toNat_add]; omega
  have nn : ∀ c : Word, 2 ^ 64 - 64 ≤ c.toNat → top + c ≠ env.nextAddr := fun c hc =>
    Tactic.ne_of_toNat (by rw [e c hc]; omega)
  have nb : ∀ c : Word, 2 ^ 64 - 64 ≤ c.toNat → ∀ b : Word,
      (b.toNat < env.heapEnd.toNat ∨ top.toNat ≤ b.toNat) → b ≠ top + c := fun c hc b hb =>
    Tactic.ne_of_toNat (by rw [e c hc]; have := c.isLt; omega)
  refine ⟨?_, fun b hb => ?_⟩
  · rw [Pro, Tactic.next_setMem (nn _ (by decide)), Tactic.next_setMem (nn _ (by decide)),
      Tactic.next_setMem (nn _ (by decide)), Tactic.next_setMem (nn _ (by decide)),
      Tactic.next_setMem (nn _ (by decide)), Tactic.next_setMem (nn _ (by decide)),
      Tactic.next_setMem (nn _ (by decide))]
  · rw [Pro, MachineState.getMem_setMem_ne (nb _ (by decide) b hb),
      MachineState.getMem_setMem_ne (nb _ (by decide) b hb),
      MachineState.getMem_setMem_ne (nb _ (by decide) b hb), MachineState.getMem_setMem_ne (nb _ (by decide) b hb),
      MachineState.getMem_setMem_ne (nb _ (by decide) b hb), MachineState.getMem_setMem_ne (nb _ (by decide) b hb),
      MachineState.getMem_setMem_ne (nb _ (by decide) b hb)]

/-- **What the prologue's stores keep**: a vector of the weight `VecT`, the point `OwnSlice`. -/
theorem pro_vec {env : Env} {m : MachineState} {top v1 v2 v3 v4 v5 v6 v7 a : Word} {c : Nat}
    (hlim : env.stackLimit.toNat + 64 ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (ho : a.toNat + 64 ≤ (env.next m).toNat ∨ top.toNat ≤ a.toNat) (hl : a.toNat + 64 < 2 ^ 64) (hc : c ≤ 40)
    (hv : VecT env m (a + BitVec.ofNat 64 c) 16) :
    VecT env (Pro m top v1 v2 v3 v4 v5 v6 v7) (a + BitVec.ofNat 64 c) 16 :=
  have hk := pro_keep (m := m) (v1 := v1) (v2 := v2) (v3 := v3) (v4 := v4) (v5 := v5) (v6 := v6) (v7 := v7) hlim
  Rv64mc.Proof.Layout.FormReprT.vecT_keep hv (by rw [hk.1]) fun b h1 h2 => hk.2 b (by
    rw [toNat_add_ofNat (by omega)] at h1 h2; omega)

/-- The point `OwnSlice` across the prologue's stores. -/
theorem pro_own {env : Env} {m : MachineState} {top v1 v2 v3 v4 v5 v6 v7 a : Word} {n : Nat}
    (hlim : env.stackLimit.toNat + 64 ≤ top.toNat) (h : OwnSlice env m top a n) :
    OwnSlice env (Pro m top v1 v2 v3 v4 v5 v6 v7) top a n := by
  have hk := pro_keep (m := m) (v1 := v1) (v2 := v2) (v3 := v3) (v4 := v4) (v5 := v5) (v6 := v6) (v7 := v7) hlim
  rcases h with h | ⟨⟨h1, h2⟩, hw, ha⟩
  · exact .inl h
  · exact .inr ⟨⟨by rw [hk.1]; exact h1, h2⟩, hw, ha⟩

/-- The tag `t ^^^ 2^63 = 0` is `2^63`. -/
theorem tag_eq {t c : Word} (h : t ^^^ 0x8000000000000000#64 = c) : t = c ^^^ 0x8000000000000000#64 := by
  rw [← h, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- A slice `OwnSlice` at a lower stack pointer. -/
theorem own_mono {env : Env} {m : MachineState} {top top' a : Word} {n : Nat} (h : OwnSlice env m top a n)
    (ht : top'.toNat ≤ top.toNat) : OwnSlice env m top' a n :=
  h.imp_right fun ⟨⟨h1, h2⟩, hw⟩ => ⟨⟨h1.imp id fun h => le_trans ht h, h2⟩, hw⟩

/-- The registers at the variant test's join (instruction 14): the stack pointer, `len`, `x` and `self` in `s0`,
    `s1`, `a0`, and `s6` to `s11` as at the entry. -/
def JRegs (top : Word) (regs : Reg → Word) (R : Reg → Word) : Prop :=
  R .x2 = top + 18446744073709551552#64 ∧ R .x8 = regs .x12 ∧ R .x9 = regs .x11 ∧ R .x10 = regs .x10 ∧
    R .x22 = regs .x22 ∧ R .x23 = regs .x23 ∧ R .x24 = regs .x24 ∧ R .x25 = regs .x25 ∧ R .x26 = regs .x26 ∧
    R .x27 = regs .x27

/-- The state at the variant test's join (instruction 14): the stack pointer, `len`, `x` and `self` in `s0`, `s1`,
    `a0`; the saved slots; `x` `OwnSlice`; by `a1`, a `Ring` weight's or a `Placed` weight's vectors `VecT`. -/
def JInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  JRegs top regs R ∧
    Rv64mc.Proof.Runtime.SavedT.MemOk env top (fun _ => False)
      [18446744073709551608#64, 18446744073709551600#64, 18446744073709551592#64, 18446744073709551584#64,
        18446744073709551576#64, 18446744073709551568#64, 18446744073709551560#64]
      [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20, regs .x21] m M ∧
    OwnSlice env M top (regs .x11) (regs .x12).toNat ∧ (regs .x10).toNat % 8 = 0 ∧
    ((regs .x10).toNat + 64 ≤ (env.next M).toNat ∨ top.toNat ≤ (regs .x10).toNat) ∧ InWin env (regs .x10) 64 ∧
    (R .x11 = 1#64 → VecT env M (regs .x10 + 8#64) 16 ∧ VecT env M (regs .x10 + 32#64) 16) ∧
    (R .x11 ≠ 1#64 → VecT env M (regs .x10) 16 ∧ VecT env M (regs .x10 + 24#64) 16)

set_option rv_sym.heap true in
/-- From the variant test's join (instruction 14): a `Ring` weight's `RingWeight::evaluate` tail call, or a `Placed`
    weight's `eq_above`, the prefix check (`slice_index_fail`), `RingWeight::evaluate` of the prefix, and the
    product's tail call. -/
theorem j14 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needR needA needM needF : Nat} (hnA : 64 + needA ≤ need) (hnR' : 64 + needR ≤ need)
    (hnM : needM ≤ need) (hnF : 64 + needF ≤ need)
    (hrw : RingWeightEvaluateT.specT env p L.evaluate.idx needR)
    (hea : HoldsT env p L.eqAbove.idx needA (fun regs m => OwnSlice env m (regs .x2) (regs .x12) (regs .x13).toNat)
      (fun _ _ _ _ => True) (Stop := AbortStop))
    (hmul : Field.EMulT.specT env p L.mul.idx needM) (hsf : Aborts env p L.sliceIndexFail.idx needF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' m', HoldsT.post env (fun _ _ _ _ => True) (fun _ _ _ => False) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m) :
    ∀ R M, JInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 28, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hM, hx, hal, ho, hw, hring, hplaced⟩
  have hc0 := hM.2.1
  have hn0 := hM.1.1
  have hs0 := hM.2.2.1
  have hnM := hM.1.2.1
  have hX := PLift.up (And.intro hring hplaced)
  clear hring hplaced
  rv_introT hR
  rv_introT hM
  have hlim : env.stackLimit.toNat + 64 ≤ top.toNat := by omega
  rv_symT hp with [hL, hlim] using [hrw, hea, hmul, hsf]
  all_goals
    have hsp : (top + 18446744073709551552#64).toNat = top.toNat - 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hwl := hw.lt
  -- `Placed`: `RingWeight::evaluate`'s vectors read through `eq_above`'s frame
  iterate 6
    first
    | have vk : ∀ c : Nat, c ≤ 40 → VecT env M (regs .x10 + BitVec.ofNat 64 c) 16 →
          VecT env m1 (regs .x10 + BitVec.ofNat 64 c) 16 := fun c hc hv =>
        Rv64mc.Proof.Layout.FormReprT.vecT_keep hv hret1_14.1 fun b h1 h2 => keep1_2 b (by
          rw [toNat_add_ofNat (by omega)] at h1 h2; rw [hsp]; omega)
      have hz : regs .x10 + BitVec.ofNat 64 0 = regs .x10 := by
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      have hv0 := vk 0 (by omega) (by rw [hz]; exact (hX.down.2 hc_1).1)
      have hv24 := vk 24 (by omega) (hX.down.2 hc_1).2
      rw [hz] at hv0
      first
      | exact hv0.2.1.2.2.1 | exact hv0.2.1.2.2.2 | exact hv24.2.1.2.2.1 | exact hv24.2.1.2.2.2
      | simpa [vecLen, vecCap, Layouts.Vec.len, Layouts.Vec.cap] using (hX.down.2 hc_1).1.2.2
      | simpa [vecLen, vecCap, Layouts.Vec.len, Layouts.Vec.cap, BitVec.add_assoc] using (hX.down.2 hc_1).2.2.2
  · refine ⟨⟨rfl, hM_5, hM_6, hM_7, hM_8, hM_9, hM_10, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, hret4_15, trivial⟩
    exact ((hM_1.trans hret1_14 (by rw [hsp]; omega) fun _ h => h.elim).trans hret3_14 (by rw [hsp]; omega)
      fun _ h => h.elim).trans hret4_14 (Nat.le_refl _) fun _ h => h.elim
  -- `Ring`: its vectors at `self + 8` and `self + 32`
  all_goals try (have e : regs .x10 + 8#64 + 24#64 = regs .x10 + 32#64 := by rw [BitVec.add_assoc]; rfl
                 rw [e])
  · exact (hX.down.1 hc).1.2.1.2.2.1
  · exact (hX.down.1 hc).1.2.1.2.2.2
  · simpa [vecLen, vecCap, Layouts.Vec.len, Layouts.Vec.cap, BitVec.add_assoc] using (hX.down.1 hc).1.2.2
  · exact (hX.down.1 hc).2.2.1.2.1
  · exact (hX.down.1 hc).2.2.1.2.2.1
  · exact (hX.down.1 hc).2.2.1.2.2.2
  · simpa [vecLen, vecCap, Layouts.Vec.len, Layouts.Vec.cap, BitVec.add_assoc] using (hX.down.1 hc).2.2.2
  · exact hM_1.trans hret5_14 (Nat.le_refl _) fun _ h => h.elim

set_option rv_sym.heap true in
/-- **`StackWeight::evaluate` is safe.** -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needR needE needA needM needF : Nat} (hnE : needE ≤ need) (hnA : 64 + needA ≤ need)
    (hnR' : 64 + needR ≤ need) (hnM : needM ≤ need) (hnF : 64 + needF ≤ need)
    (hrw : RingWeightEvaluateT.specT env p L.evaluate.idx needR)
    (heq : Multilinear.EqEvalOwnT.specT env p L.eqEval.idx needE)
    (hea : Multilinear.EqAboveT.specT env p L.eqAbove.idx needA)
    (hmul : Field.EMulT.specT env p L.mul.idx needM) (hsf : Aborts env p L.sliceIndexFail.idx needF) :
    specT env p i need := by
  have heq' := Multilinear.EqEvalSafeT.eqSafe heq
  have hea' := Multilinear.EqAboveSafeT.eqAboveSafe hea
  rv_autoT hp with [hL] using [hrw, heq', hea', hmul, hsf]
  all_goals have hlim : env.stackLimit.toNat + 64 ≤ top.toNat := by omega
  all_goals rw [hpre_2] at hpre_8 hpre_10 hpre_11
  · refine j14 env p i L hp hL hnA hnR' hnM hnF hrw hea' hmul hsf hstop hk hpre_3 hpre_14 hpre_15 _ _
      ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨?_, ?_, ?_, ?_⟩, pro_own hlim hpre_10, hpre_7,
        by rw [(pro_keep hlim).1]; exact hpre_8, hpre_6, fun h => ?_, fun h => ?_⟩
    iterate 3 · rv_closeT
    · simp only [Rv64mc.Proof.Runtime.SavedT.Saved]
      simp (disch := decide) only [Rv64mc.Proof.Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq, and_true]
    · have ht := tag_eq h
      rw [show (1#64 ^^^ 0x8000000000000000#64 : Word) = 0x8000000000000001#64 from by decide] at ht
      exact ⟨pro_vec (c := 8) hlim hpre_5 hpre_8 hpre_9 (by omega) (hpre_12 ht).1,
        pro_vec (c := 32) hlim hpre_5 hpre_8 hpre_9 (by omega) (hpre_12 ht).2⟩
    · obtain ⟨hv0, hv24⟩ := hpre_13 (fun ht => hc (by rw [ht]; decide)) (fun ht => h (by
        rw [ht]; exact (by decide : (0x8000000000000001#64 ^^^ 0x8000000000000000#64 : Word) = 1#64)))
      have hz : regs .x10 + BitVec.ofNat 64 0 = regs .x10 := by
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      refine ⟨?_, pro_vec (c := 24) hlim hpre_5 hpre_8 hpre_9 (by omega) hv24⟩
      rw [← hz]
      exact pro_vec (c := 0) hlim hpre_5 hpre_8 hpre_9 (by omega) (by rw [hz]; exact hv0)
  · have ht := tag_eq hc
    rw [show (0#64 ^^^ 0x8000000000000000#64 : Word) = 0x8000000000000000#64 from by decide] at ht
    exact pro_own hlim (hpre_11 ht)
  · refine j14 env p i L hp hL hnA hnR' hnM hnF hrw hea' hmul hsf hstop hk hpre_3 hpre_14 hpre_15 _ _
      ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨?_, ?_, ?_, ?_⟩, pro_own hlim hpre_10, hpre_7,
        by rw [(pro_keep hlim).1]; exact hpre_8, hpre_6,
        fun h => absurd (h : (2#64 : Word) = 1#64) (by decide : ¬ (2#64 : Word) = 1#64), fun _ => ?_⟩
    iterate 3 · rv_closeT
    · simp only [Rv64mc.Proof.Runtime.SavedT.Saved]
      simp (disch := decide) only [Rv64mc.Proof.Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq, and_true]
    · obtain ⟨hv0, hv24⟩ := hpre_13 (fun ht => by rw [ht] at hc_1; exact absurd hc_1 (by decide))
        (fun ht => by rw [ht] at hc_1; exact absurd hc_1 (by decide))
      have hz : regs .x10 + BitVec.ofNat 64 0 = regs .x10 := by
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      refine ⟨?_, pro_vec (c := 24) hlim hpre_5 hpre_8 hpre_9 (by omega) hv24⟩
      rw [← hz]
      exact pro_vec (c := 0) hlim hpre_5 hpre_8 hpre_9 (by omega) (by rw [hz]; exact hv0)

end Rv64mc.Proof.Whir.StackWeightEvaluateT

/-- info: 'Rv64mc.Proof.Whir.StackWeightEvaluateT.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.StackWeightEvaluateT.total
