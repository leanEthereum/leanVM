/-
  Rv64mc.Proof.Whir.FoldRowB

  `verifier::whir::fold_row` never aborts on a row of `2^rounds` values (`specB`): `FoldRowT`'s total contract with
  no stopping set, under `PreB`, `PreT` and the row's length `2^rounds`. Each round halves the values left, so the
  final `assert_eq!(values.len(), 1)` fails on no path; the inner loop's bounds check (`values[2 * i + 1]`,
  `2 * i + 1 < 2 * half ≤ len`) already fails on none in `FoldRowT`'s invariant, which `rv_symT`'s closer finds. The
  proof is `FoldRowT`'s, its loop invariants with the values left (`OInvB`, `BInvB`: `2^k` and `2^(k + 1)` at `k`
  rounds left after this one) and the inner loop's count halved (`inner`'s `hh`), the assert's path closed against
  them. It does not allocate, so `NEXT` is kept (`HoldsT.within` with budget
  `0` at its `Table` instance).

  ## Main definitions

  * `PreB`, `specB`, `ExitInvB`, `OInvB`, `BInvB`

  ## Main results

  * `preB_lower`, `exit_ok`, `inner`, `body`, `outer`, `total`
-/

import Rv64mc.Proof.Whir.FoldRowT
import Rv64mc.Proof.Runtime.WinB

namespace Rv64mc.Proof.Whir.FoldRowB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Whir.FoldRowT (PreT PreR BufR preR_of_preT ExitInv Ctx LInv OInv BInv cnt_dec ushr1 cur_step shl5)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Gen.Verifier.Whir.FoldRow (Link tmpl)

/-- The precondition with no abort: `PreT`, the row's length `2^rounds`, and the rounds, unless there are none,
    allocated before the entry or on the stack (`Placed`, for `HoldsT.within`). -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ (vecLen m (regs .x10)).toNat = 2 ^ (regs .x13).toNat ∧
    ((regs .x13).toNat = 0 ∨ Placed env m (regs .x12) (32 * (regs .x13).toNat))

/-- `PreB` at a heap end no lower than `NEXT`: the header is in the caller's frame, the rounds `Placed`. -/
theorem preB_lower {env : Env} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m) (hle : (env.next m).toNat ≤ hE.toNat) :
    PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨hV, hx, hr⟩, hl, hpl⟩, -⟩, -⟩ := h
  rw [ht] at hx
  refine ⟨⟨Runtime.WinB.VecT.lower hV (.of_stack (by omega)) hn hle, ht ▸ hx, ?_⟩, hl, hpl⟩
  rcases hr with h0 | ⟨hw, ha⟩
  · exact .inl h0
  rcases hpl with h0 | hp
  · exact .inl h0
  · exact .inr ⟨Runtime.WinB.InWin.lower hw hp hn hle, ha⟩

/-- **`fold_row` with no abort**: on a row of `2^rounds` values it returns, writing at most the row's elements. -/
def specB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (fun _ _ _ _ => True) Spec.Whir.FoldRow.Out

/-- The final check with one value left. -/
def ExitInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  ExitInv env ret top regs m R M ∧ (R .x8).toNat = 1

/-- The outer loop's head, `k` rounds left after this one: `2^k` values left. -/
def OInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  OInv env ret top regs m k R M ∧ (R .x8).toNat = 2 ^ k

/-- A round's head, `k` rounds left after it: `2^(k + 1)` values. -/
def BInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  BInv env ret top regs m k R M ∧ (R .x19).toNat = 2 ^ (k + 1)

set_option rv_sym.heap true in
/-- From the final check, one value left: the first element read, the return. -/
theorem exit_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA : Nat} (hnA : 144 + needA ≤ need)
    (haf : Aborts env p L.assertFailedUsizeUsize.idx needA) {Q : State rvIsa → Prop} {ret top : Word}
    {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', False → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' m', HoldsT.post env (fun _ _ _ _ => True) Spec.Whir.FoldRow.Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (htop : top.toNat ≤ (regs .x10).toNat) (hw : InWin env (regs .x10) 24) (ha : (regs .x10).toNat % 8 = 0)
    (hb : BufR env m (m.getMem (regs .x10 + 8#64)) (m.getMem (regs .x10 + 16#64))) :
    ∀ R M, ExitInvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 144, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hinv
  have := hW.top_le
  have hlay := env.layout
  have hl := hw.lt
  unfold InWin at hw
  rv_introT hinv
  have hge := hW.next_ge
  have hhe := hW.heapEnd_le
  have hnx := hinv_3.2.1
  have hnm := hinv_3.1
  have hP : M.getMem (regs .x10 + 8#64) = m.getMem (regs .x10 + 8#64) := by
    refine hinv_3.getMem_above (by omega) (by rw [toNat_add_ofNat (by omega)]; omega) ?_
    simp only [Spec.Whir.FoldRow.Out, InRange, vecPtr, vecLen, Layouts.Vec.ptr, Layouts.Vec.len, Layouts.E.byteSize,
      toNat_add_ofNat (show (regs .x10).toNat + 8 < 2 ^ 64 by omega)]
    rcases hb with h0 | ⟨-, h1, -⟩
    · omega
    · omega
  rv_symT hp with [hL, (by omega : env.stackLimit.toNat + 144 ≤ top.toNat)] using [haf]
  -- the `assert_eq!`'s failure: one value left
  all_goals try (exfalso; exact hc (BitVec.eq_of_toNat_eq (by rw [hinv_20]; rfl)))
  all_goals
    obtain ⟨hp0, hpl, hpa⟩ := hb.resolve_left (by omega)
    have hp8 : (m.getMem (regs .x10 + 8#64) + 8#64).toNat = (m.getMem (regs .x10 + 8#64)).toNat + 8 :=
      toNat_add_ofNat (by have := env.heapEnd.isLt; omega)
    rw [hinv_6, hP]
    first | (rw [Rv64mc.inWindow_iff]; (try rw [hp8]); omega) | (simp only [hp8]; omega) | omega

set_option rv_sym.heap true in
/-- **The inner loop**, `h = 2^k` pairs of the round's `2 h` values: a pair folded, then back to the head or to the
    outer loop's with `2^k` values left; its bounds check fails on no path. -/
theorem inner (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM needB : Nat} (hnM : 144 + needM ≤ need) (hnB : 144 + needB ≤ need)
    (hmu : Field.EMulT.specT env p L.mul.idx needM) (hpb : Aborts env p L.panicBoundsCheck.idx needB)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', False → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hC : Ctx env top regs m) {k c h : Nat} (hh : h = 2 ^ k)
    (hp0 : 0x10000000 ≤ (m.getMem (regs .x10 + 8#64)).toNat)
    (hpl : (m.getMem (regs .x10 + 8#64)).toNat + 16 * (m.getMem (regs .x10 + 16#64)).toNat ≤ (env.next m).toNat)
    (hpa : (m.getMem (regs .x10 + 8#64)).toNat % 8 = 0)
    (hout : ∀ R M, OInvB env ret top regs m k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 56, ret, top⟩ :: rest, R, M⟩) :
    ∀ ki R M, LInv env ret top regs m k c h ki R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 104, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (LInv env ret top regs m k c h) fun ki R M hI ih => ?_
  obtain ⟨hstk', hal, hW, htop, hw, ha, -, hrn, hrw, hra⟩ := hC
  have hlay := env.layout
  have := hW.top_le
  have hge := hW.next_ge
  have hhe := hW.heapEnd_le
  obtain ⟨-, -, -, -, -, -, -, -, -, hkh, h2c, hcl, -, hF, -⟩ := id hI
  have hnm := hF.1
  have hnx := hF.2.1
  rv_introT hI
  have hsp : (top + 18446744073709551472#64).toNat = top.toNat - 144 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hx24 : (R .x24 + 18446744073709551608#64).toNat = (R .x24).toNat - 8 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hlt : (m.getMem (regs .x10 + 8#64)).toNat + 16 * (m.getMem (regs .x10 + 16#64)).toNat < 2 ^ 64 := by
    have := env.heapEnd.isLt; omega
  have hF2 : ∀ (X : MachineState) (v0 v8 : Word), env.Frame (top + 18446744073709551472#64) Tactic.F M X →
      env.Frame top (Spec.Whir.FoldRow.Out regs m) m
        ((X.setMem (R .x24 + 18446744073709551608#64) v0).setMem (R .x24) v8) := by
    intro X v0 v8 hX
    have hFX := Tactic.frame_callF hI_14 hX (by omega)
    have hnX := hFX.2.1
    refine Tactic.frame_out (Tactic.frame_out hFX ?_ ?_) ?_ ?_
    · simp only [Spec.Whir.FoldRow.Out, vecPtr, vecLen, Layouts.Vec.ptr, Layouts.Vec.len, Layouts.E.byteSize,
        InRange, hx24]
      omega
    · intro he; have := congrArg BitVec.toNat he; rw [hx24] at this; omega
    · simp only [Spec.Whir.FoldRow.Out, vecPtr, vecLen, Layouts.Vec.ptr, Layouts.Vec.len, Layouts.E.byteSize,
        InRange]
      omega
    · intro he; have := congrArg BitVec.toNat he; omega
  rv_symT hp stop [56, 104] with [hL, (by omega : env.stackLimit.toNat + 144 ≤ top.toNat)] using [hmu, hpb]
  · -- back to the head
    have hk0 : ki ≠ 0 := fun h0 => hc (by rw [h0]; decide)
    clear hc
    refine ih (ki - 1) _ _ (by omega) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try simp only [Tactic.rf]
    case refine_6 => rw [cnt_dec, Nat.sub_add_cancel (by omega)]
    case refine_7 => rw [toNat_add_ofNat (by omega)]; omega
    case refine_8 => rw [toNat_add_ofNat (by omega)]; omega
    case refine_9 => rw [toNat_add_ofNat (by omega)]; omega
    case refine_14 => exact hF2 _ _ _ hret2_14
    all_goals try omega
    all_goals rv_closeT
  · -- the last pair: to the outer loop's head
    clear hc
    refine hout _ _ ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_⟩, ?_⟩
    all_goals try simp only [Tactic.rf]
    case refine_4 => omega
    case refine_6 => exact hF2 _ _ _ hret2_14
    all_goals try omega
    all_goals rv_closeT

set_option rv_sym.heap true in
/-- **A round**, `2^(k + 1)` values: `beta * x`, the count halved to `2^k`, into the inner loop. -/
theorem body (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM needB needK : Nat} (hnM : 144 + needM ≤ need) (hnB : 144 + needB ≤ need)
    (hnK : 144 + needK ≤ need) (hmu : Field.EMulT.specT env p L.mul.idx needM)
    (hpb : Aborts env p L.panicBoundsCheck.idx needB) (hbm : Field.BaseMulT.specT env p L.baseMul.idx needK)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', False → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hC : Ctx env top regs m) {k : Nat}
    (hout : ∀ R M, OInvB env ret top regs m k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 56, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, BInvB env ret top regs m k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 64, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hC' := hC
  obtain ⟨hstk', hal, hW, htop, hw, ha, hb, hrn, hrw, hra⟩ := hC'
  have hlay := env.layout
  have := hW.top_le
  have hge := hW.next_ge
  have hhe := hW.heapEnd_le
  have hrl := hrw.lt
  unfold InWin at hrw
  obtain ⟨⟨-, -, -, hcl, hkr, hF, -⟩, hpow⟩ := id hI
  have hnm := hF.1
  have hnx := hF.2.1
  have hj : (regs .x12 + BitVec.ofNat 64 (32 * ((regs .x13).toNat - (k + 1)))).toNat =
      (regs .x12).toNat + 32 * ((regs .x13).toNat - (k + 1)) := toNat_add_ofNat (by omega)
  have hsp : (top + 18446744073709551472#64).toNat = top.toNat - 144 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hhalf : 2 ^ (k + 1) / 2 = 2 ^ k := by rw [Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
  have hpos := Nat.one_le_two_pow (n := k)
  rv_introT hI
  rv_symT hp stop [56, 104] with [hL, (by omega : env.stackLimit.toNat + 144 ≤ top.toNat)] using [hbm, hmu, hpb]
  all_goals have hF2 := Tactic.frame_callF (Tactic.frame_callF hF hret1_14 (by omega)) hret2_14 (by omega)
  all_goals have hh := ushr1 (R .x19)
  · -- no pair: `2^k = 0` is false
    exfalso
    exact absurd (congrArg BitVec.toNat hc) (by rw [hh, hI_26, hhalf]; simp only [BitVec.toNat_ofNat]; omega)
  · -- into the inner loop
    have hh0 : 1 ≤ (R .x19).toNat / 2 := by rw [hI_26, hhalf]; exact hpos
    obtain ⟨hp0, hpl, hpa⟩ := hb.resolve_left (by omega)
    clear hc
    refine inner env p i L hp hL hnM hnB hmu hpb hstop hstk hC (c := (R .x19).toNat) (h := (R .x19).toNat / 2)
      (by rw [hI_26, hhalf]) hp0 hpl hpa hout ((R .x19).toNat / 2 - 1) _ _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try simp only [Tactic.rf]
    case refine_6 =>
      apply BitVec.eq_of_toNat_eq
      rw [hh, Nat.sub_add_cancel hh0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    case refine_7 => rw [show (1#64 : Word).toNat = 1 from rfl]; omega
    case refine_8 => rw [hI_10, toNat_add_ofNat (by have := env.heapEnd.isLt; omega)]; omega
    case refine_9 => rw [hI_11, toNat_add_ofNat (by have := env.heapEnd.isLt; omega)]; omega
    case refine_14 => exact hF2
    all_goals try omega
    all_goals rv_closeT

set_option rv_sym.heap true in
/-- **The outer loop**, from its head with `2^k` values left: to the final check with one after the last round, else
    a round of `2^k` (`body`), which comes back here. -/
theorem outer (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM needB needK needA : Nat} (hnM : 144 + needM ≤ need) (hnB : 144 + needB ≤ need)
    (hnK : 144 + needK ≤ need) (hnA : 144 + needA ≤ need) (hmu : Field.EMulT.specT env p L.mul.idx needM)
    (hpb : Aborts env p L.panicBoundsCheck.idx needB) (hbm : Field.BaseMulT.specT env p L.baseMul.idx needK)
    (haf : Aborts env p L.assertFailedUsizeUsize.idx needA)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', False → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' m', HoldsT.post env (fun _ _ _ _ => True) Spec.Whir.FoldRow.Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hC : Ctx env top regs m) :
    ∀ k R M, OInvB env ret top regs m k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 56, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (OInvB env ret top regs m) fun k R M hI ih => ?_
  have hC' := hC
  obtain ⟨hstk', hal, hW, htop, hw, ha, hb, hrn, hrw, hra⟩ := hC'
  have hlay := env.layout
  have := hW.top_le
  have hrl := hrw.lt
  obtain ⟨⟨-, -, -, hcl, hkr, hF, -⟩, hpow⟩ := id hI
  have hsh := shl5 (regs .x13)
  rv_introT hI
  rv_symT hp stop [64, 144] with [hL, (by omega : env.stackLimit.toNat + 144 ≤ top.toNat)]
  · -- the last round done: to the final check, `k = 0`
    have hk0 : k = 0 := by
      have := congrArg BitVec.toNat hc
      rw [cur_step, hI_12, hsh, toNat_add_ofNat (by have := hrw.lt; omega),
        toNat_add_ofNat (by have := hrw.lt; omega)] at this
      omega
    clear hc
    refine exit_ok env p i L hp hL hnA haf hstop hk hstk hal hW htop hw ha hb _ _ ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    all_goals try simp only [Tactic.rf]
    case refine_20 => rw [hI_26, hk0]; rfl
    all_goals omega
  · -- a round
    have hk0 : k ≠ 0 := by
      intro h0
      apply hc
      rw [cur_step, hI_12, hsh, h0, show (regs .x13).toNat - (0 + 1) + 1 = (regs .x13).toNat by omega]
    clear hc
    refine body env p i L hp hL hnM hnB hnK hmu hpb hbm hstop hstk hC (k := k - 1) (ih (k - 1) · · (by omega)) _ _
      ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    all_goals try simp only [Tactic.rf]
    case refine_2 =>
      rw [cur_step, show (regs .x13).toNat - (k - 1 + 1) = (regs .x13).toNat - (k + 1) + 1 by omega]
    case refine_26 => rw [hI_26, Nat.sub_add_cancel (by omega)]
    all_goals omega

set_option rv_sym.heap true in
/-- The steps from the entry. -/
theorem total_raw (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM needB needK needA : Nat} (hnM : 144 + needM ≤ need) (hnB : 144 + needB ≤ need)
    (hnK : 144 + needK ≤ need) (hnA : 144 + needA ≤ need) (hmu : Field.EMulT.specT env p L.mul.idx needM)
    (hpb : Aborts env p L.panicBoundsCheck.idx needB) (hbm : Field.BaseMulT.specT env p L.baseMul.idx needK)
    (haf : Aborts env p L.assertFailedUsizeUsize.idx needA) :
    HoldsT env p i need (fun regs m => PreR env regs m ∧ (m.getMem (regs .x10 + 16#64)).toNat = 2 ^ (regs .x13).toNat)
      (fun _ _ _ _ => True) Spec.Whir.FoldRow.Out := by
  rv_autoT hp stop [64, 144] with [hL] using [hbm, hmu, hpb, haf]
  all_goals have htop : top.toNat ≤ (regs .x10).toNat := hpre_2 ▸ hpre_6
  · -- no rounds: to the final check, one value
    refine exit_ok env p i L hp hL hnA haf hstop hk hpre_3 hpre_12 hpre_13 htop hpre_7 hpre_8 hpre_9 _ _
      ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    all_goals try simp only [Tactic.rf]
    case refine_2 => exact Nat.le_refl _
    case refine_20 => rw [hpre_11, show (regs .x13).toNat = 0 by rw [hc]; rfl]; rfl
    all_goals rv_closeT
  · -- the first round
    have hrn : 1 ≤ (regs .x13).toNat := by
      rcases Nat.eq_zero_or_pos (regs .x13).toNat with h0 | h0
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [h0]; rfl)) hc
      · exact h0
    obtain ⟨hrw, hra⟩ := hpre_10.resolve_left (by omega)
    have hC : Ctx env top regs m := ⟨by omega, hpre_12, hpre_13, htop, hpre_7, hpre_8, hpre_9, hrn, hrw, hra⟩
    clear hc
    refine body env p i L hp hL hnM hnB hnK hmu hpb hbm hstop hpre_3 hC (k := (regs .x13).toNat - 1)
      (outer env p i L hp hL hnM hnB hnK hnA hmu hpb hbm haf hstop hk hpre_3 hC _) _ _
      ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    all_goals try simp only [Tactic.rf]
    case refine_2 => rw [show (regs .x13).toNat - ((regs .x13).toNat - 1 + 1) = 0 by omega]; simp
    case refine_4 => exact Nat.le_refl _
    case refine_26 => rw [hpre_11, Nat.sub_add_cancel hrn]
    all_goals try omega
    all_goals rv_closeT

/-- **`fold_row` never aborts on a row of `2^rounds` values.** -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM needB needK needA : Nat} (hnM : 144 + needM ≤ need) (hnB : 144 + needB ≤ need)
    (hnK : 144 + needK ≤ need) (hnA : 144 + needA ≤ need) (hmu : Field.EMulT.specT env p L.mul.idx needM)
    (hpb : Aborts env p L.panicBoundsCheck.idx needB) (hbm : Field.BaseMulT.specT env p L.baseMul.idx needK)
    (haf : Aborts env p L.assertFailedUsizeUsize.idx needA) : specB env p i need :=
  Isa.TContract.mono (total_raw env p i L hp hL hnM hnB hnK hnA hmu hpb hbm haf)
    (fun _ _ _ _ ⟨⟨h1, h2, h3, h4, ⟨hP, hl, _⟩, h5⟩, hw⟩ => ⟨⟨h1, h2, h3, h4, ⟨preR_of_preT hP, hl⟩, h5⟩, hw⟩)
    (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.Whir.FoldRowB

/-- info: 'Rv64mc.Proof.Whir.FoldRowB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.FoldRowB.total
