/-
  Rv64mc.Proof.Multilinear.MultilinearEvalEW.Outer

  `multilinear_eval::<E>`'s point loop with values: `MultilinearEvalET`'s `fin_ok`, `body_ok` and `outer_ok` again,
  each invariant the first conjunct of its `…W`, which adds the heap kept from the entry, the point's cursor, and the
  table after the coordinates so far (`curT`) in the buffer with its length in the length register. The body's
  `Scaler::new` is its functional contract at the coordinate read (`newVal`); the final read stores
  `Model.multilinearEvalRust`'s value (`eval_eq`).

  ## Main definitions

  * `PostS`, `FInvW`, `BInvW`, `OInvW`

  ## Main results

  * `res_some`, `fin_okW`, `body_okW`, `outer_okW`
-/

import Rv64mc.Proof.Multilinear.MultilinearEvalEW.Inner
import Rv64mc.Spec.Multilinear.MultilinearEvalE

namespace Rv64mc.Proof.Multilinear.MultilinearEvalEW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Whir
open Rv64mc.Spec.Transcript (HeapKept)
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Multilinear.MultilinearEvalET
open Rv64mc.Gen.Verifier.Multilinear.MultilinearEvalE (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- `MultilinearEvalE.Post`, sealed so that the executor keeps it as one goal. -/
@[irreducible] def PostS (mle pt : List E) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  Spec.Multilinear.MultilinearEvalE.Post mle pt regs m r' m'

theorem postS {mle pt : List E} {regs : Reg → Word} {m : MachineState} {r' : Reg → Word} {m' : MachineState} :
    PostS mle pt regs m r' m' ↔ Spec.Multilinear.MultilinearEvalE.Post mle pt regs m r' m' := by
  unfold PostS; rfl

/-- **`Ok(v)` stored** into the slot `a`: the limbs at `a + 8`, `a + 16`, then the tag `0`. -/
theorem res_some {M : MachineState} {a x y : Word} {v : E} (ha : a.toNat + 24 < 2 ^ 64)
    (hx : x = (Model.limbs v).1) (hy : y = (Model.limbs v).2) :
    ResultEAt (((M.setMem (a + 8#64) x).setMem (a + 16#64) y).setMem a 0#64) a (some v) := by
  have e8 : (a + 8#64).toNat = a.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (a + 16#64).toNat = a.toNat + 16 := toNat_add_ofNat (by omega)
  simp only [ResultEAt, EAt, Layouts.ResultE.tagOffset, Layouts.ResultE.Ok.tag, Layouts.ResultE.Ok.f0,
    Layouts.E.c0, Layouts.E.c1, Rv64mc.Proof.Transcript.add_ofNat_lit]
  refine ⟨by simp, ?_, ?_⟩
  · rw [show a + BitVec.ofNat 64 (8 + 0) = a + 8#64 from rfl, MachineState.getMem_setMem_ne
      (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_eq, hx]
  · rw [show a + BitVec.ofNat 64 (8 + 8) = a + 16#64 from rfl, MachineState.getMem_setMem_ne
      (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq, hy]

/-- The final read with values: `FInv`, the heap kept from the entry, the table after every coordinate in the buffer,
    its length in `x19`. -/
def FInvW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (q : Word) (N : Nat) (mle pt : List E)
    (R : Reg → Word) (M : MachineState) : Prop :=
  FInv env ret top regs m q N R M ∧ HeapKept env m M ∧
    EListAt M q ((curT mle pt pt.length).map Model.limbs) ∧ (R .x19).toNat = (curT mle pt pt.length).length

set_option rv_sym.heap true in
/-- **The final read with values**: entry `0` of the table into the slot as `Ok`, `Model.multilinearEvalRust`'s
    value. -/
theorem fin_okW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needP : Nat} (hnP : 160 + needP ≤ need) (hpanic : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {mle pt : List E} (hsz : pt.length < 64 ∧ mle.length = 2 ^ pt.length)
    (hk : ∀ r' m', HoldsT.post env (PostS mle pt) (SretOut 24) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hwS : InWin env (regs .x10) 24) (haS : (regs .x10).toNat % 8 = 0) (hoS : env.Owned m top (regs .x10) 24)
    {q : Word} {N : Nat} (hB : Buf env m q N) :
    ∀ R M, FInvW env ret top regs m q N mle pt R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 216, ret, top⟩ :: rest, R, M⟩ := by
  rintro R M ⟨hinv, -, hE, hl⟩
  have hlim : env.stackLimit.toNat + 160 ≤ top.toNat := by omega
  obtain ⟨-, h19, hq, hs, hM⟩ := id hinv
  have h1 : (curT mle pt pt.length).length = 1 := by rw [length_curT hsz.2 le_rfl, Nat.sub_self, Nat.pow_zero]
  have hw := hB.2.1.lt
  have g := elist_get hE (i := 0) (x := q) (y := q + 8#64) (by rw [h1]; exact Nat.one_pos) (by simp)
    (by rw [toNat_add_ofNat (by omega)])
  have hX : True → _ := fun _ => g
  clear g hE
  rv_introT hinv
  rv_symT hp with [hL, hlim] using [hpanic]
  all_goals
    obtain ⟨hfq, hwq, haq⟩ := hB
    have hN : 1 ≤ N := by
      have : (R .x19).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
      omega
    have := hwq.lt
  · rw [hq]; simpa using (hwq.dword_add (x := q) (o := 0) (k := 0) hW haq (by omega) (by omega) (by omega)).1
  · rw [hq]; exact (hwq.dword_add (x := q) (o := 0) (k := 8) hW haq (by omega) (by omega) (by omega)).1
  · have hl := hwS.lt
    have o : ∀ k : Nat, k < 24 → SretOut 24 regs m (regs .x10 + BitVec.ofNat 64 k) := fun k hk =>
      ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩
    rw [hs]
    exact Tactic.frame_out (Tactic.frame_out (Tactic.frame_out hM.1 (o 8 (by omega))
      (hwS.ne_next_add (o := 8) (by omega))) (o 16 (by omega)) (hwS.ne_next_add (o := 16) (by omega)))
      (by simpa using o 0 (by omega)) (hwS.ne_next (Nat.le_refl _) (by omega))
  · rw [postS]
    unfold Spec.Multilinear.MultilinearEvalE.Post
    rw [eval_eq hsz, hq, hs]
    exact res_some hwS.lt (hX trivial).1 (hX trivial).2

/-- The point loop's body with values (instruction 130), `k` coordinates left from the current one: `BInv`, the
    cursor at coordinate `|pt| - k`, the heap kept from the entry, the table after the first `|pt| - k` coordinates
    in the buffer, its length in `x18`. -/
def BInvW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (q : Word) (N : Nat) (mle pt : List E)
    (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  BInv env ret top regs m q N k R M ∧ (R .x9).toNat = (regs .x13).toNat + 16 * (pt.length - k) ∧ k ≤ pt.length ∧
    HeapKept env m M ∧ EListAt M q ((curT mle pt (pt.length - k)).map Model.limbs) ∧
    (R .x18).toNat = (curT mle pt (pt.length - k)).length

/-- The point loop's head with values (instruction 124), `k` coordinates left from the current one: `OInv`, the
    cursor at coordinate `|pt| - k`, the heap kept from the entry, the table after the first `|pt| - k + 1`
    coordinates in the buffer, its length in `x19`. -/
def OInvW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (q : Word) (N : Nat) (mle pt : List E)
    (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  OInv env ret top regs m q N k R M ∧ (R .x9).toNat = (regs .x13).toNat + 16 * (pt.length - k) ∧ k ≤ pt.length ∧
    HeapKept env m M ∧ EListAt M q ((curT mle pt (pt.length - k + 1)).map Model.limbs) ∧
    (R .x19).toNat = (curT mle pt (pt.length - k + 1)).length

set_option rv_sym.heap true in
/-- **The point loop's body with values**: the coordinate read, `Scaler::new` of it into the frame, then the point
    loop's head (no pair) or the inner loop from its first pair. -/
theorem body_okW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN needM needP : Nat} (hnN : 160 + needN ≤ need) (hnM : 160 + needM ≤ need)
    (hnP : 160 + needP ≤ need) (hnew : ScalerNewT.specT env p L.new.idx needN)
    (hmul : ScalerMulT.mulSpecT env p L.mul.idx needM) (hpanic : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    {q : Word} {N k : Nat} {mle pt : List E} (hB : Buf env m q N) (hsz : mle.length = 2 ^ pt.length)
    (hpt : EListAt m (regs .x13) (pt.map Model.limbs)) (hptl : env.Live m (regs .x13) (Layouts.E.byteSize * pt.length))
    (hnext : ∀ R M, OInvW env ret top regs m q N mle pt k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 124, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, BInvW env ret top regs m q N mle pt k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩ := by
  rintro R M ⟨hI, h9, hkl, hHK, hE, h18v⟩
  have hlay := env.layout
  obtain ⟨-, h18, hPt, h24, hFr, hM, hnx⟩ := id hI
  have hlim : env.stackLimit.toNat + 160 ≤ top.toNat := by omega
  have hpack : PLift (BInv env ret top regs m q N k R M) := ⟨hI⟩
  have hR : R .x2 = top + 18446744073709551456#64 ∧ R .x24 = q + 16#64 := ⟨hI.1, h24⟩
  have hst := hM.2.2.1
  have hnxM := hM.1.2.1
  have hnm := hM.1.1
  have hcode := hM.2.1
  obtain ⟨-, hkk, hwx, hax⟩ := hPt
  have hptM := Rv64mc.Spec.Transcript.keepEList hHK hpt (by simpa using hptl)
  have hpl := hpt.1
  simp only [List.length_map, Layouts.E.byteSize] at hpl
  have g := elist_get hptM (i := pt.length - k) (x := R .x9) (y := R .x9 + 8#64) (by omega) h9
    (by rw [toNat_add_ofNat (by omega)]; omega)
  have hX : True → _ := fun _ => And.intro g (And.intro hHK (And.intro hE h18v))
  clear hI hFr hM g hHK hE h18v hptM
  rv_introT hR
  rv_symT hp stop [168, 124] with [hL, hlim] using [newVal hnew]
  all_goals
    obtain ⟨-, -, hPt, -, hFr, hM, -⟩ := hpack.down
    have hS : ScalerMulSafeT.ScalerOk env m1 (top + 18446744073709551488#64) := by
      by_cases hu : (R .x18 >>> 1).toNat ≤ 255
      · exact .inl (hret1_16 hu).1
      · exact .inr ⟨(hret1_17 (by omega)).1, (hret1_17 (by omega)).2.1⟩
    have e : (top + 18446744073709551488#64).toNat = top.toNat - 128 := by tn
    have hkeep : ∀ a : Word, a.toNat < (env.next M).toNat → m1.getMem a = M.getMem a := fun a ha =>
      Env.Frame.getMem_below_next hret1_14 hnxM ha (by
        simp only [Spec.Multilinear.Scaler.NewOut, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq,
          ↓reduceIte, e, Spec.Multilinear.Scaler.byteSize]
        omega)
    obtain ⟨hM1, hk1⟩ := hM.call_at (K := 104) (F := 160) slots (by omega) hlim (by tn) hret1_14
      (fun a ha => by
        simp only [Spec.Multilinear.Scaler.NewOut, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq,
          ↓reduceIte, e, Spec.Multilinear.Scaler.byteSize] at ha
        omega)
      keep1_1 hret1_19 hret1_15
    simp only [Spec.Multilinear.Scaler.NewOut, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq,
      ↓reduceIte, e, Spec.Multilinear.Scaler.byteSize] at hk1
    have hFr1 : Fr top regs q m1 := by
      obtain ⟨f1, f2, f3⟩ := hFr
      exact ⟨(hk1 _ (by tn) (by tn)).trans f1, (hk1 _ (by tn) (by tn)).trans f2,
        (hk1 _ (by tn) (by tn)).trans f3⟩
    have hnx1 : q.toNat + 16 * N ≤ (env.next m1).toNat := by have := hret1_14.1; omega
    have hn2 := shr1 (R .x18)
    obtain ⟨g, hHK, hE, h18v⟩ := hX trivial
    have hr : Model.ofLimbsW (M.getMem (R .x9), M.getMem (R .x9 + 8#64)) = (pt[pt.length - k]'(by omega)) := by
      rw [g.1, g.2, Prod.mk.eta, Model.ofLimbsW_limbs, List.getD_eq_getElem]
    rw [hr] at hret1_18
    have hHK1 : HeapKept env m m1 :=
      ⟨by have := hret1_14.1; have := hHK.1; omega, fun b hb => (hkeep b (by have := hHK.1; omega)).trans (hHK.2 b hb)⟩
    have hcl : (curT mle pt (pt.length - k)).length = 2 ^ k := by
      rw [length_curT hsz (by omega), show pt.length - (pt.length - k) = k by omega]
    have hE1 : EListAt m1 q ((curT mle pt (pt.length - k)).map Model.limbs) :=
      hE.keep fun b hb => hkeep b (by
        unfold InRange at hb; simp only [List.length_map, Layouts.E.byteSize] at hb; omega)
    have hsucc := curT_succ mle pt (t := pt.length - k) (by omega)
    have hk1' : pt.length - k + 1 = pt.length - (k - 1) := by omega
  -- no pair: the point loop's head
  · have hl0 : (Model.mlePass (curT mle pt (pt.length - k)) (pt[pt.length - k]'(by omega))).length = 0 := by
      rw [length_mlePass, ← h18v, ← hn2, hc]; rfl
    refine hnext _ _ ⟨⟨rfl, by simp only [Tactic.rf]; omega, hPt, rfl, hFr1, hM1, hnx1⟩, h9, hkl, hHK1, ?_, ?_⟩
    · rw [hsucc, List.eq_nil_of_length_eq_zero hl0]
      exact ⟨by simpa using q.isLt, nofun⟩
    · simp only [Tactic.rf]; rw [hsucc, hl0, hc]; rfl
  -- the inner loop: `x10 = min((n + 1) / 2, n / 2 - 1)` is `n / 2 - 1`
  all_goals
    have hB' := hB
    obtain ⟨-, hwq, -⟩ := hB'
    have := hwq.lt
    have hh1 : 1 ≤ (R .x18).toNat / 2 := by
      have : (R .x18 >>> 1).toNat ≠ 0 := fun h => hc_1 (BitVec.eq_of_toNat_eq h)
      omega
    have hc1 : ((R .x18 + 1#64) >>> 1).toNat = ((R .x18).toNat + 1) / 2 := by
      rw [shr1, toNat_add_ofNat (by omega)]
    have hm1 : (R .x18 >>> 1 + 18446744073709551615#64).toNat = (R .x18).toNat / 2 - 1 := by
      rw [BitVec.toNat_add, hn2, BitVec.toNat_ofNat]; omega
  · rw [BitVec.lt_def, hc1, hm1] at hc; omega
  · have hcl2 : (curT mle pt (pt.length - k)).length = 2 * ((R .x18).toNat / 2) := by
      rw [h18v, hcl, pow_pred hkk]; omega
    refine inner_okW env p i L hp hL hnM hnP hmul hpanic hstop hstk hal hW hB
      (cur := curT mle pt (pt.length - k)) (s := Model.Scaler.new (pt[pt.length - k]'(by omega)) ((R .x18).toNat / 2))
      (a9 := R .x9) ?_ ((R .x18).toNat / 2) _ _
      ⟨⟨rfl, hn2, by omega, hPt, rfl, hFr1, hM1, hnx1, ?_, hh1, le_rfl, ?_, ?_, hS⟩, rfl, hHK1, hcl2, ?_, ?_⟩
    · intro R' M' hO h9' h19' hHK' hE'
      refine hnext R' M' ⟨hO, by rw [h9']; exact h9, hkl, hHK', ?_, ?_⟩
      · rw [hsucc, mlePass_eq, hcl2, Nat.mul_div_cancel_left _ (by decide)]; exact hE'
      · rw [hsucc, length_mlePass, hcl2, Nat.mul_div_cancel_left _ (by decide)]; exact h19'
    all_goals try simp only [Tactic.rf]
    · rw [cnt _ _ (by rw [hm1, hc1]; omega) (by rw [hm1]; omega), hc1, hm1]; omega
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [hFr.2.2, toNat_add_ofNat (by omega)]; omega
    · rw [Nat.sub_self]; exact hE1
    · refine ⟨?_, fun tabs ht => ?_⟩
      · rw [← hn2]; exact hret1_18
      · have hu : 255 < (R .x18 >>> 1).toNat := by
          rw [hn2]
          unfold Model.Scaler.new at ht
          split at ht
          · omega
          · exact absurd ht (by simp)
        have hp8 := (hret1_17 hu).2.2
        rw [Runtime.VecHdrT.vecPtr_eq] at hp8
        simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hp8
        omega

set_option rv_sym.heap true in
/-- **The point loop with values**, from its head: the final read (none left) or the body, whose inner loop comes
    back to the head with one coordinate fewer. -/
theorem outer_okW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN needM needP : Nat} (hnN : 160 + needN ≤ need) (hnM : 160 + needM ≤ need)
    (hnP : 160 + needP ≤ need) (hnew : ScalerNewT.specT env p L.new.idx needN)
    (hmul : ScalerMulT.mulSpecT env p L.mul.idx needM) (hpanic : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {mle pt : List E} (hsz : pt.length < 64 ∧ mle.length = 2 ^ pt.length)
    (hpt : EListAt m (regs .x13) (pt.map Model.limbs)) (hptl : env.Live m (regs .x13) (Layouts.E.byteSize * pt.length))
    (hk : ∀ r' m', HoldsT.post env (PostS mle pt) (SretOut 24) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hwS : InWin env (regs .x10) 24) (haS : (regs .x10).toNat % 8 = 0) (hoS : env.Owned m top (regs .x10) 24)
    {q : Word} {N : Nat} (hB : Buf env m q N) :
    ∀ k R M, OInvW env ret top regs m q N mle pt k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 124, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (OInvW env ret top regs m q N mle pt) fun k R M ⟨hI, h9, hkl, hHK, hE, h19v⟩ ih => ?_
  have hlay := env.layout
  obtain ⟨-, h19, ⟨h21, hk1, hwx, hax⟩, h24, hFr, hM, hnx⟩ := id hI
  have hlim : env.stackLimit.toNat + 160 ≤ top.toNat := by omega
  have hpack : PLift (Fr top regs q M ∧ Mem env ret top regs m M) := ⟨hFr, hM⟩
  have hR : R .x2 = top + 18446744073709551456#64 ∧ R .x24 = q + 16#64 := ⟨hI.1, h24⟩
  have hwl := hwx.lt
  have hX : True → _ := fun _ => And.intro hHK (And.intro hE h19v)
  clear hI hFr hM hHK hE h19v
  rv_introT hR
  rv_symT hp stop [130, 216] with [hL, hlim]
  all_goals
    obtain ⟨hFr, hM⟩ := hpack.down
    obtain ⟨hHK, hE, h19v⟩ := hX trivial
    have h9' : (R .x9 + 16#64).toNat = (R .x9).toNat + 16 := toNat_add_ofNat (by omega)
  -- none left: the final read
  · have hk1' : k = 1 := by have := congrArg BitVec.toNat hc; rw [h9'] at this; omega
    subst hk1'
    rw [show pt.length - 1 + 1 = pt.length by omega] at hE h19v
    exact fin_okW env p i L hp hL hnP hpanic hsz hk hstop hstk hal hW hwS haS hoS hB _ _
      ⟨⟨rfl, h19, hFr.1, hFr.2.1, hM⟩, hHK, hE, h19v⟩
  -- the point loop's body, one coordinate fewer
  · have hk2 : k ≠ 1 := fun h => hc (BitVec.eq_of_toNat_eq (by omega))
    have e1 : pt.length - k + 1 = pt.length - (k - 1) := by omega
    rw [e1] at hE h19v
    refine body_okW env p i L hp hL hnN hnM hnP hnew hmul hpanic hstop hstk hal hW hB hsz.2 hpt hptl
      (fun R' M' h => ih (k - 1) R' M' (by omega) h) _ _
      ⟨⟨rfl, h19, ⟨?_, by omega, ?_, ?_⟩, rfl, hFr, hM, hnx⟩, ?_, by omega, hHK, hE, h19v⟩
    all_goals simp only [Tactic.rf]
    · omega
    · exact hwx.sub (by omega) (by omega)
    · omega
    · rw [h9']; omega

end Rv64mc.Proof.Multilinear.MultilinearEvalEW
