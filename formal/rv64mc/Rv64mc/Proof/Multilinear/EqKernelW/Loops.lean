/-
  Rv64mc.Proof.Multilinear.EqKernelW.Loops

  `eq_kernel`'s two loops with values (`Proof/Multilinear/EqKernelW`): `EqKernelT/Loops.lean`'s `inner` and `outer`
  re-run, each invariant `EqKernelT`'s and the buffer's values. At the outer loop's head with coordinate `i` the
  buffer holds `outAt pt i` (`OInvW`); at the inner loop's head with `j` pairs left it holds the pass of `pt[i]` after
  `2^i - j` steps, and the scaler at the stack pointer is `Scaler::new(pt[i], 2^i)` (`IInvW`). `Scaler::new` and
  `Scaler::mul` are stepped with their functional total contracts (`ScalerNewT.specT`, `ScalerMulT.mulSpecT`), the
  point read through the entry's frame (`pt_keep`: it is below `NEXT` at the entry, the result's slot in the caller's
  frame).

  ## Main definitions

  * `OInvW`, `IInvW`, `FInvW`

  ## Main results

  * `pt_keep`, `pt_get`, `innerW`, `outerW`
-/

import Rv64mc.Proof.Multilinear.EqKernelT
import Rv64mc.Proof.Multilinear.EqKernelW.Vals
import Rv64mc.Spec.Multilinear.EqKernelR

namespace Rv64mc.Proof.Multilinear.EqKernelW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime LeanVM.Parameters
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Multilinear.ScalerMulSafeT (ScalerOk)
open Rv64mc.Proof.Multilinear.EqKernelT
open Rv64mc.Gen.Verifier.Multilinear.EqKernel (Link tmpl)

/-- The outer loop's head with the buffer after the first `i = x19` coordinates' passes. -/
def OInvW (env : Env) (pt : List E) (ret top : Word) (regs : Reg → Word) (m : MachineState) (N q : Word) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  OInv env ret top regs m N q k R M ∧ EListAt M q ((outAt pt (R .x19).toNat).map Model.limbs)

/-- The inner loop's head, `j` pairs left: the buffer after `2^i - j` steps of coordinate `i = x19`'s pass, the
    scaler `Scaler::new(pt[i], 2^i)`, its tables past the buffer. -/
def IInvW (env : Env) (pt : List E) (ret top : Word) (regs : Reg → Word) (m : MachineState) (N q : Word)
    (k j : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  IInv env ret top regs m N q k j R M ∧
    EListAt M q ((passAt (pt.getD (R .x19).toNat 0) (R .x19).toNat (2 ^ (R .x19).toNat - j)
      (outAt pt (R .x19).toNat)).map Model.limbs) ∧
    ScV env M (top + 18446744073709551488#64) (pt.getD (R .x19).toNat 0) (2 ^ (R .x19).toNat)
      (q.toNat + 16 * N.toNat)

/-- The exit with the buffer after every pass. -/
def FInvW (env : Env) (pt : List E) (ret top : Word) (regs : Reg → Word) (m : MachineState) (N q : Word)
    (R : Reg → Word) (M : MachineState) : Prop :=
  FInv env ret top regs m N q R M ∧ EListAt M q ((Model.eqKernelRust pt).map Model.limbs)

set_option hygiene false in
/-- A word `x + c` as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

variable {env : Env}

/-- **The point is kept** from the entry: below `NEXT` there, apart from the result's slot (in the caller's frame),
    from the stack and from what is allocated. -/
theorem pt_keep {ret top : Word} {regs : Reg → Word} {m M : MachineState} {N q a : Word} {n : Nat}
    (hF : Frm env ret top regs m N q M) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hin : Spec.Transcript.InFrame top (regs .x10) Layouts.Vec.byteSize) (hl : env.Live m a n) : Keeps m M a n :=
  fun b hb => hF.1.1.2.2 b fun hw => by
    have := env.layout
    have hnx := hF.1.1.1
    have hhe := hF.1.1.2.1
    unfold Env.Live at hl
    unfold InRange at hb
    rcases hw with hw | hw | hw | hw
    · omega
    · omega
    · rw [hw] at hb; omega
    · unfold Spec.Whir.SretOut InRange at hw; unfold Spec.Transcript.InFrame at hin; omega

/-- **Coordinate `i` of the point**, its two words at `x8` and `x8 + 8`, read in a memory with `Frm`. -/
theorem pt_get {ret top : Word} {regs : Reg → Word} {m M : MachineState} {N q x8 : Word} {pt : List E} {i : Nat}
    (hF : Frm env ret top regs m N q M) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hin : Spec.Transcript.InFrame top (regs .x10) Layouts.Vec.byteSize)
    (hpt : EListAt m (regs .x11) (pt.map Model.limbs)) (hl : env.Live m (regs .x11) (16 * pt.length))
    (hi : i < pt.length) (h8 : x8.toNat = (regs .x11).toNat + 16 * i) :
    M.getMem x8 = (Model.limbs (pt.getD i 0)).1 ∧ M.getMem (x8 + 8#64) = (Model.limbs (pt.getD i 0)).2 := by
  have hM : EListAt M (regs .x11) (pt.map Model.limbs) :=
    hpt.keep (by simpa only [List.length_map, Layouts.E.byteSize] using pt_keep hF hlim hin hl)
  have hg : pt.getD i 0 = pt[i] := by simp [hi]
  rw [hg]
  have := elist_get hM (by simpa using hi) h8
  simpa only [List.getElem_map] using this

/-- **The scaler across one pass of the inner loop**: `Scaler::mul` (`m1`, keeping everything below `NEXT` and from
    the stack pointer `a` on), then four stores into the buffer below `lo`. -/
theorem ScV.pass {M m1 : MachineState} {a q x18 x26 : Word} {r : E} {hh lo h j : Nat}
    (hS : ScV env M a r hh lo) (ha : a.toNat + 24 < 2 ^ 64) (hna : (env.next M).toNat ≤ a.toNat)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) (hlo : lo ≤ (env.next M).toNat)
    (hn1 : (env.next M).toNat ≤ (env.next m1).toNat)
    (hk2 : ∀ b : Word, b.toNat < (env.next M).toNat ∨ a.toNat ≤ b.toNat → m1.getMem b = M.getMem b)
    (h18 : x18.toNat + 16 * j = q.toNat + 8 + 16 * h) (h26 : x26.toNat + 16 * j = q.toNat + 8 + 32 * h)
    (hj1 : 1 ≤ j) (hjh : j ≤ h) (hq : q.toNat + 32 * h ≤ lo) (v1 v2 v3 v4 : Word) :
    ScV env ((((m1.setMem (x26 + 18446744073709551608#64) v1).setMem x26 v2).setMem
      (x18 + 18446744073709551608#64) v3).setMem x18 v4) a r hh lo := by
  have := env.layout
  have e26 : (x26 + 18446744073709551608#64).toNat = x26.toNat - 8 := by tn
  have e18 : (x18 + 18446744073709551608#64).toNat = x18.toNat - 8 := by tn
  have nn : ∀ c : Word, c.toNat < lo → c ≠ env.nextAddr := fun c hc => Tactic.ne_of_toNat (by omega)
  refine hS.keep ha ?_ fun b hb => ?_
  · rw [Tactic.next_setMem (nn _ (by omega)), Tactic.next_setMem (nn _ (by omega)),
      Tactic.next_setMem (nn _ (by omega)), Tactic.next_setMem (nn _ (by omega))]
    exact hn1
  · have hb' : lo ≤ b.toNat ∨ a.toNat ≤ b.toNat := by omega
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
    exact hk2 b (by omega)

/-- The last step of coordinate `i`'s pass gives the buffer after `i + 1` coordinates. -/
theorem pass_last {pt : List E} {i j : Nat} (hi : i < pt.length) (hj : j = 1) :
    passAt (pt.getD i 0) i (2 ^ i - j + 1) (outAt pt i) = outAt pt (i + 1) := by
  subst hj
  have : 2 ^ i - 1 + 1 = 2 ^ i := Nat.sub_add_cancel Nat.one_le_two_pow
  rw [this, outAt_succ pt hi, show pt.getD i 0 = pt[i] by simp [hi]]

-- One executor run through `Scaler::mul` and four stores, with the step's values: above the default budget.
set_option maxHeartbeats 400000 in
set_option rv_sym.heap true in
/-- **The inner loop with values**, from its head: one pair (`elist_step`); back to the head, or on to the next
    coordinate (`OInvW`, one fewer) or the exit. -/
theorem innerW (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM : Nat} (hnM : 128 + needM ≤ need) (hmul : ScalerMulT.mulSpecT env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (ho : (regs .x10).toNat + 24 ≤ (env.next m).toNat ∨ top.toNat ≤ (regs .x10).toNat) {N q : Word} {k : Nat}
    {pt : List E} (hN : N.toNat = 2 ^ (pt.length % 64)) (hlen : (regs .x12).toNat = pt.length)
    (hpb : (regs .x11).toNat + 16 * pt.length < 2 ^ 64)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hout : ∀ R M, 2 ≤ k → OInvW env pt ret top regs m N q (k - 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 80, ret, top⟩ :: rest, R, M⟩)
    (hfin : ∀ R M, FInvW env pt ret top regs m N q R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 154, ret, top⟩ :: rest, R, M⟩) :
    ∀ j R M, IInvW env pt ret top regs m N q k j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 120, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (IInvW env pt ret top regs m N q k) fun j R M hI ih => ?_
  have hlay := env.layout
  have hlim : env.stackLimit.toNat + 128 ≤ top.toNat := by omega
  obtain ⟨⟨-, -, -, -, -, -, -, h19, h19l, h8, h20, hk1, h18, h26, h27, hj1, hjh, h2h, hS, hF⟩, hB, hSV⟩ := id hI
  obtain ⟨hM, hV, hl, hq, hN1, hN2, hq1, hq2, hq3, hq4⟩ := id hF
  have hhe := hW.heapEnd_le
  have hnx := hM.1.2.1
  replace hI := hI.1
  have hcl : (passAt (pt.getD (R .x19).toNat 0) (R .x19).toNat (2 ^ (R .x19).toNat - j)
      (outAt pt (R .x19).toNat)).length = N.toNat := by rw [length_passAt, length_outAt, hN]
  generalize hcur : passAt (pt.getD (R .x19).toNat 0) (R .x19).toNat (2 ^ (R .x19).toNat - j)
    (outAt pt (R .x19).toNat) = cur at hB hcl
  have e18 : (R .x18 + 18446744073709551608#64).toNat = (R .x18).toNat - 8 := by tn
  have hlow : M.getMem (R .x18 + 18446744073709551608#64) = (Model.limbs (cur.getD (2 ^ (R .x19).toNat - j) 0)).1 ∧
      M.getMem (R .x18) = (Model.limbs (cur.getD (2 ^ (R .x19).toNat - j) 0)).2 := by
    have ht : 2 ^ (R .x19).toNat - j < cur.length := by omega
    obtain ⟨g0, g1⟩ := elist_get hB (by simpa using ht) (a := R .x18 + 18446744073709551608#64) (by rw [e18]; omega)
    have hm : R .x18 + 18446744073709551608#64 + 8#64 = R .x18 := by
      rw [BitVec.add_assoc]; exact BitVec.add_zero _
    rw [hm] at g1
    have hg : cur.getD (2 ^ (R .x19).toNat - j) 0 = cur[2 ^ (R .x19).toNat - j] := by simp [ht]
    rw [hg]
    simp only [List.getElem_map] at g0 g1
    exact ⟨g0, g1⟩
  have hm := hmul (Model.Scaler.new (pt.getD (R .x19).toNat 0) (2 ^ (R .x19).toNat))
    (cur.getD (2 ^ (R .x19).toNat - j) 0)
  have hTW := hSV.tabWin hS (by omega) hnx
  have hSA := hSV.1
  have hVals : True → EListAt M q (cur.map Model.limbs) ∧ ScV env M (top + 18446744073709551488#64)
      (pt.getD (R .x19).toNat 0) (2 ^ (R .x19).toNat) (q.toNat + 16 * N.toNat) := fun _ => ⟨hB, hSV⟩
  clear hB hSV
  generalize hsc : Model.Scaler.new (pt.getD (R .x19).toNat 0) (2 ^ (R .x19).toNat) = sc at hm hTW hSA
  generalize hv : cur.getD (2 ^ (R .x19).toNat - j) 0 = v at hm hlow
  rv_introT hI
  rv_symT hp stop [120, 80, 154] through [74] with [hL, hlim] using [hm]
  · cases sc with
    | table tabs => exact hSA
    | plain r =>
      obtain ⟨h0, h1, h2⟩ := hSA
      rw [BitVec.add_assoc] at h1 h2
      exact ⟨h0, h1, h2⟩
  · cases sc with
    | table tabs =>
      simp only [ScalerMulT.TabWin] at hTW
      rw [BitVec.add_assoc] at hTW
      exact hTW
    | plain r => exact True.intro
  all_goals
    obtain ⟨hF2, hS2⟩ := pass_mem hlim ho hF hS hret1_14 keep1_1 keep1_2 hret1_18 hret1_15 h18 h26 hj1 hjh h2h
      (Model.limbs (sc.mul v)).1 (Model.limbs (sc.mul v)).2
      (M.getMem (R .x18 + 18446744073709551608#64) ^^^ (Model.limbs (sc.mul v)).1)
      (M.getMem (R .x18) ^^^ (Model.limbs (sc.mul v)).2)
    obtain ⟨hB0, hSV0⟩ := hVals trivial
    have hB2 := elist_step (s := sc) (r10 := (Model.limbs (sc.mul v)).1) (r11 := (Model.limbs (sc.mul v)).2) hB0
      (fun b _ h2 => keep1_2 b (.inl (by omega))) h18 h26 hj1 hjh (by omega) (by rw [hv])
    have hl : Model.eqKernelStep sc (2 ^ (R .x19).toNat) cur (2 ^ (R .x19).toNat - j) =
        passAt (pt.getD (R .x19).toNat 0) (R .x19).toNat (2 ^ (R .x19).toNat - j + 1) (outAt pt (R .x19).toNat) := by
      rw [← hcur, ← hsc, passAt_succ]
    rw [hl] at hB2
    have e488 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := by tn
    have hSV2 := hSV0.pass (by omega) (by omega) hnx (by omega) hret1_14.1
      (fun b hb => keep1_2 b (by rw [e488] at hb ⊢; omega)) h18 h26 hj1 hjh (by omega)
      (Model.limbs (sc.mul v)).1 (Model.limbs (sc.mul v)).2
      (M.getMem (R .x18 + 18446744073709551608#64) ^^^ (Model.limbs (sc.mul v)).1)
      (M.getMem (R .x18) ^^^ (Model.limbs (sc.mul v)).2)
    have hi : (R .x19).toNat < pt.length := by omega
  -- back to the head
  · have hj2 : 2 ≤ j := Nat.le_of_not_lt fun h => hc (BitVec.eq_of_toNat_eq (by
      rw [toNat_add_ofNat (by omega)]; omega))
    refine ih (j - 1) _ _ (by omega) ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, h19, h19l, h8, h20, hk1, ?_, ?_, h27,
      ?_, ?_, h2h, hS2, hF2⟩, ?b, ?s⟩
    case b =>
      simp only [Tactic.rf]
      rw [show 2 ^ (R .x19).toNat - (j - 1) = 2 ^ (R .x19).toNat - j + 1 by omega]
      exact hB2
    case s => exact hSV2
    all_goals try simp only [Tactic.rf]
    all_goals try rw [toNat_add_ofNat (by omega)]
    all_goals omega
  -- the exit
  · have hj : j = 1 := by
      have := congrArg BitVec.toNat hc_1; rw [toNat_add_ofNat (by omega)] at this; omega
    have hk : (R .x19).toNat + 1 = pt.length := by
      have := congrArg BitVec.toNat hc; rw [toNat_add_ofNat (by omega)] at this; omega
    rw [pass_last hi hj, hk, outAt_length] at hB2
    exact hfin _ _ ⟨⟨rfl, hF2⟩, hB2⟩
  -- the next coordinate
  · have hk2 : 2 ≤ k := Nat.le_of_not_lt fun h => hc (BitVec.eq_of_toNat_eq (by
      rw [toNat_add_ofNat (by omega)]; omega))
    have hj : j = 1 := by
      have := congrArg BitVec.toNat hc_1; rw [toNat_add_ofNat (by omega)] at this; omega
    rw [pass_last hi hj] at hB2
    refine hout _ _ hk2 ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, h20, by omega, hF2⟩, ?b⟩
    case b =>
      simp only [Tactic.rf]
      rw [toNat_add_ofNat (by omega)]
      exact hB2
    all_goals simp only [Tactic.rf]
    all_goals rw [toNat_add_ofNat (by omega)]
    all_goals try rw [toNat_add_ofNat (by omega)]
    all_goals omega

set_option rv_sym.heap true in
/-- **The outer loop with values**, from its head: the checks, `Scaler::new(pt[i], 2^i)`, then the inner loop from
    the buffer `outAt pt i`; one coordinate fewer left after each. -/
theorem outerW (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needN needM needS needP : Nat} (hnN : 128 + needN ≤ need) (hnM : 128 + needM ≤ need)
    (hnS : 128 + needS ≤ need) (hnP : 128 + needP ≤ need)
    (hnew : ScalerNewT.specT env p L.new.idx needN) (hmul : ScalerMulT.mulSpecT env p L.mul.idx needM)
    (hsif : Aborts env p L.sliceIndexFail.idx needS) (hpf : Aborts env p L.panicFmt.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (ho : (regs .x10).toNat + 24 ≤ (env.next m).toNat ∨ top.toNat ≤ (regs .x10).toNat)
    (hpt : InWin env (regs .x11) (16 * (regs .x12).toNat) ∧ (regs .x11).toNat % 8 = 0) {N q : Word}
    {pt : List E} (hN : N.toNat = 2 ^ (pt.length % 64)) (hlen : (regs .x12).toNat = pt.length)
    (hin : Spec.Transcript.InFrame top (regs .x10) Layouts.Vec.byteSize)
    (hptv : EListAt m (regs .x11) (pt.map Model.limbs)) (hlv : env.Live m (regs .x11) (16 * pt.length))
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hfin : ∀ R M, FInvW env pt ret top regs m N q R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 154, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, OInvW env pt ret top regs m N q k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 80, ret, top⟩ :: rest, R, M⟩ := by
  have hpb : (regs .x11).toNat + 16 * pt.length < 2 ^ 64 := by
    have := hptv.1; simpa only [List.length_map, Layouts.E.byteSize] using this
  refine Total.loop (I := rvIsa) (OInvW env pt ret top regs m N q) fun k R M hI ih => ?_
  have hlay := env.layout
  have hlim : env.stackLimit.toNat + 128 ≤ top.toNat := by omega
  obtain ⟨⟨-, -, -, -, -, -, -, h19, h19l, h8, h20, hk1, hF⟩, hB⟩ := id hI
  obtain ⟨hM, hV, hl, hq, hN1, hN2, hq1, hq2, hq3, hq4⟩ := id hF
  replace hI := hI.1
  obtain ⟨hpw, hpa⟩ := hpt
  have hhe := hW.heapEnd_le
  have hnx := hM.1.2.1
  have hpos : 1 ≤ 2 ^ (R .x19).toNat := Nat.one_le_two_pow
  have hp59 : 2 ^ (R .x19).toNat < 2 ^ 59 := Nat.pow_lt_pow_right (by decide) h19l
  have hs1 : (1#64 <<< (R .x19 &&& 63#64).toNat).toNat = 2 ^ (R .x19).toNat := by
    rw [shl_toNat (by omega) (by simp; omega)]; simp
  have hs2 : (2#64 <<< (R .x19 &&& 63#64).toNat).toNat = 2 * 2 ^ (R .x19).toNat := by
    rw [shl_toNat (by omega) (by simp; omega)]; simp
  have hs16 : (16#64 <<< (R .x19 &&& 63#64).toNat).toNat = 16 * 2 ^ (R .x19).toNat := by
    rw [shl_toNat (by omega) (by simp; omega)]; simp
  have hi : (R .x19).toNat < pt.length := by omega
  obtain ⟨hr0, hr1⟩ := pt_get hF (by omega) hin hptv hlv hi h8
  have hn := hnew (pt.getD (R .x19).toNat 0)
  have hBv : True → EListAt M q ((outAt pt (R .x19).toNat).map Model.limbs) := fun _ => hB
  clear hB
  rv_introT hI
  have hin' := innerW (pt := pt) p i L hp hL hnM hmul hstk hal hW ho hN hlen hpb hstop (k := k)
    (fun R M hk2 h => ih (k - 1) R M (by omega) h) hfin
  rv_symT hp stop [120, 80, 154] through [74] with [hL, hlim] using [hn, hsif, hpf]
  -- `i > 59`: refuted
  · exact absurd (BitVec.lt_def.1 hc_3) (by simp; omega)
  · exact absurd (BitVec.lt_def.1 hc_3) (by simp; omega)
  -- the inner loop's head
  have h2N := BitVec.le_def.1 hc_1
  rw [hs2] at h2N
  have hi1 : (R .x19).toNat + 1 < 59 := by
    have : 2 ^ ((R .x19).toNat + 1) < 2 ^ 59 := by rw [Nat.pow_succ]; omega
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 this
  have hF3 := Frm.new hlim ho hF hret3_14 (fun a ha => by
    simpa only [Spec.Multilinear.Scaler.NewOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] using ha)
    keep3_1 keep3_2 hret3_19 hret3_15
  have hS3 : ScalerOk env m3 (top + 18446744073709551488#64) := by
    by_cases hu : (1#64 <<< (R .x19 &&& 63#64).toNat).toNat ≤ 255
    · exact .inl (hret3_16 hu).1
    · have h17 := hret3_17 (by omega)
      simp only [Field.ScaledNewT.PostT, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at h17
      exact .inr ⟨h17.1, h17.2.1⟩
  have hSA : Spec.Multilinear.Scaler.ScalerAt env m3 (top + 18446744073709551488#64)
      (Model.Scaler.new (pt.getD (R .x19).toNat 0) (1#64 <<< (R .x19 &&& 63#64).toNat).toNat) := hret3_18
  rw [hs1] at hSA
  have hSV : ScV env m3 (top + 18446744073709551488#64) (pt.getD (R .x19).toNat 0) (2 ^ (R .x19).toNat)
      (q.toNat + 16 * N.toNat) := by
    refine ⟨hSA, fun h256 => ?_⟩
    have h17 := hret3_17 (by omega)
    simp only [Field.ScaledNewT.PostT, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at h17
    omega
  have hB3 : EListAt m3 q ((passAt (pt.getD (R .x19).toNat 0) (R .x19).toNat (2 ^ (R .x19).toNat -
      2 ^ (R .x19).toNat) (outAt pt (R .x19).toNat)).map Model.limbs) := by
    rw [Nat.sub_self]
    have hB := hBv trivial
    refine hB.keep fun b hb => ?_
    have := hb.2
    simp only [List.length_map, length_outAt, ← hN, Layouts.E.byteSize] at this
    have e488 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := by tn
    exact keep3_2 b (.inl (by omega)) fun h => by
      simp only [Spec.Multilinear.Scaler.NewOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
        InRange] at h
      omega
  have hx11 := half_bytes hs16 hpos (by omega)
  refine hin' (2 ^ (R .x19).toNat) _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, h19, hi1, h8, h20, hk1, ?_, ?_, ?_,
    hpos, Nat.le_refl _, h2N, hS3, hF3⟩, ?b, ?s⟩
  case b => simpa only [Tactic.rf] using hB3
  case s => simpa only [Tactic.rf] using hSV
  all_goals simp only [Tactic.rf]
  · rw [toNat_add_ofNat (by omega)]
  · rw [BitVec.toNat_add, toNat_add_ofNat (by omega), hs16]; omega
  · rw [BitVec.toNat_add, BitVec.toNat_add, toNat_add_ofNat (by omega), hs16, hx11]; omega

end Rv64mc.Proof.Multilinear.EqKernelW
