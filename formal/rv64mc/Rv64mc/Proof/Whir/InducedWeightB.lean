/-
  Rv64mc.Proof.Whir.InducedWeightB

  `verifier::whir::induced_weight(message_log, queries, query_weights, point)` never aborts where the heap at entry
  holds `iwBudget` (`specB`): `InducedWeightT`'s contract with no stopping set under `PreB`.
  `Subspace::new(message_log)` takes at most `snBudget` at `message_log`, and each query's `Subspace::at` at most
  `qBudget`, one block of `roots.len() = message_log + 1` words; there are at most `queries.len()` queries.
  The outer loop (`outerB`) and the
  inner loop (`Parts`' `innerB`) carry `Nx`: the heap after `NEXT` holds the queries left, and `roots`' length word is
  `message_log + 1` (from `Subspace::new`'s `PostT`).

  ## Main definitions

  * `iwBudget`, `PlacedS`, `PreB`, `specB`, `AtW`, `NewW`

  ## Main results

  * `fits_at`, `nx_at`, `outerB`, `new_okB`, `total`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Whir.InducedWeightB.Parts
import Rv64mc.Proof.Whir.SubspaceNewB
import Rv64mc.Proof.Whir.SubspaceAtB
import Rv64mc.Proof.Runtime.WinB

namespace Rv64mc.Proof.Whir.InducedWeightB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Whir
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Whir.InducedWeightT
open Rv64mc.Proof.Whir.RingCoefficientsB (MulW)
open Rv64mc.Gen.Verifier.Whir.InducedWeight (Link tmpl)

/-- `induced_weight`'s heap: `Subspace::new(message_log)` and one `Subspace::at` per query, at most `queries.len()`. -/
def iwBudget (regs : Reg → Word) (m : MachineState) : Nat :=
  SubspaceNewB.snBudget regs m + (regs .x13).toNat * qBudget regs

/-- `n` elements of `w` bytes at `a`: none, or `Placed`. -/
def PlacedS (env : Env) (m : MachineState) (a n : Word) (w : Nat) : Prop :=
  n.toNat = 0 ∨ Placed env m a (w * n.toNat)

/-- The precondition with no abort: `PreT`, `Fits`, the three slices `PlacedS`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Fits env iwBudget regs m ∧ PlacedS env m (regs .x12) (regs .x13) 8 ∧
    PlacedS env m (regs .x14) (regs .x15) 16 ∧ PlacedS env m (regs .x16) (regs .x17) 16

/-- **`induced_weight` with no abort.** -/
def specB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (fun _ _ _ _ => True) (SretOut Layouts.ResultE.byteSize)

/-- `Subspace::at` with no abort and its heap use (`BoolB2a.subspaceAtW`). -/
def AtW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (SubspaceAtB.PreB env)
    (fun regs m r' m' => SubspaceAtT.PostT env regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + SubspaceAtB.saBudget regs m) (SretOut Layouts.Vec.byteSize)

/-- `Subspace::new` with no abort and its heap use (`BoolB2a.subspaceNewW`). -/
def NewW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (SubspaceNewB.PreB env)
    (fun regs m r' m' => SubspaceNewT.PostT env regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + SubspaceNewB.snBudget regs m) (SretOut Layouts.Subspace.byteSize)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **A query's `Subspace::at` fits** the heap `Nx` leaves. -/
theorem fits_at {env : Env} {top : Word} {regs R : Reg → Word} {d : Nat} {M : MachineState}
    (hR : R .x11 = top + 18446744073709551440#64) (hd : 1 ≤ d) (hx : Nx env top regs d M) :
    (env.next M).toNat + SubspaceAtB.saBudget R M + (d - 1) * qBudget regs ≤ env.heapEnd.toNat := by
  obtain ⟨hx1, hx2⟩ := hx
  unfold SubspaceAtB.saBudget
  rw [hR, show top + 18446744073709551440#64 + 16#64 = top + 18446744073709551456#64 by rw [BitVec.add_assoc]; rfl,
    hx2]
  have hkP : (d - 1) * qBudget regs + qBudget regs = d * qBudget regs := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hd]
  have hq : qBudget regs = 8 * ((regs .x11).toNat + 1) + 7 := rfl
  omega

theorem fits_atN {env : Env} {top : Word} {regs R : Reg → Word} {d : Nat} {M : MachineState}
    (hR : R .x11 = top + 18446744073709551440#64) (hd : 1 ≤ d) (hx : Nx env top regs d M) :
    (env.next M).toNat + SubspaceAtB.saBudget R M ≤ env.heapEnd.toNat := by
  have := fits_at hR hd hx
  omega

/-- **After a query's `Subspace::at`**: `Nx` with one query fewer. -/
theorem nx_at {env : Env} {top : Word} {regs R : Reg → Word} {d : Nat} {M m1 : MachineState}
    (hR : R .x11 = top + 18446744073709551440#64) (hd : 1 ≤ d) (hx : Nx env top regs d M)
    (hb : (env.next m1).toNat ≤ (env.next M).toNat + SubspaceAtB.saBudget R M)
    (hl : m1.getMem (top + 18446744073709551456#64) = M.getMem (top + 18446744073709551456#64)) :
    Nx env top regs (d - 1) m1 := by
  have := fits_at hR hd hx
  exact ⟨by omega, by rw [hl]; exact hx.2⟩

/-- `roots`' length word is not in `what`'s slot (`top - 128`, `24` bytes). -/
theorem not_out160 {top : Word} {R : Reg → Word} {M : MachineState} (hlim : 224 ≤ top.toNat)
    (hR : R .x10 = top + 18446744073709551488#64) :
    ¬ SretOut Layouts.Vec.byteSize R M (top + 18446744073709551456#64) := by
  unfold SretOut InRange
  rw [hR]
  simp only [Layouts.Vec.byteSize]
  have e128 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := by tn
  have e160 : (top + 18446744073709551456#64).toNat = top.toNat - 160 := by tn
  omega

-- `outer`'s run with `Nx` carried runs past the default heartbeat budget.
set_option maxHeartbeats 250000 in
set_option rv_sym.heap true in
/-- **The outer loop with no abort**: `outer` with `Nx` carried; `Subspace::at` within one `qBudget`. -/
theorem outerB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA : Nat} (hnA : 224 + needA ≤ need) (hat : AtW env p L.«at».idx needA)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hsq : SliceN env (regs .x12) (regs .x13) 8) (hsw : SliceN env (regs .x14) (regs .x15) 16)
    (hsp : SliceN env (regs .x16) (regs .x17) 16) {c : Nat}
    (hfin : ∀ R M, FinInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 192, ret, top⟩ :: rest, R, M⟩)
    (hin : ∀ d, (∀ R M, 2 ≤ d → OInv env ret top regs m c (d - 1) R M ∧ Nx env top regs (d - 1) M →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 84, ret, top⟩ :: rest, R, M⟩) →
      ∀ n W e R M, IInv env ret top regs m c d n W e R M ∧ Nx env top regs (d - 1) M →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩) :
    ∀ d R M, OInv env ret top regs m c d R M ∧ Nx env top regs d M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 84, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (fun d R M => OInv env ret top regs m c d R M ∧ Nx env top regs d M)
    fun d R M hIx ih => ?_
  obtain ⟨hI, hx⟩ := hIx
  obtain ⟨-, -, h18, h9, hd1, hdc, hcq, hcw, hM, hF⟩ := id hI
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := id hF
  have hlay := env.layout
  have hc0 := hM.2.1
  have hn0 := hM.1.1
  have hs0 := hM.2.2.1
  have hnM := hM.1.2.1
  have hlim : env.stackLimit.toNat + 224 ≤ top.toNat := by omega
  obtain ⟨hwq, hqa⟩ := hsq.resolve_left (by omega)
  obtain ⟨hww, hwa⟩ := hsw.resolve_left (by omega)
  have hql := hwq.lt
  have hwl := hww.lt
  have e3 : (regs .x12 + BitVec.ofNat 64 (c - d) <<< 3).toNat = (regs .x12).toNat + 8 * (c - d) := by
    rw [Runtime.WinT.elem_toNat (s := 3) (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]; rfl
  have e4 : (regs .x14 + BitVec.ofNat 64 (c - d) <<< 4).toNat = (regs .x14).toNat + 16 * (c - d) := by
    rw [Runtime.WinT.elem_toNat (s := 4) (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]; rfl
  obtain ⟨dq, dqa⟩ := hwq.dword hW hqa e3 (by omega) (by omega)
  obtain ⟨dw0, dw0a⟩ := hww.dword hW hwa e4 (by omega) (by omega)
  obtain ⟨dw8, dw8a⟩ := hww.dword_add (k := 8) hW hwa e4 (by omega) (by omega)
  have hV2 : VecT env M (top + 18446744073709551440#64 + 24#64) 8 := by
    rw [BitVec.add_assoc]; exact f7
  have e128 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := by tn
  have e160 : (top + 18446744073709551456#64).toNat = top.toNat - 160 := by tn
  have hR : R .x2 = top + 18446744073709551392#64 ∧ R .x8 = BitVec.ofNat 64 (c - d) := ⟨hI.1, hI.2.1⟩
  have hX := PLift.up (And.intro hI (And.intro hM hF))
  have hXx := PLift.up hx
  clear hM hF hI hwq hww hsq hsw f7 hx
  rv_introT hR
  rv_symT hp stop [84, 130, 192] through [72] with [hL, hlim] using [hat]
  · rw [f5]; exact dw0
  · rw [f5]; exact dw0a
  · rw [f5]; exact dw8
  · rw [f5]; exact dw8a
  · rw [f4]; exact dq
  · rw [f4]; exact dqa
  · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact f6.2.2
  · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hV2.2.2
  · exact fits_atN (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) hd1 hXx.down
  all_goals
    have hb24 := PLift.up hret1_24
    clear hret1_24
    obtain ⟨hI, hM, hF⟩ := hX.down
    obtain ⟨hM1, hF1, rd1⟩ := keep_call hM hF hlim hret1_14 (fun a ha => by
      simp only [SretOut, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, e128,
        Layouts.Vec.byteSize] at ha
      omega) keep1_1 hret1_25 hret1_15
    have hx1 := PLift.up <| nx_at (hb := hb24.down) (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq,
      ↓reduceIte]) hd1 hXx.down (rd1 _ (by rw [e160]; exact Nat.sub_le_sub_left (by decide) _)
        (not_out160 (by omega) (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])))
    clear hb24 hXx
    have hc9 : (R .x9).toNat < 2 ^ 64 := (R .x9).isLt
    obtain ⟨bc, bp, -, -, bL⟩ := Runtime.SavedT.hdr_at top 18446744073709551488#64 m1
    simp only [BitVec.reduceAdd] at bp bL
    rw [bc, bp] at hret1_19
    rw [bc] at hret1_20
    have hcl := hret1_21
    simp only [vecLen, vecCap, Layouts.Vec.len, Layouts.Vec.cap, BitVec.add_zero] at hcl
    rw [show top + 18446744073709551488#64 + BitVec.ofNat 64 16 = top + 18446744073709551504#64 by
      rw [BitVec.add_assoc]; rfl] at hcl
    have hnm1 := hM1.1.2.1
    have hpl := hsp
  -- no pair, the last query: the exit
  · exact hfin _ _ ⟨rfl, hM1, hF1.1⟩
  -- no pair: the next query
  · have hd2 : 2 ≤ d := Nat.le_of_not_lt fun h => hc (BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h18]; omega))
    refine ih (d - 1) _ _ (by omega) ⟨⟨rfl, ?_, ?_, ?_, by omega, by omega, hcq, hcw, hM1, hF1⟩, hx1.down⟩
    all_goals simp only [Tactic.rf]
    · apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    · exact h18
    · exact hF.2.2.1
  -- the inner loop over `point.len` pairs
  · have hn0 : (regs .x17).toNat ≠ 0 := fun h => hc (by rw [h9]; exact BitVec.eq_of_toNat_eq (by rw [h]; rfl))
    obtain ⟨hwp, hpa⟩ := hpl.resolve_left hn0
    have hpl' := hwp.lt
    have hlt : (regs .x17).toNat < (m1.getMem (top + 18446744073709551504#64)).toNat := by
      rw [← h9]; exact hc_1
    obtain ⟨hW1, hW2, hW3⟩ := hret1_19.resolve_left (by omega)
    unfold Env.Live at hW2
    refine hin d (fun R' M' h hO => ih (d - 1) R' M' (by omega) hO) (regs .x17).toNat
      (m1.getMem (top + 18446744073709551496#64)) (regs .x17).toNat _ _ ⟨⟨rfl, rfl, ?_, ?_, ?_, ?_, by omega,
      Nat.le_refl _, Nat.le_refl _, .inl ⟨hW1, by omega⟩, hW3, hd1, hdc, hcq, hcw, hM1, hF1⟩, hx1.down⟩
    all_goals simp only [Tactic.rf]
    · exact h18
    · rw [h9, Runtime.WinT.elem_toNat (s := 3) (by omega)]; rfl
    · rw [f2, toNat_add_ofNat (by omega)]
  -- no pair, the last query: the exit
  · exact hfin _ _ ⟨rfl, hM1, hF1.1⟩
  -- no pair: the next query
  · have hd2 : 2 ≤ d := Nat.le_of_not_lt fun h => hc (BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h18]; omega))
    refine ih (d - 1) _ _ (by omega) ⟨⟨rfl, ?_, ?_, ?_, by omega, by omega, hcq, hcw, hM1, hF1⟩, hx1.down⟩
    all_goals simp only [Tactic.rf]
    · apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    · exact h18
    · exact hF.2.2.1
  -- the inner loop over `what.len` pairs
  · have hn0 : (m1.getMem (top + 18446744073709551504#64)).toNat ≠ 0 := fun h =>
      hc (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
    have hle : (m1.getMem (top + 18446744073709551504#64)).toNat ≤ (regs .x17).toNat := by
      rw [← h9]; exact hc_1
    obtain ⟨hwp, hpa⟩ := hpl.resolve_left (by omega)
    have hpl' := hwp.lt
    obtain ⟨hW1, hW2, hW3⟩ := hret1_19.resolve_left (by omega)
    unfold Env.Live at hW2
    refine hin d (fun R' M' h hO => ih (d - 1) R' M' (by omega) hO) (m1.getMem (top + 18446744073709551504#64)).toNat
      (m1.getMem (top + 18446744073709551496#64)) (m1.getMem (top + 18446744073709551504#64)).toNat _ _
      ⟨⟨rfl, rfl, ?_, ?_, ?_, ?_, by omega, Nat.le_refl _, hle, .inl ⟨hW1, by omega⟩, hW3, hd1, hdc, hcq, hcw, hM1,
        hF1⟩, hx1.down⟩
    all_goals simp only [Tactic.rf]
    · exact h18
    · rw [Runtime.WinT.elem_toNat (s := 3) (by omega)]; rfl
    · rw [f2, toNat_add_ofNat (by omega)]
/-- What the heap holds at `Subspace::new`'s call: `snBudget` at `message_log` and `queries.len()` queries. -/
def NxN (env : Env) (regs : Reg → Word) (M : MachineState) : Prop :=
  (env.next M).toNat + SubspaceNewB.snBudget regs M + (regs .x13).toNat * qBudget regs ≤ env.heapEnd.toNat

/-- `snBudget` reads only `log_n` (`a1`). -/
theorem sn_eq {R regs : Reg → Word} {M M' : MachineState} (h : R .x11 = regs .x11) :
    SubspaceNewB.snBudget R M = SubspaceNewB.snBudget regs M' := by
  unfold SubspaceNewB.snBudget SubspaceRootsB.srBudget SubspaceRootsB.srTotal SubspaceRootsB.srA
  rw [h]

/-- **After `Subspace::new`**: `Nx` for `c ≤ queries.len()` queries. -/
theorem nx_new {env : Env} {top : Word} {regs R : Reg → Word} {c : Nat} {M m1 M3 : MachineState}
    (hR : R .x11 = regs .x11) (hc : c ≤ (regs .x13).toNat) (hN : NxN env regs M)
    (hb : (env.next m1).toNat ≤ (env.next M).toNat + SubspaceNewB.snBudget R M) (hn : env.next M3 = env.next m1)
    (hl : (M3.getMem (top + 18446744073709551456#64)).toNat = (R .x11).toNat + 1) : Nx env top regs c M3 := by
  unfold NxN at hN
  rw [sn_eq (M' := M) hR] at hb
  have := Nat.mul_le_mul_right (qBudget regs) hc
  refine ⟨by rw [hn]; omega, by rw [hl, hR]⟩

set_option rv_sym.heap true in
/-- **`Subspace::new` with no abort**: `new_ok` with `Fits` from `NxN`, and `Nx` established for the outer loop. -/
theorem new_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN : Nat} (hnN : 224 + needN ≤ need) (hnw : NewW env p L.new.idx needN)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hfin : ∀ R M, FinInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 192, ret, top⟩ :: rest, R, M⟩)
    (hout : ∀ c d R M, OInv env ret top regs m c d R M ∧ Nx env top regs d M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 84, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, (NRegs top regs R ∧ R .x11 = regs .x11) ∧ Mem env ret top regs m M ∧ NWords top regs M ∧
        NxN env regs M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 48, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hR11⟩, hM, hw, hN⟩
  have hc0 := hM.2.1
  have hn0 := hM.1.1
  have hs0 := hM.2.2.1
  have hnM := hM.1.2.1
  have hlay := env.layout
  have hlim : env.stackLimit.toNat + 224 ≤ top.toNat := by omega
  have e176 : (top + 18446744073709551440#64).toNat = top.toNat - 176 := by tn
  have hX := PLift.up (And.intro hM (And.intro hw hN))
  clear hM hw hN
  rv_introT hR
  rv_symT hp stop [84, 192] with [hL, hlim] using [hnw]
  · obtain ⟨-, -, hN⟩ := hX.down
    unfold NxN at hN
    rw [sn_eq (M' := M) (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hR11)]
    omega
  all_goals
    have hb32 := PLift.up hret1_32
    clear hret1_32
    obtain ⟨hM, ⟨w1, w2, w3⟩, hN⟩ := hX.down
    have hV1 : VecT env m1 (top + 18446744073709551440#64) 8 :=
      ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩
    have hV2 : VecT env m1 (top + 18446744073709551464#64) 8 := by
      have h : VecT env m1 (top + 18446744073709551440#64 + 24#64) 8 :=
        ⟨hret1_24, ⟨hret1_25, hret1_26, hret1_27, hret1_28⟩, hret1_29⟩
      rwa [BitVec.add_assoc] at h
    have h22 := hret1_22
    simp only [vecLen, Layouts.Vec.len] at h22
    rw [show top + 18446744073709551440#64 + BitVec.ofNat 64 16 = top + 18446744073709551456#64 by
      rw [BitVec.add_assoc]; rfl] at h22
    obtain ⟨hM1, rd⟩ := hM.call_at slots (by omega) hlim (by tn) hret1_14 (fun a ha => by
      simp only [SretOut, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, e176,
        Layouts.Subspace.byteSize] at ha
      omega) keep1_1 hret1_33 hret1_15
    have rw : ∀ c : Word, ∀ d, c.toNat + d = 2 ^ 64 → 176 < d → d ≤ 224 → m1.getMem (top + c) = M.getMem (top + c) :=
      fun c d hc' hd hd' => rd _ (by rw [BitVec.toNat_add]; omega) fun h => by
        simp only [SretOut, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, e176,
          Layouts.Subspace.byteSize] at h
        rw [BitVec.toNat_add] at h; omega
    have v1 := (rw _ 216 rfl (by omega) (by omega)).trans w1
    have hF := fun (hsl : env.stackLimit.toNat + 224 ≤ top.toNat) => frm_init (regs := regs) hsl hV1 hV2 v1
      ((rw _ 192 rfl (by omega) (by omega)).trans w2) ((rw _ 184 rfl (by omega) (by omega)).trans w3)
    obtain ⟨hM2, n2⟩ := hM1.slot (a := top + 18446744073709551408#64) (v := regs .x16 + 8#64) slots (F := 224) hlim
      (by tn) (by tn)
    obtain ⟨hM3, n3⟩ := hM2.slot (a := top + 18446744073709551416#64) (v := regs .x17) slots (F := 224) hlim
      (by tn) (by tn)
    have hl3 : ((((m1.setMem (top + 18446744073709551408#64) (regs .x16 + 8#64)).setMem
        (top + 18446744073709551416#64) (regs .x17)).getMem (top + 18446744073709551456#64))).toNat =
        (R .x11).toNat + 1 := by
      rw [Transcript.getMem_setMem_off (by decide), Transcript.getMem_setMem_off (by decide)]; exact h22
    have hx := fun c (hc : c ≤ (regs .x13).toNat) => nx_new (c := c) hR11 hc hN hb32.down (by rw [n3, n2]) hl3
    clear hb32
  -- no query: the exit
  · exact hfin _ _ ⟨rfl, hM1, v1⟩
  -- `query_weights.len` queries
  · refine hout (regs .x15).toNat (regs .x15).toNat _ _ ⟨⟨rfl, ?_, rfl, rfl, ?_, Nat.le_refl _, ?_, Nat.le_refl _,
      hM3, hF hlim⟩, hx _ (Nat.le_of_lt (BitVec.lt_def.1 hc_1))⟩
    · simp only [Tactic.rf, Nat.sub_self]
    · exact Nat.pos_of_ne_zero fun h => hc (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
    · exact Nat.le_of_lt (BitVec.lt_def.1 hc_1)
  · exact hfin _ _ ⟨rfl, hM1, v1⟩
  -- `queries.len` queries
  · refine hout (regs .x13).toNat (regs .x13).toNat _ _ ⟨⟨rfl, ?_, rfl, rfl, ?_, Nat.le_refl _, Nat.le_refl _, ?_,
      hM3, hF hlim⟩, hx _ (Nat.le_refl _)⟩
    · simp only [Tactic.rf, Nat.sub_self]
    · exact Nat.pos_of_ne_zero fun h => hc (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
    · exact BitVec.le_def.1 hc_1

set_option rv_sym.heap true in
/-- **`induced_weight` never aborts where the heap holds `iwBudget`**: the prologue, `Err` when
    `point.len ≠ message_log`, else the parts. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needN needA needB needU : Nat} (hnN : 224 + needN ≤ need) (hnA : 224 + needA ≤ need)
    (hnB : 224 + needB ≤ need) (hnU : 224 + needU ≤ need) (hnw : NewW env p L.new.idx needN)
    (hat : AtW env p L.«at».idx needA) (hbm : BaseMulW env p L.baseMul.idx needB)
    (hmul : MulW env p L.mul.idx needU) : specB env p i need := by
  rv_autoT hp stop [2] with [hL, (by omega : env.stackLimit.toNat + 224 ≤ top.toNat)]
  have hfin := fin_ok env p i L hp hk hpre_3 (by omega) hpre_17 hpre_18 hpre_6 hpre_7 (hpre_2 ▸ ⟨hpre_8, hpre_9⟩)
  have hnew := new_okB env p i L hp hL hnN hnw hpre_3 hpre_17 hpre_18 hfin
    fun c => outerB env p i L hp hL hnA hat hpre_3 hpre_17 hpre_18 hpre_10 hpre_11 hpre_12 (c := c) hfin
      fun _ hl _ _ => innerB env p i L hp hL hnB hnU hbm hmul hpre_3 hpre_17 hpre_18 hpre_12 hfin hl
  have hF := PLift.up hpre_13
  clear hpre_10 hpre_11 hpre_12 hfin hpre_13 hpre_14 hpre_15 hpre_16
  rv_symT hp stop [48] with [hL, (by omega : env.stackLimit.toNat + 224 ≤ top.toNat)]
  refine hnew _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  rotate_right
  · have h := hF.down
    unfold Fits iwBudget at h
    unfold NxN
    rw [sn_eq (M' := m) rfl]
    simp (disch := tn) only [Env.next_setMem_stack]
    omega
  all_goals rv_closeT

variable {env : Env}

/-- `PreB` at the heap end `hE = NEXT + iwBudget`: the slot `Owned`, the slices `PlacedS`. -/
theorem preB_lower {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m) (hle : (env.next m).toNat + iwBudget regs m = hE.toNat) :
    PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨hws, has, hos, hq, hw, hpt⟩, hf, hpq, hpw, hpp⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  have hsl : ∀ {a n : Word} {w : Nat}, SliceN env a n w → PlacedS env m a n w → SliceN (env.lowerHeap hE) a n w :=
    fun hs hp => by
      rcases hs with h0 | ⟨hw, ha⟩
      · exact .inl h0
      rcases hp with h0 | hp
      · exact .inl h0
      · exact .inr ⟨Runtime.WinB.InWin.lower hw hp hn hge, ha⟩
  refine ⟨⟨Runtime.WinB.InWin.lower hws (hos.1.imp id fun h => by rw [ht] at h; omega) hn hge, has, hos,
    hsl hq hpq, hsl hw hpw, hsl hpt hpp⟩, ?_, hpq, hpw, hpp⟩
  unfold Fits
  rw [Env.lowerHeap_heapEnd hhE]
  exact Nat.le_of_eq hle

/-- **`induced_weight`'s heap use**: `NEXT` at most `iwBudget` higher (`HoldsT.within`). -/
theorem within {p : Lprog (Op Reg) Reg} {i need : Nat} (h : specB env p i need)
    (hl : ∀ hE, specB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreB env)
      (fun regs m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + iwBudget regs m)
      (SretOut Layouts.ResultE.byteSize) :=
  HoldsT.within (Pre := PreB) (B := iwBudget) h hl fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Whir.InducedWeightB

/-- info: 'Rv64mc.Proof.Whir.InducedWeightB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.InducedWeightB.total
