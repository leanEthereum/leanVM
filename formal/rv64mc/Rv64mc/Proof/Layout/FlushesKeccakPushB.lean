/-
  Rv64mc.Proof.Layout.FlushesKeccakPushB

  `flushes_keccak`'s (187) `reserve` and twelve pushes with no abort: `FlushesKeccakBcF.pResF` and
  `FlushesKeccakPushF`'s parts re-run with `reserve`'s and `col`'s no-abort contracts, each carrying `NEXT` at most
  `2304 + 62 k` above the entry's before push `k` (`PContB`). `reserve` charges `1063` (`rb_eq`: its header
  `(12, B, 0)` and `12` more), each `col` `62`; the stores into the block keep `NEXT` (`push_okB`).

  ## Main definitions

  * `PContB`, `RPreB`, `RPostB`

  ## Main results

  * `push_okB`, `rb_eq`, `res_preB`, `pResB`, `push0B` to `push11B`
-/

import Rv64mc.Proof.Layout.FlushesKeccakBudB
import Rv64mc.Proof.Runtime.ReserveB

namespace Rv64mc.Proof.Layout.FlushesKeccakPushB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.SavedT (MemOk)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub)
open Rv64mc.Proof.Layout.FlushesInBuild (FlIn)
open Rv64mc.Proof.Layout.FlushesKeccakBaseT
open Rv64mc.Proof.Layout.FlushesKeccakPushT
open Rv64mc.Proof.Layout.FlushesKeccakMidT
open Rv64mc.Proof.Layout.FlushesKeccakVals
open Rv64mc.Proof.Layout.FlushesKeccakPushF
open Rv64mc.Proof.Layout.FlushesKeccakBcF (res_keep)
open Rv64mc.Proof.Layout.FlushesKeccakBudB (kT fitPre)
open Rv64mc.Proof.Layout.BytecodeB (ColAB)
open Rv64mc.Gen.Verifier.Layout.FlushesKeccak (Link tmpl)

variable {env : Env}

/-- **One push, with values and its heap use**: `push_okF`, and the stores into the block keep `NEXT`. -/
theorem push_okB {m M m1 : MachineState} {top ret B a0 a8 a16 : Word} {regs R' : Reg → Word} {N k : Nat}
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hlim : env.stackLimit.toNat + 1248 ≤ top.toNat) (hP : PMemF env top ret regs m B N k M) (hk : k < 12)
    (eB0 : a0.toNat = B.toNat + 24 * k) (eB8 : a8.toNat = B.toNat + 24 * k + 8)
    (eB16 : a16.toNat = B.toNat + 24 * k + 16)
    (hf : env.Frame (top + 18446744073709550368#64) (Term.Out R' M) M m1)
    (r10 : R' .x10 = top + 18446744073709551296#64)
    (e : FormIn (env.next M) (env.next m1) m1 (top + 18446744073709551296#64) (Model.colRust (k + 2) 0))
    (a : TermAlT.FormAl m1 (top + 18446744073709551296#64)) (hst : env.Static m1) (hc : m1.code = M.code)
    (hN : (env.next M).toNat ≤ (env.next m).toNat + (2304 + 62 * k))
    (hb : (env.next m1).toNat ≤ (env.next M).toNat + 62) :
    PMemF env top ret regs m B N (k + 1) (cp3 m1 top a0 a8 a16) ∧
      (env.next (cp3 m1 top a0 a8 a16)).toNat ≤ (env.next m).toNat + (2304 + 62 * (k + 1)) := by
  refine ⟨push_okF hW h16 hlim hP hk eB0 eB8 eB16 hf r10 e a hst hc, ?_⟩
  obtain ⟨⟨hM, -, -, -, hmB, -, hBn, -⟩, -, -⟩ := hP
  have hlay := env.layout
  have htl := hW.top_le
  have hE := hW.heapEnd_le
  have hgm := hW.next_ge
  have hx := hM.1.2.1
  have n1 := hf.1
  have x1 := hf.2.1
  have hn2 : env.next (cp3 m1 top a0 a8 a16) = env.next m1 := by
    exact cp3_get eB0 eB8 eB16 (.inr (by omega))
  rw [hn2]
  omega

/-- **What a push part continues with, with values and `NEXT` at most `2304 + 62 k` above the entry's.** -/
def PContB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word)
    (rest : List Frame) (regs : Reg → Word) (m : MachineState) (B : Word) (N k : Nat) (x8 : Word) (pc : Nat)
    (E : (Reg → Word) → Prop) : Prop :=
  ∀ R M, R .x2 = top + 18446744073709550368#64 → R .x9 = B → R .x8 = x8 → E R →
    PMemF env top ret regs m B N k M → (env.next M).toNat ≤ (env.next m).toNat + (2304 + 62 * k) →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, R, M⟩

/-! ## `reserve` -/

/-- `reserve`'s no-abort precondition, sealed so that the executor leaves it as one goal. -/
@[irreducible] def RPreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  Runtime.ReserveB.ReservePreB env 8 24 regs m

/-- `reserve`'s no-abort postcondition and heap use, sealed so that the executor keeps them as one hypothesis. -/
@[irreducible] def RPostB (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  Runtime.ReserveB.ReservePostB env 24 regs m r' m' ∧
    (env.next m').toNat ≤ (env.next m).toNat + Runtime.ReserveB.reserveBudget 24 regs m

/-- **`reserve`'s budget** on the header `(12, B, 0)` and `12` more: `1063`. -/
theorem rb_eq {m M : MachineState} {top ret B : Word} {regs R' : Reg → Word} {N : Nat} (hW : Windows env top m)
    (hlim : env.stackLimit.toNat + 1248 ≤ top.toNat) (hA : AMem env top ret regs m B N M)
    (r10 : R' .x10 = top + 18446744073709551488#64) (r11 : R' .x11 = 12#64) :
    Runtime.ReserveB.reserveBudget 24 R' (hdr M top B) = 1063 := by
  obtain ⟨-, -, -, w0, -, w16⟩ := hdr_ok hW hlim hA
  obtain ⟨-, -, v0, -, v16⟩ := Runtime.SavedT.hdr_at top 18446744073709551488#64 (hdr M top B)
  have e16 : (18446744073709551488#64 : Word) + 16#64 = 18446744073709551504#64 := rfl
  rw [e16] at v16
  unfold Runtime.ReserveB.reserveBudget
  rw [r10, r11, v0, v16, w0, w16]
  rfl

/-- **`reserve`'s no-abort precondition** on the header `(12, B, 0)`. -/
theorem res_preB {m M : MachineState} {top ret B : Word} {regs R' : Reg → Word} {N : Nat} (hW : Windows env top m)
    (hlim : env.stackLimit.toNat + 1248 ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hA : AMem env top ret regs m B N M)
    (r2 : R' .x2 = top + 18446744073709550368#64) (r10 : R' .x10 = top + 18446744073709551488#64)
    (r11 : R' .x11 = 12#64) (hF : (env.next M).toNat + 1063 ≤ env.heapEnd.toNat) : RPreB env R' (hdr M top B) := by
  have h := res_pre hW hlim h16 hA r2 r10
  have hb := rb_eq hW hlim hA r10 r11
  obtain ⟨-, -, n3, -⟩ := hdr_ok hW hlim hA
  unfold RPre at h
  unfold RPreB Runtime.ReserveB.ReservePreB Fits
  refine ⟨h.1, h.2, ?_, by rw [hb, n3]; exact hF⟩
  unfold Runtime.ReserveB.reserveBudget at hb
  omega

/-- **After `reserve`**: its total post, and `NEXT` at most `1063` higher. -/
theorem res_postB {m M m1 : MachineState} {top ret B : Word} {regs R' r1 : Reg → Word} {N : Nat}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 1248 ≤ top.toNat) (hA : AMem env top ret regs m B N M)
    (h : RPostB env R' (hdr M top B) r1 m1) (r10 : R' .x10 = top + 18446744073709551488#64)
    (r11 : R' .x11 = 12#64) :
    RPost env R' (hdr M top B) r1 m1 ∧ (env.next m1).toNat ≤ (env.next M).toNat + 1063 := by
  unfold RPostB Runtime.ReserveB.ReservePostB at h
  obtain ⟨⟨hv1, hv2, -⟩, hb⟩ := h
  rw [rb_eq hW hlim hA r10 r11, (hdr_ok hW hlim hA).2.2.1] at hb
  unfold RPost
  exact ⟨⟨hv1, hv2⟩, hb⟩

set_option rv_sym.heap true in
/-- **From label 29** (pc 59) with no abort: `FlushesKeccakBcF.pResF`, `reserve` charging `1063`. -/
theorem pResB {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needR : Nat} (hnR : 1248 + needR ≤ need)
    (hres : HoldsT env p L.reserve.idx needR (RPreB env) (RPostB env) GrowOut)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {bc : Nat} (hfit : (env.next m).toNat + kT bc ≤ env.heapEnd.toNat) {B : Word} {N : Nat}
    (hk : PContB env p i Q ret top rest regs m B N 0 0#64 79 (fun _ => True)) :
    ∀ R M, R .x2 = top + 18446744073709550368#64 → R .x10 = B → AMem env top ret regs m B N M →
      FlIn env N M (top + 18446744073709550416#64) fl0 → (env.next M).toNat ≤ (env.next m).toNat + 1241 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 59, ret, top⟩ :: rest, R, M⟩ := by
  intro R M r2 r10 hA hfl hN
  subst r10
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hA.1.2.1 hA.1.1.1
  obtain ⟨-, A3, -⟩ := hdr_ok hW hlim hA
  have hF : (env.next M).toNat + 1063 ≤ env.heapEnd.toNat := fitPre hN (by omega) hfit
  replace hA : True → AMem env top ret regs m (R .x10) N M := fun _ => hA
  replace A3 : True → MemOk env top Tactic.F cs (vs ret regs) m (hdr M top (R .x10)) := fun _ => A3
  replace hfl : True → FlIn env N M (top + 18446744073709550416#64) fl0 := fun _ => hfl
  replace hN : True → (env.next M).toNat ≤ (env.next m).toNat + 1241 := fun _ => hN
  clear hfit
  rv_introT r2
  rv_symT hp stop [79] with [hL, hnR] using [hres]
  all_goals try first
    | exact (A3 trivial).2.2.1
    | exact res_preB hW hlim h16 (hA trivial) rfl rfl rfl hF
  obtain ⟨hv, hb⟩ := res_postB hW hlim (hA trivial) hret1_16 rfl rfl
  obtain ⟨hP, e9, e8⟩ := res_post hW hlim h16 (hA trivial) rfl rfl hret1_14 hret1_15 hv hret1_17
  refine hk _ _ (by rw [Tactic.rf_get_x2]) (by rw [Tactic.rf_get_x9]; exact e9) (by rw [Tactic.rf_get_x8]; exact e8)
    trivial ⟨hP, ?_, fun j hj => absurd hj (Nat.not_lt_zero _)⟩ (by have := hN trivial; omega)
  exact (hfl trivial).keep (res_keep hW hlim (hA trivial) rfl hret1_14).1 (res_keep hW hlim (hA trivial) rfl hret1_14).2

/-! ## The pushes -/

set_option rv_sym.heap true in
/-- **Push 0** with no abort: `FlushesKeccakPushF.push0F`, `col` charging `62`. -/
theorem push0B {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnC : 1248 + needC ≤ need) (hcol : ColAB env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {bc : Nat} (hfit : (env.next m).toNat + kT bc ≤ env.heapEnd.toNat) {B : Word} {N : Nat}
    (hk : PContB env p i Q ret top rest regs m B N 1 0#64 109
      (fun _ => True)) :
    PContB env p i Q ret top rest regs m B N 0 0#64 79 (fun _ => True) := by
  intro R M r2 r9 r8 _ hP hN
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hP.1.1.2.1 hP.1.1.1.1
  obtain ⟨hb1, hb2, hb3⟩ := pmem_heap hW hP.1
  have hB := pmem_heap hW hP.1
  rw [← r9] at hB
  obtain ⟨hB1, hB2, hB3⟩ := hB
  have hz : R .x9 + (R .x8 <<< 4 + R .x8 <<< 3) = R .x9 := by rw [r8]; exact BitVec.add_zero _
  have hF : (env.next M).toNat + 62 ≤ env.heapEnd.toNat := fitPre hN (by omega) hfit
  replace hP : True → PMemF env top ret regs m B N 0 M := fun _ => hP
  replace hN : True → (env.next M).toNat ≤ (env.next m).toNat + (2304 + 62 * 0) := fun _ => hN
  clear hfit
  rv_introT r2
  rv_symT hp stop [109] with [hL, hnC] using [hcol]
  all_goals try exact (hP trivial).1.1.2.2.1
  rw [hz]
  refine hk _ _ (by rw [Tactic.rf_get_x2]) (by rw [Tactic.rf_get_x9, r9]) (by rw [Tactic.rf_get_x8, r8])
    trivial ?_ ?_
  all_goals rw [r9]
  all_goals first
    | exact (push_okB (a0 := B) (a8 := B + 8#64) (a16 := B + 16#64) hW h16 hlim (hP trivial) (by omega)
        (by omega) (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) hret1_14 rfl
        hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_20 (hN trivial) hret1_19).1
    | exact (push_okB (a0 := B) (a8 := B + 8#64) (a16 := B + 16#64) hW h16 hlim (hP trivial) (by omega)
        (by omega) (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) hret1_14 rfl
        hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_20 (hN trivial) hret1_19).2

set_option rv_sym.heap true in
/-- **Push 1** with no abort: `FlushesKeccakPushF.push1F`, `col` charging `62`. -/
theorem push1B {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnC : 1248 + needC ≤ need) (hcol : ColAB env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {bc : Nat} (hfit : (env.next m).toNat + kT bc ≤ env.heapEnd.toNat) {B : Word} {N : Nat}
    (hk : PContB env p i Q ret top rest regs m B N 2 0#64 131
      (fun _ => True)) :
    PContB env p i Q ret top rest regs m B N 1 0#64 109 (fun _ => True) := by
  intro R M r2 r9 r8 _ hP hN
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hP.1.1.2.1 hP.1.1.1.1
  obtain ⟨hb1, hb2, hb3⟩ := pmem_heap hW hP.1
  have hB := pmem_heap hW hP.1
  rw [← r9] at hB
  obtain ⟨hB1, hB2, hB3⟩ := hB
  have hF : (env.next M).toNat + 62 ≤ env.heapEnd.toNat := fitPre hN (by omega) hfit
  replace hP : True → PMemF env top ret regs m B N 1 M := fun _ => hP
  replace hN : True → (env.next M).toNat ≤ (env.next m).toNat + (2304 + 62 * 1) := fun _ => hN
  clear hfit
  rv_introT r2
  rv_symT hp stop [131] with [hL, hnC] using [hcol]
  all_goals try exact (hP trivial).1.1.2.2.1
  refine hk _ _ (by rw [Tactic.rf_get_x2]) (by rw [Tactic.rf_get_x9, r9]) (by rw [Tactic.rf_get_x8, r8])
    trivial ?_ ?_
  all_goals rw [r9]
  all_goals first
    | exact (push_okB (a0 := B + 24#64) (a8 := B + 32#64) (a16 := B + 40#64) hW h16 hlim (hP trivial) (by omega)
        (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) hret1_14 rfl
        hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_20 (hN trivial) hret1_19).1
    | exact (push_okB (a0 := B + 24#64) (a8 := B + 32#64) (a16 := B + 40#64) hW h16 hlim (hP trivial) (by omega)
        (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) hret1_14 rfl
        hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_20 (hN trivial) hret1_19).2

set_option rv_sym.heap true in
/-- **Push 2** with no abort: `FlushesKeccakPushF.push2F`, `col` charging `62`. -/
theorem push2B {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnC : 1248 + needC ≤ need) (hcol : ColAB env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {bc : Nat} (hfit : (env.next m).toNat + kT bc ≤ env.heapEnd.toNat) {B : Word} {N : Nat}
    (hk : PContB env p i Q ret top rest regs m B N 3 0#64 153
      (fun _ => True)) :
    PContB env p i Q ret top rest regs m B N 2 0#64 131 (fun _ => True) := by
  intro R M r2 r9 r8 _ hP hN
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hP.1.1.2.1 hP.1.1.1.1
  obtain ⟨hb1, hb2, hb3⟩ := pmem_heap hW hP.1
  have hB := pmem_heap hW hP.1
  rw [← r9] at hB
  obtain ⟨hB1, hB2, hB3⟩ := hB
  have hF : (env.next M).toNat + 62 ≤ env.heapEnd.toNat := fitPre hN (by omega) hfit
  replace hP : True → PMemF env top ret regs m B N 2 M := fun _ => hP
  replace hN : True → (env.next M).toNat ≤ (env.next m).toNat + (2304 + 62 * 2) := fun _ => hN
  clear hfit
  rv_introT r2
  rv_symT hp stop [153] with [hL, hnC] using [hcol]
  all_goals try exact (hP trivial).1.1.2.2.1
  refine hk _ _ (by rw [Tactic.rf_get_x2]) (by rw [Tactic.rf_get_x9, r9]) (by rw [Tactic.rf_get_x8, r8])
    trivial ?_ ?_
  all_goals rw [r9]
  all_goals first
    | exact (push_okB (a0 := B + 48#64) (a8 := B + 56#64) (a16 := B + 64#64) hW h16 hlim (hP trivial) (by omega)
        (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) hret1_14 rfl
        hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_20 (hN trivial) hret1_19).1
    | exact (push_okB (a0 := B + 48#64) (a8 := B + 56#64) (a16 := B + 64#64) hW h16 hlim (hP trivial) (by omega)
        (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) hret1_14 rfl
        hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_20 (hN trivial) hret1_19).2

set_option rv_sym.heap true in
/-- **Push 3** with no abort: `FlushesKeccakPushF.push3F`, `col` charging `62`. -/
theorem push3B {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnC : 1248 + needC ≤ need) (hcol : ColAB env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {bc : Nat} (hfit : (env.next m).toNat + kT bc ≤ env.heapEnd.toNat) {B : Word} {N : Nat}
    (hk : PContB env p i Q ret top rest regs m B N 4 0#64 175
      (fun _ => True)) :
    PContB env p i Q ret top rest regs m B N 3 0#64 153 (fun _ => True) := by
  intro R M r2 r9 r8 _ hP hN
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hP.1.1.2.1 hP.1.1.1.1
  obtain ⟨hb1, hb2, hb3⟩ := pmem_heap hW hP.1
  have hB := pmem_heap hW hP.1
  rw [← r9] at hB
  obtain ⟨hB1, hB2, hB3⟩ := hB
  have hF : (env.next M).toNat + 62 ≤ env.heapEnd.toNat := fitPre hN (by omega) hfit
  replace hP : True → PMemF env top ret regs m B N 3 M := fun _ => hP
  replace hN : True → (env.next M).toNat ≤ (env.next m).toNat + (2304 + 62 * 3) := fun _ => hN
  clear hfit
  rv_introT r2
  rv_symT hp stop [175] with [hL, hnC] using [hcol]
  all_goals try exact (hP trivial).1.1.2.2.1
  refine hk _ _ (by rw [Tactic.rf_get_x2]) (by rw [Tactic.rf_get_x9, r9]) (by rw [Tactic.rf_get_x8, r8])
    trivial ?_ ?_
  all_goals rw [r9]
  all_goals first
    | exact (push_okB (a0 := B + 72#64) (a8 := B + 80#64) (a16 := B + 88#64) hW h16 hlim (hP trivial) (by omega)
        (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) hret1_14 rfl
        hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_20 (hN trivial) hret1_19).1
    | exact (push_okB (a0 := B + 72#64) (a8 := B + 80#64) (a16 := B + 88#64) hW h16 hlim (hP trivial) (by omega)
        (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) hret1_14 rfl
        hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_20 (hN trivial) hret1_19).2

set_option rv_sym.heap true in
/-- **Push 4** with no abort: `FlushesKeccakPushF.push4F`, `col` charging `62`. -/
theorem push4B {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnC : 1248 + needC ≤ need) (hcol : ColAB env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {bc : Nat} (hfit : (env.next m).toNat + kT bc ≤ env.heapEnd.toNat) {B : Word} {N : Nat}
    (hk : PContB env p i Q ret top rest regs m B N 5 0#64 197
      (fun _ => True)) :
    PContB env p i Q ret top rest regs m B N 4 0#64 175 (fun _ => True) := by
  intro R M r2 r9 r8 _ hP hN
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hP.1.1.2.1 hP.1.1.1.1
  obtain ⟨hb1, hb2, hb3⟩ := pmem_heap hW hP.1
  have hB := pmem_heap hW hP.1
  rw [← r9] at hB
  obtain ⟨hB1, hB2, hB3⟩ := hB
  have hF : (env.next M).toNat + 62 ≤ env.heapEnd.toNat := fitPre hN (by omega) hfit
  replace hP : True → PMemF env top ret regs m B N 4 M := fun _ => hP
  replace hN : True → (env.next M).toNat ≤ (env.next m).toNat + (2304 + 62 * 4) := fun _ => hN
  clear hfit
  rv_introT r2
  rv_symT hp stop [197] with [hL, hnC] using [hcol]
  all_goals try exact (hP trivial).1.1.2.2.1
  refine hk _ _ (by rw [Tactic.rf_get_x2]) (by rw [Tactic.rf_get_x9, r9]) (by rw [Tactic.rf_get_x8, r8])
    trivial ?_ ?_
  all_goals rw [r9]
  all_goals first
    | exact (push_okB (a0 := B + 96#64) (a8 := B + 104#64) (a16 := B + 112#64) hW h16 hlim (hP trivial) (by omega)
        (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) hret1_14 rfl
        hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_20 (hN trivial) hret1_19).1
    | exact (push_okB (a0 := B + 96#64) (a8 := B + 104#64) (a16 := B + 112#64) hW h16 hlim (hP trivial) (by omega)
        (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) hret1_14 rfl
        hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_20 (hN trivial) hret1_19).2

set_option rv_sym.heap true in
/-- **Push 5** with no abort: `FlushesKeccakPushF.push5F`, `col` charging `62`. -/
theorem push5B {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnC : 1248 + needC ≤ need) (hcol : ColAB env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {bc : Nat} (hfit : (env.next m).toNat + kT bc ≤ env.heapEnd.toNat) {B : Word} {N : Nat}
    (hk : PContB env p i Q ret top rest regs m B N 6 0#64 219
      (fun _ => True)) :
    PContB env p i Q ret top rest regs m B N 5 0#64 197 (fun _ => True) := by
  intro R M r2 r9 r8 _ hP hN
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hP.1.1.2.1 hP.1.1.1.1
  obtain ⟨hb1, hb2, hb3⟩ := pmem_heap hW hP.1
  have hB := pmem_heap hW hP.1
  rw [← r9] at hB
  obtain ⟨hB1, hB2, hB3⟩ := hB
  have hF : (env.next M).toNat + 62 ≤ env.heapEnd.toNat := fitPre hN (by omega) hfit
  replace hP : True → PMemF env top ret regs m B N 5 M := fun _ => hP
  replace hN : True → (env.next M).toNat ≤ (env.next m).toNat + (2304 + 62 * 5) := fun _ => hN
  clear hfit
  rv_introT r2
  rv_symT hp stop [219] with [hL, hnC] using [hcol]
  all_goals try exact (hP trivial).1.1.2.2.1
  refine hk _ _ (by rw [Tactic.rf_get_x2]) (by rw [Tactic.rf_get_x9, r9]) (by rw [Tactic.rf_get_x8, r8])
    trivial ?_ ?_
  all_goals rw [r9]
  all_goals first
    | exact (push_okB (a0 := B + 120#64) (a8 := B + 128#64) (a16 := B + 136#64) hW h16 hlim (hP trivial) (by omega)
        (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) hret1_14 rfl
        hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_20 (hN trivial) hret1_19).1
    | exact (push_okB (a0 := B + 120#64) (a8 := B + 128#64) (a16 := B + 136#64) hW h16 hlim (hP trivial) (by omega)
        (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) hret1_14 rfl
        hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_20 (hN trivial) hret1_19).2

set_option rv_sym.heap true in
/-- **Push 6** with no abort: `FlushesKeccakPushF.push6F`, `col` charging `62`. -/
theorem push6B {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnC : 1248 + needC ≤ need) (hcol : ColAB env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {bc : Nat} (hfit : (env.next m).toNat + kT bc ≤ env.heapEnd.toNat) {B : Word} {N : Nat}
    (hk : PContB env p i Q ret top rest regs m B N 7 0#64 241
      (fun _ => True)) :
    PContB env p i Q ret top rest regs m B N 6 0#64 219 (fun _ => True) := by
  intro R M r2 r9 r8 _ hP hN
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hP.1.1.2.1 hP.1.1.1.1
  obtain ⟨hb1, hb2, hb3⟩ := pmem_heap hW hP.1
  have hB := pmem_heap hW hP.1
  rw [← r9] at hB
  obtain ⟨hB1, hB2, hB3⟩ := hB
  have hF : (env.next M).toNat + 62 ≤ env.heapEnd.toNat := fitPre hN (by omega) hfit
  replace hP : True → PMemF env top ret regs m B N 6 M := fun _ => hP
  replace hN : True → (env.next M).toNat ≤ (env.next m).toNat + (2304 + 62 * 6) := fun _ => hN
  clear hfit
  rv_introT r2
  rv_symT hp stop [241] with [hL, hnC] using [hcol]
  all_goals try exact (hP trivial).1.1.2.2.1
  refine hk _ _ (by rw [Tactic.rf_get_x2]) (by rw [Tactic.rf_get_x9, r9]) (by rw [Tactic.rf_get_x8, r8])
    trivial ?_ ?_
  all_goals rw [r9]
  all_goals first
    | exact (push_okB (a0 := B + 144#64) (a8 := B + 152#64) (a16 := B + 160#64) hW h16 hlim (hP trivial) (by omega)
        (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) hret1_14 rfl
        hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_20 (hN trivial) hret1_19).1
    | exact (push_okB (a0 := B + 144#64) (a8 := B + 152#64) (a16 := B + 160#64) hW h16 hlim (hP trivial) (by omega)
        (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) hret1_14 rfl
        hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_20 (hN trivial) hret1_19).2

set_option rv_sym.heap true in
/-- **Push 7** with no abort: `FlushesKeccakPushF.push7F`, `col` charging `62`. -/
theorem push7B {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnC : 1248 + needC ≤ need) (hcol : ColAB env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {bc : Nat} (hfit : (env.next m).toNat + kT bc ≤ env.heapEnd.toNat) {B : Word} {N : Nat}
    (hk : PContB env p i Q ret top rest regs m B N 8 0#64 263
      (fun _ => True)) :
    PContB env p i Q ret top rest regs m B N 7 0#64 241 (fun _ => True) := by
  intro R M r2 r9 r8 _ hP hN
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hP.1.1.2.1 hP.1.1.1.1
  obtain ⟨hb1, hb2, hb3⟩ := pmem_heap hW hP.1
  have hB := pmem_heap hW hP.1
  rw [← r9] at hB
  obtain ⟨hB1, hB2, hB3⟩ := hB
  have hF : (env.next M).toNat + 62 ≤ env.heapEnd.toNat := fitPre hN (by omega) hfit
  replace hP : True → PMemF env top ret regs m B N 7 M := fun _ => hP
  replace hN : True → (env.next M).toNat ≤ (env.next m).toNat + (2304 + 62 * 7) := fun _ => hN
  clear hfit
  rv_introT r2
  rv_symT hp stop [263] with [hL, hnC] using [hcol]
  all_goals try exact (hP trivial).1.1.2.2.1
  refine hk _ _ (by rw [Tactic.rf_get_x2]) (by rw [Tactic.rf_get_x9, r9]) (by rw [Tactic.rf_get_x8, r8])
    trivial ?_ ?_
  all_goals rw [r9]
  all_goals first
    | exact (push_okB (a0 := B + 168#64) (a8 := B + 176#64) (a16 := B + 184#64) hW h16 hlim (hP trivial) (by omega)
        (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) hret1_14 rfl
        hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_20 (hN trivial) hret1_19).1
    | exact (push_okB (a0 := B + 168#64) (a8 := B + 176#64) (a16 := B + 184#64) hW h16 hlim (hP trivial) (by omega)
        (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) hret1_14 rfl
        hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_20 (hN trivial) hret1_19).2

set_option rv_sym.heap true in
/-- **Push 8** with no abort: `FlushesKeccakPushF.push8F`, `col` charging `62`. -/
theorem push8B {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnC : 1248 + needC ≤ need) (hcol : ColAB env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {bc : Nat} (hfit : (env.next m).toNat + kT bc ≤ env.heapEnd.toNat) {B : Word} {N : Nat}
    (hk : PContB env p i Q ret top rest regs m B N 9 0#64 287
      (fun R => R .x18 = 10#64)) :
    PContB env p i Q ret top rest regs m B N 8 0#64 263 (fun _ => True) := by
  intro R M r2 r9 r8 _ hP hN
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hP.1.1.2.1 hP.1.1.1.1
  obtain ⟨hb1, hb2, hb3⟩ := pmem_heap hW hP.1
  have hB := pmem_heap hW hP.1
  rw [← r9] at hB
  obtain ⟨hB1, hB2, hB3⟩ := hB
  have hF : (env.next M).toNat + 62 ≤ env.heapEnd.toNat := fitPre hN (by omega) hfit
  replace hP : True → PMemF env top ret regs m B N 8 M := fun _ => hP
  replace hN : True → (env.next M).toNat ≤ (env.next m).toNat + (2304 + 62 * 8) := fun _ => hN
  clear hfit
  rv_introT r2
  rv_symT hp stop [287] with [hL, hnC] using [hcol]
  all_goals try exact (hP trivial).1.1.2.2.1
  refine hk _ _ (by rw [Tactic.rf_get_x2]) (by rw [Tactic.rf_get_x9, r9]) (by rw [Tactic.rf_get_x8, r8])
    (by beta_reduce; rw [Tactic.rf_get_x18]) ?_ ?_
  all_goals rw [r9]
  all_goals first
    | exact (push_okB (a0 := B + 192#64) (a8 := B + 200#64) (a16 := B + 208#64) hW h16 hlim (hP trivial) (by omega)
        (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) hret1_14 rfl
        hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_20 (hN trivial) hret1_19).1
    | exact (push_okB (a0 := B + 192#64) (a8 := B + 200#64) (a16 := B + 208#64) hW h16 hlim (hP trivial) (by omega)
        (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) hret1_14 rfl
        hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_20 (hN trivial) hret1_19).2

set_option rv_sym.heap true in
/-- **Push 9** with no abort: `FlushesKeccakPushF.push9F`, `col` charging `62`. -/
theorem push9B {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnC : 1248 + needC ≤ need) (hcol : ColAB env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {bc : Nat} (hfit : (env.next m).toNat + kT bc ≤ env.heapEnd.toNat) {B : Word} {N : Nat}
    (hk : PContB env p i Q ret top rest regs m B N 10 0#64 311
      (fun R => R .x18 = 10#64 ∧ R .x19 = 11#64)) :
    PContB env p i Q ret top rest regs m B N 9 0#64 287 (fun R => R .x18 = 10#64) := by
  intro R M r2 r9 r8 hE hP hN
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hP.1.1.2.1 hP.1.1.1.1
  obtain ⟨hb1, hb2, hb3⟩ := pmem_heap hW hP.1
  have hB := pmem_heap hW hP.1
  rw [← r9] at hB
  obtain ⟨hB1, hB2, hB3⟩ := hB
  have hF : (env.next M).toNat + 62 ≤ env.heapEnd.toNat := fitPre hN (by omega) hfit
  replace hP : True → PMemF env top ret regs m B N 9 M := fun _ => hP
  replace hN : True → (env.next M).toNat ≤ (env.next m).toNat + (2304 + 62 * 9) := fun _ => hN
  clear hfit
  have hR := And.intro r2 hE
  rv_introT hR
  rv_symT hp stop [311] with [hL, hnC] using [hcol]
  all_goals try exact (hP trivial).1.1.2.2.1
  refine hk _ _ (by rw [Tactic.rf_get_x2]) (by rw [Tactic.rf_get_x9, r9]) (by rw [Tactic.rf_get_x8, r8])
    (by beta_reduce; exact ⟨by rw [Tactic.rf_get_x18], by rw [Tactic.rf_get_x19]⟩) ?_ ?_
  all_goals rw [r9]
  all_goals first
    | exact (push_okB (a0 := B + 216#64) (a8 := B + 224#64) (a16 := B + 232#64) hW h16 hlim (hP trivial) (by omega)
        (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) hret1_14 rfl
        hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_20 (hN trivial) hret1_19).1
    | exact (push_okB (a0 := B + 216#64) (a8 := B + 224#64) (a16 := B + 232#64) hW h16 hlim (hP trivial) (by omega)
        (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) hret1_14 rfl
        hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_20 (hN trivial) hret1_19).2

set_option rv_sym.heap true in
/-- **Push 10** with no abort: `FlushesKeccakPushF.push10F`, `col` charging `62`. -/
theorem push10B {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnC : 1248 + needC ≤ need) (hcol : ColAB env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {bc : Nat} (hfit : (env.next m).toNat + kT bc ≤ env.heapEnd.toNat) {B : Word} {N : Nat}
    (hk : PContB env p i Q ret top rest regs m B N 11 0#64 333
      (fun R => R .x18 = 10#64 ∧ R .x19 = 11#64)) :
    PContB env p i Q ret top rest regs m B N 10 0#64 311 (fun R => R .x18 = 10#64 ∧ R .x19 = 11#64) := by
  intro R M r2 r9 r8 hE hP hN
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hP.1.1.2.1 hP.1.1.1.1
  obtain ⟨hb1, hb2, hb3⟩ := pmem_heap hW hP.1
  have hB := pmem_heap hW hP.1
  rw [← r9] at hB
  obtain ⟨hB1, hB2, hB3⟩ := hB
  have hF : (env.next M).toNat + 62 ≤ env.heapEnd.toNat := fitPre hN (by omega) hfit
  replace hP : True → PMemF env top ret regs m B N 10 M := fun _ => hP
  replace hN : True → (env.next M).toNat ≤ (env.next m).toNat + (2304 + 62 * 10) := fun _ => hN
  clear hfit
  have hR := And.intro r2 hE
  rv_introT hR
  rv_symT hp stop [333] with [hL, hnC] using [hcol]
  all_goals try exact (hP trivial).1.1.2.2.1
  refine hk _ _ (by rw [Tactic.rf_get_x2]) (by rw [Tactic.rf_get_x9, r9]) (by rw [Tactic.rf_get_x8, r8])
    (by beta_reduce; exact ⟨by rw [Tactic.rf_get_x18], by rw [Tactic.rf_get_x19]⟩) ?_ ?_
  all_goals rw [r9]
  all_goals first
    | exact (push_okB (a0 := B + 240#64) (a8 := B + 248#64) (a16 := B + 256#64) hW h16 hlim (hP trivial) (by omega)
        (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) hret1_14 rfl
        hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_20 (hN trivial) hret1_19).1
    | exact (push_okB (a0 := B + 240#64) (a8 := B + 248#64) (a16 := B + 256#64) hW h16 hlim (hP trivial) (by omega)
        (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) hret1_14 rfl
        hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_20 (hN trivial) hret1_19).2

set_option rv_sym.heap true in
/-- **Push 11** with no abort: `FlushesKeccakPushF.push11F`, `col` charging `62`. -/
theorem push11B {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnC : 1248 + needC ≤ need) (hcol : ColAB env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {bc : Nat} (hfit : (env.next m).toNat + kT bc ≤ env.heapEnd.toNat) {B : Word} {N : Nat}
    (hk : PContB env p i Q ret top rest regs m B N 12 12#64 359
      (fun R => R .x22 = 13#64 ∧ R .x18 = 10#64 ∧ R .x19 = 11#64)) :
    PContB env p i Q ret top rest regs m B N 11 0#64 333 (fun R => R .x18 = 10#64 ∧ R .x19 = 11#64) := by
  intro R M r2 r9 r8 hE hP hN
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hP.1.1.2.1 hP.1.1.1.1
  obtain ⟨hb1, hb2, hb3⟩ := pmem_heap hW hP.1
  have hB := pmem_heap hW hP.1
  rw [← r9] at hB
  obtain ⟨hB1, hB2, hB3⟩ := hB
  have hF : (env.next M).toNat + 62 ≤ env.heapEnd.toNat := fitPre hN (by omega) hfit
  replace hP : True → PMemF env top ret regs m B N 11 M := fun _ => hP
  replace hN : True → (env.next M).toNat ≤ (env.next m).toNat + (2304 + 62 * 11) := fun _ => hN
  clear hfit
  have hR := And.intro r2 hE
  rv_introT hR
  rv_symT hp stop [359] with [hL, hnC] using [hcol]
  all_goals try exact (hP trivial).1.1.2.2.1
  refine hk _ _ (by rw [Tactic.rf_get_x2]) (by rw [Tactic.rf_get_x9, r9]) (by rw [Tactic.rf_get_x8, r8]; rfl)
    (by beta_reduce; exact ⟨by rw [Tactic.rf_get_x22], by rw [Tactic.rf_get_x18],
      by rw [Tactic.rf_get_x19]⟩) ?_ ?_
  all_goals rw [r9]
  all_goals first
    | exact (push_okB (a0 := B + 264#64) (a8 := B + 272#64) (a16 := B + 280#64) hW h16 hlim (hP trivial) (by omega)
        (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) hret1_14 rfl
        hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_20 (hN trivial) hret1_19).1
    | exact (push_okB (a0 := B + 264#64) (a8 := B + 272#64) (a16 := B + 280#64) hW h16 hlim (hP trivial) (by omega)
        (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) hret1_14 rfl
        hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_20 (hN trivial) hret1_19).2

end Rv64mc.Proof.Layout.FlushesKeccakPushB
