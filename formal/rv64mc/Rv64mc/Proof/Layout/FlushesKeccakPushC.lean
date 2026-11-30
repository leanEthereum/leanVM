/-
  Rv64mc.Proof.Layout.FlushesKeccakPushC

  `flushes_keccak`'s (187) `reserve` and twelve pushes with no abort under the additive budget `kTC bc`
  (`FlushesKeccakBudC`): `FlushesKeccakPushB`'s `pResB` and `push0B` to `push11B` re-run with `hfit` over `kTC bc` in
  place of `kT bc` (each reads it only for its call's `Fits`, through `fitPreC`).

  ## Main results

  * `pResC`, `push0C` to `push11C`
-/

import Rv64mc.Proof.Layout.FlushesKeccakPushB
import Rv64mc.Proof.Layout.FlushesKeccakBudC

namespace Rv64mc.Proof.Layout.FlushesKeccakPushC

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
open Rv64mc.Proof.Layout.FlushesKeccakBudC (kTC fitPreC)
open Rv64mc.Proof.Layout.FlushesKeccakPushB
open Rv64mc.Proof.Layout.BytecodeB (ColAB)
open Rv64mc.Gen.Verifier.Layout.FlushesKeccak (Link tmpl)

variable {env : Env}

set_option rv_sym.heap true in
/-- **From label 29** (pc 59) with no abort: `FlushesKeccakBcF.pResF`, `reserve` charging `1063`. -/
theorem pResC {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needR : Nat} (hnR : 1248 + needR ≤ need)
    (hres : HoldsT env p L.reserve.idx needR (RPreB env) (RPostB env) GrowOut)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {bc : Nat} (hfit : (env.next m).toNat + kTC bc ≤ env.heapEnd.toNat) {B : Word} {N : Nat}
    (hk : PContB env p i Q ret top rest regs m B N 0 0#64 79 (fun _ => True)) :
    ∀ R M, R .x2 = top + 18446744073709550368#64 → R .x10 = B → AMem env top ret regs m B N M →
      FlIn env N M (top + 18446744073709550416#64) fl0 → (env.next M).toNat ≤ (env.next m).toNat + 1241 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 59, ret, top⟩ :: rest, R, M⟩ := by
  intro R M r2 r10 hA hfl hN
  subst r10
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hA.1.2.1 hA.1.1.1
  obtain ⟨-, A3, -⟩ := hdr_ok hW hlim hA
  have hF : (env.next M).toNat + 1063 ≤ env.heapEnd.toNat := fitPreC hN (by omega) hfit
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
theorem push0C {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnC : 1248 + needC ≤ need) (hcol : ColAB env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {bc : Nat} (hfit : (env.next m).toNat + kTC bc ≤ env.heapEnd.toNat) {B : Word} {N : Nat}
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
  have hF : (env.next M).toNat + 62 ≤ env.heapEnd.toNat := fitPreC hN (by omega) hfit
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
theorem push1C {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnC : 1248 + needC ≤ need) (hcol : ColAB env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {bc : Nat} (hfit : (env.next m).toNat + kTC bc ≤ env.heapEnd.toNat) {B : Word} {N : Nat}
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
  have hF : (env.next M).toNat + 62 ≤ env.heapEnd.toNat := fitPreC hN (by omega) hfit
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
theorem push2C {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnC : 1248 + needC ≤ need) (hcol : ColAB env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {bc : Nat} (hfit : (env.next m).toNat + kTC bc ≤ env.heapEnd.toNat) {B : Word} {N : Nat}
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
  have hF : (env.next M).toNat + 62 ≤ env.heapEnd.toNat := fitPreC hN (by omega) hfit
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
theorem push3C {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnC : 1248 + needC ≤ need) (hcol : ColAB env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {bc : Nat} (hfit : (env.next m).toNat + kTC bc ≤ env.heapEnd.toNat) {B : Word} {N : Nat}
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
  have hF : (env.next M).toNat + 62 ≤ env.heapEnd.toNat := fitPreC hN (by omega) hfit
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
theorem push4C {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnC : 1248 + needC ≤ need) (hcol : ColAB env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {bc : Nat} (hfit : (env.next m).toNat + kTC bc ≤ env.heapEnd.toNat) {B : Word} {N : Nat}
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
  have hF : (env.next M).toNat + 62 ≤ env.heapEnd.toNat := fitPreC hN (by omega) hfit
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
theorem push5C {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnC : 1248 + needC ≤ need) (hcol : ColAB env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {bc : Nat} (hfit : (env.next m).toNat + kTC bc ≤ env.heapEnd.toNat) {B : Word} {N : Nat}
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
  have hF : (env.next M).toNat + 62 ≤ env.heapEnd.toNat := fitPreC hN (by omega) hfit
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
theorem push6C {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnC : 1248 + needC ≤ need) (hcol : ColAB env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {bc : Nat} (hfit : (env.next m).toNat + kTC bc ≤ env.heapEnd.toNat) {B : Word} {N : Nat}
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
  have hF : (env.next M).toNat + 62 ≤ env.heapEnd.toNat := fitPreC hN (by omega) hfit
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
theorem push7C {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnC : 1248 + needC ≤ need) (hcol : ColAB env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {bc : Nat} (hfit : (env.next m).toNat + kTC bc ≤ env.heapEnd.toNat) {B : Word} {N : Nat}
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
  have hF : (env.next M).toNat + 62 ≤ env.heapEnd.toNat := fitPreC hN (by omega) hfit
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
theorem push8C {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnC : 1248 + needC ≤ need) (hcol : ColAB env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {bc : Nat} (hfit : (env.next m).toNat + kTC bc ≤ env.heapEnd.toNat) {B : Word} {N : Nat}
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
  have hF : (env.next M).toNat + 62 ≤ env.heapEnd.toNat := fitPreC hN (by omega) hfit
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
theorem push9C {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnC : 1248 + needC ≤ need) (hcol : ColAB env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {bc : Nat} (hfit : (env.next m).toNat + kTC bc ≤ env.heapEnd.toNat) {B : Word} {N : Nat}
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
  have hF : (env.next M).toNat + 62 ≤ env.heapEnd.toNat := fitPreC hN (by omega) hfit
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
theorem push10C {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnC : 1248 + needC ≤ need) (hcol : ColAB env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {bc : Nat} (hfit : (env.next m).toNat + kTC bc ≤ env.heapEnd.toNat) {B : Word} {N : Nat}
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
  have hF : (env.next M).toNat + 62 ≤ env.heapEnd.toNat := fitPreC hN (by omega) hfit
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
theorem push11C {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnC : 1248 + needC ≤ need) (hcol : ColAB env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {bc : Nat} (hfit : (env.next m).toNat + kTC bc ≤ env.heapEnd.toNat) {B : Word} {N : Nat}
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
  have hF : (env.next M).toNat + 62 ≤ env.heapEnd.toNat := fitPreC hN (by omega) hfit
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

end Rv64mc.Proof.Layout.FlushesKeccakPushC
