/-
  Rv64mc.Proof.Layout.FlushesKeccakBcC

  `flushes_keccak` (187) with no abort from the length's store to its outer loop's head, under the additive budget
  `kTC bc` (`FlushesKeccakBudC`): `FlushesKeccakBcB.pBCB` re-run with `hfit` over `kTC bc` in place of `kT bc`
  (read only for `bytecode`'s `Fits`, through `fitBCC`). The continuation is `FlushesKeccakBcB.OContB`.

  ## Main results

  * `pBCC`
-/

import Rv64mc.Proof.Layout.FlushesKeccakBcB
import Rv64mc.Proof.Layout.FlushesKeccakBudC

namespace Rv64mc.Proof.Layout.FlushesKeccakBcC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub)
open Rv64mc.Proof.Layout.FlushesSetB (BCPreB BCPostB)
open Rv64mc.Proof.Layout.FlushesBuildF (BCPreF BCPostF)
open Rv64mc.Proof.Layout.FlushesKeccakBaseT
open Rv64mc.Proof.Layout.FlushesKeccakPushT
open Rv64mc.Proof.Layout.FlushesKeccakBcT
open Rv64mc.Proof.Layout.FlushesKeccakVals
open Rv64mc.Proof.Layout.FlushesKeccakPushF
open Rv64mc.Proof.Layout.FlushesKeccakBcF
open Rv64mc.Proof.Layout.FlushesKeccakBudB (preT bcK bc_eq pair_leK bndBC)
open Rv64mc.Proof.Layout.FlushesKeccakBudC (kTC fitBCC)
open Rv64mc.Proof.Layout.FlushesKeccakPushB (PContB)
open Rv64mc.Proof.Layout.FlushesKeccakBcB
open Rv64mc.Gen.Verifier.Layout.FlushesKeccak (Link tmpl)

variable {env : Env}

set_option rv_sym.heap true in
/-- **From the length's store** (label 179, pc 359) with no abort: `FlushesKeccakBcF.pBCF`, `bytecode` charging
    `bc` and `pair`'s, the tables keeping `NEXT`. -/
theorem pBCC {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needB : Nat} (hnB : 1248 + needB ≤ need)
    (hbc : HoldsT env p L.bytecode.idx needB (BCPreB env fl0 ops) (BCPostB env fl0 ops) PairT.OutT)
    (hcl : HoldsT env p L.keccakCellLanes.idx 0 (CLPreB env) (CLPostB env) KeccakCellLanesT.CellOut)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {bc : Nat} (hbcK : bcK = bc) (hfit : (env.next m).toNat + kTC bc ≤ env.heapEnd.toNat) {B : Word} {N : Nat}
    (hk : OContB env p i Q ret top rest regs m (L.d_c32_b0e6f25f.hi + L.d_c32_b0e6f25f.lo) (preT bc)) :
    PContB env p i Q ret top rest regs m B N 12 12#64 359
      (fun R => R .x22 = 13#64 ∧ R .x18 = 10#64 ∧ R .x19 = 11#64) := by
  intro R M r2 r9 r8 hE hP hN
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hP.1.1.2.1 hP.1.1.1.1
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨-, -, -, -, -, t112, -, -, -⟩ := pnat (top := top) (by omega)
  have hS1 : env.Static (M.setMem (top + 18446744073709551504#64) 12#64) :=
    Tactic.static_store hP.1.1.2.2.1 (by omega)
  have hn' : env.next (M.setMem (top + 18446744073709551504#64) 12#64) = env.next M := get_ne (by omega)
  have hmM : (env.next m).toNat ≤ (env.next M).toNat := hP.1.1.1.1
  have hpr : ∀ R' : Reg → Word, R' .x10 = top + 18446744073709550416#64 →
      PairB.pairBudget R' (M.setMem (top + 18446744073709551504#64) 12#64) + 6 * (env.next m).toNat ≤
        6 * (env.next M).toNat + 446 := fun R' r10 => by
    rw [pair_store (by omega) htl r10]; exact pair_leK hP.1.2.2.1 hmM r10
  replace hP : True → PMemF env top ret regs m B N 12 M := fun _ => hP
  replace hN : True → (env.next M).toNat ≤ (env.next m).toNat + (2304 + 62 * 12) := fun _ => hN
  replace hfit : True → (env.next m).toNat + kTC bc ≤ env.heapEnd.toNat := fun _ => hfit
  have hR := And.intro r2 hE
  rv_introT hR
  rv_symT hp stop [439] with [hL, hnB] using [hbc, hcl]
  · rw [r8]; exact hS1
  · exact (hP trivial).1.1.1.2.1
  · rw [r8]
    refine bcPreB_of (bc_preF hW hlim h16 (hP trivial) rfl rfl rfl) ?_
    unfold Fits
    rw [bc_eq rfl rfl, hn', hbcK]
    exact fitBCC (hN trivial) (hpr _ rfl) (hfit trivial)
  all_goals rw [r8] at hret1_14 hret1_16 hret1_17
  all_goals
    have hv := hret1_16
    unfold BCPostB at hv
    obtain ⟨hv1, hv2⟩ := hv
    rw [bc_eq rfl rfl, hn', hbcK] at hv2
    have N1 := bndBC (hN trivial) (hpr _ rfl) hv2
    obtain ⟨F1, S1, V1⟩ := bc_postF hW hlim h16 (hP trivial) rfl rfl rfl hret1_14 hret1_15
      (by unfold BCPostF; exact hv1) hret1_17
  · exact cl_preB_at hlim htl h16 (c := 18446744073709550464#64) (k := 1152) rfl (by decide) rfl false rfl
  · exact cl_preB_at hlim htl h16 (c := 18446744073709550880#64) (k := 736) rfl (by decide) rfl true rfl
  obtain ⟨hc2, N2⟩ := cl_postB hret2_16
  obtain ⟨hc3, N3⟩ := cl_postB hret3_16
  have e1 := top_sub (top := top) (c := 18446744073709550464#64) (k := 1152) rfl (by omega)
  have e2 := top_sub (top := top) (c := 18446744073709550880#64) (k := 736) rfl (by omega)
  have e3 := top_sub (top := top) (c := 18446744073709550368#64) (k := 1248) rfl (by omega)
  obtain ⟨F2, k2⟩ := FK.call hW hlim h16 F1 hret2_14
    (fun x hx => by have := cell_out (a := top + 18446744073709550464#64) rfl (by omega) hx; omega) hret2_15 hret2_17
  obtain ⟨F3, k3⟩ := FK.call hW hlim h16 F2 hret3_14
    (fun x hx => by have := cell_out (a := top + 18446744073709550880#64) rfl (by omega) hx; omega) hret3_15 hret3_17
  have s3 : m3.getMem (top + 18446744073709550384#64) = regs .x10 := by
    have e4 := top_sub (top := top) (c := 18446744073709550384#64) (k := 1232) rfl (by omega)
    rw [k3 _ (by omega) (by omega), k2 _ (by omega) (by omega)]
    exact S1
  have V2 := V1.call (by omega) hret2_14 (by omega) (by omega)
    (fun x hx => by have := cell_out (a := top + 18446744073709550464#64) rfl (by omega) hx; omega)
  have V3 := V2.call (by omega) hret3_14 (by omega) (by omega)
    (fun x hx => by have := cell_out (a := top + 18446744073709550880#64) rfl (by omega) hx; omega)
  have L0' := cl_at (a := top + 18446744073709550464#64) (odd := false) hc2 rfl rfl
  have L0 := lanes_call L0' hret3_14 (by omega) (by omega) (by omega)
    fun x l1 l2 h => by have := cell_out (a := top + 18446744073709550880#64) rfl (by omega) h; omega
  have L1 := cl_at (a := top + 18446744073709550880#64) (odd := true) hc3 rfl rfl
  obtain ⟨V4, D4⟩ := arr_okF (D := L.d_c32_b0e6f25f.hi + L.d_c32_b0e6f25f.lo) hW hlim h16 F3 V3 L0 L1
  exact hk _ _ (by rw [Tactic.rf_get_x2]) (by rw [Tactic.rf_get_x10]) (by rw [Tactic.rf_get_x13])
    (by rw [Tactic.rf_get_x22]) (by rw [Tactic.rf_get_x27]) ⟨arr_ok hW hlim h16 F3 s3, V4, D4⟩
    (Nat.le_trans (Nat.le_of_eq (congrArg BitVec.toNat
      (arr_next (D := L.d_c32_b0e6f25f.hi + L.d_c32_b0e6f25f.lo) hW hlim F3))) (by omega))

end Rv64mc.Proof.Layout.FlushesKeccakBcC
