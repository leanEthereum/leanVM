/-
  Rv64mc.Proof.Bus.FrameworkW.Run

  `FrameworkT.total_raw` re-run with `dot`'s functional contract (`DotFnT.dotFn`) to `PostRF`: `FrameworkT.PostR`
  and `FinR`. The run's one return is closed by `finR_of`, from the frames of the alloc, `gpow` and `dot` calls
  composed with the stores between them.

  ## Main definitions

  * `PostRF`

  ## Main results

  * `total_raw`
-/

import Rv64mc.Proof.Bus.FrameworkW.Vals

namespace Rv64mc.Proof.Bus.FrameworkW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Bus.FrameworkT (PreT PostR Out)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance.Closure2 (Link tmpl)

/-- The postcondition the steps give: `PostR` and `FinR`. -/
def PostRF (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostR env regs m r' m' ∧ FinR regs m m'

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- Stores into the frame below `top` over a memory in `m`'s frame stay in it. -/
local macro "fstores " h:term : tactic =>
  `(tactic| ((repeat' (first | exact $h | refine Tactic.frame_store ?_ ?_ ?_)) <;> tn))

/- `FrameworkT.total_raw`'s one straight-line path through five calls with no loop head to cut at, its three
   `dot` results now carried as values to the result's stores: the default heartbeats do not cover it. -/
set_option maxHeartbeats 3550000 in
set_option rv_sym.heap true in
/-- The steps, to `PostRF`. -/
theorem total_raw (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needG needD needP needS needB : Nat} (hnA : 288 + needA ≤ need) (hnG : 288 + needG ≤ need)
    (hnD : 288 + needD ≤ need) (hnP : 288 + needP ≤ need) (hnS : 288 + needS ≤ need) (hnB : 288 + needB ≤ need)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA) (hg : Layout.GpowT.specT env p L.gpow.idx needG)
    (hd : Multilinear.DotOwnT.specT env p L.dot.idx needD)
    (hpn : Aborts env p L.panicNounwindFmt.idx needP) (hsf : Aborts env p L.sliceIndexFail.idx needS)
    (hpb : Aborts env p L.panicBoundsCheck.idx needB) :
    HoldsT env p i need (PreT env) (PostRF env) Out (Stop := AbortStop) := by
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  have hd' := Multilinear.DotFnT.dotFn hd
  rv_autoT hp with [hL] using [hal', hg, hd', hpn, hsf, hpb]
  all_goals try first
    | (have hL : 2 ≤ (m.getMem (m.getMem (regs .x11 + 16#64) + 16#64)).toNat := by
        by_contra hn
        rcases (by omega : (m.getMem (m.getMem (regs .x11 + 16#64) + 16#64)).toNat = 0 ∨
          (m.getMem (m.getMem (regs .x11 + 16#64) + 16#64)).toNat = 1) with h | h
        · exact hc (BitVec.eq_of_toNat_eq (by simpa using h))
        · exact hc_4 (BitVec.eq_of_toNat_eq (by simpa using h))
       obtain ⟨-, hwm, ham⟩ := hpre_22.resolve_left (by omega)
       first
        | exact (hwm.dword_add (o := 0) (k := 8) hpre_30 ham (by simp) (by omega) (by omega)).1
        | exact (hwm.dword_add (o := 0) (k := 8) hpre_30 ham (by simp) (by omega) (by omega)).2
        | exact (hwm.dword_add (o := 0) (k := 16) hpre_30 ham (by simp) (by omega) (by omega)).1
        | exact (hwm.dword_add (o := 0) (k := 16) hpre_30 ham (by simp) (by omega) (by omega)).2
        | exact (hwm.dword_add (o := 0) (k := 24) hpre_30 ham (by simp) (by omega) (by omega)).1
        | exact (hwm.dword_add (o := 0) (k := 24) hpre_30 ham (by simp) (by omega) (by omega)).2
        | exact (hwm.dword (o := 0) hpre_30 ham (by simp) (by omega) (by omega)).1
        | exact (hwm.dword (o := 0) hpre_30 ham (by simp) (by omega) (by omega)).2)
  -- the return
  have hl := env.layout
  have hlim : env.stackLimit.toNat + 288 ≤ top.toNat := by omega
  have hsp : (top + 18446744073709551328#64).toNat ≤ top.toNat := by tn
  have hF1 : env.Frame top Tactic.F m m1 :=
    Tactic.frame_call (by fstores (Tactic.frame_refl (top := top) hpre_5)) hret1_14 hsp
  have hF4 := Tactic.frame_call hF1 hret4_14 hsp
  have hwl : 4 < (m.getMem (m.getMem (regs .x11) + 16#64)).toNat := by
    have := BitVec.lt_def.1 hc_3; simpa using this
  have hml : 2 ≤ (m.getMem (m.getMem (regs .x11 + 16#64) + 16#64)).toNat := by
    by_contra hn
    rcases (by omega : (m.getMem (m.getMem (regs .x11 + 16#64) + 16#64)).toNat = 0 ∨
      (m.getMem (m.getMem (regs .x11 + 16#64) + 16#64)).toNat = 1) with h | h
    · exact hc (BitVec.eq_of_toNat_eq (by simpa using h))
    · exact hc_4 (BitVec.eq_of_toNat_eq (by simpa using h))
  have hWl := (hpre_15.resolve_left (by omega)).1
  have hBl := (hpre_22.resolve_left (by omega)).1
  unfold Env.Live at hWl hBl
  have hP : (r1 .x10).toNat + 48 ≤ env.heapEnd.toNat := by
    have := hret1_14.2.1; have h48 : (48#64).toNat = 48 := rfl; omega
  have hSw : (regs .x10).toNat + 24 < 2 ^ 64 := by have := env.heapEnd.isLt; rcases hpre_7 with h | h <;> omega
  exact finR_of (M4 := m4) (M5 := m5) (M9 := m9) (M10 := m10) hlim hpre_5 (by rw [← hpre_2]; exact hpre_6) hSw hP
    hwl hml (by omega) (by omega) hF4 hret5_14 hret9_14

end Rv64mc.Proof.Bus.FrameworkW
