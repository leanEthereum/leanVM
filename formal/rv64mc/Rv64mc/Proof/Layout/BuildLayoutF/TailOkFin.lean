/-
  Rv64mc.Proof.Layout.BuildLayoutF.TailOkFin

  `build_layout` (function 45) from `memcpy`'s call (label 481, pc 962) to the return, with the values
  (`BuildLayoutT.fin_ok`): the functional postcondition at the end memory by `postF_of`, every fact it asks read
  off the stores at `sret`, the frame and `memcpy`'s contract.

  ## Main results

  * `finOkF`
-/

import Rv64mc.Proof.Layout.BuildLayoutF.TailOk

namespace Rv64mc.Proof.Layout.BuildLayoutF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Model
open Rv64mc.Proof.Layout.BuildLayoutT
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub)
open Rv64mc.Proof.Layout.PlacementNextT (StackObj)
open Rv64mc.Gen.Verifier.Layout.BuildLayout (Link tmpl)

variable {env : Env}

set_option rv_sym.heap true in
/-- **`memcpy` and the last stores** with the values (labels 481 to 502, pc 962 to the return): the result is the
    Model's `Layout`, the bytecode as at the entry. -/
theorem finOkF {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM : Nat} (hnM : 544 + needM ≤ need) (hmc : Runtime.MemcpyT.MemcpySpecT env p L.memcpy.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {bc : BytecodeRust} {rows : List (BitVec 64)}
    (hk : ∀ r' m', HoldsT.post env (PostF env bc rows) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hpre : PreT env regs m) (h2 : regs .x2 = top)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hrows : rows ≠ []) (hbcm : Spec.Walk.BytecodeAt env m (regs .x11) bc)
    (hown : (regs .x11).toNat + 64 ≤ (env.next m).toNat ∨ top.toNat ≤ (regs .x11).toNat)
    (ha11 : (regs .x11).toNat + 64 < 2 ^ 64)
    (hap : (regs .x10).toNat + 192 ≤ (regs .x11).toNat ∨ (regs .x11).toNat + 64 ≤ (regs .x10).toNat) :
    ∀ R M, PCF env top ret regs m bc rows R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 962, ret, top⟩ :: rest, R, M⟩ := by
  rintro R M ⟨Mx, M0, MT, B, hc, hp', hl, r2, r22, r19, r24, hSF, hFr, hb, h21, h9, hcw, hXF, hnMx, hkMx, ps, hps,
    hpl, hpa, r18, r23, r20⟩
  have hlim : env.stackLimit.toNat + 544 ≤ top.toNat := by omega
  have htl := hW.top_le
  have hM := hFr.mem
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hS0 := hM.2.2.1
  have hnM' := hM.1.2.1
  have hs := hpre.1
  rw [h2] at hs
  have hsa := hpre.2.1
  have hmcS := mc_sealed (s := regs .x10) hmc hlim htl h16
  replace hSF := fun _ : True => hSF
  replace hFr := fun _ : True => hFr
  replace hb := fun _ : True => hb
  replace hcw := fun _ : True => hcw
  replace hXF := fun _ : True => hXF
  replace hkMx := fun _ : True => hkMx
  replace hpa := fun _ : True => hpa
  replace hps := fun _ : True => hps
  replace hbcm := fun _ : True => hbcm
  rv_introT r2
  rv_symT hp stop [174] with [hL, hnM] using [hmcS]
  · unfold McPre
    exact ⟨by rw [up1, Tactic.rf_get_x2], by rw [up1, Tactic.rf_get_x10, r22], by rw [up1, Tactic.rf_get_x11],
      by rw [up1, Tactic.rf_get_x12], hs, hsa⟩
  unfold McPost at hret1_16
  simp only [r22]
  obtain ⟨hs1, hs2⟩ := hs
  have hlay := env.layout
  obtain ⟨hn0, hn1, hk1, -⟩ := Fr.get (hFr trivial)
  have hFW := (hSF trivial).2.2.1
  have hsp : (top + 18446744073709551072#64).toNat = top.toNat - 544 := top_sub rfl (by omega)
  have hM1 : Mem env ret top regs m m1 := Runtime.SavedT.MemOk.call (K := 104) hM Runtime.SavedT.slots_le
    (by omega) (by omega) hret1_14 hret1_17 hret1_15
    (fun a ha => .inr (.inr (.inr (by unfold OutT InRange at *; omega))))
    (fun a h1 h2 => keep1_1 a (Tactic.le_of_toNat (by omega)) (by unfold InRange; omega))
  have e : ∀ k, k < 192 → (regs .x10 + BitVec.ofNat 64 k).toNat = (regs .x10).toNat + k := fun k hk =>
    toNat_add_ofNat (by omega)
  have st : ∀ (X : MachineState) (k : Nat) (v : Word), k + 8 ≤ 192 → Mem env ret top regs m X →
      Mem env ret top regs m (X.setMem (regs .x10 + BitVec.ofNat 64 k) v) ∧
        env.next (X.setMem (regs .x10 + BitVec.ofNat 64 k) v) = env.next X := fun X k v hk hX =>
    mem_out h2 hlim hpre (e k (by omega)) hk hX
  have e96 := e 96 (by decide)
  have e104 := e 104 (by decide)
  have e112 := e 112 (by decide)
  have e120 := e 120 (by decide)
  have e128 := e 128 (by decide)
  have e136 := e 136 (by decide)
  have e144 := e 144 (by decide)
  have e152 := e 152 (by decide)
  have e160 := e 160 (by decide)
  have e168 := e 168 (by decide)
  have e176 := e 176 (by decide)
  have e184 := e 184 (by decide)
  have hnA : ∀ k, k < 192 → regs .x10 + BitVec.ofNat 64 k ≠ env.nextAddr := fun k hk =>
    Tactic.ne_of_toNat (by rw [e k hk]; omega)
  have hn1' := hret1_14.1
  have hnx1 := hret1_14.2.1
  refine retOkG hp hL hk hW hlim h16 _ _ (by rw [Tactic.rf_get_x2]) ?_ fun r' => ?_
  · repeat (refine (st _ _ _ (by omega) ?_).1)
    exact hM1
  refine postF_of hlim ⟨hs1, hs2⟩ hsa rfl (hSF trivial) (hXF trivial) hrows ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (hps trivial) (hpa trivial) hpl h21 h9 (hb trivial) ?_ ?_ ?_ ?_ ?_ ?_
  · simp (disch := exact hnA _ (by decide)) only [Tactic.next_setMem]; omega
  · simp (disch := exact hnA _ (by decide)) only [Tactic.next_setMem]; omega
  · intro x hx
    simp (disch := omega) only [get_ne]
    rw [keep1_2 x (.inl (by omega)) (by unfold InRange; omega), hk1 x hx]
  · intro w hw
    have ew := e (8 * w) (by omega)
    simp (disch := omega) only [get_ne]
    rw [hret1_16 w hw, hcw trivial w hw]
  · rdf; rw [(hFr trivial).lo hlim (by decide) (by decide)]; exact hFW.1
  · rdf; exact r19
  · rdf; exact r24
  · rdf; exact (hFr trivial).lo hlim (by decide) (by decide)
  · rdf; exact (hFr trivial).lo hlim (by decide) (by decide)
  · rdf; exact r18
  · rdf; exact r23
  · rdf; exact r20
  · rdf
  · simp (disch := exact hnA _ (by decide)) only [Tactic.next_setMem]; have := hnMx; omega
  · refine (hkMx trivial).trans (fun x hx => ?_) hnMx
    simp (disch := omega) only [get_ne]
    exact keep1_2 x (.inl (by omega)) (by unfold InRange; omega)
  · rdf
  · rdf
  · rdf
  · refine bytecode_end (ret := ret) h2 hlim hpre ?_ (hbcm trivial) hown ha11 hap
    repeat (refine (st _ _ _ (by omega) ?_).1)
    exact hM1

end Rv64mc.Proof.Layout.BuildLayoutF
