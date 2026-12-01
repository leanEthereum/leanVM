/-
  Rv64mc.Proof.Layout.BuildLayoutF.TailPlace

  `build_layout` (function 45) from label 338 (`P338F`) to the placements loop's head (`PRF 1`), as
  `BuildLayoutT.sh_okR` with the values: the offsets' header copied to `sp + 0xb8`, the shunt over the kappas, its
  first `next` (`Model.placementRust offsets (ks[0], 0)`), then its error (`ErrSF`) or its value stored as the first
  placement. The first `next` never ends the slice (there are kappas, `ks_pos`), so the `Layout`'s stores are not
  reached from here.

  ## Main results

  * `vecAt_fr`, `resF_cases`, `sh_okF`
-/

import Rv64mc.Proof.Layout.BuildLayoutF.TailLoopEx

namespace Rv64mc.Proof.Layout.BuildLayoutF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Model
open Rv64mc.Spec.Layout (ElemsAt UsizesAt OptPlacementAt)
open Rv64mc.Spec.Transcript (ArrayAt)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub)
open Rv64mc.Proof.Layout.BuildLayoutT (SF Fr Kb hPl up1 iterT_mk vecT_of ErrS next_slot ms)
open Rv64mc.Proof.Layout.StackF (OptU64At)
open Rv64mc.Proof.Layout.PlacementNextT (IterT)
open Rv64mc.Proof.Layout.PlacementNextF (ResF)
open Rv64mc.Gen.Verifier.Layout.BuildLayout (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- The frame at `next`'s first call: the offsets' header copied to `sp + 0xb8`, the closure's environment, the
    residual, the shunt over the kappas at `sp + 0x148`. -/
local macro "shX" : term => `(((((((((((M.setMem (top + 18446744073709551280#64) (top + 18446744073709551256#64)).setMem
  (top + 18446744073709551256#64) (M.getMem (top + 18446744073709551288#64))).setMem
  (top + 18446744073709551264#64) (M.getMem (top + 18446744073709551296#64))).setMem
  (top + 18446744073709551272#64) (M.getMem (top + 18446744073709551304#64))).setMem
  (top + 18446744073709551384#64) 18446744073709551615#64).setMem
  (top + 18446744073709551400#64) (R .x21)).setMem
  (top + 18446744073709551408#64) (R .x21 + R .x22 <<< 3)).setMem
  (top + 18446744073709551416#64) 0#64).setMem
  (top + 18446744073709551424#64) (top + 18446744073709551280#64)).setMem
  (top + 18446744073709551432#64) (top + 18446744073709551384#64)))

/-- **The offsets' vector** copied: its header's words, its elements below `NEXT` at `M1`, kept by `Fr`. -/
theorem vecAt_fr {ret top : Word} {regs : Reg → Word} {m M1 X : MachineState} {a b q : Word} {cap : Nat}
    {xs : List (Option (BitVec 64))} (hF : Fr env ret top regs m M1 X) (h : VecAt (ElemsAt 16 OptU64At) M1 a q cap xs)
    (hq : q.toNat + 16 * xs.length ≤ (env.next M1).toNat) (h0 : X.getMem b = M1.getMem a)
    (h8 : X.getMem (b + 8#64) = M1.getMem (a + 8#64)) (h16 : X.getMem (b + 16#64) = M1.getMem (a + 16#64)) :
    VecAt (ElemsAt 16 OptU64At) X b q cap xs := by
  have hk := hF.get.2.2.1
  refine ⟨?_, ?_, ?_, h.len_le, h.cap_lt, StackF.elems_keep h.elems fun c h1 h2 => hk c (by omega)⟩
  · rw [vecPtr_eq, h8, ← vecPtr_eq]; exact h.ptr_eq
  · rw [vecCap_eq, h0, ← vecCap_eq]; exact h.cap_eq
  · rw [vecLen_eq, h16, ← vecLen_eq]; exact h.len_eq

/-- `ResF` by `Model.placementRust`'s outcome. -/
theorem resF_cases {offs : List (Option (BitVec 64))} {kappa n : Word} {M : MachineState} {s r : Word}
    (h : ResF offs kappa n M s r) :
    (placementRust offs (kappa.toNat, n.toNat) = none ∧ M.getMem s = 2#64 ∧ M.getMem r = 28#64) ∨
      ∃ o, placementRust offs (kappa.toNat, n.toNat) = some o ∧ OptPlacementAt M s o := by
  unfold ResF at h
  cases hp : placementRust offs (kappa.toNat, n.toNat) with
  | none => rw [hp] at h; exact .inl ⟨rfl, h⟩
  | some o => rw [hp] at h; exact .inr ⟨o, rfl, h⟩

set_option hygiene false in
/-- `Fr` across a chain of stores into the frame above `sp + 0xa0`. -/
local macro "frs" : tactic => `(tactic| repeat (refine Fr.slot hlim (by decide) (by decide) ?_))

-- One executor run over the three exits, carrying the values, passes the default limit.
set_option maxHeartbeats 620000 in
set_option linter.unusedSimpArgs false in
set_option rv_sym.heap true in
/-- **From label 338** (pc 676) to the placements loop's head (pc 822) or the residual's error (pc 864), with the
    values. -/
theorem sh_okF {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needN needA needH : Nat} (hnN : 544 + needN ≤ need) (hnA : 544 + needA ≤ need) (hnH : 544 + needH ≤ need)
    (hnx : NextR env p L.next.idx needN)
    (halloc : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop))
    (hhe : Runtime.Aborts env p L.handleError.idx needH)
    {bc : BytecodeRust} {rows : List (BitVec 64)}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h822 : ∀ R M, PRF env top ret regs m bc rows 1 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 822, ret, top⟩ :: rest, R, M⟩)
    (h864 : ∀ R M, ErrSF env top ret regs m bc rows R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 864, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, P338F env top ret regs m bc rows R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 676, ret, top⟩ :: rest, R, M⟩ := by
  rintro R M ⟨M0, MT, B, hk0, hq, hl, r2, r19, r24, hSF, hF0, hK, r21, r22, hO, hX, r18, r20, hkl, hku, hov, hlog⟩
  have hFr := BuildLayoutT.Fr.init hF0.mem
  have hnx' := nxr_sealed hnx (offsB bc regs rows)
  obtain ⟨q, cap, hov⟩ := hov
  replace hF0 := fun _ : True => hF0
  replace hX := fun _ : True => hX
  replace hku := fun _ : True => hku
  replace hov := fun _ : True => hov
  have hlim : env.stackLimit.toNat + 544 ≤ top.toNat := by omega
  have htl := hW.top_le
  have hM := hFr.mem
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hS0 := hM.2.2.1
  have hnM := hM.1.2.1
  obtain ⟨kb, kl, kc⟩ := FormReprT.vecT_buf hK
  have kp : (vecPtr M (top + 18446744073709551232#64)).toNat +
      8 * (vecLen M (top + 18446744073709551232#64)).toNat < 2 ^ 64 := by
    rcases kb with h0 | ⟨-, h2, -⟩
    · rw [h0]; have := (vecPtr M (top + 18446744073709551232#64)).isLt; omega
    · unfold Env.Live at h2; have := (env.next M).isLt; omega
  have e3 : (R .x22 <<< 3).toNat = 8 * (R .x22).toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, r22, Nat.mod_eq_of_lt (by omega)]; omega
  have ee : (R .x21 + R .x22 <<< 3).toNat = (R .x21).toNat + 8 * (R .x22).toNat := by
    rw [BitVec.toNat_add, e3, r21, r22]; omega
  rw [← r21, ← r22] at kb kp
  obtain ⟨ob, oc, ol⟩ := (show BufT env M (M.getMem (top + 18446744073709551288#64))
      (M.getMem (top + 18446744073709551296#64)) 16 ∧ (M.getMem (top + 18446744073709551288#64)).toNat * 16 < 2 ^ 63 ∧
      (M.getMem (top + 18446744073709551304#64)).toNat ≤ (M.getMem (top + 18446744073709551288#64)).toNat by
    have := PairFormT.vecT_bufCap hO
    obtain ⟨-, -, h3⟩ := FormReprT.vecT_buf hO
    have h4 := hO.2.2
    rw [vecCap_eq, vecPtr_eq, BitVec.add_assoc] at this
    rw [vecCap_eq] at h3
    rw [vecCap_eq, vecLen_eq, BitVec.add_assoc] at h4
    exact ⟨this, h3, h4⟩)
  clear hK hO
  replace kb := fun _ : True => kb
  replace kp := fun _ : True => kp
  replace ee := fun _ : True => ee
  replace hSF := fun _ : True => hSF
  replace hFr := fun _ : True => hFr
  have hks0 := ks_pos bc regs rows
  have hk64 : (R .x22).toNat = (ksB bc regs rows).length := by
    rw [r22, hkl, BitVec.toNat_ofNat]; have := (hku trivial).1; simp only [List.length_map] at this; omega
  have hkb : (R .x21).toNat + 8 * (ksB bc regs rows).length ≤ (env.next M).toNat := by
    rcases kb trivial with h0 | ⟨-, h2, -⟩
    · omega
    · unfold Env.Live at h2; omega
  have hqb : q.toNat + 16 * (ksB bc regs rows).length ≤ (env.next M).toNat := by
    have hv := hov trivial
    have hcl := hv.cap_lt
    have hc := hv.cap_eq
    have hpq := hv.ptr_eq
    have hle := hv.len_le
    rw [offs_len] at hle
    rw [vecCap_eq] at hc
    rw [vecPtr_eq, BitVec.add_assoc] at hpq
    rw [hc] at ob oc
    rcases ob with h0 | ⟨-, h2, -⟩
    · rw [BitVec.toNat_ofNat] at h0 oc; omega
    · unfold Env.Live at h2
      rw [BitVec.toNat_ofNat] at h2 oc
      rw [show (18446744073709551288#64 : Word) + 8#64 = 18446744073709551296#64 from rfl] at hpq
      rw [hpq] at h2
      omega
  have FX : Fr env ret top regs m M shX := by frs; exact hFr trivial
  replace FX := fun _ : True => FX
  rv_introT r2
  rv_symT hp stop [822, 914, 864] with [hL, hnN, hnA, hnH] using [hnx', halloc, hhe]
  · have := ee trivial; omega
  · have := ee trivial; rw [this]; omega
  · have e := ee trivial
    have := kp trivial
    rcases kb trivial with h0 | ⟨g1, g2, g3⟩
    · left; apply BitVec.eq_of_toNat_eq; rw [e, h0]; rfl
    · right; unfold Env.Live at g2; rw [e]; exact ⟨.inl ⟨g1, by rw [Nat.add_sub_cancel_left]; omega⟩, g3⟩
  all_goals
    try simp (disch := decide) only [up1, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11,
      Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, vecLen_eq, vecCap_eq, vecPtr_eq]
    try simp only [BitVec.add_assoc, BitVec.reduceAdd]
    try simp (disch := decide) only [MachineState.getMem_setMem_eq, Transcript.getMem_setMem_off]
  all_goals
    have ea : (top + 18446744073709551256#64).toNat = top.toNat - 360 := top_sub rfl (by omega)
  · rw [ea, top_sub (k := 544) rfl (by omega)]; exact Nat.sub_le_sub_left (by decide) _
  · rw [ea, top_sub (k := 216) rfl (by omega)]; omega
  · simp only [Layouts.Vec.byteSize]; rw [ea]; exact .inr ⟨by omega, by omega⟩
  · simp only [Layouts.RawVecInner.byteSize]; rw [ea]; exact .inr ⟨by omega, by omega⟩
  · rw [ea]; omega
  · rw [show top + 18446744073709551256#64 + 8#64 = top + 18446744073709551264#64 from by rw [BitVec.add_assoc]; rfl]
    rdf
    rcases ob with h | ⟨g1, g2, g3⟩
    · exact .inl h
    · refine .inr ⟨g1, ?_, g3⟩
      unfold Env.Live at g2 ⊢
      nxf; exact g2
  · exact oc
  · rw [show top + 18446744073709551256#64 + 16#64 = top + 18446744073709551272#64 from by rw [BitVec.add_assoc]; rfl]
    rdf; exact ol
  · have t1464 : (top + 18446744073709551464#64).toNat = top.toNat - 152 := top_sub rfl (by omega)
    have t1400 : (top + 18446744073709551400#64).toNat = top.toNat - 216 := top_sub rfl (by omega)
    have t1384 : (top + 18446744073709551384#64).toNat = top.toNat - 232 := top_sub rfl (by omega)
    refine extraF_of (s := top + 18446744073709551464#64) (it := top + 18446744073709551400#64)
      (by rw [up1, Tactic.rf_get_x10]) (by rw [up1, Tactic.rf_get_x11]) (by omega) ?_ ?_ ?_ ?_
    · rw [show top + 18446744073709551400#64 + 32#64 = top + 18446744073709551432#64 by rw [BitVec.add_assoc]; rfl]
      rdf; omega
    · rw [show top + 18446744073709551400#64 + 32#64 = top + 18446744073709551432#64 by rw [BitVec.add_assoc]; rfl]
      rdf; omega
    · rw [show top + 18446744073709551400#64 + 8#64 = top + 18446744073709551408#64 by rw [BitVec.add_assoc]; rfl]
      rdf; nxf; rw [ee trivial]; omega
    · rw [show top + 18446744073709551400#64 + 24#64 = top + 18446744073709551424#64 by rw [BitVec.add_assoc]; rfl]
      rdf
      exact ⟨q, cap, vecAt_fr (FX trivial) (hov trivial) (by rw [offs_len]; exact hqb) (by rdf) (by rdf) (by rdf)⟩
  -- the three exits share `Fr` across `next`
  all_goals
    have t1464 : (top + 18446744073709551464#64).toNat = top.toNat - 152 := top_sub rfl (by omega)
    have t1400 : (top + 18446744073709551400#64).toNat = top.toNat - 216 := top_sub rfl (by omega)
    have t1416 : (top + 18446744073709551416#64).toNat = top.toNat - 200 := top_sub rfl (by omega)
    have t1384 : (top + 18446744073709551384#64).toNat = top.toNat - 232 := top_sub rfl (by omega)
    obtain ⟨F1, rd1⟩ := Fr.call hlim (show Fr env ret top regs m M _ by frs; exact hFr trivial) hret1_14
      (fun a ha => by
        simp (disch := decide) only [PlacementNextT.OutT, up1, Tactic.rf_get_x10, Tactic.rf_get_x11,
          BitVec.add_assoc, BitVec.reduceAdd, MachineState.getMem_setMem_eq, Transcript.getMem_setMem_off] at ha
        unfold InRange at ha
        simp only [t1464, t1400, t1416, t1384] at ha
        omega)
      (fun a ha ho => keep1_1 a ha ho) hret1_18 hret1_15
    have nout : ∀ c : Word, 18446744073709551072 ≤ c.toNat → c.toNat < 18446744073709551384 ∨
        (18446744073709551392 ≤ c.toNat ∧ c.toNat < 18446744073709551400) ∨
        (18446744073709551408 ≤ c.toNat ∧ c.toNat < 18446744073709551416) ∨
        (18446744073709551424 ≤ c.toNat ∧ c.toNat < 18446744073709551464) →
        top.toNat - 544 ≤ (top + c).toNat ∧ (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := fun c h1 h2 => by
      have := c.isLt
      have e : (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := by rw [BitVec.toNat_add]; omega
      exact ⟨by omega, e⟩
    have rd1' := fun (c : Word) (h1 : 18446744073709551072 ≤ c.toNat) (h2 : c.toNat < 18446744073709551384 ∨
        (18446744073709551392 ≤ c.toNat ∧ c.toNat < 18446744073709551400) ∨
        (18446744073709551408 ≤ c.toNat ∧ c.toNat < 18446744073709551416) ∨
        (18446744073709551424 ≤ c.toNat ∧ c.toNat < 18446744073709551464)) =>
      rd1 (top + c) (nout c h1 h2).1 (by
        intro ha
        have e := (nout c h1 h2).2
        simp (disch := decide) only [PlacementNextT.OutT, up1, Tactic.rf_get_x10, Tactic.rf_get_x11,
          BitVec.add_assoc, BitVec.reduceAdd, MachineState.getMem_setMem_eq, Transcript.getMem_setMem_off] at ha
        unfold InRange at ha
        simp only [t1464, t1400, t1416, t1384] at ha
        have := c.isLt
        omega)
    -- `next`'s outcome at kappa `0`
    have hNV := nxv_of hret1_17 (s := top + 18446744073709551464#64) (it := top + 18446744073709551400#64)
      (by rw [up1, Tactic.rf_get_x10]) (by rw [up1, Tactic.rf_get_x11])
    unfold NxV at hNV
    simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, MachineState.getMem_setMem_eq,
      Transcript.getMem_setMem_off] at hNV
    rw [(FX trivial).get.2.2.1 _ (by omega)] at hNV
    have hne : R .x21 ≠ R .x21 + R .x22 <<< 3 := fun h => by
      have := congrArg BitVec.toNat h; rw [ee trivial] at this; omega
    obtain ⟨hc1, hR, hK⟩ := hNV.2 hne
    have hkap : (M.getMem (R .x21)).toNat = (ksB bc regs rows)[0] := by
      have := (hku trivial).2 0 (by simp; omega)
      simp only [List.getElem_map, Nat.mul_zero, BitVec.add_zero, r21] at this
      rw [← r21] at this
      rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ksOf_lt (hX trivial).1 _ (List.getElem_mem _))]
    have hRc := resF_cases hR
    rw [hkap] at hRc hK
    simp only [BitVec.toNat_ofNat, Nat.zero_mod] at hRc hK
    clear hR
    have hz : 0 < (ksB bc regs rows).zipIdx.length := by simpa using hks0
  · -- `Some`: `alloc(96)`, the first placement, the shunt copied
    obtain ⟨-, ht2, -⟩ | ⟨o, hpl0, hR⟩ := hRc
    · exact absurd ht2 ‹¬MachineState.getMem m1 (top + 18446744073709551464#64) = 2#64›
    have hres1 := hK (by rw [hpl0]; exact Option.some_ne_none o)
    have hP0 := (Fr.get F1).2.1
    have hA : (env.next M).toNat ≤ (r2 .x10).toNat := by omega
    have hB : (r2 .x10).toNat + 96 = (env.next m2).toNat := by simpa using hret2_18
    have hge := hW.next_ge
    obtain ⟨F2, -⟩ := Fr.call hlim F1 hret2_14 (fun a h => h.elim) (fun a ha _ => keep2_1 a ha) hret2_19 hret2_15
    have hm2 := (Fr.mem F2).1.2.1
    have p8 : (r2 .x10 + 8#64).toNat = (r2 .x10).toNat + 8 := toNat_add_ofNat (by omega)
    have p16 : (r2 .x10 + 16#64).toNat = (r2 .x10).toNat + 16 := toNat_add_ofNat (by omega)
    obtain ⟨G1, n1⟩ := Fr.fresh hlim (a := r2 .x10) (v := MachineState.getMem m1 (top + 18446744073709551464#64))
      hA (by omega) F2
    obtain ⟨G2, n2⟩ := Fr.fresh hlim (a := r2 .x10 + 8#64)
      (v := MachineState.getMem m1 (top + 18446744073709551472#64)) (by omega) (by rw [n1]; omega) G1
    obtain ⟨G3, n3⟩ := Fr.fresh hlim (a := r2 .x10 + 16#64)
      (v := MachineState.getMem m1 (top + 18446744073709551480#64)) (by omega) (by rw [n2, n1]; omega) G2
    have hh : ∀ (X : MachineState) (c v : Word) (k : Nat), 18446744073709551072 ≤ c.toNat → k ≤ 16 →
        (X.setMem (r2 .x10 + BitVec.ofNat 64 k) v).getMem (top + c) = X.getMem (top + c) := fun X c v k h1 h2 => by
      have := c.isLt
      have hlay := env.layout
      apply get_ne
      rw [BitVec.toNat_add, toNat_add_ofNat (by omega)]; omega
    have hh0 : ∀ (X : MachineState) (c v : Word), 18446744073709551072 ≤ c.toNat →
        (X.setMem (r2 .x10) v).getMem (top + c) = X.getMem (top + c) := fun X c v h1 => by
      have := hh X c v 0 h1 (by omega); simpa using this
    have hh8 : ∀ (X : MachineState) (c v : Word), 18446744073709551072 ≤ c.toNat →
        (X.setMem (r2 .x10 + 8#64) v).getMem (top + c) = X.getMem (top + c) := fun X c v h1 => hh X c v 8 h1 (by omega)
    have hh16 : ∀ (X : MachineState) (c v : Word), 18446744073709551072 ≤ c.toNat →
        (X.setMem (r2 .x10 + 16#64) v).getMem (top + c) = X.getMem (top + c) := fun X c v h1 =>
      hh X c v 16 h1 (by omega)
    have hP1 := (Fr.get F1).1
    have rd2 : ∀ c : Word, 18446744073709551072 ≤ c.toNat →
        MachineState.getMem m2 (top + c) = MachineState.getMem m1 (top + c) := fun c h1 =>
      keep2_1 _ (Tactic.le_of_toNat (by
        have := c.isLt; rw [top_sub (k := 544) rfl (by omega), BitVec.toNat_add]; omega))
    obtain ⟨hlt, hcur⟩ := hret1_16.resolve_left ‹¬MachineState.getMem m1 (top + 18446744073709551464#64) = 2#64›
    simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, MachineState.getMem_setMem_eq,
      Transcript.getMem_setMem_off] at hlt hcur
    have e := ee trivial
    have kp' := kp trivial
    have hnx3 : env.next (((MachineState.setMem m2 (r2 .x10)
        (MachineState.getMem m1 (top + 18446744073709551464#64))).setMem
        (r2 .x10 + 8#64) (MachineState.getMem m1 (top + 18446744073709551472#64))).setMem (r2 .x10 + 16#64)
        (MachineState.getMem m1 (top + 18446744073709551480#64))) = env.next m2 := by rw [n3, n2, n1]
    have hlay := env.layout
    have f296 : (top + 18446744073709551320#64).toNat = top.toNat - 296 := top_sub rfl (by omega)
    have f176 : (top + 18446744073709551440#64).toNat = top.toNat - 176 := top_sub rfl (by omega)
    have f168 : (top + 18446744073709551448#64).toNat = top.toNat - 168 := top_sub rfl (by omega)
    have f160 : (top + 18446744073709551456#64).toNat = top.toNat - 160 := top_sub rfl (by omega)
    have f328 : (top + 18446744073709551288#64).toNat = top.toNat - 328 := top_sub rfl (by omega)
    have f320 : (top + 18446744073709551296#64).toNat = top.toNat - 320 := top_sub rfl (by omega)
    have f312 : (top + 18446744073709551304#64).toNat = top.toNat - 312 := top_sub rfl (by omega)
    have f304 : (top + 18446744073709551312#64).toNat = top.toNat - 304 := top_sub rfl (by omega)
    refine h822 _ _ ⟨M0, MT, B, hk0, hq, hl, M, _, R .x21, q, cap, [o], by rw [Tactic.rf_get_x2],
      by rw [Tactic.rf_get_x19, r19], by rw [Tactic.rf_get_x24, r24], by rw [Tactic.rf_get_x9], hSF trivial,
      hF0 trivial, by frs; exact G3, hX trivial, ?vt, ?dj, ?g22, ?g21, ?g8, ?gw, ?it, by rw [Tactic.rf_get_x18, r18],
      by rw [Tactic.rf_get_x20, r20], by rw [Tactic.rf_get_x23]; exact hlog, ?vd, fun _ _ _ _ _ _ => rfl, hks0,
      ?cur, ?cnt, ?res, ?mp, rfl, ?g21', ?arr⟩
    case vt =>
      refine vecT_of (c := 4#64) (q := r2 .x10) (l := 1#64) (.inr ⟨?_, ?_⟩) ?_ (by rdf)
        (by rdf) (by rdf)
        (.inr ⟨by omega, ?_, hret2_17⟩) (by decide) (by decide)
      · rw [top_sub (k := 176) rfl (by omega)]; omega
      · rw [top_sub (k := 176) rfl (by omega)]; omega
      · rw [top_sub (k := 176) rfl (by omega)]; omega
      · unfold Env.Live; nxf; rw [hnx3]; simp; omega
    case dj => right; rw [vecPtr_eq]; rdf; exact hA
    case g22 => rw [Tactic.rf_get_x22, vecPtr_eq]; rdf
    case g21 => rw [Tactic.rf_get_x21, vecLen_eq]; rdf
    case g8 => rw [Tactic.rf_get_x8, Tactic.rf_get_x21]; rfl
    case gw => rdf; simp (disch := decide) only [rd1']; rdf
    case it =>
      have hl1 : 1 ≤ (R .x22).toNat := by omega
      have c8 : (R .x21 + 8#64).toNat = (R .x21).toNat + 8 := toNat_add_ofNat (by omega)
      have hnM2 : (env.next M).toNat ≤ (env.next m2).toNat := by
        have a1 := hret1_14.1
        simp (disch := decide) only [next_slot hlim] at a1
        have a2 := hret2_14.1
        omega
      refine iterT_mk (cur := R .x21 + 8#64) (en := R .x21 + R .x22 <<< 3) hlim htl h16 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rdf; exact hcur
      · rdf; simp (disch := decide) only [rd1']; rdf
      · rdf; simp (disch := decide) only [rd1']; rdf
      · rdf; simp (disch := decide) only [hh0, hh8, hh16, rd2, rd1']; rdf
      · refine vecT_of (c := M.getMem (top + 18446744073709551288#64)) (q := M.getMem (top + 18446744073709551296#64))
          (l := M.getMem (top + 18446744073709551304#64)) (.inr ⟨?_, ?_⟩) ?_ ?_ ?_ ?_ ?_ ol oc
        · rw [top_sub (k := 360) rfl (by omega)]; omega
        · rw [top_sub (k := 360) rfl (by omega)]; omega
        · rw [top_sub (k := 360) rfl (by omega)]; omega
        · rdf; simp (disch := decide) only [hh0, hh8, hh16, rd2, rd1']; rdf
        · rdf; simp (disch := decide) only [hh0, hh8, hh16, rd2, rd1']; rdf
        · rdf; simp (disch := decide) only [hh0, hh8, hh16, rd2, rd1']; rdf
        · refine ob.mono ?_; nxf; rw [hnx3]; exact hnM2
      · rdf; simp (disch := decide) only [rd1']; rdf
      · rw [c8, e]; omega
      · rw [c8, e]; omega
      · rcases Nat.lt_or_ge 1 (R .x22).toNat with h1 | h1
        · rcases kb trivial with h0 | ⟨g1, g2, g3⟩
          · omega
          · unfold Env.Live at g2
            right; rw [c8, e]; exact ⟨.inl ⟨by omega, by omega⟩, by omega⟩
        · left; apply BitVec.eq_of_toNat_eq; rw [c8, e]; omega
    case vd =>
      have hv := hov trivial
      refine ⟨by rw [r21]; exact hku trivial, by omega, hks0, ksOf_lt (hX trivial).1, hv.elems, hqb, ?_, ?_, ?_,
        by rw [← offs_len]; exact hv.len_le, hv.cap_lt, ?_, ?_, ?_⟩
      · rdf; simp (disch := decide) only [hh0, hh8, hh16, rd2, rd1']; rdf
        rw [← vecCap_eq]; exact hv.cap_eq
      · rdf; simp (disch := decide) only [hh0, hh8, hh16, rd2, rd1']; rdf
        rw [show top + 18446744073709551296#64 = top + 18446744073709551288#64 + 8#64 by rw [BitVec.add_assoc]; rfl,
          ← vecPtr_eq]; exact hv.ptr_eq
      · rdf; simp (disch := decide) only [hh0, hh8, hh16, rd2, rd1']; rdf
        rw [show top + 18446744073709551304#64 = top + 18446744073709551288#64 + 16#64 by rw [BitVec.add_assoc]; rfl,
          ← vecLen_eq, hv.len_eq, offs_len]
      · rdf; simp (disch := decide) only [hh0, hh8, hh16, rd2, rd1']; rdf
        apply BitVec.eq_of_toNat_eq
        rw [e, toNat_add_ofNat (by omega)]; omega
      · rdf; simp (disch := decide) only [hh0, hh8, hh16, rd2, rd1']; rdf
      · rdf; simp (disch := decide) only [hh0, hh8, hh16, rd2, rd1']; rdf
    case cur => rdf; exact hcur
    case cnt => rdf; exact hc1
    case res => rdf; simp (disch := decide) only [hh0, hh8, hh16, rd2, rd1']; exact hres1
    case mp =>
      have := mapM_step (ps := []) hks0 (by simp) hpl0
      simpa using this
    case g21' => rw [Tactic.rf_get_x21]; rfl
    case arr =>
      rw [Tactic.rf_get_x22]
      refine arr_snoc (ps := []) (fun k hk => absurd hk (by simp)) ?_
      simp only [List.length_nil, Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
      refine opt_copy hR ?_ ?_ ?_
      · simp (disch := omega) only [get_ne, MachineState.getMem_setMem_eq]
      · simp (disch := omega) only [get_ne, MachineState.getMem_setMem_eq]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      · simp (disch := omega) only [get_ne, MachineState.getMem_setMem_eq]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
  all_goals
    have hx : MachineState.getMem m1 (top + 18446744073709551112#64) = regs .x10 := by
      simp (disch := decide) only [rd1']
      rdf
      rw [(hF0 trivial).lo hlim (by decide) (by decide)]
      exact (hSF trivial).2.1.2.1
  · -- the residual's error: `Model.placementRust`'s error at kappa `0`
    rcases hRc with ⟨hn, -, -⟩ | ⟨o, -, hR⟩
    · exact h864 _ _ ⟨⟨M0, MT, B, hk0, hq, hl, by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x22, hx], hSF trivial,
        fr_trans (hF0 trivial) F1⟩, layout_none (hX trivial).1 hks0 hn⟩
    · exact absurd hc_1 (opt_tag hR)
  · -- the `Layout`'s stores: not reached, the first kappa's error sets the residual
    exfalso
    rcases hRc with ⟨-, -, h28⟩ | ⟨o, -, hR⟩
    · rw [h28] at hc; exact absurd hc (by decide)
    · exact absurd hc_1 (opt_tag hR)

end Rv64mc.Proof.Layout.BuildLayoutF
