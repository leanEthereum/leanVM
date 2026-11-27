/-
  Rv64mc.Proof.Layout.BuildLayoutT.Place

  `build_layout` (function 45) from label 338 to the placements loop's head (label 411), past it with no placement
  (label 457) or to the residual's error (label 432): the offsets' header copied to `sp + 0xb8`, the shunt over the
  kappas at `sp + 0x148` with the residual `sp + 0x138`, its first `next` into `sp + 0x188`, then `None` (label 365)
  or `alloc(96)` and the first placement stored, the shunt copied to `sp + 0xd8`.

  ## Main definitions

  * `PI`, `ErrS`, `OkS`

  ## Main results

  * `sh_ok`
-/

import Rv64mc.Proof.Layout.BuildLayoutT.Mid

namespace Rv64mc.Proof.Layout.BuildLayoutT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.PlacementNextT (IterT)
open Rv64mc.Gen.Verifier.Layout.BuildLayout (Link tmpl)

variable {env : Env}

/-- **The placements loop's head** (label 411) with `n` bytes of kappas left: `SF` at the outer loop's exit, `Fr`
    since, the heights' registers, `x9 = 2`, the placements' header at `sp + 0x170` a vector of 24-byte elements
    allocated since the exit, its pointer and length in `x22`, `x21`, `x8 = 24 len`, the shunt at `sp + 0xd8` with
    `n` bytes left, `next`'s iterator for the result `sp + 0x1a0`. -/
def PI (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (n : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  ∃ M0 MT B hc hp hl, R .x2 = top + 18446744073709551072#64 ∧ R .x19 = hp ∧ R .x24 = hl ∧ R .x9 = 2#64 ∧
    SF env top ret regs m MT B hc hp hl M0 ∧ Fr env ret top regs m M0 M ∧
    VecT env M (top + 18446744073709551440#64) 24 ∧
    ((vecCap M (top + 18446744073709551440#64)).toNat = 0 ∨
      (env.next M0).toNat ≤ (vecPtr M (top + 18446744073709551440#64)).toNat) ∧
    R .x22 = vecPtr M (top + 18446744073709551440#64) ∧ R .x21 = vecLen M (top + 18446744073709551440#64) ∧
    R .x8 = BitVec.ofNat 64 (24 * (R .x21).toNat) ∧
    IterT env M (top + 18446744073709551072#64) (top + 18446744073709551488#64) (top + 18446744073709551288#64) ∧
    (M.getMem (top + 18446744073709551296#64)).toNat - (M.getMem (top + 18446744073709551288#64)).toNat = n

/-- **At the residual's error** (label 432): `SF` at the outer loop's exit, `Fr` since, `sret` in `x22`. -/
def ErrS (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  ∃ M0 MT B hc hp hl, R .x2 = top + 18446744073709551072#64 ∧ R .x22 = regs .x10 ∧
    SF env top ret regs m MT B hc hp hl M0 ∧ Fr env ret top regs m M0 M

/-- **At the `Layout`'s stores** (label 457): `SF` at the outer loop's exit, `Fr` since, `sret` in `x22`, the
    heights' registers, the placements' capacity, pointer and length in `x9`, `x8`, `x21`, a vector's. -/
def OkS (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  ∃ M0 MT B hc hp hl, R .x2 = top + 18446744073709551072#64 ∧ R .x22 = regs .x10 ∧ R .x19 = hp ∧ R .x24 = hl ∧
    SF env top ret regs m MT B hc hp hl M0 ∧ Fr env ret top regs m M0 M ∧ BufT env M (R .x9) (R .x8) 24 ∧
    (R .x21).toNat ≤ (R .x9).toNat ∧ (R .x9).toNat * 24 < 2 ^ 63

/-- **`next`'s iterator at `sp + 0xd8`** for the result `sp + 0x1a0`, from its words: the cursor `cur` and the end
    `en` a slice of whole words in a window, the closure's environment `sp + 0xd0` holding `sp + 0xb8`, a vector of
    16-byte elements, the residual `sp + 0x138`. -/
theorem iterT_mk {M : MachineState} {top cur en : Word} (hlim : env.stackLimit.toNat + 544 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (h16 : top.toNat % 16 = 0)
    (h0 : M.getMem (top + 18446744073709551288#64) = cur) (h8 : M.getMem (top + 18446744073709551296#64) = en)
    (h24 : M.getMem (top + 18446744073709551312#64) = top + 18446744073709551280#64)
    (hc : M.getMem (top + 18446744073709551280#64) = top + 18446744073709551256#64)
    (hv : VecT env M (top + 18446744073709551256#64) 16)
    (h32 : M.getMem (top + 18446744073709551320#64) = top + 18446744073709551384#64)
    (hle : cur.toNat ≤ en.toNat) (hm : (en.toNat - cur.toNat) % 8 = 0)
    (hw : cur = en ∨ (InWin env cur (en.toNat - cur.toNat) ∧ cur.toNat % 8 = 0)) :
    IterT env M (top + 18446744073709551072#64) (top + 18446744073709551488#64) (top + 18446744073709551288#64) := by
  have e8 : top + 18446744073709551288#64 + 8#64 = top + 18446744073709551296#64 := by rw [BitVec.add_assoc]; rfl
  have e24 : top + 18446744073709551288#64 + 24#64 = top + 18446744073709551312#64 := by rw [BitVec.add_assoc]; rfl
  have e32 : top + 18446744073709551288#64 + 32#64 = top + 18446744073709551320#64 := by rw [BitVec.add_assoc]; rfl
  have q1 : (top + 18446744073709551072#64).toNat = top.toNat - 544 := top_sub rfl (by omega)
  have q2 : (top + 18446744073709551288#64).toNat = top.toNat - 328 := top_sub rfl (by omega)
  have q3 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := top_sub rfl (by omega)
  have q4 : (top + 18446744073709551280#64).toNat = top.toNat - 336 := top_sub rfl (by omega)
  have q5 : (top + 18446744073709551256#64).toNat = top.toNat - 360 := top_sub rfl (by omega)
  have q6 : (top + 18446744073709551384#64).toNat = top.toNat - 232 := top_sub rfl (by omega)
  unfold IterT PlacementNextT.StackObj
  rw [e8, e24, e32, h0, h8, h24, hc, h32, q1, q2, q3, q4, q5, q6]
  refine ⟨⟨by omega, by omega⟩, by omega, by omega, hle, hm, ?_, by omega, by omega, by omega, by omega, by omega, hv,
    ⟨by omega, by omega⟩, by omega, by omega⟩
  rcases hw with h | h
  · exact .inl (by rw [h])
  · exact .inr h

set_option hygiene false in
/-- `Fr` across a chain of stores into the frame above `sp + 0xa0`. -/
local macro "frs" : tactic => `(tactic| repeat (refine Fr.slot hlim (by decide) (by decide) ?_))

set_option linter.unusedSimpArgs false in
set_option rv_sym.heap true in
/-- **From label 338** (pc 676) to the placements loop's head (pc 822), the `Layout`'s stores (pc 914) or the
    residual's error (pc 864). -/
theorem sh_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needN needA needH : Nat} (hnN : 544 + needN ≤ need) (hnA : 544 + needA ≤ need) (hnH : 544 + needH ≤ need)
    (hnx : PlacementNextT.SpecT env p L.next.idx needN)
    (halloc : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop))
    (hhe : Runtime.Aborts env p L.handleError.idx needH)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h822 : ∀ n R M, PI env top ret regs m n R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 822, ret, top⟩ :: rest, R, M⟩)
    (h914 : ∀ R M, OkS env top ret regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 914, ret, top⟩ :: rest, R, M⟩)
    (h864 : ∀ R M, ErrS env top ret regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 864, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, P338 env top ret regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 676, ret, top⟩ :: rest, R, M⟩ := by
  rintro R M ⟨M0, MT, B, hk0, hq, hl, r2, r19, r24, hSF, hFr, hK, r21, r22, hO⟩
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
  rv_introT r2
  rv_symT hp stop [822, 914, 864] with [hL, hnN, hnA, hnH] using [hnx, halloc, hhe]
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
  -- the three exits share `Fr` across `next`
  all_goals
    have t1464 : (top + 18446744073709551464#64).toNat = top.toNat - 152 := top_sub rfl (by omega)
    have t1400 : (top + 18446744073709551400#64).toNat = top.toNat - 216 := top_sub rfl (by omega)
    have t1416 : (top + 18446744073709551416#64).toNat = top.toNat - 200 := top_sub rfl (by omega)
    have t1384 : (top + 18446744073709551384#64).toNat = top.toNat - 232 := top_sub rfl (by omega)
    obtain ⟨F1, rd1⟩ := Fr.call hlim (show Fr env ret top regs m M0 _ by frs; exact hFr trivial) hret1_14
      (fun a ha => by
        simp (disch := decide) only [PlacementNextT.OutT, up1, Tactic.rf_get_x10, Tactic.rf_get_x11,
          BitVec.add_assoc, BitVec.reduceAdd, MachineState.getMem_setMem_eq, Transcript.getMem_setMem_off] at ha
        unfold InRange at ha
        simp only [t1464, t1400, t1416, t1384] at ha
        omega)
      (fun a ha ho => keep1_1 a ha ho) hret1_17 hret1_15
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
  · -- `Some`: `alloc(96)`, the first placement, the shunt copied
    have hP0 := (Fr.get F1).2.1
    have hA : (env.next M0).toNat ≤ (r2 .x10).toNat := by omega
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
    refine h822 _ _ _ ⟨M0, MT, B, hk0, hq, hl, by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x19, r19],
      by rw [Tactic.rf_get_x24, r24], by rw [Tactic.rf_get_x9], hSF trivial, by frs; exact G3, ?_, ?_, ?_, ?_, ?_, ?_,
      rfl⟩
    · refine vecT_of (c := 4#64) (q := r2 .x10) (l := 1#64) (.inr ⟨?_, ?_⟩) ?_ (by rdf)
        (by rdf) (by rdf)
        (.inr ⟨by omega, ?_, hret2_17⟩) (by decide) (by decide)
      · rw [top_sub (k := 176) rfl (by omega)]; omega
      · rw [top_sub (k := 176) rfl (by omega)]; omega
      · rw [top_sub (k := 176) rfl (by omega)]; omega
      · unfold Env.Live; nxf; rw [hnx3]; simp; omega
    · right; rw [vecPtr_eq]; rdf; exact hA
    · rw [Tactic.rf_get_x22, vecPtr_eq]; rdf
    · rw [Tactic.rf_get_x21, vecLen_eq]; rdf
    · rw [Tactic.rf_get_x8, Tactic.rf_get_x21]; rfl
    · have hl1 : 1 ≤ (R .x22).toNat := by omega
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
  all_goals
    have hx : MachineState.getMem m1 (top + 18446744073709551112#64) = regs .x10 := by
      simp (disch := decide) only [rd1']
      rdf
      rw [(hFr trivial).lo hlim (by decide) (by decide)]
      exact (hSF trivial).2.1.2.1
  · exact h864 _ _ ⟨M0, MT, B, hk0, hq, hl, by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x22, hx], hSF trivial, F1⟩
  · exact h914 _ _ ⟨M0, MT, B, hk0, hq, hl, by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x22, hx],
      by rw [Tactic.rf_get_x19, r19], by rw [Tactic.rf_get_x24, r24], hSF trivial, F1,
      (by rw [Tactic.rf_get_x9]; exact .inl rfl),
      by rw [Tactic.rf_get_x21]; simp, by rw [Tactic.rf_get_x9]; simp⟩

end Rv64mc.Proof.Layout.BuildLayoutT
