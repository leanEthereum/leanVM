/-
  Rv64mc.Proof.Whir.RingSwitchW.Ends

  `ring_switch`'s functional parts from `ring_coefficients` on: `RingSwitchT`'s `rc_ok`, `rt_ok`, `fin_ok` and
  `out_ok` re-run with values. `ring_coefficients(f, g)` (`rc_okW`) and `ring_target(s, f, g)` (`rt_okW`) over the
  samples' halves give the weight's coefficients (a fresh vector in the frame) and the target (in `a0`, `a1`), the
  transcript kept across both frames (`tr_call`); the point's header copied into the frame (`fin_okW`); the target and
  the two headers into the slot, `Ok` of the target and the weight (`out_post`, `out_okW`).

  ## Main results

  * `heap_set`, `heap_trans`, `tr_call`, `rc_pre`, `rt_pre`, `stores_get`, `out_post`, `rc_okW`, `rt_okW`,
    `fin_okW`, `out_okW`
-/

import Rv64mc.Proof.Whir.RingSwitchW.Parts

namespace Rv64mc.Proof.Whir.RingSwitchW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime LeanVM.Parameters
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Spec.Whir.RingSwitch (SwitchPreR SwitchPost ResultAt FAt CoefficientsPreAl TargetPreR)
open Rv64mc.Spec.Whir.RingWeight (ESlice EVecAt RingWeightAt)
open Rv64mc.Proof.Whir.RingSwitchT (Out Ctx BaseM CRegs RRegs DRegs GRegs SBlk Stores base_call base_slot
  sponge_keep vecT_keep vecT_copy stores_ok point_kept)
open Rv64mc.Proof.Transcript (getMem_setMem_off)
open Rv64mc.Gen.Verifier.RingSwitch.RingSwitch (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- A register of a call's register file. -/
local macro "rf_simp" : tactic => `(tactic| simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])

/-- A store at or above the stack's limit keeps the heap and `NEXT`. -/
theorem heap_set {env : Env} {M : MachineState} {a v : Word} (h : env.stackLimit.toNat ≤ a.toNat)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) :
    HeapKept env M (M.setMem a v) ∧ env.next (M.setMem a v) = env.next M := by
  have hn : a ≠ env.nextAddr := fun he => by have := env.layout; rw [he] at h; omega
  exact ⟨Transcript.heapKept_stack h hnx, Tactic.next_setMem hn⟩

theorem heap_trans {env : Env} {M X Y : MachineState} (h1 : HeapKept env M X) (h2 : HeapKept env X Y) :
    HeapKept env M Y :=
  ⟨le_trans h1.1 h2.1, fun b hb => (h2.2 b (lt_of_lt_of_le hb h1.1)).trans (h1.2 b hb)⟩

/-- **The transcript across a call from `sp`** whose `out` lies in the frame. -/
theorem tr_call {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {t tc : Model.TState}
    {point s : List E} (hS : SwitchPreR env t point s regs m) (h2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat + 144 ≤ top.toNat) (hB : BaseM env ret top regs m M)
    (hT : TranscriptAt env M (regs .x14) tc) {out : Word → Prop}
    (hf : env.Frame (top + 18446744073709551472#64) out M X)
    (hout : ∀ b, out b → env.stackLimit.toNat ≤ b.toNat ∧ b.toNat < top.toNat) :
    TranscriptAt env X (regs .x14) tc := by
  have hlay := env.layout
  have hsp : (top + 18446744073709551472#64).toNat = top.toNat - 144 := by tn
  obtain ⟨⟨-, hT1, -⟩, hq, -⟩ := hS
  rw [h2] at hT1 hq
  have hpa : proofAddr M (regs .x14) = proofAddr m (regs .x14) := hB.2.2.2
  have hnM := hB.1.1.2.1
  have hn0 := hB.1.1.1
  refine hT.frameS hf hnM (by rw [hsp]; omega) (by rw [hsp]; omega) hT1 hq hpa hn0 fun b hb => ?_
  obtain ⟨h1, h2⟩ := hout b hb
  have := hT1.1
  refine ⟨by omega, fun h => by unfold InRange at h; omega, fun h => ?_⟩
  unfold InRange at h
  rw [hpa] at h
  unfold ProofSafe at hq
  rcases hq with hq | hq
  · unfold Env.Live at hq; simp only [Layouts.Proof.byteSize] at hq h; omega
  · omega

/-- `ring_coefficients(f, g)`'s functional precondition: the slot at `sp + 0x38`, the samples' halves. -/
theorem rc_pre {env : Env} {M : MachineState} {top P : Word} {xs : List E} (hE : EListAt M P (xs.map Model.limbs))
    (hl : xs.length = 16) (hS : SBlk env P M) (hlim : 144 ≤ top.toNat) (r : Reg → Word)
    (r2 : r .x2 = top + 18446744073709551472#64) (r10 : r .x10 = top + 18446744073709551528#64) (r11 : r .x11 = P)
    (r12 : r .x12 = P + 128#64) (r13 : r .x13 = 8#64) : RcS env (xs.take 8) (xs.drop 8) r M := by
  have hsp : (top + 18446744073709551472#64).toNat = top.toNat - 144 := by tn
  have hs : (top + 18446744073709551528#64).toNat = top.toNat - 88 := by tn
  rw [rcS]
  unfold CoefficientsPreAl Spec.Whir.RingSwitch.CoefficientsPreR
  rw [r2, r10, r11, r12, r13]
  have := hS.2.1
  have := (env.next M).isLt
  refine ⟨⟨⟨.inr (by omega), by simp only [Layouts.Vec.byteSize]; omega⟩, f_at hE hl hS, g_slice hE hl hS⟩, .inr ?_⟩
  rw [toNat_add_ofNat (k := 128) (by omega)]
  have := hS.2.2
  omega

/-- `ring_target(s, f, g)`'s functional precondition: `s` the entry's, the samples' halves. -/
theorem rt_pre {env : Env} {top : Word} {regs : Reg → Word} {m M : MachineState} {t : Model.TState}
    {point s : List E} {P : Word} {xs : List E} (hS : SwitchPreR env t point s regs m) (h2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat ≤ top.toNat) (hf : env.Frame top (Out regs m) m M)
    (hE : EListAt M P (xs.map Model.limbs)) (hl : xs.length = 16) (hSB : SBlk env P M) (r : Reg → Word)
    (r10 : r .x10 = regs .x12) (r11 : r .x11 = regs .x13) (r12 : r .x12 = P) (r13 : r .x13 = P + 128#64)
    (r14 : r .x14 = 8#64) : RtS env s (xs.take 8) (xs.drop 8) r M := by
  rw [rtS]
  unfold TargetPreR
  rw [r10, r11, r12, r13, r14]
  exact ⟨s_slice hS h2 hlim hf, f_at hE hl hSB, g_slice hE hl hSB⟩

/-- The slot's first two words after its eight stores. -/
theorem stores_get {M : MachineState} {a v0 v1 v2 v3 v4 v5 v6 v7 : Word} (ha : a.toNat + 64 < 2 ^ 64) :
    (Stores M a v0 v1 v2 v3 v4 v5 v6 v7).getMem a = v0 ∧
      (Stores M a v0 v1 v2 v3 v4 v5 v6 v7).getMem (a + 8#64) = v1 := by
  have e : ∀ k : Nat, k < 64 → (a + BitVec.ofNat 64 k).toNat = a.toNat + k := fun k hk => toNat_add_ofNat (by omega)
  have ne : ∀ j k : Nat, j < 64 → k < 64 → j ≠ k → a + BitVec.ofNat 64 j ≠ a + BitVec.ofNat 64 k :=
    fun j k hj hk h => Tactic.ne_of_toNat (by rw [e j hj, e k hk]; omega)
  have e8 : (a + 8#64).toNat = a.toNat + 8 := e 8 (by omega)
  have q : ∀ k : Nat, 8 < k → k < 64 → ∀ (N : MachineState) (v : Word),
      (N.setMem (a + BitVec.ofNat 64 k) v).getMem a = N.getMem a ∧
      (N.setMem (a + BitVec.ofNat 64 k) v).getMem (a + 8#64) = N.getMem (a + 8#64) := fun k h1 h2 N v =>
    ⟨MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e k h2]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e k h2, e8]; omega))⟩
  simp only [Stores]
  rw [(q 56 (by omega) (by omega) _ _).1, (q 48 (by omega) (by omega) _ _).1, (q 40 (by omega) (by omega) _ _).1,
    (q 32 (by omega) (by omega) _ _).1, (q 24 (by omega) (by omega) _ _).1, (q 16 (by omega) (by omega) _ _).1,
    (q 56 (by omega) (by omega) _ _).2, (q 48 (by omega) (by omega) _ _).2, (q 40 (by omega) (by omega) _ _).2,
    (q 32 (by omega) (by omega) _ _).2, (q 24 (by omega) (by omega) _ _).2, (q 16 (by omega) (by omega) _ _).2,
    MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e8]; omega)),
    MachineState.getMem_setMem_eq]
  exact ⟨rfl, rfl⟩

/-- **`Ok((target, weight))` in the slot after its eight stores**: the target's limbs, the point's header the entry's,
    the coefficients' the frame's, the transcript at the run's last state. -/
theorem out_post {env : Env} {ret top : Word} {regs r' : Reg → Word} {m M : MachineState} {t t2 : Model.TState}
    {point s xs : List E} {v0 v1 : Word} (hS : SwitchPreR env t point s regs m) (h2 : regs .x2 = top)
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 144 ≤ top.toNat) (hB : BaseM env ret top regs m M)
    (hrun : (Model.ringSwitchRust point s).run t = Run2 point s xs t2)
    (h0 : v0 = (Model.limbs (Model.ringTargetRust s (xs.take 8) (xs.drop 8))).1)
    (h1 : v1 = (Model.limbs (Model.ringTargetRust s (xs.take 8) (xs.drop 8))).2)
    (hT : TranscriptAt env M (regs .x14) t2)
    (hV : EVecAt env M (top + 18446744073709551528#64) (Model.ringCoefficientsRust (xs.take 8) (xs.drop 8))) :
    PostS env t point s regs m r' (Stores M (regs .x10) v0 v1 (m.getMem (regs .x11)) (m.getMem (regs .x11 + 8#64))
      (m.getMem (regs .x11 + 16#64)) (M.getMem (top + 18446744073709551528#64))
      (M.getMem (top + 18446744073709551536#64)) (M.getMem (top + 18446744073709551544#64))) := by
  have hlay := env.layout
  have hwS := hC.wS
  have hlS := hwS.lt
  have hnM := hB.1.1.2.1
  have hta : top.toNat ≤ (regs .x10).toNat := by have := hS.1.2.2.1.1; rwa [h2] at this
  have hso := stores_ok (M := M) (T := regs .x14) (v0 := v0) (v1 := v1) (v2 := m.getMem (regs .x11))
    (v3 := m.getMem (regs .x11 + 8#64)) (v4 := m.getMem (regs .x11 + 16#64))
    (v5 := M.getMem (top + 18446744073709551528#64)) (v6 := M.getMem (top + 18446744073709551536#64))
    (v7 := M.getMem (top + 18446744073709551544#64)) hwS
  have hsg := stores_get (M := M) (a := regs .x10) (v0 := v0) (v1 := v1) (v2 := m.getMem (regs .x11))
    (v3 := m.getMem (regs .x11 + 8#64)) (v4 := m.getMem (regs .x11 + 16#64))
    (v5 := M.getMem (top + 18446744073709551528#64)) (v6 := M.getMem (top + 18446744073709551536#64))
    (v7 := M.getMem (top + 18446744073709551544#64)) (by omega)
  have hhM : HeapKept env M (Stores M (regs .x10) v0 v1 (m.getMem (regs .x11)) (m.getMem (regs .x11 + 8#64))
      (m.getMem (regs .x11 + 16#64)) (M.getMem (top + 18446744073709551528#64))
      (M.getMem (top + 18446744073709551536#64)) (M.getMem (top + 18446744073709551544#64))) :=
    ⟨by rw [hso.2.1], fun b hb => keeps_stores (n := 1) (by omega) (.inr (by omega)) b ⟨Nat.le_refl _, by omega⟩⟩
  have hhm := heap_trans (heap_entry hS h2 (by omega) hB.1.1) hhM
  obtain ⟨ptr, cap, hv, hl⟩ := hS.1.2.2.2.2.2.1
  obtain ⟨ptr', cap', hv', hl'⟩ := hV
  have hapT := hS.1.2.2.2.1
  have hapP := hS.2.2.1
  have hpa : proofAddr M (regs .x14) = proofAddr m (regs .x14) := hB.2.2.2
  have hT1 := hS.1.2.1.2
  rw [postS, SwitchPost, hrun]
  simp only [ResultAt, RingWeightAt, Layouts.ResultERingWeight.tagOffset, Layouts.ResultERingWeight.Err.tag,
    Layouts.ResultERingWeight.Ok.f0, Layouts.ERingWeight.f0, Layouts.ERingWeight.f1, Layouts.RingWeight.point,
    Layouts.RingWeight.coefficients, Nat.add_zero, Nat.zero_add, BitVec.add_zero]
  have a40 : regs .x10 + BitVec.ofNat 64 16 + BitVec.ofNat 64 24 = regs .x10 + 40#64 := by rw [BitVec.add_assoc]; rfl
  have c8 : top + 18446744073709551528#64 + BitVec.ofNat 64 8 = top + 18446744073709551536#64 := by
    rw [BitVec.add_assoc]; rfl
  have c16 : top + 18446744073709551528#64 + BitVec.ofNat 64 16 = top + 18446744073709551544#64 := by
    rw [BitVec.add_assoc]; rfl
  have hcap := hv.cap_eq
  simp only [vecCap, Layouts.Vec.cap, BitVec.add_zero] at hcap
  refine ⟨⟨?_, ⟨?_, ?_⟩, ⟨ptr, cap, ⟨?_, ?_, ?_, hv.len_le, hv.cap_lt, keepEList hhm hv.elems (by simpa using hl)⟩,
    hhm.live hl⟩, ⟨ptr', cap', ⟨?_, ?_, ?_, hv'.len_le, hv'.cap_lt, keepEList hhM hv'.elems (by simpa using hl')⟩,
    hhM.live hl'⟩⟩, ?_⟩
  · rw [show regs .x10 + BitVec.ofNat 64 16 = regs .x10 + 16#64 from rfl, hso.2.2.1, hcap]
    intro he
    have he' := congrArg BitVec.toNat he
    have := hv.cap_lt
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at he'
    omega
  · simp only [Layouts.E.c0, BitVec.add_zero]; rw [hsg.1, h0]
  · simp only [Layouts.E.c1]; rw [show regs .x10 + BitVec.ofNat 64 8 = regs .x10 + 8#64 from rfl, hsg.2, h1]
  · rw [← hv.ptr_eq]; simp only [vecPtr, Layouts.Vec.ptr]; exact hso.2.2.2.1
  · rw [← hv.cap_eq]; simp only [vecCap, Layouts.Vec.cap, BitVec.add_zero]; exact hso.2.2.1
  · rw [← hv.len_eq]; simp only [vecLen, Layouts.Vec.len]; exact hso.2.2.2.2.1
  · rw [← hv'.ptr_eq, a40]; simp only [vecPtr, Layouts.Vec.ptr]; rw [c8]; exact hso.2.2.2.2.2.2.1
  · rw [← hv'.cap_eq, a40]; simp only [vecCap, Layouts.Vec.cap, BitVec.add_zero]; exact hso.2.2.2.2.2.1
  · rw [← hv'.len_eq, a40]; simp only [vecLen, Layouts.Vec.len]; rw [c16]; exact hso.2.2.2.2.2.2.2
  · refine hT.keep hT1 (keeps_stores (by omega) ?_) (keeps_stores (by omega) ?_) hhM
    · unfold Apart at hapT; simpa [Layouts.ResultERingWeight.byteSize] using hapT
    · have e : M.getMem (regs .x14 + BitVec.ofNat 64 Layouts.Transcript.proof) = proofAddr m (regs .x14) := hpa
      rw [e]
      unfold Apart at hapP; simpa [Layouts.ResultERingWeight.byteSize] using hapP

/-- A call whose `out` lies at or above the stack's limit keeps the heap. -/
theorem heap_out {env : Env} {M X : MachineState} {top : Word} {out : Word → Prop} (hf : env.Frame top out M X)
    (hout : ∀ b, out b → env.stackLimit.toNat ≤ b.toNat) : HeapKept env M X :=
  HeapKept.of_frame hf (le_trans hf.1 hf.2.1) fun b h => by
    have := hout b h; have := env.layout; have := hf.1; have := hf.2.1; omega

/-- `ring_coefficients`' `out`: the slot at `sp + 0x38`, in the frame. -/
theorem sret_lim {env : Env} {top : Word} {r : Reg → Word} {M : MachineState} {b : Word}
    (r10 : r .x10 = top + 18446744073709551528#64) (hlim : env.stackLimit.toNat + 144 ≤ top.toNat)
    (h : Spec.Whir.SretOut Layouts.Vec.byteSize r M b) : env.stackLimit.toNat ≤ b.toNat ∧ b.toNat < top.toNat := by
  have e88 : (top + 18446744073709551528#64).toNat = top.toNat - 88 := by tn
  simp only [Spec.Whir.SretOut, InRange, Layouts.Vec.byteSize, r10, e88] at h
  omega

/-- After `ring_coefficients`: the run reduced to `Run2`, the transcript at `t2`, the samples at `P`, the
    coefficients a vector at `sp + 0x38`. -/
def W3 (env : Env) (t : Model.TState) (point s : List E) (regs : Reg → Word) (top P : Word) (M : MachineState) :
    Prop :=
  ∃ xs t2, (Model.ringSwitchRust point s).run t = Run2 point s xs t2 ∧ TranscriptAt env M (regs .x14) t2 ∧
    xs.length = 16 ∧ EListAt M P (xs.map Model.limbs) ∧
    EVecAt env M (top + 18446744073709551528#64) (Model.ringCoefficientsRust (xs.take 8) (xs.drop 8))

/-- After `ring_target`: the run reduced to `Run2`, the target in `a0`, `a1`, the transcript at `t2`, the
    coefficients a vector at `sp + 0x38`. -/
def W5 (env : Env) (t : Model.TState) (point s : List E) (regs : Reg → Word) (top : Word) (R : Reg → Word)
    (M : MachineState) : Prop :=
  ∃ xs t2, (Model.ringSwitchRust point s).run t = Run2 point s xs t2 ∧
    R .x10 = (Model.limbs (Model.ringTargetRust s (xs.take 8) (xs.drop 8))).1 ∧
    R .x11 = (Model.limbs (Model.ringTargetRust s (xs.take 8) (xs.drop 8))).2 ∧ TranscriptAt env M (regs .x14) t2 ∧
    EVecAt env M (top + 18446744073709551528#64) (Model.ringCoefficientsRust (xs.take 8) (xs.drop 8))

set_option rv_sym.heap true in
/-- `ring_coefficients(f, g)` into the frame (`sp + 0x38`, instructions 78 to 82): the weight's coefficients. -/
theorem rc_okW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC : Nat} (hnC : 144 + needC ≤ need)
    (hrc : RingCoefficientsW.FnT env p L.ringCoefficients.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {point s : List E}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hS : SwitchPreR env t point s regs m) (h2 : regs .x2 = top)
    (hnext : ∀ P R M, (RRegs top regs P R ∧ BaseM env ret top regs m M ∧ SBlk env P M ∧
        VecT env M (top + 18446744073709551528#64) 16) ∧ W3 env t point s regs top P M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 82, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, (CRegs top regs (M.getMem (top + 18446744073709551488#64)) R ∧ BaseM env ret top regs m M ∧
        SBlk env (M.getMem (top + 18446744073709551488#64)) M) ∧
      (∃ xs t2, (Model.ringSwitchRust point s).run t = Run2 point s xs t2 ∧ TranscriptAt env M (regs .x14) t2 ∧
        xs.length = 16 ∧ EListAt M (M.getMem (top + 18446744073709551488#64)) (xs.map Model.limbs)) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB, hSB⟩, xs, t2, hrun, hT, hl, hE⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  generalize M.getMem (top + 18446744073709551488#64) = P at hR hSB hE
  obtain ⟨hP1, hP2, hP3⟩ := id hSB
  have hrcW := rcW hrc (xs.take 8) (xs.drop 8)
  have hlim0 : env.stackLimit.toNat + 144 ≤ top.toNat := by omega
  have hY : True → _ := fun _ => And.intro (rc_pre hE hl hSB (top := top) (by omega))
    (And.intro hrun (And.intro hT hE))
  clear hrun hT hE hSB
  rv_introT hR
  have hlim : env.stackLimit.toNat + 144 ≤ top.toNat := by omega
  rv_symT hp stop [82] with [hL, hlim] using [hrcW]
  · exact (hY trivial).1 _ (by rf_simp) (by rf_simp) (by rf_simp) (by rf_simp) (by rf_simp)
  have hV1 : VecT env m1 (top + 18446744073709551528#64) 16 :=
    ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩
  have e88 : (top + 18446744073709551528#64).toNat = top.toNat - 88 := by tn
  obtain ⟨hB1, rd1⟩ := base_call hB hlim hret1_14 hret1_25 hret1_15 (fun a ha => .inl (by
      simp only [Spec.Whir.SretOut, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, e88,
        Layouts.Vec.byteSize] at ha
      omega)) keep1_1 (sponge_keep hB hlim keep1_2 fun a ha => by
      simp only [Spec.Whir.SretOut, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, e88,
        Layouts.Vec.byteSize] at ha
      omega)
  obtain ⟨-, hrun, hT, hE⟩ := hY trivial
  have hq := hret1_24
  rw [rcQ] at hq
  simp only [Spec.Whir.RingSwitch.CoefficientsPost, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hq
  have hV := evec_of_fresh hq (by rw [coeffs_length]; simp [hl])
  exact hnext P _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hB1,
    ⟨hP1, by have := hret1_14.1; omega, hP3⟩, hV1⟩, xs, t2, hrun,
    tr_call hS h2 hlim0 hB hT hret1_14 (fun b hb => sret_lim (by rf_simp) hlim hb), hl,
    keepEList (heap_out hret1_14 fun b hb => (sret_lim (by rf_simp) hlim hb).1) hE
      (by unfold Env.Live; simp only [Layouts.E.byteSize, List.length_map, hl]; omega), hV⟩

set_option rv_sym.heap true in
/-- `ring_target(s, f, g)` (instructions 82 to 96): the target in `a0`, `a1`. -/
theorem rt_okW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needT : Nat} (hnT : 144 + needT ≤ need)
    (hrt : RingTargetW.FnT env p L.ringTarget.idx needT)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {point s : List E}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hS : SwitchPreR env t point s regs m) (h2 : regs .x2 = top)
    (hnext : ∀ R M, (DRegs top regs R ∧ BaseM env ret top regs m M ∧
        VecT env M (top + 18446744073709551528#64) 16) ∧ W5 env t point s regs top R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 96, ret, top⟩ :: rest, R, M⟩) :
    ∀ P R M, (RRegs top regs P R ∧ BaseM env ret top regs m M ∧ SBlk env P M ∧
        VecT env M (top + 18446744073709551528#64) 16) ∧ W3 env t point s regs top P M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 82, ret, top⟩ :: rest, R, M⟩ := by
  intro P R M ⟨⟨hR, hB, hSB, hV⟩, xs, t2, hrun, hT, hl, hE, hW3⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  obtain ⟨hP1, hP2, hP3⟩ := id hSB
  have hrtW := rtW hrt s (xs.take 8) (xs.drop 8)
  have hlim0 : env.stackLimit.toNat + 144 ≤ top.toNat := by omega
  have hY : True → _ := fun _ => And.intro (rt_pre hS h2 (by omega) hB.1.1 hE hl hSB)
    (And.intro hrun (And.intro hT hW3))
  clear hrun hT hE hSB hW3
  rv_introT hR
  have hlim : env.stackLimit.toNat + 144 ≤ top.toNat := by omega
  have hs := hC.s
  have hX := PLift.up (And.intro hC (And.intro hB hV))
  clear hC hB hV
  rv_symT hp stop [96] with [hL, hlim] using [hrtW]
  · exact (hY trivial).1 _ (by rf_simp) (by rf_simp) (by rf_simp) (by rf_simp) (by rf_simp)
  obtain ⟨hC, hB, hV⟩ := hX.down
  obtain ⟨-, hrun, hT, hW3⟩ := hY trivial
  have hcode : m1.code = M.code := by assumption
  obtain ⟨hB1, rd1⟩ := base_call hB hlim hret1_14 hcode hret1_15 (fun _ h => h.elim)
    (fun a h _ => keep1_1 a h) (sponge_keep (out' := fun _ => False) hB hlim (fun a h _ => keep1_2 a h)
      fun _ h => h.elim)
  have r : ∀ k : Nat, k ≤ 16 → m1.getMem (top + 18446744073709551528#64 + BitVec.ofNat 64 k) =
      M.getMem (top + 18446744073709551528#64 + BitVec.ofNat 64 k) := fun k hk =>
    rd1 _ (by rw [BitVec.add_assoc, BitVec.toNat_add, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega) id
  have hq := hret1_16
  rw [rtQ] at hq
  simp only [Spec.Whir.RingSwitch.TargetPost] at hq
  have hsp : (top + 18446744073709551472#64).toNat = top.toNat - 144 := by tn
  have e88 : (top + 18446744073709551528#64).toNat = top.toNat - 88 := by tn
  refine hnext _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hB1, vecT_keep hV ?_ (r 8 (by omega))
    (r 16 (by omega)) hret1_14.1⟩, xs, t2, hrun, hq.1, hq.2, tr_call hS h2 hlim0 hB hT hret1_14 (fun _ h => h.elim),
    evec_keep hW3 (by omega) (Env.Frame.keeps_above hret1_14 (by rw [hsp]; omega) (by rw [hsp, e88]; omega)
      fun _ _ h => h) (heap_out hret1_14 fun _ h => h.elim)⟩
  simpa using r 0 (by omega)

/-- The point's header copied into the frame (`sp + 0x20`) keeps the transcript and the coefficients' vector. -/
theorem fin_mem {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {t tc : Model.TState}
    {point s cs : List E} {a b c : Word} (hS : SwitchPreR env t point s regs m) (h2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat + 144 ≤ top.toNat) (hB : BaseM env ret top regs m M)
    (hT : TranscriptAt env M (regs .x14) tc) (hV : EVecAt env M (top + 18446744073709551528#64) cs) :
    TranscriptAt env (((M.setMem (top + 18446744073709551504#64) a).setMem (top + 18446744073709551512#64) b).setMem
      (top + 18446744073709551520#64) c) (regs .x14) tc ∧
    EVecAt env (((M.setMem (top + 18446744073709551504#64) a).setMem (top + 18446744073709551512#64) b).setMem
      (top + 18446744073709551520#64) c) (top + 18446744073709551528#64) cs := by
  have hlay := env.layout
  have e1 : (top + 18446744073709551504#64).toNat = top.toNat - 112 := by tn
  have e2 : (top + 18446744073709551512#64).toNat = top.toNat - 104 := by tn
  have e3 : (top + 18446744073709551520#64).toNat = top.toNat - 96 := by tn
  have e88 : (top + 18446744073709551528#64).toNat = top.toNat - 88 := by tn
  have hnM := hB.1.1.2.1
  have hta : top.toNat ≤ (regs .x14).toNat := by have := hS.1.2.1.1; rwa [h2] at this
  have hq : ProofSafe env M top (regs .x14) := by
    have hq := hS.2.1
    rw [h2] at hq
    unfold ProofSafe at hq ⊢
    rw [show proofAddr M (regs .x14) = proofAddr m (regs .x14) from hB.2.2.2]
    rcases hq with hq | hq
    · exact .inl (by unfold Env.Live at hq ⊢; have := hB.1.1.1; omega)
    · exact .inr hq
  obtain ⟨h1, n1⟩ := heap_set (env := env) (M := M) (a := top + 18446744073709551504#64) (v := a)
    (by rw [e1]; omega) hnM
  obtain ⟨h2', n2⟩ := heap_set (env := env) (M := M.setMem (top + 18446744073709551504#64) a)
    (a := top + 18446744073709551512#64) (v := b) (by rw [e2]; omega) (by rw [n1]; exact hnM)
  obtain ⟨h3, -⟩ := heap_set (env := env) (M := (M.setMem (top + 18446744073709551504#64) a).setMem
    (top + 18446744073709551512#64) b) (a := top + 18446744073709551520#64) (v := c) (by rw [e3]; omega)
    (by rw [n2, n1]; exact hnM)
  have hk : ∀ (x : Word), x.toNat + 8 ≤ top.toNat - 112 ∨ top.toNat - 88 ≤ x.toNat →
      (((M.setMem (top + 18446744073709551504#64) a).setMem (top + 18446744073709551512#64) b).setMem
        (top + 18446744073709551520#64) c).getMem x = M.getMem x := fun x hx => by
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e3]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e2]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e1]; omega))]
  refine ⟨hT.stack hS.1.2.1.2 hta hq hnM fun x hx => hk x (by omega), evec_keep hV (by omega)
    (fun x hx => hk x (by unfold InRange at hx; omega)) (heap_trans (heap_trans h1 h2') h3)⟩

set_option rv_sym.heap true in
/-- The point's header copied into the frame (`sp + 0x20`), to the stores into the slot (instruction 114). -/
theorem fin_okW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {t : Model.TState} {point s : List E}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 144 ≤ need) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) (hC : Ctx env top regs m) (hS : SwitchPreR env t point s regs m) (h2 : regs .x2 = top)
    (hnext : ∀ R M, (GRegs top regs m M R ∧ BaseM env ret top regs m M ∧
        VecT env M (top + 18446744073709551528#64) 16) ∧ W5 env t point s regs top R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 114, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, (DRegs top regs R ∧ BaseM env ret top regs m M ∧ VecT env M (top + 18446744073709551528#64) 16) ∧
      W5 env t point s regs top R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 96, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB, hV⟩, xs, t2, hrun, h10, h11, hT, hW3⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hY : True → ∀ a b c, _ := fun _ a b c => fin_mem (a := a) (b := b) (c := c) hS h2 (by omega) hB hT hW3
  have hZ : True → _ := fun _ => hrun
  clear hT hW3 hrun
  rv_introT hR
  have hwP : InWin env (regs .x11) 24 := hC.vP.1
  have haP := hC.vP.2.1.2.1
  have hlim : env.stackLimit.toNat + 144 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hC (And.intro hB hV))
  clear hC hB hV
  rv_symT hp stop [114] with [hlim]
  obtain ⟨hC, hB, hV⟩ := hX.down
  have hnM := hB.1.1.2.1
  have pk := point_kept hC hB (by omega) (by omega)
  refine hnext _ _ ⟨⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, xs, t2, hZ trivial, ?_, ?_,
    (hY trivial _ _ _).1, (hY trivial _ _ _).2⟩
  iterate 8 · rfl
  all_goals try simp only [Tactic.rf]
  · simpa using pk 0 (by omega)
  · exact pk 8 (by omega)
  · exact pk 16 (by omega)
  iterate 3 simp (disch := decide) only [getMem_setMem_off]
  · refine base_slot (base_slot (base_slot hB hlim ?_ ?_) hlim ?_ ?_) hlim ?_ ?_ <;> tn
  · have hlay := env.layout
    have n : ∀ c : Word, 2 ^ 64 - 144 ≤ c.toNat → top + c ≠ env.nextAddr := fun c hc =>
      Tactic.ne_of_toNat (by rw [BitVec.toNat_add]; omega)
    refine vecT_keep hV (by simp (disch := decide) only [getMem_setMem_off]) ?_ ?_ ?_
    · rw [BitVec.add_assoc]; simp (disch := decide) only [BitVec.reduceAdd, getMem_setMem_off]
    · rw [BitVec.add_assoc]; simp (disch := decide) only [BitVec.reduceAdd, getMem_setMem_off]
    · rw [Tactic.next_setMem (n _ (by decide)), Tactic.next_setMem (n _ (by decide)),
        Tactic.next_setMem (n _ (by decide))]
  · exact h10
  · exact h11

set_option rv_sym.heap true in
/-- The target and the two headers into the slot, the return (instruction 114): `Ok((target, weight))`. -/
theorem out_okW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {t : Model.TState} {point s : List E}
    (hk : ∀ r' m', HoldsT.post env (PostKW env t point s) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 144 ≤ need)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hS : SwitchPreR env t point s regs m) (h2 : regs .x2 = top) :
    ∀ R M, (GRegs top regs m M R ∧ BaseM env ret top regs m M ∧ VecT env M (top + 18446744073709551528#64) 16) ∧
      W5 env t point s regs top R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 114, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB, hV⟩, xs, t2, hrun, h10, h11, hT, hW3⟩
  have hX' : True → ∀ r', PostS env t point s regs m r' (Stores M (regs .x10) (R .x10) (R .x11)
      (m.getMem (regs .x11)) (m.getMem (regs .x11 + 8#64)) (m.getMem (regs .x11 + 16#64))
      (M.getMem (top + 18446744073709551528#64)) (M.getMem (top + 18446744073709551536#64))
      (M.getMem (top + 18446744073709551544#64))) := fun _ _ =>
    out_post hS h2 hC (by omega) hB hrun h10 h11 hT hW3
  clear hrun hT hW3 h10 h11
  have hM := hB.1
  rv_introT hR
  rv_introT hM
  have hwS := hC.wS
  have haS := hC.aS
  have hoS := hC.oS
  have hlim : env.stackLimit.toNat + 144 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hC (And.intro hB hV))
  clear hC hB hV
  rv_symT hp with [hlim]
  all_goals
    obtain ⟨hC, hB, hV⟩ := hX.down
    have hlS := hwS.lt
    have hlT := hC.tT.2.1.lt
    have e : ∀ k : Nat, k < 64 → (regs .x10 + BitVec.ofNat 64 k).toNat = (regs .x10).toNat + k := fun k hk =>
      toNat_add_ofNat (by omega)
    have o : ∀ k : Nat, k < 64 → Out regs m (regs .x10 + BitVec.ofNat 64 k) := fun k hk =>
      Or.inl ⟨by rw [e k hk]; omega, by rw [e k hk]; omega⟩
    have n : ∀ k : Nat, k < 64 → regs .x10 + BitVec.ofNat 64 k ≠ env.nextAddr := fun k hk => hwS.ne_next_add hk
    have o0 : Out regs m (regs .x10) := Or.inl ⟨Nat.le_refl _, by omega⟩
    have n0 : regs .x10 ≠ env.nextAddr := hwS.ne_next (Nat.le_refl _) (by omega)
    have hso := stores_ok (M := M) (T := regs .x14) (v0 := R .x10) (v1 := R .x11) (v2 := m.getMem (regs .x11))
      (v3 := m.getMem (regs .x11 + 8#64)) (v4 := m.getMem (regs .x11 + 16#64))
      (v5 := M.getMem (top + 18446744073709551528#64)) (v6 := M.getMem (top + 18446744073709551536#64))
      (v7 := M.getMem (top + 18446744073709551544#64)) hwS
    have hsT := hso.1 hB.2.1.1 hC.apST hlT
  · exact Tactic.frame_out (Tactic.frame_out (Tactic.frame_out (Tactic.frame_out (Tactic.frame_out (Tactic.frame_out
      (Tactic.frame_out (Tactic.frame_out hM_1 o0 n0) (o 8 (by omega)) (n 8 (by omega))) (o 16 (by omega))
      (n 16 (by omega))) (o 24 (by omega)) (n 24 (by omega))) (o 32 (by omega)) (n 32 (by omega)))
      (o 40 (by omega)) (n 40 (by omega))) (o 48 (by omega)) (n 48 (by omega))) (o 56 (by omega)) (n 56 (by omega))
  · exact hsT.1
  · exact hsT.2.1
  · exact hsT.2.2.1
  · exact hsT.2.2.2
  · intro _
    have hnS := hso.2.1
    refine ⟨vecT_copy hC.vP (hwS.sub (by have := e 16 (by omega); omega) (by have := e 16 (by omega); omega))
      (by have := e 16 (by omega); omega) hso.2.2.1 hso.2.2.2.1 hso.2.2.2.2.1 (by rw [hnS]; exact hM_1.1),
      vecT_copy hV (hwS.sub (by have := e 40 (by omega); omega) (by have := e 40 (by omega); omega))
      (by have := e 40 (by omega); omega) hso.2.2.2.2.2.1 ?_ ?_ (by rw [hnS])⟩
    · rw [hso.2.2.2.2.2.2.1]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    · rw [hso.2.2.2.2.2.2.2]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  · exact hX' trivial _

end Rv64mc.Proof.Whir.RingSwitchW
