/-
  Rv64mc.Proof.Whir.RingSwitchB

  `ring_switch(point, s, transcript)` never aborts (`specB`) from `PreB`: `RingSwitchT.PreT`, no ground challenge
  waiting (`grind_check`'s `PreBP`), the proof's stream `Placed`, the heap at entry holding `rsBudget` (`samples(16)`'s
  `1184`, `ring_coefficients`' `rcBudget` at `g.len = 8`, `55494`, and `ring_target`'s `64 s.len + 142`), and `s`
  `Placed`. It returns `RingSwitchT.PostT` and, on `Ok`, no ground challenge waiting: `grind_check(13)` may leave one,
  `samples(16)` takes it, and nothing after touches the sponge.

  The parts are `RingSwitchT`'s, cut at the same instructions, carrying `BaseB` after `samples` (`BaseM`, the ground
  tag `none`, the heap left after `NEXT`): `errB`, `samB`, `lenB`, `rcB`, `rtB`, `finB`, `outB`, `midB`, `keptB`.

  ## Main definitions

  * `rsBudget`, `PreB`, `PostB`, `specB`, `PostKB`, `BaseB`, `GrindW`, `SamplesW`, `RcW`, `RtW`

  ## Main results

  * `ground_keep`, `ground_slot`, `ground_stores`
  * `errB`, `samB`, `lenB`, `rcB`, `rtB`, `finB`, `outB`, `midB`, `keptB`, `total`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Whir.RingSwitchT
import Rv64mc.Proof.Transcript.GrindCheckB
import Rv64mc.Proof.Transcript.SamplesB
import Rv64mc.Proof.Whir.RingCoefficientsB
import Rv64mc.Proof.Whir.RingTargetB

namespace Rv64mc.Proof.Whir.RingSwitchB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Transcript
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Whir.RingSwitchT
open Rv64mc.Gen.Verifier.RingSwitch.RingSwitch (Link tmpl)

/-- `ring_switch`'s heap: `samples(16)`, `ring_coefficients` at `g.len = 8`, `ring_target` at `s.len` (`a3`). -/
def rsBudget (regs : Reg → Word) (_m : MachineState) : Nat := 56820 + 64 * (regs .x13).toNat

/-- The precondition with no abort: `PreT`, no ground challenge waiting, the stream `Placed`, `Fits`, `s` unless
    empty `Placed`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Ground m (regs .x14) false ∧ StreamPlaced env m (regs .x14) ∧ Fits env rsBudget regs m ∧
    ((regs .x13).toNat = 0 ∨ Placed env m (regs .x12) (16 * (regs .x13).toNat))

/-- The postcondition with no abort: `PostT`, and on `Ok` no ground challenge waiting. -/
def PostB (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧
    (m'.getMem (regs .x10 + 16#64) ≠ 18446744073709551615#64 → Ground m' (regs .x14) false)

/-- **`ring_switch` with no abort**: `PreB` to `PostB`, writing at most the slot, the sponge and the stream offset. -/
def specB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostB env) RingSwitchT.Out

/-- What the run gives: `PostK`, on `Ok` the ground tag `none`. -/
def PostKB (env : Env) (regs : Reg → Word) (_m : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  SpongeT env m' (regs .x14) ∧ OkW env regs m' ∧
    (m'.getMem (regs .x10 + 16#64) ≠ 18446744073709551615#64 → m'.getMem (regs .x14) = 0#64)

/-- What the parts keep after `samples`: `BaseM`, no ground challenge waiting, `k` bytes of heap after `NEXT`. -/
def BaseB (env : Env) (ret top : Word) (regs : Reg → Word) (m M : MachineState) (k : Nat) : Prop :=
  BaseM env ret top regs m M ∧ Ground M (regs .x14) false ∧ (env.next M).toNat + k ≤ env.heapEnd.toNat

/-- `grind_check` with no abort, `NEXT` kept (`BoolB1c.grindCheckW`). -/
def GrindW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (GrindCheckB.PreBP env)
    (fun r m r' m' => GrindCheckB.PostB env r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
    GrindCheck.Out

/-- `samples` with no abort and its heap use (`BoolB1c.samplesW`). -/
def SamplesW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (SamplesB.PreB env)
    (fun r m r' m' => SamplesB.PostB env r m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + SamplesB.samplesBudget r m)
    (NextScalar.Out Layouts.Vec.byteSize)

/-- `ring_coefficients` with no abort and its heap use (`BoolB2a3.ringCoefficientsW`). -/
def RcW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (RingCoefficientsB.PreB env)
    (fun r m r' m' => RingCoefficientsT.PostT env r m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + RingCoefficientsB.rcBudget r m)
    (Spec.Whir.SretOut Layouts.Vec.byteSize)

/-- `ring_target` with no abort and its heap use (`BoolB2a2.ringTargetW`). -/
def RtW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (RingTargetB.PreB env)
    (fun r m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + RingTargetB.rtBudget r m)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **The ground tag kept by a call writing at most words of the frame**, the transcript owned by the caller. -/
theorem ground_keep {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {out' : Word → Prop}
    (hB : BaseM env ret top regs m M) (hlim : env.stackLimit.toNat + 144 ≤ top.toNat)
    (hk : ∀ a : Word, a.toNat < (env.next M).toNat ∨ (top + 18446744073709551472#64).toNat ≤ a.toNat → ¬ out' a →
      X.getMem a = M.getMem a)
    (hout : ∀ a, out' a → top.toNat - 144 ≤ a.toNat ∧ a.toNat + 64 < top.toNat)
    (hg : Ground M (regs .x14) false) : Ground X (regs .x14) false := by
  obtain ⟨hM, -, hO, -⟩ := hB
  have hlay := env.layout
  have hnM := hM.1.2.1
  have hsp : (top + 18446744073709551472#64).toNat = top.toNat - 144 := by tn
  have hO1 := hO.1.1
  simp only [Layouts.Transcript.byteSize] at hO1
  show X.getMem _ = _
  rw [hk _ (by omega) fun h => by have := hout _ h; omega]
  exact hg

/-- **The ground tag kept by a store into the frame** below the slots. -/
theorem ground_slot {env : Env} {ret top a v : Word} {regs : Reg → Word} {m M : MachineState}
    (hB : BaseM env ret top regs m M) (hlim : env.stackLimit.toNat + 144 ≤ top.toNat)
    (hlo : top.toNat - 144 ≤ a.toNat) (hhi : a.toNat + 72 ≤ top.toNat) (hg : Ground M (regs .x14) false) :
    Ground (M.setMem a v) (regs .x14) false := by
  have hlay := env.layout
  have hnM := hB.1.1.2.1
  have hO1 := hB.2.2.1.1.1
  simp only [Layouts.Transcript.byteSize] at hO1
  show (M.setMem a v).getMem _ = _
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  exact hg

/-- A store missing the ground tag's word keeps it. -/
theorem ground_setMem {M : MachineState} {T b v : Word} {g : Bool} (hg : Ground M T g)
    (hb : b.toNat + 8 ≤ T.toNat ∨ T.toNat + 8 ≤ b.toNat) : Ground (M.setMem b v) T g := by
  have hne : T ≠ b := Tactic.ne_of_toNat (by omega)
  cases g <;> (show (M.setMem b v).getMem T = _; rw [MachineState.getMem_setMem_ne hne]; exact hg)

/-- **The slot's stores**, apart from the transcript, keep the ground tag. -/
theorem ground_stores {env : Env} {M : MachineState} {a T v0 v1 v2 v3 v4 v5 v6 v7 : Word} {g : Bool}
    (hw : InWin env a 64) (hg : Ground M T g) (hap : Apart a 64 T Layouts.Transcript.byteSize) :
    Ground (Stores M a v0 v1 v2 v3 v4 v5 v6 v7) T g := by
  have hlt := hw.lt
  unfold Apart at hap
  simp only [Layouts.Transcript.byteSize] at hap
  have e : ∀ k : Nat, k < 64 → (a + BitVec.ofNat 64 k).toNat = a.toNat + k := fun k hk => toNat_add_ofNat (by omega)
  have s : ∀ k : Nat, k ≤ 56 → (a + BitVec.ofNat 64 k).toNat + 8 ≤ T.toNat ∨ T.toNat + 8 ≤
      (a + BitVec.ofNat 64 k).toNat := fun k hk => by rw [e k (by omega)]; omega
  exact ground_setMem (ground_setMem (ground_setMem (ground_setMem (ground_setMem (ground_setMem (ground_setMem
    (ground_setMem hg (by omega)) (s 8 (by omega))) (s 16 (by omega))) (s 24 (by omega))) (s 32 (by omega)))
    (s 40 (by omega))) (s 48 (by omega))) (s 56 (by omega))

set_option rv_sym.heap true in
/-- On `grind_check`'s error (instruction 20): `err_ok`, the tag's conjunct vacuous (`-1` at `16`). -/
theorem errB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostKB env) RingSwitchT.Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 144 ≤ need)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) :
    ∀ R M, BRegs top regs R ∧ R .x12 = 18446744073709551615#64 ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 40, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, h12, hB⟩
  have hM := hB.1
  have hsT := hB.2.1.1
  have hc0 := hM.2.1
  have hn0 := hM.1.1
  rv_introT hR
  rv_introT hM
  have hwS := hC.wS
  have haS := hC.aS
  have hoS := hC.oS
  have hlim : env.stackLimit.toNat + 144 ≤ top.toNat := by omega
  rv_symT hp with [hlim]
  all_goals try exact fun h => absurd h12 h
  all_goals
    have hlS := hwS.lt
    have hw24 : InWin env (regs .x10) 24 := hwS.sub (Nat.le_refl _) (by omega)
    have hap24 : Apart (regs .x10) 24 (regs .x14) Layouts.Transcript.byteSize := by
      have := hC.apST; unfold Apart at this ⊢; omega
    have o : ∀ k : Nat, k < 64 → RingSwitchT.Out regs m (regs .x10 + BitVec.ofNat 64 k) := fun k hk =>
      Or.inl ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩
    have n : ∀ k : Nat, k < 64 → regs .x10 + BitVec.ofNat 64 k ≠ env.nextAddr := fun k hk => hwS.ne_next_add hk
    have o0 : RingSwitchT.Out regs m (regs .x10) := Or.inl ⟨Nat.le_refl _, by omega⟩
    have n0 : regs .x10 ≠ env.nextAddr := hwS.ne_next (Nat.le_refl _) (by omega)
  · exact Tactic.frame_out (Tactic.frame_out (Tactic.frame_out hM_1 o0 n0) (o 8 (by omega)) (n 8 (by omega)))
      (o 16 (by omega)) (n 16 (by omega))
  · exact (NextScalarsT.sret_spongeT hw24 hsT hap24 hC.tT.2.1.lt).2.2.1
  · exact (NextScalarsT.sret_spongeT hw24 hsT hap24 hC.tT.2.1.lt).2.2.2

/-- A bound rewritten by an equation on its budget. -/
theorem bud_le {a b c d : Nat} (h : a ≤ b + c) (e : c = d) : a ≤ b + d := e ▸ h

/-- A heap bound carried to a memory with the same `NEXT`. -/
theorem nb_of_eq {env : Env} {M m : MachineState} {k : Nat} (h : env.next M = env.next m)
    (hF : (env.next m).toNat + k ≤ env.heapEnd.toNat) : (env.next M).toNat + k ≤ env.heapEnd.toNat := h ▸ hF

/-- `samples(16)`'s budget. -/
theorem sb_eq {R : Reg → Word} {M : MachineState} (h : R .x12 = 16#64) : SamplesB.samplesBudget R M = 1184 := by
  unfold SamplesB.samplesBudget; rw [h]; rfl

/-- `ring_coefficients`' budget at `g.len = 8`. -/
theorem rc_eq {R : Reg → Word} {M : MachineState} (h : R .x13 = 8#64) :
    RingCoefficientsB.rcBudget R M = 55494 := by
  unfold RingCoefficientsB.rcBudget; rw [h]; rfl

/-- `ring_target`'s budget at `s.len`. -/
theorem rt_eq {R regs : Reg → Word} {M : MachineState} (h : R .x11 = regs .x13) :
    RingTargetB.rtBudget R M = 64 * (regs .x13).toNat + 142 := by
  unfold RingTargetB.rtBudget; rw [h]

set_option rv_sym.heap true in
/-- `samples(16)` into the frame (instruction 48), to the length's load: `samples` under `Fits`, the tag `none`
    after it, `NEXT` at most `1184` higher. -/
theorem samB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS : Nat} (hnS : 144 + needS ≤ need) (hsa : SamplesW env p L.samples.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hnext : ∀ R M, BRegs top regs R ∧ BaseB env ret top regs m M (55636 + 64 * (regs .x13).toNat) ∧
        M.getMem (top + 18446744073709551496#64) = 16#64 ∧ SBlk env (M.getMem (top + 18446744073709551488#64)) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 58, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, BRegs top regs R ∧ BaseM env ret top regs m M ∧
        (env.next M).toNat + rsBudget regs m ≤ env.heapEnd.toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 48, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB, hF⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  rv_introT hR
  have hlim : env.stackLimit.toNat + 144 ≤ top.toNat := by omega
  have hFx := PLift.up hF
  clear hF
  rv_symT hp stop [58] with [hL, hlim] using [hsa]
  all_goals try first
    | (have hF := hFx.down; unfold rsBudget at hF
       rw [sb_eq (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])]; omega)
    | (obtain ⟨-, ⟨⟨_, _, _, _⟩, _, _, _, _, _⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩, -⟩ := hB; assumption)
  have hlay := env.layout
  obtain ⟨hB1, -⟩ := base_call hB hlim hret1_14 hret1_29 hret1_15 (fun a ha => by
    simp only [NextScalar.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
      Layouts.Vec.byteSize] at ha
    have e : (top + 18446744073709551480#64).toNat = top.toNat - 136 := by tn
    rcases ha with h | h | h
    · rw [e] at h; exact .inl ⟨by omega, by omega⟩
    · exact .inr (.inl h)
    · exact .inr (.inr h)) keep1_1 ⟨hret1_23, hret1_24, hret1_25, hret1_26⟩
  rw [sb_eq (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])] at hret1_28
  have hF := hFx.down
  unfold rsBudget at hF
  obtain ⟨-, -, -, bP, bL⟩ := Runtime.SavedT.hdr_at top 18446744073709551480#64 m1
  obtain ⟨bc, bp, -, -, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551480#64 m1
  simp only [BitVec.reduceAdd] at bP bL bp
  have h16 : m1.getMem (top + 18446744073709551496#64) = 16#64 := bL ▸ hret1_22
  rw [bc, bp] at hret1_19
  have hcl := hret1_21
  simp only [vecLen, vecCap, Layouts.Vec.len, Layouts.Vec.cap, BitVec.add_zero] at hcl
  rw [BitVec.add_assoc, show (18446744073709551480#64 : Word) + 16#64 = 18446744073709551496#64 from rfl,
    h16] at hcl
  refine hnext _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨hB1, hret1_27 (by decide), by omega⟩,
    h16, ?_⟩
  obtain ⟨h1, h2, h3⟩ := hret1_19.resolve_left (by simp only [BitVec.toNat_ofNat] at hcl; omega)
  unfold Env.Live at h2
  exact ⟨h1, by simp only [BitVec.toNat_ofNat] at hcl; nlinarith, h3⟩

set_option rv_sym.heap true in
/-- The samples' length checked against `8` (instruction 58 to 78): `len_ok`, `BaseB` carried. -/
theorem lenB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need k : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 144 ≤ need)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hnext : ∀ R M, CRegs top regs (M.getMem (top + 18446744073709551488#64)) R ∧ BaseB env ret top regs m M k ∧
        SBlk env (M.getMem (top + 18446744073709551488#64)) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, BRegs top regs R ∧ BaseB env ret top regs m M k ∧
        M.getMem (top + 18446744073709551496#64) = 16#64 ∧ SBlk env (M.getMem (top + 18446744073709551488#64)) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 58, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB, h16, hS⟩
  have hc0 := hB.1.1.2.1
  have hn0 := hB.1.1.1.1
  have hs0 := hB.1.1.2.2.1
  rv_introT hR
  have hlim : env.stackLimit.toNat + 144 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hB hS)
  clear hB hS
  rv_symT hp stop [78] with [hlim]
  · exact absurd hc (by rw [h16]; decide)
  · refine hnext _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩,
      hX.down.1, hX.down.2⟩
    all_goals simp only [Tactic.rf]; rw [h16]; rfl

set_option rv_sym.heap true in
/-- `ring_coefficients` into the frame (`sp + 0x38`) under `Fits` (instruction 78 to 82): the tag kept, `NEXT` at
    most `55494` higher. -/
theorem rcB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC : Nat} (hnC : 144 + needC ≤ need) (hrc : RcW env p L.ringCoefficients.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hnext : ∀ P R M, RRegs top regs P R ∧ BaseB env ret top regs m M (64 * (regs .x13).toNat + 142) ∧
        SBlk env P M ∧ VecT env M (top + 18446744073709551528#64) 16 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 82, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, CRegs top regs (M.getMem (top + 18446744073709551488#64)) R ∧
        BaseB env ret top regs m M (55636 + 64 * (regs .x13).toNat) ∧
        SBlk env (M.getMem (top + 18446744073709551488#64)) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, ⟨hB, hg, hF⟩, hS⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  obtain ⟨hP1, hP2, hP3⟩ := hS
  generalize M.getMem (top + 18446744073709551488#64) = P at hR hP1 hP2 hP3
  rv_introT hR
  have hlim : env.stackLimit.toNat + 144 ≤ top.toNat := by omega
  have hFx := PLift.up (And.intro hF hg)
  clear hF hg
  rv_symT hp stop [82] with [hL, hlim] using [hrc]
  · unfold Fits
    rw [rc_eq (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])]
    have := hFx.down.1
    omega
  have hV1 : VecT env m1 (top + 18446744073709551528#64) 16 :=
    ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩
  have e88 : (top + 18446744073709551528#64).toNat = top.toNat - 88 := by tn
  obtain ⟨hF, hg⟩ := hFx.down
  have hb := bud_le hret1_24 (rc_eq (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]))
  have hg1 := ground_keep hB hlim keep1_2 (fun a ha => by
    simp only [Spec.Whir.SretOut, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, e88,
      Layouts.Vec.byteSize] at ha
    omega) hg
  obtain ⟨hB1, -⟩ := base_call hB hlim hret1_14 hret1_25 hret1_15 (fun a ha => .inl (by
      simp only [Spec.Whir.SretOut, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, e88,
        Layouts.Vec.byteSize] at ha
      omega)) keep1_1 (sponge_keep hB hlim keep1_2 fun a ha => by
      simp only [Spec.Whir.SretOut, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, e88,
        Layouts.Vec.byteSize] at ha
      omega)
  exact hnext P _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨hB1, hg1, by omega⟩,
    ⟨hP1, by have := hret1_14.1; omega, hP3⟩, hV1⟩

set_option rv_sym.heap true in
/-- `ring_target(s, f, g)` under `Fits` (instruction 82 to 96): the tag kept. -/
theorem rtB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needT : Nat} (hnT : 144 + needT ≤ need) (hrt : RtW env p L.ringTarget.idx needT)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hps : (regs .x13).toNat = 0 ∨ Placed env m (regs .x12) (16 * (regs .x13).toNat))
    (hnext : ∀ R M, DRegs top regs R ∧ (BaseM env ret top regs m M ∧ Ground M (regs .x14) false) ∧
        VecT env M (top + 18446744073709551528#64) 16 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 96, ret, top⟩ :: rest, R, M⟩) :
    ∀ P R M, RRegs top regs P R ∧ BaseB env ret top regs m M (64 * (regs .x13).toNat + 142) ∧ SBlk env P M ∧
        VecT env M (top + 18446744073709551528#64) 16 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 82, ret, top⟩ :: rest, R, M⟩ := by
  intro P R M ⟨hR, ⟨hB, hg, hF⟩, hS, hV⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  obtain ⟨hP1, hP2, hP3⟩ := hS
  rv_introT hR
  have hlim : env.stackLimit.toNat + 144 ≤ top.toNat := by omega
  have hs := hC.s
  have hX := PLift.up (And.intro hC (And.intro hB (And.intro hV (And.intro hF (And.intro hg hps)))))
  clear hC hB hV hF hg hps
  rv_symT hp stop [96] with [hL, hlim] using [hrt]
  · obtain ⟨-, -, -, hF, -, -⟩ := hX.down
    rw [rt_eq (regs := regs) (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])]
    omega
  · obtain ⟨-, -, -, -, -, hps⟩ := hX.down
    exact hps.imp id fun h => h.imp (fun h' => by omega) id
  obtain ⟨hC, hB, hV, -, hg, -⟩ := hX.down
  obtain ⟨hB1, rd1⟩ := base_call hB hlim hret1_14 hret1_17 hret1_15 (fun _ h => h.elim)
    (fun a h _ => keep1_1 a h) (sponge_keep (out' := fun _ => False) hB hlim (fun a h _ => keep1_2 a h)
      fun _ h => h.elim)
  have hg1 := ground_keep (out' := fun _ => False) hB hlim (fun a h _ => keep1_2 a h) (fun _ h => h.elim) hg
  have r : ∀ k : Nat, k ≤ 16 → m1.getMem (top + 18446744073709551528#64 + BitVec.ofNat 64 k) =
      M.getMem (top + 18446744073709551528#64 + BitVec.ofNat 64 k) := fun k hk =>
    rd1 _ (by rw [BitVec.add_assoc, BitVec.toNat_add, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega) id
  refine hnext _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨hB1, hg1⟩,
    vecT_keep hV ?_ (r 8 (by omega)) (r 16 (by omega)) hret1_14.1⟩
  simpa using r 0 (by omega)

set_option rv_sym.heap true in
/-- `grind_check(13)` with no abort (instruction 32), then the branch on its result. -/
theorem midB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needG : Nat} (hnG : 144 + needG ≤ need) (hgc : GrindW env p L.grindCheck.idx needG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (herr : ∀ R M, BRegs top regs R ∧ R .x12 = 18446744073709551615#64 ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 40, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, BRegs top regs R ∧ BaseM env ret top regs m M ∧
        (env.next M).toNat + rsBudget regs m ≤ env.heapEnd.toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 48, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, ARegs top regs R ∧ BaseM env ret top regs m M ∧ Ground M (regs .x14) false ∧
        StreamPlaced env M (regs .x14) ∧ (env.next M).toNat + rsBudget regs m ≤ env.heapEnd.toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 32, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hinv, hBM, hg, hsp, hF⟩
  have hc0 := hBM.1.2.1
  have hn0 := hBM.1.1.1
  have hs0 := hBM.1.2.2.1
  rv_introT hinv
  have hlim : env.stackLimit.toNat + 144 ≤ top.toNat := by omega
  have hFx := PLift.up hF
  clear hF
  rv_symT hp stop [36] with [hL, hlim] using [hgc]
  all_goals try exact hg
  all_goals try (obtain ⟨-, ⟨⟨_, _, _, _⟩, _, _, _, _, _⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩, -⟩ := hBM; assumption)
  have hT1 : TranscriptAtT env m1 (regs .x14) :=
    ⟨⟨hret1_16, hret1_17, hret1_18, hret1_19⟩, hret1_20, hret1_21, hret1_22, hret1_23, hret1_24⟩
  obtain ⟨hB1, -⟩ := base_call hBM hlim hret1_14 hret1_32 hret1_15 (fun a ha => by
    simp only [GrindCheck.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at ha
    exact Or.inr ha) keep1_1 hT1.1
  have hc1 := hret1_32.trans hc0
  have hn1 := hret1_14.1
  have hs1 := hret1_15
  have hF1 := PLift.up (show (env.next m1).toNat + rsBudget regs m ≤ env.heapEnd.toNat by
    have := hFx.down; omega)
  clear hret1_14 hret1_16 hret1_17 hret1_18 hret1_19 hret1_20 hret1_21 hret1_22 hret1_23 hret1_24 hret1_25 hret1_26
    hret1_27 hret1_28 hret1_29 hret1_30 hret1_31 hret1_32 keep1_1 keep1_2 hT1 hBM hFx hg hsp
  have hwS := hC.wS
  have haS := hC.aS
  have hoS := hC.oS
  rv_symT hp stop [40, 48] with [hL, hlim]
  · exact hok _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hB1, hF1.down⟩
  · exact herr _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, hB1⟩

/-- **The ground tag kept by a frame writing nothing outside the stack and the allocations**, the transcript owned. -/
theorem ground_frame {env : Env} {m m' : MachineState} {top a : Word} {g : Bool} (hg : Ground m a g)
    (ho : OwnedT env m top a) (hf : env.Frame top Tactic.F m m') (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hlim : env.stackLimit.toNat ≤ top.toNat) : Ground m' a g := by
  have h := getMem_owned_out (k := 0) hf hnx hlim ho.1 (by simp only [Layouts.Transcript.byteSize]; omega) id
  simp only [BitVec.add_zero] at h
  cases g <;> (show m'.getMem a = _; rw [h]; exact hg)

set_option rv_sym.heap true in
/-- The target and the two headers into the slot, the return (instruction 114): `out_ok`, the tag kept. -/
theorem outB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostKB env) RingSwitchT.Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 144 ≤ need)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) :
    ∀ R M, GRegs top regs m M R ∧ (BaseM env ret top regs m M ∧ Ground M (regs .x14) false) ∧
        VecT env M (top + 18446744073709551528#64) 16 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 114, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, ⟨hB, hg⟩, hV⟩
  have hM := hB.1
  rv_introT hR
  rv_introT hM
  have hwS := hC.wS
  have haS := hC.aS
  have hoS := hC.oS
  have hlim : env.stackLimit.toNat + 144 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hC (And.intro hB (And.intro hV hg)))
  clear hC hB hV hg
  rv_symT hp with [hlim]
  all_goals
    obtain ⟨hC, hB, hV, hg⟩ := hX.down
    have hlS := hwS.lt
    have hlT := hC.tT.2.1.lt
    have e : ∀ k : Nat, k < 64 → (regs .x10 + BitVec.ofNat 64 k).toNat = (regs .x10).toNat + k := fun k hk =>
      toNat_add_ofNat (by omega)
    have o : ∀ k : Nat, k < 64 → RingSwitchT.Out regs m (regs .x10 + BitVec.ofNat 64 k) := fun k hk =>
      Or.inl ⟨by rw [e k hk]; omega, by rw [e k hk]; omega⟩
    have n : ∀ k : Nat, k < 64 → regs .x10 + BitVec.ofNat 64 k ≠ env.nextAddr := fun k hk => hwS.ne_next_add hk
    have o0 : RingSwitchT.Out regs m (regs .x10) := Or.inl ⟨Nat.le_refl _, by omega⟩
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
  · exact fun _ => ground_stores hwS hg hC.apST

set_option rv_sym.heap true in
/-- The point's header copied into the frame (instruction 96 to 114): `fin_ok`, the tag kept. -/
theorem finB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 144 ≤ need) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) (hC : Ctx env top regs m)
    (hnext : ∀ R M, GRegs top regs m M R ∧ (BaseM env ret top regs m M ∧ Ground M (regs .x14) false) ∧
        VecT env M (top + 18446744073709551528#64) 16 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 114, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, DRegs top regs R ∧ (BaseM env ret top regs m M ∧ Ground M (regs .x14) false) ∧
        VecT env M (top + 18446744073709551528#64) 16 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 96, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, ⟨hB, hg⟩, hV⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  rv_introT hR
  have hwP : InWin env (regs .x11) 24 := hC.vP.1
  have haP := hC.vP.2.1.2.1
  have hlim : env.stackLimit.toNat + 144 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hC (And.intro hB (And.intro hV hg)))
  clear hC hB hV hg
  rv_symT hp stop [114] with [hlim]
  obtain ⟨hC, hB, hV, hg⟩ := hX.down
  have hnM := hB.1.1.2.1
  have pk := point_kept hC hB (by omega) (by omega)
  refine hnext _ _ ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  iterate 8 · rfl
  all_goals try simp only [Tactic.rf]
  · simpa using pk 0 (by omega)
  · exact pk 8 (by omega)
  · exact pk 16 (by omega)
  iterate 3 simp (disch := decide) only [getMem_setMem_off]
  · refine base_slot (base_slot (base_slot hB hlim ?_ ?_) hlim ?_ ?_) hlim ?_ ?_ <;> tn
  · refine ground_slot (base_slot (base_slot hB hlim ?_ ?_) hlim ?_ ?_) hlim ?_ ?_
      (ground_slot (base_slot hB hlim ?_ ?_) hlim ?_ ?_ (ground_slot hB hlim ?_ ?_ hg)) <;> tn
  · have hlay := env.layout
    have n : ∀ c : Word, 2 ^ 64 - 144 ≤ c.toNat → top + c ≠ env.nextAddr := fun c hc =>
      Tactic.ne_of_toNat (by rw [BitVec.toNat_add]; omega)
    refine vecT_keep hV (by simp (disch := decide) only [getMem_setMem_off]) ?_ ?_ ?_
    · rw [BitVec.add_assoc]; simp (disch := decide) only [BitVec.reduceAdd, getMem_setMem_off]
    · rw [BitVec.add_assoc]; simp (disch := decide) only [BitVec.reduceAdd, getMem_setMem_off]
    · rw [Tactic.next_setMem (n _ (by decide)), Tactic.next_setMem (n _ (by decide)),
        Tactic.next_setMem (n _ (by decide))]

set_option rv_sym.heap true in
/-- **`ring_switch` returns `PostKB`**: the prologue, then the parts. -/
theorem keptB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needG needS needC needT : Nat} (hnG : 144 + needG ≤ need) (hnS : 144 + needS ≤ need)
    (hnC : 144 + needC ≤ need) (hnT : 144 + needT ≤ need) (hgc : GrindW env p L.grindCheck.idx needG)
    (hsa : SamplesW env p L.samples.idx needS) (hrc : RcW env p L.ringCoefficients.idx needC)
    (hrt : RtW env p L.ringTarget.idx needT) :
    HoldsT env p i need (PreB env) (PostKB env) RingSwitchT.Out := by
  rv_autoT hp stop [2] with [hL, (by omega : env.stackLimit.toNat + 144 ≤ top.toNat)]
  have hC : Ctx env top regs m := hpre_2 ▸ ⟨⟨⟨hpre_6, hpre_7, hpre_8, hpre_9⟩, hpre_10, hpre_11, hpre_12, hpre_13,
    hpre_14⟩, ⟨⟨hpre_15, hpre_16⟩, ⟨hpre_17, hpre_18⟩⟩, hpre_19, hpre_20, ⟨hpre_21, hpre_22⟩, hpre_23, hpre_24,
    ⟨hpre_25, ⟨hpre_26, hpre_27, hpre_28, hpre_29⟩, hpre_30⟩, ⟨hpre_31, hpre_32⟩, hpre_33, hpre_34, hpre_35⟩
  have hX := PLift.up (And.intro hpre_36 (And.intro hpre_37 hpre_38))
  clear hpre_6 hpre_7 hpre_8 hpre_9 hpre_10 hpre_11 hpre_12 hpre_13 hpre_14 hpre_15 hpre_16 hpre_17 hpre_18 hpre_19
    hpre_20 hpre_21 hpre_22 hpre_23 hpre_24 hpre_25 hpre_26 hpre_27 hpre_28 hpre_29 hpre_30 hpre_31 hpre_32 hpre_33
    hpre_34 hpre_35 hpre_36 hpre_37 hpre_38
  have hn : 144 ≤ need := by omega
  have hrest := samB env p i L hp hL hnS hsa hpre_3 hpre_40 hpre_41
    (lenB env p i L hp hpre_3 hn hpre_40 hpre_41
      (rcB env p i L hp hL hnC hrc hpre_3 hpre_40 hpre_41
        (rtB env p i L hp hL hnT hrt hpre_3 hpre_40 hpre_41 hC hpre_39
          (finB env p i L hp hpre_3 hn hpre_40 hpre_41 hC (outB env p i L hp hk hpre_3 hn hpre_40 hpre_41 hC)))))
  have herr := errB env p i L hp hk hpre_3 hn hpre_40 hpre_41 hC
  clear hpre_39
  rv_symT hp stop [32] with [hL, (by omega : env.stackLimit.toNat + 144 ≤ top.toNat)]
  refine midB env p i L hp hL hnG hgc hpre_3 hpre_40 hpre_41 hC herr hrest _ _
    ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  iterate 16 · rv_closeT
  · simp only [Runtime.SavedT.Saved]
    simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq, and_true]
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).1
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.1
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.2
  · exact ground_frame hX.down.1 hC.tO (by rv_closeT) hpre_5 (by omega)
  · exact TranscriptOkB.StreamPlaced.frame (out := Tactic.F) hX.down.2.1 hC.tO (by rv_closeT) hpre_5 (by omega)
      (fun h => h) fun _ _ h => h
  · refine nb_of_eq ?_ hX.down.2.2
    rv_closeT

/-- **`ring_switch` never aborts from `PreB`**, from `keptB` and `Out`'s frame (`TranscriptAtT.frameS`). -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needG needS needC needT : Nat} (hnG : 144 + needG ≤ need) (hnS : 144 + needS ≤ need)
    (hnC : 144 + needC ≤ need) (hnT : 144 + needT ≤ need) (hgc : GrindW env p L.grindCheck.idx needG)
    (hsa : SamplesW env p L.samples.idx needS) (hrc : RcW env p L.ringCoefficients.idx needC)
    (hrt : RtW env p L.ringTarget.idx needT) :
    specB env p i need :=
  Isa.TContract.mono (keptB env p i L hp hL hnG hnS hnC hnT hgc hsa hrc hrt) (fun _ _ _ _ h => h)
    (fun _ top regs m _ _ ⟨⟨he, hs, _, hn, hP, _⟩, _⟩ ⟨⟨ha, hf, hst', hK, hV, hg⟩, hc⟩ => by
      have hT := hP.1.1.frameS hK (he.2 ▸ hP.1.2.1) hf hn (by omega) (out_miss hP.1).1 (out_miss hP.1).2
      exact ⟨⟨ha, hf, hst', ⟨hT.1, he.2 ▸ hT.2.1, hT.2.2, hV⟩, hg⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

variable {env : Env}

/-- `PreB` at the heap end `hE = NEXT + rsBudget`: the transcript, its proof, the slot and the point's header
    owned, the stream and `s` `Placed`. -/
theorem preB_lower {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m) (hle : (env.next m).toNat + rsBudget regs m = hE.toNat) :
    PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨hT, hO, hwS, haS, hoS, ha1, ha2, hvP, hoP, ha3, ha4, hsl⟩, hg, hsp, hf, hps⟩, -⟩,
    -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  refine ⟨⟨TranscriptOkB.TranscriptAtT.lower hT hO hsp hlim hn hge, hO,
    Runtime.WinB.InWin.lower hwS (Multilinear.OwnSliceB.placed_of_owned hoS hlim) hn hge, haS, hoS, ha1, ha2,
    Runtime.WinB.VecT.lower hvP (Multilinear.OwnSliceB.placed_of_owned hoP hlim) hn hge, hoP, ha3, ha4, ?_⟩,
    hg, hsp, ?_, hps⟩
  · rcases hsl with h0 | ⟨hw, ha⟩
    · exact .inl h0
    rcases hps with h0 | hp'
    · exact .inl h0
    · exact .inr ⟨Runtime.WinB.InWin.lower hw hp' hn hge, ha⟩
  · unfold Fits
    rw [Env.lowerHeap_heapEnd hhE]
    exact Nat.le_of_eq hle

/-- **`ring_switch`'s heap use**: `NEXT` at most `rsBudget` higher (`HoldsT.within`). -/
theorem within {p : Lprog (Op Reg) Reg} {i need : Nat} (h : specB env p i need)
    (hl : ∀ hE, specB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreB env)
      (fun regs m r' m' => PostB env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + rsBudget regs m)
      RingSwitchT.Out :=
  HoldsT.within (Pre := PreB) (B := rsBudget) h hl fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Whir.RingSwitchB

/-- info: 'Rv64mc.Proof.Whir.RingSwitchB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.RingSwitchB.total
