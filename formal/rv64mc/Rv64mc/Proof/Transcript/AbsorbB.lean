/-
  Rv64mc.Proof.Transcript.AbsorbB

  `Sponge::absorb` never aborts when no ground challenge waits (`specB`): `AbsorbT`'s total contract with no stopping
  set, under `PreB`, `AbsorbT.PreT` and the ground state `none` (`TranscriptOkB.Ground`), so `assert!(self.ground
  .is_none())` holds, returning the sponge `SpongeT` with the ground state still `none`. A full queue is permuted by
  `duplex`, which leaves no scalar waiting (`DuplexB.PostB`), so the slot's bounds check passes. The proof is
  `AbsorbT`'s over `DuplexB`. It does not allocate.

  ## Main definitions

  * `PreB`, `PostB`, `specB`, `TailInvB`

  ## Main results

  * `tail_ok`, `total`, `preB_lower`
-/

import Rv64mc.Proof.Transcript.AbsorbT
import Rv64mc.Proof.Transcript.DuplexB

namespace Rv64mc.Proof.Transcript.AbsorbB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Transcript.SpongeReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.Transcript.AbsorbT (PreT slot_toNat)
open Rv64mc.Gen.Verifier.Transcript.Sponge.Absorb (Link tmpl)

/-- The precondition with no abort: `AbsorbT.PreT` and no ground challenge waiting. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Ground m (regs .x10) false

/-- The postcondition with no abort: the sponge `SpongeT`, no ground challenge waiting. -/
def PostB (env : Env) (regs : Reg → Word) (_m : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  SpongeT env m' (regs .x10) ∧ Ground m' (regs .x10) false

/-- **`Sponge::absorb` with no abort**: `PreB` to `PostB`, writing at most the sponge. -/
def specB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostB env) Absorb.Out

/-- The state at instruction 25, the slot's address computed (`s`): the registers kept, the frame, the code, the
    static data, the saved registers' slots, the count `n` and the ground tag `None`'s. -/
def TailInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s n : Word) (R : Reg → Word)
    (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551568#64 ∧ R .x8 = regs .x13 ∧ R .x9 = regs .x10 ∧ R .x10 = s ∧
    R .x18 = regs .x12 ∧ R .x19 = regs .x11 ∧ R .x20 = regs .x20 ∧ R .x21 = regs .x21 ∧ R .x22 = regs .x22 ∧
    R .x23 = regs .x23 ∧ R .x24 = regs .x24 ∧ R .x25 = regs .x25 ∧ R .x26 = regs .x26 ∧ R .x27 = regs .x27 ∧
    env.Frame top (Absorb.Out regs m) m M ∧ M.code = m.code ∧ env.Static M ∧
    M.getMem (top + 18446744073709551608#64) = ret ∧ M.getMem (top + 18446744073709551600#64) = regs .x8 ∧
    M.getMem (top + 18446744073709551592#64) = regs .x9 ∧ M.getMem (top + 18446744073709551584#64) = regs .x18 ∧
    M.getMem (top + 18446744073709551576#64) = regs .x19 ∧ M.getMem (regs .x10 + 320#64) = n ∧
    M.getMem (regs .x10) = 0#64

set_option rv_sym.heap true in
/-- From the slot's address: the value, the zero and the tag stored into it, the count raised, the return. -/
theorem tail_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (fun regs _ _ m' => SpongeT env m' (regs .x10) ∧ m'.getMem (regs .x10) = 0#64)
      Absorb.Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hn48 : 48 ≤ need) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (ha8 : (regs .x10).toNat % 8 = 0) (hw : InWin env (regs .x10) 328) (ho : env.Owned m top (regs .x10) 328)
    {s n : Word} (hn : n.toNat ≤ 3) (hs : s.toNat = (regs .x10).toNat + 24 * n.toNat) :
    ∀ R M, TailInvB env ret top regs m s n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 50, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hinv
  have hlt := hw.lt
  have hne : regs .x10 ≠ env.nextAddr := hw.ne_next (Nat.le_refl _) (by omega)
  have hown := ho.1
  have := hW.top_le
  unfold InWin at hw
  rv_introT hinv
  rv_symT hp with [(by omega : env.stackLimit.toNat + 48 ≤ top.toNat)]
  exact Or.inl hinv_24

set_option rv_sym.heap true in
/-- **`Sponge::absorb` never aborts with no ground challenge waiting.** -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needD needP needB : Nat} (hnD : 48 + needD ≤ need) (hnP : 48 + needP ≤ need) (hnB : 48 + needB ≤ need)
    (hdx : DuplexB.specB env p L.duplex.idx needD) (hpf : Aborts env p L.panicFmt.idx needP)
    (hpb : Aborts env p L.panicBoundsCheck.idx needB) : specB env p i need := by
  show HoldsT env p i need (fun regs m => PreT env regs m ∧ m.getMem (regs .x10) = 0#64)
    (fun regs _ _ m' => SpongeT env m' (regs .x10) ∧ m'.getMem (regs .x10) = 0#64) Absorb.Out
  rv_autoT hp stop [50] with [hL, (by omega : env.stackLimit.toNat + 48 ≤ top.toNat), hpre_14.top_le]
    using [hdx, hpf, hpb]
  -- the assert (a ground challenge waiting) and the slot's bounds check (a count past three) are not reached
  on_goal 1 => exact hc hpre_12
  on_goal 1 =>
    have h1 := BitVec.lt_def.1 hc
    have h2 := hpre_8
    simp only [BitVec.toNat_ofNat] at h1
    exact hc_2 (BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega))
  all_goals
    refine tail_ok env p i L hp hk hpre_3 hpre_5 (by omega) hpre_13 hpre_14 hpre_6 hpre_7
      (hpre_2 ▸ ⟨hpre_10, hpre_11⟩) (BitVec.le_def.1 hc) (slot_toNat (by omega) hc) _ _ ?_
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try rv_closeT
  -- the ground tag: the five stack stores miss the sponge, which `duplex` keeps
  on_goal 6 =>
    have hown := TranscriptOkB.owned_lt (hpre_2 ▸ ⟨hpre_10, hpre_11⟩ : env.Owned m top (regs .x10) 328) (by decide)
    rw [hret3_21]
    simp (disch := first | decide | assumption) only [TranscriptOkB.getMem_setMem_frame (k := 48)]
    exact hpre_12
  all_goals
    have hsp : (top + 18446744073709551568#64).toNat = top.toNat - 48 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have h8 : (top + 18446744073709551608#64).toNat = top.toNat - 8 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have h16 : (top + 18446744073709551600#64).toNat = top.toNat - 16 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have h24 : (top + 18446744073709551592#64).toNat = top.toNat - 24 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have h32 : (top + 18446744073709551584#64).toNat = top.toNat - 32 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have h40 : (top + 18446744073709551576#64).toNat = top.toNat - 40 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hown := hpre_2 ▸ hpre_10
    have := env.layout
    rw [keep3_1 _ (BitVec.le_def.2 (by omega)) (by
      simp only [Duplex.Out, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, h8, h16, h24, h32,
        h40, Layouts.Sponge.byteSize]
      omega)]
    simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq]

variable {env : Env}

/-- `PreB` at a heap end no lower than `NEXT`: the sponge owned. -/
theorem preB_lower {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m) (hle : (env.next m).toNat ≤ hE.toNat) :
    PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨hS, ho⟩, hg⟩, -⟩, -⟩ := h
  have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  exact ⟨⟨TranscriptOkB.SpongeT.lower hS ho hlim hn hle, ho⟩, hg⟩

end Rv64mc.Proof.Transcript.AbsorbB

/-- info: 'Rv64mc.Proof.Transcript.AbsorbB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Transcript.AbsorbB.total
