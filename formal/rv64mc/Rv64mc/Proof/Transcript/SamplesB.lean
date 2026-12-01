/-
  Rv64mc.Proof.Transcript.SamplesB

  `Transcript::samples` never aborts where the heap at entry holds its budget (`specB`, `samplesBudget = 64 count +
  160`, `from_elem`'s: the block of `16 count` bytes and `alloc`'s rounding, and what `reserve`'s stated budget
  charges, though `reserve` finds the room): `SamplesT`'s total contract with no stopping set, under `PreB`,
  `SamplesT.PreT` and `Fits`, which bounds `count` so that the size check passes (no `handle_error`) and `reserve`'s
  bytes fit. It returns `SamplesT.PostT` and, when it sampled (`count ≠ 0`), no ground challenge waiting
  (`TranscriptOkB.Ground`, `SampleB`'s post), what a caller that grinds, samples and absorbs again reads. The proof
  is `SamplesT`'s, `alloc` through its heap use (`AllocB`), `reserve` through `ReserveSpecB`, `sample` through
  `SampleB`; the loop's invariant carries the tag after the first sample (`LInvB`, `AInvB`).

  ## Main definitions

  * `samplesBudget`, `PreB`, `PostB`, `specB`, `PostKB`, `LInvB`, `AInvB`

  ## Main results

  * `fin_ok`, `after_ok`, `loop`, `tail_ok`, `total`, `preB_lower`
-/

import Rv64mc.Proof.Transcript.SamplesT
import Rv64mc.Proof.Transcript.SampleB
import Rv64mc.Proof.Runtime.FromElemB
import Rv64mc.Proof.Multilinear.OwnSliceB

namespace Rv64mc.Proof.Transcript.SamplesB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Runtime.AllocB (allocBudget)
open Rv64mc.Proof.Runtime.ReserveB (ReserveSpecB reserveBudget)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.Transcript.SamplesT (PreT PostT FinInv LInv LoopCtx TailInv cnt_dec hdr_eq)
open Rv64mc.Gen.Verifier.Transcript.Transcript.Samples (Link tmpl)

/-- `samples`' budget, from the count (`a2`): `from_elem::<E>`'s. -/
def samplesBudget (regs : Reg → Word) (_m : MachineState) : Nat := 64 * (regs .x12).toNat + 160

/-- The precondition with no abort: `SamplesT.PreT` and `Fits`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Fits env samplesBudget regs m

/-- The postcondition with no abort: `SamplesT.PostT`, and no ground challenge waiting when it sampled. -/
def PostB (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ (regs .x12 ≠ 0#64 → Ground m' (regs .x11) false)

/-- **`Transcript::samples` with no abort**: `PreB` to `PostB`, writing at most the slot and the sponge besides what
    it allocates. -/
def specB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostB env) (NextScalar.Out Layouts.Vec.byteSize)

/-- `PostB`, its ground state unfolded. -/
def PostKB (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ (regs .x12 ≠ 0#64 → m'.getMem (regs .x11) = 0#64)

set_option rv_sym.heap true in
/-- From the copy of the header: the slot written, the return. -/
theorem fin_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostKB env) (NextScalar.Out Layouts.Vec.byteSize) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn80 : 80 ≤ need) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) (hw : InWin env (regs .x10) 24) (ha8 : (regs .x10).toNat % 8 = 0)
    (hos : env.Owned m top (regs .x10) 24) (hap : Apart (regs .x10) 24 (regs .x11) 328)
    {c q : Word} (hc : c = regs .x12) (hov : 16 * (regs .x12).toNat < 2 ^ 63) :
    ∀ R M, FinInv env ret top regs m c q R M → BufT env M c q 16 →
      (regs .x12 ≠ 0#64 → M.getMem (regs .x11) = 0#64) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 110, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hinv hbM hg
  have hlt := hw.lt
  have := hW.top_le
  have hown := hos.1
  have o0 : NextScalar.Out Layouts.Vec.byteSize regs m (regs .x10) := Or.inl ⟨Nat.le_refl _, by
    simp only [Layouts.Vec.byteSize]; omega⟩
  have o8 : NextScalar.Out Layouts.Vec.byteSize regs m (regs .x10 + 8#64) := Or.inl ⟨by
    rw [toNat_add_ofNat (by omega)]; omega, by
    rw [toNat_add_ofNat (by omega)]; simp only [Layouts.Vec.byteSize]; omega⟩
  have o16 : NextScalar.Out Layouts.Vec.byteSize regs m (regs .x10 + 16#64) := Or.inl ⟨by
    rw [toNat_add_ofNat (by omega)]; omega, by
    rw [toNat_add_ofNat (by omega)]; simp only [Layouts.Vec.byteSize]; omega⟩
  have n0 : regs .x10 ≠ env.nextAddr := hw.ne_next (Nat.le_refl _) (by omega)
  have n8 : regs .x10 + 8#64 ≠ env.nextAddr := hw.ne_next_add (by omega)
  have n16 : regs .x10 + 16#64 ≠ env.nextAddr := hw.ne_next_add (by omega)
  unfold InWin at hw
  unfold Apart at hap
  rv_introT hinv
  rv_symT hp with [(by omega : env.stackLimit.toNat + 80 ≤ top.toNat)]
  · exact Tactic.frame_out (Tactic.frame_out (Tactic.frame_out hinv_11 o0 n0) o8 n8) o16 n16
  all_goals
    have r0 : ∀ v0 v8 v16 : Word, (((M.setMem (regs .x10) v0).setMem (regs .x10 + 8#64) v8).setMem
        (regs .x10 + 16#64) v16).getMem (rvCapAt (regs .x10)) = v0 := fun _ _ _ => by
      simp only [rvCapAt, Layouts.RawVecInner.cap, BitVec.add_zero]
      rw [MachineState.getMem_setMem_ne (Multilinear.SelectorPoint.ne16 _).symm,
        MachineState.getMem_setMem_ne (Multilinear.SelectorPoint.ne8 _).symm, MachineState.getMem_setMem_eq]
    have r8 : ∀ v0 v8 v16 : Word, (((M.setMem (regs .x10) v0).setMem (regs .x10 + 8#64) v8).setMem
        (regs .x10 + 16#64) v16).getMem (rvPtrAt (regs .x10)) = v8 := fun _ _ _ => by
      simp only [rvPtrAt, Layouts.RawVecInner.ptr]
      rw [MachineState.getMem_setMem_ne (Multilinear.SelectorPoint.ne8_16 _), MachineState.getMem_setMem_eq]
    rw [r0]
  · rw [r8, hinv_20, hinv_21]
    refine hbM.mono ?_
    rw [Tactic.next_setMem n16, Tactic.next_setMem n8, Tactic.next_setMem n0]
  · rw [hinv_20, hc]; omega

/-- The loop's head with `k + 1` samples left: `SamplesT.LInv`, and no ground challenge waiting once a sample was
    taken. -/
def LInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (q : Word) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  LInv env ret top regs m q k R M ∧ (k + 1 < (regs .x12).toNat → M.getMem (regs .x11) = 0#64)

/-- After a sample, `k + 1` samples left before it: `SamplesT.LInv`, no ground challenge waiting. -/
def AInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (q : Word) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  LInv env ret top regs m q k R M ∧ M.getMem (regs .x11) = 0#64

set_option hygiene false in
/-- A word of the frame at or above `sample`'s stack top is kept by it: it writes the sponge, owned by the caller. -/
local macro "slot_keep" : tactic => `(tactic| (
  rw [keep1_1 _ (BitVec.le_def.2 (by simp only [hsp, h8, h16, h24, h32, h40, h48, h64, h72]; omega)) (by
    simp only [Sample.Out, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, Layouts.Sponge.byteSize,
      not_and, Nat.not_lt, h8, h16, h24, h32, h40, h48, h64, h72]
    omega)]))

set_option rv_sym.heap true in
/-- After a sample (instruction 50): its two words stored, the cursor moved; back to the head, or to the copy. -/
theorem after_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn80 : 80 ≤ need) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostKB env) (NextScalar.Out Layouts.Vec.byteSize) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) {q : Word} (hC : LoopCtx env top regs m q) (k : Nat)
    (ih : k ≠ 0 → ∀ R M, LInvB env ret top regs m q (k - 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 94, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, AInvB env ret top regs m q k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 100, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hI, hg⟩
  obtain ⟨hstk', hal, hW, hw, ha8, hos, hap, hov, hq0, hq8⟩ := hC
  have hlay := env.layout
  have hge := hW.next_ge
  have := hW.top_le
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hk1, hx20, hqn, hF, -, -, -, -, -, -, -, -, -, -, -, hO⟩ := id hI
  have hFn := hF.2.1
  have hnm := hF.1
  have hown := hO.1
  have hx8 : (R .x20 + 18446744073709551608#64).toNat = (R .x20).toNat - 8 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hx16 : (R .x20 + 16#64).toNat = (R .x20).toNat + 16 := toNat_add_ofNat (by have := env.heapEnd.isLt; omega)
  rv_introT hI
  rv_symT hp stop [94, 110] with [(by omega : env.stackLimit.toNat + 80 ≤ top.toNat)]
  · -- back to the head
    have hk0 : k ≠ 0 := fun h0 => hc (by rw [h0]; decide)
    clear hc
    refine ih hk0 _ _ ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, hO⟩, fun _ => ?_⟩
    all_goals try simp only [Tactic.rf]
    case refine_2 => rw [cnt_dec, Nat.sub_add_cancel (by omega)]
    case refine_13 => omega
    case refine_16 =>
      refine Multilinear.frame_store_heap (Multilinear.frame_store_heap hI_16 ?_ ?_) ?_ ?_
      all_goals
        try rw [Tactic.next_setMem (fun h => by have := congrArg BitVec.toNat h; rw [hx8] at this; omega)]
        try simp only [hx8]
        omega
    all_goals rv_closeT
  · -- the last sample: to the copy
    have hk0 : k = 0 := by
      rw [cnt_dec] at hc
      have := congrArg BitVec.toNat hc
      simp only [BitVec.toNat_ofNat] at this
      omega
    clear hc
    subst hk0
    have hn2 : ∀ (v0 v8 : Word), env.next ((M.setMem (R .x20 + 18446744073709551608#64) v0).setMem (R .x20) v8) =
        env.next M := fun _ _ => by
      rw [Tactic.next_setMem (fun h => by have := congrArg BitVec.toNat h; omega),
        Tactic.next_setMem (fun h => by have := congrArg BitVec.toNat h; rw [hx8] at this; omega)]
    refine fin_ok env p i L hp hk hstk hn80 hal hW hw ha8 hos hap (q := q) rfl hov _ _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ (fun _ => ?_)
    all_goals try simp only [Tactic.rf]
    case refine_11 =>
      refine Multilinear.frame_store_heap (Multilinear.frame_store_heap hI_16 ?_ ?_) ?_ ?_
      all_goals
        try rw [Tactic.next_setMem (fun h => by have := congrArg BitVec.toNat h; rw [hx8] at this; omega)]
        try simp only [hx8]
        omega
    case refine_23 =>
      refine Or.inr ⟨by omega, ?_, hq8⟩
      unfold Env.Live
      rw [hn2]
      omega
    all_goals rv_closeT

set_option rv_sym.heap true in
/-- **The loop**, from its head: a sample, then `after_ok`. -/
theorem loop (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS : Nat} (hnS : 80 + needS ≤ need) (hsa : SampleB.specB env p L.sample.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostKB env) (NextScalar.Out Layouts.Vec.byteSize) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) {q : Word} (hC : LoopCtx env top regs m q) :
    ∀ k R M, LInvB env ret top regs m q k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 94, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (LInvB env ret top regs m q) fun k R M hIB ih => ?_
  obtain ⟨hI, -⟩ := hIB
  have hC' := hC
  obtain ⟨hstk', hal, hW, hw, ha8, hos, hap, hov, hq0, hq8⟩ := hC'
  have hlay := env.layout
  have := hW.top_le
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hk1, hx20, hqn, hF, -, -, -, -, -, -, -, -, -, -, -, hO⟩ := id hI
  have hO' : env.Owned M (top + 18446744073709551536#64) (regs .x11) Layouts.Sponge.byteSize :=
    ⟨by have := hO.1; have := hF.1; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega, hO.2⟩
  have hown : (regs .x11).toNat + 328 ≤ (env.next m).toNat ∨ top.toNat ≤ (regs .x11).toNat := hO.1
  have hnm := hF.1
  have hFn := hF.2.1
  have hsp : (top + 18446744073709551536#64).toNat = top.toNat - 80 := by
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
  have h48 : (top + 18446744073709551568#64).toNat = top.toNat - 48 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h64 : (top + 18446744073709551552#64).toNat = top.toNat - 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h72 : (top + 18446744073709551544#64).toNat = top.toNat - 72 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rv_introT hI
  have hsa' : HoldsT env p L.sample.idx needS (SampleT.PreT env)
      (fun regs _ _ m' => SpongeT env m' (regs .x10) ∧ m'.getMem (regs .x10) = 0#64) Sample.Out := hsa
  rv_symT hp stop [100] with [hL, (by omega : env.stackLimit.toNat + 80 ≤ top.toNat)] using [hsa']
  have hn1 := hret1_14.1
  refine after_ok env p i L hp (by omega) hk hstk hC k (fun hk0 R' M' h => ih (k - 1) R' M' (by omega) h) _ _
    ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hO⟩,
      ?_⟩
  all_goals try simp only [Tactic.rf]
  case refine_16 =>
    refine Env.Frame.trans hI_16 hret1_14 (by omega) fun b hb => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
    simpa only [Sample.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] using hb
  case refine_19 => slot_keep; exact hI_19
  case refine_20 => slot_keep; exact hI_20
  case refine_21 => slot_keep; exact hI_21
  case refine_22 => slot_keep; exact hI_22
  case refine_23 => slot_keep; exact hI_23
  case refine_24 => slot_keep; exact hI_24
  case refine_25 => slot_keep; exact hI_25
  case refine_26 => slot_keep; exact hI_26
  all_goals rv_closeT

set_option rv_sym.heap true in
/-- From `reserve`'s return: no sample, straight to the copy; else into the loop. -/
theorem tail_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS : Nat} (hnS : 80 + needS ≤ need) (hsa : SampleB.specB env p L.sample.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostKB env) (NextScalar.Out Layouts.Vec.byteSize) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn80 : 80 ≤ need) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) (hw : InWin env (regs .x10) 24) (ha8 : (regs .x10).toNat % 8 = 0)
    (hos : env.Owned m top (regs .x10) 24) (hap : Apart (regs .x10) 24 (regs .x11) 328)
    (hov : 16 * (regs .x12).toNat < 2 ^ 63) (hO : env.Owned m top (regs .x11) Layouts.Sponge.byteSize) {q : Word} :
    ∀ R M, TailInv env ret top regs m (regs .x12) q R M →
      ((regs .x12).toNat = 0 ∨ ((env.next m).toNat ≤ q.toNat ∧ q.toNat % 8 = 0 ∧
        q.toNat + 16 * (regs .x12).toNat ≤ (env.next M).toNat)) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 80, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI hq
  have hge := hW.next_ge
  have hF := hI.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnm := hF.1
  rv_introT hI
  rv_symT hp stop [94, 110]
  all_goals simp only [hI_24, hI_23]
  · -- no sample
    have h0 : (regs .x12).toNat = 0 := by rw [hc]; rfl
    refine fin_ok env p i L hp hk hstk hn80 hal hW hw ha8 hos hap (q := q) rfl hov _ _ ⟨?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ (Or.inl h0) (fun h => absurd hc h)
    all_goals try simp only [Tactic.rf]
    case refine_3 => rw [hc]
    all_goals rv_closeT
  · -- the loop
    have h0 : (regs .x12).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
    obtain ⟨hq0, hq8, hq'⟩ := hq.resolve_left h0
    refine loop env p i L hp hL hnS hsa hk hstk ⟨by omega, hal, hW, hw, ha8, hos, hap, hov, hq0, hq8⟩
      ((regs .x12).toNat - 1) _ _ ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hO⟩, fun h => by omega⟩
    all_goals try simp only [Tactic.rf]
    case refine_2 => rw [Nat.sub_add_cancel (by omega)]; simp
    case refine_5 => simp
    case refine_13 => omega
    case refine_14 =>
      rw [BitVec.toNat_add, BitVec.toNat_add]
      simp only [BitVec.zero_shiftLeft, BitVec.toNat_ofNat]
      have := env.heapEnd.isLt
      have := hF.2.1
      omega
    all_goals rv_closeT

set_option hygiene false in
/-- `reserve`'s `out` (the header's capacity and pointer) lies in the frame below the stack top. -/
local macro "grow_in" : tactic => `(tactic| (
  simp only [GrowOut, rvCapAt, rvPtrAt, Layouts.RawVecInner.cap, Layouts.RawVecInner.ptr, Lprog.updReg_apply,
    Tactic.rf, reduceCtorEq, ↓reduceIte, BitVec.add_zero] at hb
  rcases hb with rfl | rfl
  · exact ⟨by rw [h72]; omega, by rw [h72]; omega⟩
  · rw [BitVec.add_assoc, show (18446744073709551544#64 : Word) + BitVec.ofNat 64 8 = 18446744073709551552#64
      from rfl]
    exact ⟨by rw [h64]; omega, by rw [h64]; omega⟩))

set_option hygiene false in
/-- A saved register's slot, kept by `reserve` (its `out` is the header) and read through the prologue's stores. -/
local macro "slot_r" k:num : tactic => `(tactic| (
  rw [$(Lean.mkIdent (Lean.Name.mkSimple s!"keep{k.getNat}_1")) _
    (BitVec.le_def.2 (by rw [hsp, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)) (by
      simp only [GrowOut, rvCapAt, rvPtrAt, Layouts.RawVecInner.cap, Layouts.RawVecInner.ptr, Lprog.updReg_apply,
        Tactic.rf, reduceCtorEq, ↓reduceIte, BitVec.add_zero, BitVec.add_assoc, not_or]
      exact ⟨fun h => absurd ((BitVec.add_right_inj top).1 h) (by decide),
        fun h => absurd ((BitVec.add_right_inj top).1 h) (by decide)⟩)]
  simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq]))

set_option rv_sym.heap true in
/-- **`Transcript::samples` never aborts where the heap holds its budget.** -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needR needH needS : Nat} (hnA : 80 + needA ≤ need) (hnR : 80 + needR ≤ need)
    (hnH : 80 + needH ≤ need) (hnS : 80 + needS ≤ need)
    (hac : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hres : ReserveSpecB env 8 16 p L.reserve.idx needR)
    (hhe : Aborts env p L.handleError.idx needH) (hsa : SampleB.specB env p L.sample.idx needS) :
    specB env p i need := by
  show HoldsT env p i need (PreB env) (PostKB env) (NextScalar.Out Layouts.Vec.byteSize)
  rv_autoT hp stop [80] with [hL] using [hac, hres, hhe]
  -- the size check's failure: not reached, `Fits` bounds `count`
  all_goals try (show False
                 have hf := hpre_17
                 unfold samplesBudget at hf
                 have hEnd := hpre_19.heapEnd_le
                 exact hc (Runtime.CloneB.chk_ok (s := 4) (by decide) (by
                   rw [show (9223372036854775800#64 : Word).toNat = 9223372036854775800 from rfl]
                   simp only [Nat.reducePow]
                   omega)))
  all_goals have hov := Multilinear.SelectorPoint.ovf hc_1
  -- `alloc`'s `Fits`, `reserve`'s bytes and `Fits` (the header holds `0` or `count` and length `0`)
  all_goals try (have hf := hpre_17
                 unfold samplesBudget at hf
                 have hEnd := hpre_19.heapEnd_le
                 simp only [allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, hov.1,
                   show (0#64 : Word).toNat = 0 from rfl]
                 omega)
  all_goals try (simp only [reserveBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
                   (hdr_eq _ top).1, (hdr_eq _ top).2.2]
                 simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq]
                 have hf := hpre_17
                 unfold samplesBudget at hf
                 simp only [hov.1, show (0#64 : Word).toNat = 0 from rfl]
                 first
                   | omega
                   | (have h0 := congrArg BitVec.toNat hc
                      simp only [hov.1, show (0#64 : Word).toNat = 0 from rfl] at h0
                      omega)
                   | (have hn2 := hret2_19
                      simp only [allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, hov.1]
                        at hn2
                      omega))
  all_goals try simp only [rvCapAt, rvPtrAt, Layouts.RawVecInner.cap, Layouts.RawVecInner.ptr, BitVec.add_zero,
    Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
  all_goals rv_closeT
  all_goals
    have hsp : (top + 18446744073709551536#64).toNat = top.toNat - 80 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have h64 : (top + 18446744073709551552#64).toNat = top.toNat - 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have h72 : (top + 18446744073709551544#64).toNat = top.toNat - 72 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · simp only [(hdr_eq _ top).1, (hdr_eq _ top).2.1, (hdr_eq _ top).2.2] at hret1_16 hret1_17
    simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq] at hret1_16 hret1_17
    have h0 : (regs .x12).toNat = 0 := by have := hov.1; rw [hc] at this; simp at this; omega
    have h17 := hret1_17 (by rw [hc]; simp [h0])
    refine tail_ok env p i L hp hL hnS hsa hk hpre_3 (by omega) hpre_18 hpre_19 hpre_8 hpre_9
      (hpre_2 ▸ ⟨hpre_6, hpre_7⟩) hpre_16 hov.2 (hpre_2 ▸ ⟨hpre_14, hpre_15⟩) (q := 8#64) _ _ ⟨?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ (Or.inl h0)
    all_goals try simp only [Tactic.rf]
    all_goals try rv_closeT
    case refine_13 =>
      refine Multilinear.frame_call_own ?_ hret1_14 (by rw [hsp]; omega) fun b hb => ?_
      · rv_closeT
      · grow_in
    case refine_16 => slot_r 1
    case refine_17 => slot_r 1
    case refine_18 => slot_r 1
    case refine_19 => slot_r 1
    case refine_20 => slot_r 1
    case refine_21 => slot_r 1
    have hF1 : env.Frame top Tactic.F m m1 := by
      refine Multilinear.frame_call_own ?_ hret1_14 (by rw [hsp]; omega) fun b hb => ?_
      · rv_closeT
      · grow_in
    have hOs : env.Owned m top (regs .x11) Layouts.Sponge.byteSize := hpre_2 ▸ ⟨hpre_14, hpre_15⟩
    refine spongeT_of_get ⟨hpre_10, hpre_11, hpre_12, hpre_13⟩ ?_ ?_
    · simpa using getMem_owned_out (k := 0) hF1 hpre_5 (by omega) hOs (by decide) id
    · exact getMem_owned_out (k := 320) hF1 hpre_5 (by omega) hOs (by decide) id
  · simp only [(hdr_eq _ top).1, (hdr_eq _ top).2.1, (hdr_eq _ top).2.2] at hret3_16 hret3_17
    simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq] at hret3_16 hret3_17
    have h17 := hret3_17 (by simp)
    have hF1 : env.Frame top Tactic.F m m3 := by
      refine Multilinear.frame_call_own ?_ hret3_14 (by rw [hsp]; omega) fun b hb => ?_
      · rv_closeT
      · grow_in
    have hOs : env.Owned m top (regs .x11) Layouts.Sponge.byteSize := hpre_2 ▸ ⟨hpre_14, hpre_15⟩
    refine tail_ok env p i L hp hL hnS hsa hk hpre_3 (by omega) hpre_18 hpre_19 hpre_8 hpre_9
      (hpre_2 ▸ ⟨hpre_6, hpre_7⟩) hpre_16 hov.2 hOs (q := r2 .x10) _ _ ⟨?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ (Or.inr ⟨?_, ?_, ?_⟩)
    all_goals try simp only [Tactic.rf]
    all_goals try rv_closeT
    case refine_16 =>
      slot_r 3
      rw [keep2_1 _ (BitVec.le_def.2 (by rw [hsp, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
      simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq]
    case refine_17 =>
      slot_r 3
      rw [keep2_1 _ (BitVec.le_def.2 (by rw [hsp, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
      simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq]
    case refine_18 =>
      slot_r 3
      rw [keep2_1 _ (BitVec.le_def.2 (by rw [hsp, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
      simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq]
    case refine_19 =>
      slot_r 3
      rw [keep2_1 _ (BitVec.le_def.2 (by rw [hsp, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
      simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq]
    case refine_20 =>
      slot_r 3
      rw [keep2_1 _ (BitVec.le_def.2 (by rw [hsp, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
      simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq]
    case refine_21 =>
      slot_r 3
      rw [keep2_1 _ (BitVec.le_def.2 (by rw [hsp, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
      simp only [MachineState.getMem_setMem_eq]
    case refine_25 =>
      refine spongeT_of_get ⟨hpre_10, hpre_11, hpre_12, hpre_13⟩ ?_ ?_
      · simpa using getMem_owned_out (k := 0) hF1 hpre_5 (by omega) hOs (by decide) id
      · exact getMem_owned_out (k := 320) hF1 hpre_5 (by omega) hOs (by decide) id

variable {env : Env}

/-- `PreB` at the heap end `hE = NEXT + samplesBudget`: the slot and the sponge owned, so `Placed`. -/
theorem preB_lower {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m)
    (hle : (env.next m).toNat + samplesBudget regs m = hE.toNat) : PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨ho, hw, ha, hS, hOs, hap⟩, hf⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  refine ⟨⟨ho, Runtime.WinB.InWin.lower hw (Multilinear.OwnSliceB.placed_of_owned ho hlim) hn hge, ha,
    TranscriptOkB.SpongeT.lower hS hOs hlim hn hge, hOs, hap⟩, ?_⟩
  unfold Fits
  rw [Env.lowerHeap_heapEnd hhE]
  exact Nat.le_of_eq hle

end Rv64mc.Proof.Transcript.SamplesB

/-- info: 'Rv64mc.Proof.Transcript.SamplesB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Transcript.SamplesB.total
