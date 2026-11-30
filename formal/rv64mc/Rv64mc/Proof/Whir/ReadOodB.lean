/-
  Rv64mc.Proof.Whir.ReadOodB

  `read_ood(transcript, vars)` never aborts (`specB`) from `PreB`: `ReadOodT.PreT`, no ground challenge waiting
  (`grind_check`'s `PreBP`), the proof's stream `Placed`, the heap at entry holding `roBudget` (`samples(vars)`'s
  `64 vars + 160`; `grind_check` and `next_scalar` do not allocate), and `vars ≠ 0`. It returns `ReadOodT.PostT` and,
  unless the slot holds `Err`, the point of `vars` elements (`samples`' length, copied into the slot) and no ground
  challenge waiting: `grind_check(15)` may leave one, `samples(vars)` takes it
  (it samples, `vars ≠ 0`), so `next_scalar`'s `absorb` finds none and leaves none, and the slot's stores miss the
  sponge. With `vars = 0` a challenge `grind_check` may leave waiting would reach `next_scalar`'s `absorb`, which
  asserts there is none: hence the conjunct.

  The parts are `ReadOodT`'s, cut at the same instructions, carrying the ground tag and the heap left after `NEXT`;
  the stream's `Placed` at each call is the entry's, through the frame (`sp_of_base`): `errB`, `tailB`, `midB`,
  `keptB`.

  ## Main definitions

  * `roBudget`, `PreB`, `PostB`, `specB`, `PostKB`, `NsW`

  ## Main results

  * `out_miss_ctx`, `sp_of_base`, `ground_st`
  * `tailB`, `errB`, `midB`, `keptB`, `total`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Whir.ReadOodT
import Rv64mc.Proof.Whir.RingSwitchB
import Rv64mc.Proof.Transcript.NextScalarB

namespace Rv64mc.Proof.Whir.ReadOodB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Transcript.NextScalarsT (sret_spongeT vecT_stores)
open Rv64mc.Proof.Whir.ReadOodT
open Rv64mc.Proof.Whir.RingSwitchB (GrindW SamplesW ground_frame ground_setMem nb_of_eq)
open Rv64mc.Gen.Verifier.ReadOod (Link tmpl)

/-- `read_ood`'s heap: `samples(vars)` (`a2`). -/
def roBudget (regs : Reg → Word) (_m : MachineState) : Nat := 64 * (regs .x12).toNat + 160

/-- The precondition with no abort: `PreT`, no ground challenge waiting, the stream `Placed`, `Fits`, `vars ≠ 0`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Ground m (regs .x11) false ∧ StreamPlaced env m (regs .x11) ∧ Fits env roBudget regs m ∧
    regs .x12 ≠ 0#64

/-- The postcondition with no abort: `PostT`, and unless the slot holds `Err` no ground challenge waiting and the
    point of `vars` elements. -/
def PostB (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ (m'.getMem (regs .x10) ≠ 18446744073709551615#64 → Ground m' (regs .x11) false) ∧
    (m'.getMem (regs .x10) ≠ 18446744073709551615#64 → vecLen m' (regs .x10) = regs .x12)

/-- **`read_ood` with no abort**: `PreB` to `PostB`, writing at most the slot, the sponge and the stream offset. -/
def specB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostB env) (Spec.Whir.Transcript.TOut Layouts.ResultVecEE.byteSize)

/-- What the run gives: `PostK`, unless the slot holds `Err` the ground tag `none` and the point's length `vars`. -/
def PostKB (env : Env) (regs : Reg → Word) (_m : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  SpongeT env m' (regs .x11) ∧ OkVec env regs m' ∧
    (m'.getMem (regs .x10) ≠ 18446744073709551615#64 → m'.getMem (regs .x11) = 0#64) ∧
    (m'.getMem (regs .x10) ≠ 18446744073709551615#64 → vecLen m' (regs .x10) = regs .x12)

/-- `next_scalar` with no abort, `NEXT` kept (`BoolB1c.nextScalarW`). -/
def NsW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (NextScalarB.PreBP env)
    (fun r m r' m' => NextScalarB.PostB env r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
    (NextScalar.Out Layouts.ResultE.byteSize)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- `out_miss` from `Ctx`: `NextScalar.Out 40` misses the proof's address and the stream's words. -/
theorem out_miss_ctx {env : Env} {top : Word} {regs : Reg → Word} {m : MachineState} (hC : Ctx env top regs m) :
    ¬ NextScalar.Out 40 regs m (regs .x11 + BitVec.ofNat 64 328) ∧
      ∀ k, (k = 8 ∨ k = 16) → ¬ NextScalar.Out 40 regs m (m.getMem (regs .x11 + 328#64) + BitVec.ofNat 64 k) := by
  obtain ⟨⟨_, hT, hA, _, hQ, _⟩, _, hW, _, _, hR, hP⟩ := hC
  have ha := hT.lt
  have hq := hQ.lt
  have hw := hW.lt
  unfold Apart at hA hR hP
  simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at *
  have h336 : (regs .x11 + BitVec.ofNat 64 Layouts.Transcript.stream_offset).toNat = (regs .x11).toNat + 336 :=
    toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)
  refine ⟨?_, fun k hk => ?_⟩ <;>
    simp only [NextScalar.Out, InRange, Layouts.Sponge.byteSize, not_or] <;>
    refine ⟨?_, ?_, fun he => ?_⟩
  · rw [toNat_add_ofNat (by omega)]; omega
  · rw [toNat_add_ofNat (by omega)]; omega
  · have := congrArg BitVec.toNat he
    rw [toNat_add_ofNat (by omega), h336] at this; omega
  · rw [toNat_add_ofNat (by omega)]; omega
  · rw [toNat_add_ofNat (by omega)]; omega
  · have := congrArg BitVec.toNat he
    rw [toNat_add_ofNat (by omega), h336] at this; omega

/-- **The stream `Placed` at a part's state**, from the entry's through `BaseM`'s frame. -/
theorem sp_of_base {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}
    (hC : Ctx env top regs m) (hsp : StreamPlaced env m (regs .x11)) (hB : BaseM env ret top regs m M)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hlim : env.stackLimit.toNat ≤ top.toNat) :
    StreamPlaced env M (regs .x11) :=
  TranscriptOkB.StreamPlaced.frame hsp hC.tO hB.1 hnx hlim (out_miss_ctx hC).1 (out_miss_ctx hC).2

/-- A store into the slot, apart from the transcript, keeps the ground tag's word. -/
theorem ground_st {env : Env} {M : MachineState} {a T v : Word} {k : Nat} (hw : InWin env a 40) (hk : k + 8 ≤ 40)
    (hap : Apart a 40 T Layouts.Transcript.byteSize) (hg : M.getMem T = 0#64) :
    (M.setMem (a + BitVec.ofNat 64 k) v).getMem T = 0#64 := by
  have hlt := hw.lt
  unfold Apart at hap
  simp only [Layouts.Transcript.byteSize] at hap
  have e : (a + BitVec.ofNat 64 k).toNat = a.toNat + k := toNat_add_ofNat (by omega)
  exact ground_setMem (T := T) (g := false) hg (by rw [e]; omega)

/-- The slot's first word stored, apart from the transcript, keeps the ground tag's word. -/
theorem ground_st0 {env : Env} {M : MachineState} {a T v : Word} (hw : InWin env a 40)
    (hap : Apart a 40 T Layouts.Transcript.byteSize) (hg : M.getMem T = 0#64) :
    (M.setMem a v).getMem T = 0#64 := by
  have h := ground_st (k := 0) (v := v) hw (by omega) hap hg
  simpa using h

-- One executor run through `next_scalar` and both arms' stores, closing the tag and the length in each.
set_option maxHeartbeats 420000 in
set_option rv_sym.heap true in
/-- From `next_scalar`'s call: `tail_ok`, `next_scalar` with no abort, the tag `none` after it and kept by the slot's
    stores. -/
theorem tailB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN : Nat} (hnN : 80 + needN ≤ need)
    (hns : NsW env p L.nextScalar.idx needN)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostKB env) (NextScalar.Out 40) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hsp0 : StreamPlaced env m (regs .x11)) :
    ∀ R M, CInv env ret top regs m R M ∧ Ground M (regs .x11) false ∧
        vecLen M (top + 18446744073709551536#64) = regs .x12 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 46, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hinv, hg, hlen⟩
  have hBM := hinv.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hV := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hsp := sp_of_base hC hsp0 hBM hnx (by omega)
  rv_introT hinv
  have hnM := hinv_13.1
  rv_symT hp stop [54] with [hL, (by omega : env.stackLimit.toNat + 80 ≤ top.toNat)] using [hns]
  all_goals try exact hg
  have hsT : SpongeT env m1 (regs .x11) := ⟨hret1_16, hret1_17, hret1_18, hret1_19⟩
  have hg1 : m1.getMem (regs .x11) = 0#64 := by assumption
  have hF1 := hret1_14
  have hwS := hC.wS
  have haS := hC.aS
  have hoS := hC.oS
  rv_symT hp with [hL, (by omega : env.stackLimit.toNat + 80 ≤ top.toNat)]
  all_goals
    have hlay := env.layout
    have hlS := hwS.lt
    have hlT := hC.tT.2.1.lt
    have hnM' := hinv_13.2.1
    have hk := fun (a : Word) (h1 : top.toNat - 80 ≤ a.toNat) (h2 : a.toNat < top.toNat)
        (h3 : a.toNat < top.toNat - 56 ∨ top.toNat - 32 ≤ a.toNat) =>
      keep1_1 a (BitVec.le_def.2 (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
        (not_nsOut (by omega) hnM' h1 h2
          (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
              rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
          (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) hinv_29 hlT)
    have hF2 : env.Frame top (NextScalar.Out 40 regs m) m m1 := by
      refine Env.Frame.trans hinv_13 hF1 (by tn) fun b hb => ?_
      simp only [NextScalar.Out, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
        Layouts.ResultE.byteSize] at hb
      rcases hb with hb | hb | hb
      · rw [BitVec.toNat_add, BitVec.toNat_ofNat] at hb; exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hb))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hb))))
    have hw24 : InWin env (regs .x10) 24 := hwS.sub (Nat.le_refl _) (by omega)
    have hap24 : Apart (regs .x10) 24 (regs .x11) Layouts.Transcript.byteSize := by
      have := hC.apST; unfold Apart at this ⊢; omega
    have o : ∀ k : Nat, k < 40 → NextScalar.Out 40 regs m (regs .x10 + BitVec.ofNat 64 k) := fun k hk =>
      Or.inl ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩
    have n : ∀ k : Nat, k < 40 → regs .x10 + BitVec.ofNat 64 k ≠ env.nextAddr := fun k hk => hwS.ne_next_add hk
    have o0 : NextScalar.Out 40 regs m (regs .x10) := Or.inl ⟨Nat.le_refl _, by omega⟩
    have n0 : regs .x10 ≠ env.nextAddr := hwS.ne_next (Nat.le_refl _) (by omega)
  -- `Ok`: the point and the value
  · simp only [Tactic.rf]; rw [hk _ (by tn) (by tn) (by tn)]; exact hinv_16
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try simp only [Tactic.rf]
    · rw [hk _ (by tn) (by tn) (by tn)]; exact hinv_17
    · rw [hk _ (by tn) (by tn) (by tn)]; exact hinv_18
    · rw [hk _ (by tn) (by tn) (by tn)]; exact hinv_19
    · exact Tactic.frame_out (Tactic.frame_out (Tactic.frame_out (Tactic.frame_out (Tactic.frame_out hF2 o0 n0)
        (o 8 (by omega)) (n 8 (by omega))) (o 16 (by omega)) (n 16 (by omega))) (o 24 (by omega))
        (n 24 (by omega))) (o 32 (by omega)) (n 32 (by omega))
    · rv_closeT
    · exact spongeT_two hwS (sret_spongeT hw24 hsT hap24 hlT) hC.apST hlT
    · intro _
      obtain ⟨-, ⟨-, -, hb, hc⟩, hl⟩ := hV
      have e0 : rvCapAt (top + 18446744073709551536#64) = top + 18446744073709551536#64 := by
        simp only [rvCapAt, Layouts.RawVecInner.cap]; exact BitVec.add_zero _
      have e8 : rvPtrAt (top + 18446744073709551536#64) = top + 18446744073709551544#64 := by
        simp only [rvPtrAt, Layouts.RawVecInner.ptr, BitVec.add_assoc]; exact congrArg (top + ·) (by decide)
      have e16 : top + 18446744073709551536#64 + BitVec.ofNat 64 Layouts.Vec.len = top + 18446744073709551552#64 := by
        simp only [Layouts.Vec.len, BitVec.add_assoc]; exact congrArg (top + ·) (by decide)
      have e0' : top + 18446744073709551536#64 + BitVec.ofNat 64 Layouts.Vec.cap = top + 18446744073709551536#64 := by
        simp only [Layouts.Vec.cap]; exact BitVec.add_zero _
      rw [e0, e8] at hb
      rw [e0] at hc
      simp only [vecLen, vecCap, e16, e0'] at hl
      refine vecT_keep2 hwS (vecT_stores hw24 haS ?_ ?_ ?_)
      · rw [hk _ (by tn) (by tn) (by tn), hk _ (by tn) (by tn) (by tn)]; exact hb.mono hret1_14.1
      · rw [hk _ (by tn) (by tn) (by tn)]; exact hc
      · rw [hk _ (by tn) (by tn) (by tn), hk _ (by tn) (by tn) (by tn)]; exact hl
    · intro _
      exact ground_st hwS (by omega) hC.apST (ground_st hwS (by omega) hC.apST (ground_st hwS (by omega) hC.apST
        (ground_st hwS (by omega) hC.apST (ground_st0 hwS hC.apST hg1))))
    · intro _
      have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
      have e24 : (regs .x10 + 24#64).toNat = (regs .x10).toNat + 24 := toNat_add_ofNat (by omega)
      have e32 : (regs .x10 + 32#64).toNat = (regs .x10).toNat + 32 := toNat_add_ofNat (by omega)
      have hl' : M.getMem (top + 18446744073709551552#64) = regs .x12 := by
        rw [← hlen, Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc]; rfl
      rw [Runtime.VecHdrT.vecLen_eq, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e16, e32]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e16, e24]; omega)), MachineState.getMem_setMem_eq,
        hk _ (by tn) (by tn) (by tn)]
      exact hl'
  -- `Err`
  · simp only [Tactic.rf]; rw [hk _ (by tn) (by tn) (by tn)]; exact hinv_16
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try simp only [Tactic.rf]
    · rw [hk _ (by tn) (by tn) (by tn)]; exact hinv_17
    · rw [hk _ (by tn) (by tn) (by tn)]; exact hinv_18
    · rw [hk _ (by tn) (by tn) (by tn)]; exact hinv_19
    · exact Tactic.frame_out (Tactic.frame_out (Tactic.frame_out hF2 o0 n0) (o 8 (by omega)) (n 8 (by omega)))
        (o 16 (by omega)) (n 16 (by omega))
    · rv_closeT
    · exact sret_spongeT hw24 hsT hap24 hlT
    · intro h
      exfalso
      apply h
      have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
      have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e16]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e8]; omega)), MachineState.getMem_setMem_eq]
    · intro _
      exact ground_st hwS (by omega) hC.apST (ground_st hwS (by omega) hC.apST (ground_st0 hwS hC.apST hg1))
    · intro h
      exfalso
      apply h
      have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
      have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e16]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e8]; omega)), MachineState.getMem_setMem_eq]

set_option rv_sym.heap true in
/-- On `grind_check`'s error: `err_ok`, the tag's conjunct vacuous (`-1` at the slot's head). -/
theorem errB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostKB env) (NextScalar.Out 40) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 80 ≤ need) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) :
    ∀ R M, EInv env ret top regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 28, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hinv
  rv_introT hinv
  have hwS := hC.wS
  have haS := hC.aS
  have hoS := hC.oS
  rv_symT hp with [(by omega : env.stackLimit.toNat + 80 ≤ top.toNat)]
  all_goals
    have hlS := hwS.lt
    have hlT := hC.tT.2.1.lt
    have hsT : SpongeT env M (regs .x11) := ⟨hinv_20, hinv_21, hinv_22, hinv_23⟩
    have hw24 : InWin env (regs .x10) 24 := hwS.sub (Nat.le_refl _) (by omega)
    have hap24 : Apart (regs .x10) 24 (regs .x11) Layouts.Transcript.byteSize := by
      have := hC.apST; unfold Apart at this ⊢; omega
    have o : ∀ k : Nat, k < 40 → NextScalar.Out 40 regs m (regs .x10 + BitVec.ofNat 64 k) := fun k hk =>
      Or.inl ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩
    have n : ∀ k : Nat, k < 40 → regs .x10 + BitVec.ofNat 64 k ≠ env.nextAddr := fun k hk => hwS.ne_next_add hk
    have o0 : NextScalar.Out 40 regs m (regs .x10) := Or.inl ⟨Nat.le_refl _, by omega⟩
    have n0 : regs .x10 ≠ env.nextAddr := hwS.ne_next (Nat.le_refl _) (by omega)
  · exact Tactic.frame_out (Tactic.frame_out (Tactic.frame_out hinv_13 o0 n0) (o 8 (by omega)) (n 8 (by omega)))
      (o 16 (by omega)) (n 16 (by omega))
  · exact (sret_spongeT hw24 hsT hap24 hlT).2.2.1
  · exact (sret_spongeT hw24 hsT hap24 hlT).2.2.2
  all_goals intro h; exact absurd rfl h

/-- `samples(vars)`'s budget is `read_ood`'s. -/
theorem sb_eq {R regs : Reg → Word} {M m : MachineState} (h : R .x12 = regs .x12) :
    SamplesB.samplesBudget R M = roBudget regs m := by
  unfold SamplesB.samplesBudget roBudget; rw [h]

set_option rv_sym.heap true in
/-- From `grind_check`'s call: `mid_ok` with the callees' no-abort contracts; `samples(vars)` under `Fits` leaves the
    tag `none` (`vars ≠ 0`). -/
theorem midB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needG needS needN : Nat} (hnG : 80 + needG ≤ need) (hnS : 80 + needS ≤ need)
    (hnN : 80 + needN ≤ need) (hgc : GrindW env p L.grindCheck.idx needG)
    (hsa : SamplesW env p L.samples.idx needS) (hns : NsW env p L.nextScalar.idx needN)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostKB env) (NextScalar.Out 40) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hsp0 : StreamPlaced env m (regs .x11)) (hx12 : regs .x12 ≠ 0#64) :
    ∀ R M, AInv env ret top regs m R M ∧ Ground M (regs .x11) false ∧
        (env.next M).toNat + roBudget regs m ≤ env.heapEnd.toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 20, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hinv, hg, hF⟩
  have hBM := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hsp := sp_of_base hC hsp0 hBM hnx (by omega)
  have hFx := PLift.up hF
  clear hF
  rv_introT hinv
  have hnM := hinv_16.1
  have hwS := hC.wS
  have haS := hC.aS
  have hoS := hC.oS
  rv_symT hp stop [24] with [hL, (by omega : env.stackLimit.toNat + 80 ≤ top.toNat)] using [hgc]
  all_goals try exact hg
  have hT1 : TranscriptAtT env m1 (regs .x11) :=
    ⟨⟨hret1_16, hret1_17, hret1_18, hret1_19⟩, hret1_20, hret1_21, hret1_22, hret1_23, hret1_24⟩
  have hO1 : OwnedT env m1 (top + 18446744073709551536#64) (regs .x11) := ⟨⟨hret1_25, hret1_26⟩, ⟨hret1_27, hret1_28⟩⟩
  have hF1 := hret1_14
  have hP1 := hret1_29
  have hc1 := hret1_32
  have hs1 := hret1_15
  have hF2 := PLift.up (show (env.next m1).toNat + roBudget regs m ≤ env.heapEnd.toNat by
    have := hFx.down; have := hret1_31; omega)
  have hlay := env.layout
  have hlT := hC.tT.2.1.lt
  have hnM' := hinv_16.2.1
  have hk1 := fun (a : Word) (h1 : top.toNat - 80 ≤ a.toNat) (h2 : a.toNat < top.toNat) =>
    keep1_1 a (BitVec.le_def.2 (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
      (not_gcOut (by omega) hnM' h1 h2 (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
        hinv_32 hlT)
  have hF1' : env.Frame top (NextScalar.Out 40 regs m) m m1 := by
    refine Env.Frame.trans hinv_16 hF1 (by tn) fun b hb => ?_
    simp only [GrindCheck.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hb
    rcases hb with hb | hb
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hb))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hb))))
  clear hFx hg hsp
  rv_symT hp stop [28, 36] with [hL, (by omega : env.stackLimit.toNat + 80 ≤ top.toNat)]
  -- `Ok`: `samples`, on to `next_scalar`'s call
  · have hO0 : OwnedT env m1 top (regs .x11) := OwnedT.of_next hBM.2.2.2.2.2.2.2.2.1 hF1.1 hP1
    have hnM1 := hF1'.2.1
    have hBM1 : BaseM env ret top regs m m1 := ⟨hF1', hc1.trans hinv_17, hs1,
      by rw [hk1 _ (by tn) (by tn)]; exact hinv_19, by rw [hk1 _ (by tn) (by tn)]; exact hinv_20,
      by rw [hk1 _ (by tn) (by tn)]; exact hinv_21, by rw [hk1 _ (by tn) (by tn)]; exact hinv_22, hT1, hO0,
      hP1.trans hinv_36⟩
    rv_symT hp stop [46] with [hL, (by omega : env.stackLimit.toNat + 80 ≤ top.toNat)] using [hsa]
    · rw [sb_eq (regs := regs) (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])]
      exact hF2.down
    have hsT2 : SpongeT env m1 (regs .x11) := ⟨hret1_23, hret1_24, hret1_25, hret1_26⟩
    have hg2 : Ground m1 (regs .x11) false := hret1_27 hx12
    refine tailB env p i L hp hL hnN hns hk hstk hnx hal hW hC hsp0 _ _ ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, baseM_call hBM1 (by omega) hret1_14 hret1_29 hret1_15 hsT2
        (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; tn)
        (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, Layouts.Vec.byteSize]; tn)
        (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]),
      ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩⟩, hg2, hret1_22⟩
    iterate 12 · rv_closeT
  -- `Err`: the error into the slot
  · have hO0 : OwnedT env m1 top (regs .x11) := OwnedT.of_next hBM.2.2.2.2.2.2.2.2.1 hF1.1 hP1
    refine errB env p i L hp hk hstk (by omega) hnx hal hW hC _ _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      hF1', hc1.trans hinv_17, hs1, ?_, ?_, ?_, ?_, hT1, hO0, hP1.trans hinv_36⟩
    iterate 12 · rv_closeT
    · rw [hk1 _ (by tn) (by tn)]; exact hinv_19
    · rw [hk1 _ (by tn) (by tn)]; exact hinv_20
    · rw [hk1 _ (by tn) (by tn)]; exact hinv_21
    · rw [hk1 _ (by tn) (by tn)]; exact hinv_22

set_option rv_sym.heap true in
/-- **`read_ood` returns `PostKB`**: the prologue, then the parts. -/
theorem keptB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needG needS needN : Nat} (hnG : 80 + needG ≤ need) (hnS : 80 + needS ≤ need)
    (hnN : 80 + needN ≤ need) (hgc : GrindW env p L.grindCheck.idx needG)
    (hsa : SamplesW env p L.samples.idx needS) (hns : NsW env p L.nextScalar.idx needN) :
    HoldsT env p i need (PreB env) (PostKB env) (NextScalar.Out 40) := by
  rv_autoT hp stop [2] with [hL, (by omega : env.stackLimit.toNat + 80 ≤ top.toNat)]
  have hC : Ctx env top regs m := hpre_2 ▸ ⟨⟨⟨hpre_6, hpre_7, hpre_8, hpre_9⟩, hpre_10, hpre_11, hpre_12, hpre_13,
    hpre_14⟩, ⟨⟨hpre_15, hpre_16⟩, ⟨hpre_17, hpre_18⟩⟩, hpre_19, hpre_20, ⟨hpre_21, hpre_22⟩, hpre_23, hpre_24⟩
  have hX := PLift.up (And.intro hpre_25 (And.intro hpre_26 (And.intro hpre_27 hpre_28)))
  clear hpre_6 hpre_7 hpre_8 hpre_9 hpre_10 hpre_11 hpre_12 hpre_13 hpre_14 hpre_15 hpre_16 hpre_17 hpre_18 hpre_19
    hpre_20 hpre_21 hpre_22 hpre_23 hpre_24 hpre_25 hpre_26 hpre_27 hpre_28
  rv_symT hp stop [20] with [hL, (by omega : env.stackLimit.toNat + 80 ≤ top.toNat)]
  refine midB env p i L hp hL hnG hnS hnN hgc hsa hns hk hpre_3 hpre_5 hpre_29 hpre_30 hC hX.down.2.1
    hX.down.2.2.2 _ _
    ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  iterate 18 · rv_closeT
  iterate 4 simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq]
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).1
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.1
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.2
  · exact ground_frame hX.down.1 hC.tO (by rv_closeT) hpre_5 (by omega)
  · refine nb_of_eq ?_ hX.down.2.2.1
    rv_closeT

/-- **`read_ood` never aborts from `PreB`**, from `keptB` and `TOut`'s frame (`TranscriptAtT.frameS`). -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needG needS needN : Nat} (hnG : 80 + needG ≤ need) (hnS : 80 + needS ≤ need)
    (hnN : 80 + needN ≤ need) (hgc : GrindW env p L.grindCheck.idx needG)
    (hsa : SamplesW env p L.samples.idx needS) (hns : NsW env p L.nextScalar.idx needN) :
    specB env p i need :=
  Isa.TContract.mono (keptB env p i L hp hL hnG hnS hnN hgc hsa hns) (fun _ _ _ _ h => h)
    (fun _ top regs m _ _ ⟨⟨he, hs, _, hn, hP, _⟩, _⟩ ⟨⟨ha, hf, hst', hK, hV, hg, hl⟩, hc⟩ => by
      have hT := hP.1.1.frameS hK (he.2 ▸ hP.1.2.1) hf hn (by omega) (out_miss hP.1).1 (out_miss hP.1).2
      exact ⟨⟨ha, hf, hst', ⟨hT.1, he.2 ▸ hT.2.1, hT.2.2, hV⟩, hg, hl⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

variable {env : Env}

/-- `PreB` at the heap end `hE = NEXT + roBudget`: the transcript, its proof and the slot owned, the stream
    `Placed`. -/
theorem preB_lower {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m) (hle : (env.next m).toNat + roBudget regs m = hE.toNat) :
    PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨hT, hO, hwS, haS, hoS, ha1, ha2⟩, hg, hsp, hf, h12⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  refine ⟨⟨TranscriptOkB.TranscriptAtT.lower hT hO hsp hlim hn hge, hO,
    Runtime.WinB.InWin.lower hwS (Multilinear.OwnSliceB.placed_of_owned hoS hlim) hn hge, haS, hoS, ha1, ha2⟩,
    hg, hsp, ?_, h12⟩
  unfold Fits
  rw [Env.lowerHeap_heapEnd hhE]
  exact Nat.le_of_eq hle

/-- **`read_ood`'s heap use**: `NEXT` at most `roBudget` higher (`HoldsT.within`). -/
theorem within {p : Lprog (Op Reg) Reg} {i need : Nat} (h : specB env p i need)
    (hl : ∀ hE, specB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreB env)
      (fun regs m r' m' => PostB env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + roBudget regs m)
      (Spec.Whir.Transcript.TOut Layouts.ResultVecEE.byteSize) :=
  HoldsT.within (Pre := PreB) (B := roBudget) h hl fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Whir.ReadOodB

/-- info: 'Rv64mc.Proof.Whir.ReadOodB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.ReadOodB.total
