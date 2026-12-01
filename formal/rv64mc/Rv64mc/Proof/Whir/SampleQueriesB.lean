/-
  Rv64mc.Proof.Whir.SampleQueriesB

  `verifier::whir::sample_queries(transcript, block_length, count)` never aborts where the heap at entry holds the
  queries' block (`specB`): `SampleQueriesT`'s contract with no stopping set under `PreB` (`NextScalarT.PreT` and
  `Fits` of `sqBudget = 8 count + 7`). A ground challenge may be waiting at entry: both callers run
  `grind_check(17)` just before. On `Ok` with `count ≥ 1` it returns with none waiting (`GrOk`): the first
  `Sponge::sample` takes the waiting one, `SampleB` leaves none, and the pushes (into the fresh buffer and the frame)
  and the result's stores (into the slot, apart from the transcript) keep the ground word. `Fits` bounds the count's
  bytes below the heap's end, so the capacity's overflow check passes; `alloc` under `Fits` never returns null, so
  `handle_error` is not reached.

  The proof is `SampleQueriesT`'s, its lemmas about memory reused and the parts that call `Sponge::sample` or reach the
  exit restated with the ground word (`Gr`): `call_okB`, `loopB`, `fin_okB`, `keptB`.

  ## Main definitions

  * `sqBudget`, `Gr`, `GrOk`, `PreB`, `PreBP`, `PostKB`, `PostB`, `specB`

  ## Main results

  * `gr_store`, `fin_okB`, `call_okB`, `loopB`, `keptB`, `total`, `totalP`, `preBP_lower`, `within`
-/

import Rv64mc.Proof.Whir.SampleQueriesT
import Rv64mc.Proof.Transcript.SampleB
import Rv64mc.Proof.Transcript.NextScalarB
import Rv64mc.Proof.Runtime.AllocB

namespace Rv64mc.Proof.Whir.SampleQueriesB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Runtime.AllocB (allocBudget AllocSpecB)
open Rv64mc.Proof.Transcript
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.NextScalarsT (Ctx sret_spongeT tr_words)
open Rv64mc.Proof.Whir.VecWordT (vecT_stores shl3 ovf)
open Rv64mc.Proof.Whir.SampleQueriesT
open Rv64mc.Gen.Verifier.Whir.SampleQueries (Link tmpl)

/-- `sample_queries`' heap: the queries' block, `count` words, and `alloc`'s rounding. -/
def sqBudget (regs : Reg → Word) (_m : MachineState) : Nat := 8 * (regs .x13).toNat + 7

/-- No ground challenge waits in the transcript at `T` (`TranscriptOkB.Ground _ _ false`). -/
def Gr (T : Word) (M : MachineState) : Prop := M.getMem T = 0#64

/-- The precondition with no abort: `next_scalar`'s total one (`NextScalarT.PreT`; a ground challenge may be waiting,
    as after `grind_check`), `Fits`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Fits env sqBudget regs m

/-- On `Ok` with `count ≥ 1` (`a3`), no ground challenge waits in the transcript (`a1`): the first sample takes the
    waiting one, every later one leaves none. -/
def GrOk (regs : Reg → Word) (m' : MachineState) : Prop :=
  (regs .x13).toNat ≠ 0 → m'.getMem (regs .x10) ≠ 18446744073709551615#64 → Gr (regs .x11) m'

/-- `PreB` and the stream `Placed`, for `HoldsT.within`. -/
def PreBP (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreB env regs m ∧ TranscriptOkB.StreamPlaced env m (regs .x11)

/-- What the run gives with no abort: `PostK`, `GrOk`. -/
def PostKB (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostK env regs m r' m' ∧ GrOk regs m'

/-- The postcondition with no abort: `PostT`, `GrOk`. -/
def PostB (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ GrOk regs m'

/-- **`sample_queries` with no abort.** -/
def specB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostB env) (Spec.Whir.Transcript.TOut Layouts.ResultVecU64.byteSize)

/-- **A store keeps the ground word** of a transcript the caller owns: into the frame, or into the heap allocated
    since the entry. -/
theorem gr_store {env : Env} {m M : MachineState} {top T a v : Word}
    (hO : env.Owned m top T Layouts.Transcript.byteSize) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hlim : env.stackLimit.toNat ≤ top.toNat)
    (ha : (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat + 8 ≤ top.toNat) ∨
      ((env.next m).toNat ≤ a.toNat ∧ a.toNat < env.heapEnd.toNat)) (hg : Gr T M) : Gr T (M.setMem a v) := by
  have hlay := env.layout
  have h1 := hO.1
  simp only [Layouts.Transcript.byteSize] at h1
  unfold Gr at hg ⊢
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  exact hg

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- The result's three stores keep the ground word: the slot is apart from the transcript. -/
theorem gr_sret {M : MachineState} {a T v0 v1 v2 : Word} (hap : Apart a 24 T Layouts.Transcript.byteSize)
    (hlt : a.toNat + 24 < 2 ^ 64) (hg : Gr T M) :
    Gr T (((M.setMem a v0).setMem (a + 8#64) v1).setMem (a + 16#64) v2) := by
  unfold Apart at hap
  simp only [Layouts.Transcript.byteSize] at hap
  have e8 : (a + 8#64).toNat = a.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (a + 16#64).toNat = a.toNat + 16 := toNat_add_ofNat (by omega)
  unfold Gr at hg ⊢
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  exact hg

set_option rv_sym.heap true in
/-- The exit with no abort: `fin_ok`, the ground word kept. -/
theorem fin_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostKB env) (NextScalar.Out 24) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 160 ≤ need)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) :
    ∀ R M, FinInv env ret top regs m R M → ((regs .x13).toNat ≠ 0 → Gr (regs .x11) M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 234, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hinv hg
  obtain ⟨-, -, hbuf, hcap, hlen, hlc, hBM⟩ := id hinv
  rv_introT hinv
  have hwS := hC.wS
  have haS := hC.aS
  have hoS := hC.oS
  rv_symT hp with [(by omega : env.stackLimit.toNat + 160 ≤ top.toNat)]
  all_goals
    simp only [hinv_2]
    have hlS := hwS.lt
    have hlT := hC.tT.2.1.lt
    have hsT : SpongeT env M (regs .x11) := ⟨hinv_23, hinv_24, hinv_25, hinv_26⟩
    have o : ∀ k : Nat, k < 24 → NextScalar.Out 24 regs m (regs .x10 + BitVec.ofNat 64 k) := fun k hk =>
      Or.inl ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩
    have n : ∀ k : Nat, k < 24 → regs .x10 + BitVec.ofNat 64 k ≠ env.nextAddr := fun k hk => hwS.ne_next_add hk
    have o0 : NextScalar.Out 24 regs m (regs .x10) := Or.inl ⟨Nat.le_refl _, by omega⟩
    have n0 : regs .x10 ≠ env.nextAddr := hwS.ne_next (Nat.le_refl _) (by omega)
  · exact Tactic.frame_out (Tactic.frame_out (Tactic.frame_out hinv_7 o0 n0) (o 8 (by omega)) (n 8 (by omega)))
      (o 16 (by omega)) (n 16 (by omega))
  · exact (sret_spongeT hwS hsT hC.apST hlT).2.2.1
  · exact (sret_spongeT hwS hsT hC.apST hlT).2.2.2
  · intro _
    have h := vecT_stores (l := M.getMem (top + 18446744073709551504#64)) hwS haS hinv_3 hinv_4
      (by rw [hinv_5]; exact hinv_6)
    exact ⟨h.1, h.2.trans hinv_5⟩
  · exact fun hc _ => gr_sret hC.apST (by omega) (hg hc)

set_option rv_sym.heap true in
/-- **`Sponge::sample`'s call with no abort**, on to the inner loop's head with no ground challenge waiting. -/
theorem call_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS : Nat} (hnS : 160 + needS ≤ need) (hsa : SampleB.specB env p L.sample.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    {k : Nat}
    (hnext : ∀ R M, LInv env ret top regs m k R M → Gr (regs .x11) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 194, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, CInv env ret top regs m k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 152, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hinv
  obtain ⟨-, -, -, -, h112, hlk, -, ⟨m152, m144, m136, m128, mb, mc, mn⟩, hBM⟩ := id hinv
  rv_introT hinv
  rv_symT hp stop [194] with [hL, (by omega : env.stackLimit.toNat + 160 ≤ top.toNat)] using [hsa]
  · exfalso; have := BitVec.lt_def.1 hc; omega
  · have hlay := env.layout
    have hnM := hBM.1.2.1
    have hO := hinv_40
    simp only [Layouts.Transcript.byteSize] at hO
    have e : ∀ a : Word, top.toNat - 160 ≤ a.toNat → a.toNat + 8 ≤ top.toNat → m1.getMem a = M.getMem a :=
      fun a h0 h1 => sample_keep (T := regs .x11) hret1_14 (by tn) (by tn)
        (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) (by omega)
    have e120 := e (top + 18446744073709551496#64) (by tn) (by tn)
    refine hnext _ _ ⟨by rv_closeT, ?_, by rv_closeT, ?_, ?_, hlk, ⟨?_, ?_, ?_, ?_, ?_, mc, ?_⟩, ?_⟩ hret1_20
    all_goals try simp only [Tactic.rf]
    · exact e120.symm
    · exact (e _ (by tn) (by tn)).trans h112
    · exact shl3 (by omega)
    · exact (e _ (by tn) (by tn)).trans m152
    · exact (e _ (by tn) (by tn)).trans m144
    · exact (e _ (by tn) (by tn)).trans m136
    · exact (e _ (by tn) (by tn)).trans m128
    · rw [e120]; exact mb.mono hret1_14.1
    · rw [e120]; exact mn
    · exact baseM_sample hBM (by tn) (by tn)
        (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) hret1_14 hret1_21 hret1_15
        ⟨hret1_16, hret1_17, hret1_18, hret1_19⟩

set_option hygiene false in
/-- After a push, on to the exit: the length reached the count. -/
local macro "push_fin" : tactic => `(tactic| (
  rw [m136] at hc
  have hle := BitVec.le_def.1 hc
  refine hfin _ _ ⟨by rv_closeT, (hP _).1.1, ?_, ?_, ?_, ?_, (hP _).2.1⟩ (hG _)
  all_goals try simp only [Tactic.rf, MachineState.getMem_setMem_eq]
  · rw [(hP _).1.2.2.2.1]; exact (hP _).1.2.2.2.2.1
  · rw [(hP _).1.2.2.2.1]; exact mc
  · exact BitVec.eq_of_toNat_eq (by omega)
  · rw [(hP _).1.2.2.2.1]))

set_option hygiene false in
/-- After a push, on to `Sponge::sample`'s call: elements are left. -/
local macro "push_call" : tactic => `(tactic| (
  rw [m136] at hc
  have hle := BitVec.lt_def.1 hc
  refine hcall k (fun R' M' h g => ih k R' M' (by omega) ⟨h, g⟩) _ _
    ⟨by rv_closeT, ?_, ?_, ?_, ?_, ?_, ?_, (hP _).1, (hP _).2.1⟩
  all_goals try simp only [Tactic.rf, MachineState.getMem_setMem_eq]
  · exact m144
  · exact m136
  · exact (hP _).2.2.symm
  · omega
  · omega))

set_option hygiene false in
/-- After a push, back to the head. -/
local macro "push_head" : tactic => `(tactic| (
  refine ih k _ _ (by omega) ⟨⟨by rv_closeT, ?_, by rv_closeT, ?_, ?_, ?_, (hP _).1, (hP _).2.1⟩, hG _⟩
  all_goals try simp only [Tactic.rf, MachineState.getMem_setMem_eq]
  · exact (hP _).2.2.symm
  · rw [toNat_add_ofNat (by omega), h27]; omega
  · omega))

set_option hygiene false in
/-- `grow_one`, never reached: the length is below the count, the capacity. -/
local macro "push_grow" : tactic => `(tactic| (
  exfalso; rw [m128] at hc; have := congrArg BitVec.toNat hc; omega))

set_option rv_sym.heap true in
/-- **The inner loop with no abort**, from its head with no ground challenge waiting: `loop`, the ground word kept
    by the pushes. -/
theorem loopB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 160 ≤ need)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hcall : ∀ k, (∀ R M, LInv env ret top regs m k R M → Gr (regs .x11) M →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 194, ret, top⟩ :: rest, R, M⟩) →
      ∀ R M, CInv env ret top regs m k R M →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 152, ret, top⟩ :: rest, R, M⟩)
    (hfin : ∀ R M, FinInv env ret top regs m R M → Gr (regs .x11) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 234, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, LInv env ret top regs m k R M ∧ Gr (regs .x11) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 194, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (fun k R M => LInv env ret top regs m k R M ∧ Gr (regs .x11) M)
    fun k R M hI ih => ?_
  obtain ⟨hI, hg⟩ := hI
  obtain ⟨-, -, -, h112, h27, hlk, ⟨m152, m144, m136, m128, mb, mc, mn⟩, hBM⟩ := id hI
  rv_introT hI
  rv_symT hp stop [146, 196] with [(by omega : env.stackLimit.toNat + 160 ≤ top.toNat)]
  -- the vector full: the exit
  · have hlen : R .x23 = regs .x13 := hc.symm
    have hk0 : k = 0 := by have := congrArg BitVec.toNat hc; omega
    clear hc
    rv_symT hp stop [152, 234] with [(by omega : env.stackLimit.toNat + 160 ≤ top.toNat)]
    · refine hfin _ _ ⟨by rv_closeT, m152, ?_, ?_, h112.trans hlen, ?_, hBM⟩ hg
      · rw [m128]; exact mb
      · rw [m128]; exact mc
      · rw [m128]
    · exfalso; rw [m136, hlen] at hc; exact absurd hc (BitVec.lt_irrefl _)
  -- an element pushed
  · rcases k with _ | k
    · exact absurd (BitVec.eq_of_toNat_eq (by omega)) hc
    have hlt : (R .x23).toNat < (regs .x13).toNat := by omega
    clear hc
    have hlay := env.layout
    have hnM := hBM.1.2.1
    have hnm := hBM.1.1
    obtain ⟨hp0, hpl, hpa⟩ := mb.resolve_left (by omega)
    unfold Env.Live at hpl
    have hA : (M.getMem (top + 18446744073709551496#64) + R .x27).toNat =
        (M.getMem (top + 18446744073709551496#64)).toNat + 8 * (R .x23).toNat := by
      rw [BitVec.toNat_add, h27]; omega
    have hP := fun v => pushed (v := v) (by omega) hC.tO ⟨m152, m144, m136, m128, mb, mc, mn⟩ hBM hlt h27
    have hG : ∀ v, Gr (regs .x11) ((M.setMem (M.getMem (top + 18446744073709551496#64) + R .x27) v).setMem
        (top + 18446744073709551504#64) (R .x23 + 1#64)) := fun v =>
      gr_store hC.tO.1 (by omega) (by omega) (.inl ⟨by tn, by tn⟩)
        (gr_store hC.tO.1 (by omega) (by omega) (.inr ⟨by omega, by omega⟩) hg)
    have h1 : (R .x23 + 1#64).toNat = (R .x23).toNat + 1 := toNat_add_ofNat (by omega)
    rv_symT hp stop [152, 194, 224, 234] through [146, 176] with [(by omega : env.stackLimit.toNat + 160 ≤ top.toNat)]
    · push_fin
    · push_call
    · push_head
    · push_grow
    · push_fin
    · push_call
    · push_head
    · push_grow

/-- `Err`'s two stores keep the ground word: the slot is apart from the transcript. -/
theorem gr_err {M : MachineState} {a T v0 v1 : Word} (hap : Apart a 24 T Layouts.Transcript.byteSize)
    (hlt : a.toNat + 24 < 2 ^ 64) (hg : Gr T M) : Gr T ((M.setMem a v0).setMem (a + 8#64) v1) := by
  unfold Apart at hap
  simp only [Layouts.Transcript.byteSize] at hap
  have e8 : (a + 8#64).toNat = a.toNat + 8 := toNat_add_ofNat (by omega)
  unfold Gr at hg ⊢
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  exact hg

set_option rv_sym.heap true in
/-- **The epilogue with no abort**: `ret_ok`, the ground word carried. -/
theorem ret_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostKB env) (NextScalar.Out 24) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 160 ≤ need) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) :
    ∀ R M, RetInv env ret top regs m R M → GrOk regs M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 248, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hinv hg
  obtain ⟨-, hF, -, hS, ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩, hK⟩ := id hinv
  rv_introT hinv
  rv_symT hp with [(by omega : env.stackLimit.toNat + 160 ≤ top.toNat)]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hF, hS, hK, hg⟩ <;> simp only [Tactic.rf]
  exacts [s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13]

set_option hygiene false in
/-- `BaseM` at the prologue's memory: the frame, the saved registers' slots, the transcript kept. -/
local macro "pro_base" : tactic => `(tactic| (
  refine ⟨by rv_closeT, by rv_closeT, by rv_closeT, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_,
    ?_⟩
  iterate 13 simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq]
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).1
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.1
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.2))

/-- The capacity's overflow check passes for a count below `2^32`. -/
theorem ovf_ok {x : Word} (h : x.toNat < 2 ^ 32) :
    BinOp.ult.eval 0#64 (x >>> 61) ||| BinOp.ult.eval 9223372036854775800#64 (x <<< 3) = 0#64 := by
  have e1 : (0#64).ult (x >>> 61) = false := by
    simp only [BitVec.ult, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, decide_eq_false_iff_not]
    simp; omega
  have e2 : (9223372036854775800#64).ult (x <<< 3) = false := by
    simp only [BitVec.ult, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, decide_eq_false_iff_not]
    rw [Nat.mod_eq_of_lt (by omega)]; simp; omega
  simp only [BinOp.eval, e1, e2]
  decide

set_option rv_sym.heap true in
/-- **`sample_queries` returns `PostKB` with no abort**: `kept`, the capacity's overflow check passed by `Fits`, the
    allocation under `Fits` (never null), `Sponge::sample` with no abort. -/
theorem keptB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hdata : DataRef.InData env (tables L)) {need needS needA needH : Nat} (hnS : 160 + needS ≤ need)
    (hnA : 160 + needA ≤ need) (hnH : 160 + needH ≤ need)
    (hsa : SampleB.specB env p L.sample.idx needS) (hal : AllocSpecB env p L.alloc.idx needA)
    (hhe : Aborts env p L.handleError.idx needH) :
    HoldsT env p i need (PreB env) (PostKB env) (NextScalar.Out 24) := by
  rv_autoT hp stop [2] with [hL, (by omega : env.stackLimit.toNat + 160 ≤ top.toNat)]
  have hC : Ctx env top regs m := hpre_2 ▸
    ⟨⟨⟨hpre_6, hpre_7, hpre_8, hpre_9⟩, hpre_10, hpre_11, hpre_12, hpre_13, hpre_14⟩,
      ⟨⟨hpre_15, hpre_16⟩, ⟨hpre_17, hpre_18⟩⟩, hpre_19, hpre_20, ⟨hpre_23, hpre_24⟩, hpre_21,
      hpre_22⟩
  clear hpre_6 hpre_7 hpre_8 hpre_9 hpre_10 hpre_11 hpre_12 hpre_13 hpre_14 hpre_15 hpre_16 hpre_17 hpre_18 hpre_19
    hpre_20 hpre_21 hpre_22 hpre_23 hpre_24
  rv_symT hp stop [48, 248] with [hL, (by omega : env.stackLimit.toNat + 160 ≤ top.toNat)]
  · rv_symT hp stop [72] with [hL, (by omega : env.stackLimit.toNat + 160 ≤ top.toNat)] using [hhe]
    rotate_left
    · -- the capacity's overflow check fails: refuted by `Fits`
      have hf := hpre_25
      unfold sqBudget at hf
      have := hpre_27.heapEnd_le
      exact hc (ovf_ok (by omega))
    have hov := ovf hc
    clear hc hc_1
    obtain ⟨hca, hcw, -⟩ : _ ∧ inWindow (L.d_c8_14ca7de5.hi + L.d_c8_14ca7de5.lo) 8 = true ∧ _ :=
      Hash.KeccakFT.table_range (ws := Gen.Verifier.Whir.SampleQueries.d_c8_14ca7de5_words)
      hpre_27 hpre_4 (hdata _ (List.mem_cons_self ..)) (by decide) (by decide)
    obtain ⟨-, hbw, -⟩ : _ ∧ inWindow (L.d_c64_b1d69b10.hi + L.d_c64_b1d69b10.lo) 64 = true ∧ _ :=
      Hash.KeccakFT.table_range (ws := Gen.Verifier.Whir.SampleQueries.d_c64_b1d69b10_words) hpre_27 hpre_4
      (hdata _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (by decide) (by decide)
    have e8 := shl3 (x := regs .x13) (by omega)
    rv_symT hp stop [152, 234] with [hL, (by omega : env.stackLimit.toNat + 160 ≤ top.toNat)] using [hal, hhe]
    -- `count = 0`: the empty vector, to the exit
    · refine fin_okB env p i L hp hk hpre_3 (by omega) hpre_26 hpre_27 hC _ _
        ⟨by rv_closeT, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_
      all_goals try simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq]
      · exact .inl rfl
      · decide
      · exact hc.symm
      · rw [hc]
      · iterate 3 (refine baseM_store ?_ hC.tO (by omega) (.inl ⟨by tn, by tn⟩))
        pro_base
      · intro h; exact absurd (by rw [hc]; rfl) h
    -- `count << 3 = 0` with `count ≠ 0`: refuted by the overflow check
    · exact hcw
    · exact MerkleT.byte_in hbw _
    · exfalso; exact hc (BitVec.eq_of_toNat_eq (by
        have := congrArg BitVec.toNat hc_1; rw [e8] at this; simp only [BitVec.toNat_ofNat] at this ⊢; omega))
    -- the block fits
    · have hf := hpre_25
      unfold sqBudget at hf
      unfold allocBudget
      simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, e8]
      omega
    -- allocated with `count = 0`: refuted
    · exfalso; exact hc_1 (by rw [hc]; decide)
    · exact hcw
    · exact MerkleT.byte_in hbw _
    -- the vector allocated, `Sponge::sample`'s first call
    · have hge := hpre_27.next_ge
      have hlay := env.layout
      have hn1 : (r1 .x10).toNat + (regs .x13).toNat * 8 = (env.next m1).toNat := by rw [← hret1_18, e8]; omega
      have hnm1 := hret1_14.2.1
      have hnm0 := hret1_14.1
      refine call_okB env p i L hp hL hnS hsa hpre_3 hpre_26 hpre_27 (k := (regs .x13).toNat)
        (fun R M h g => loopB env p i L hp hpre_3 (by omega) hpre_26 hpre_27 hC
          (fun k h => call_okB env p i L hp hL hnS hsa hpre_3 hpre_26 hpre_27 h)
          (fun R M h g => fin_okB env p i L hp hk hpre_3 (by omega) hpre_26 hpre_27 hC R M h fun _ => g) _ R M
          ⟨h, g⟩) _ _
        ⟨by rv_closeT, by rv_closeT, by rv_closeT, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, hov, ?_⟩, ?_⟩
      all_goals try simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq, Tactic.rf]
      · simp
      · exact Nat.pos_of_ne_zero fun h => hc (BitVec.eq_of_toNat_eq h)
      · exact (hret1_14.getMem_above (a := top + 18446744073709551464#64) (by tn)
          (by rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat]; omega) id).trans
          (by simp only [MachineState.getMem_setMem_eq])
      · refine .inr ⟨by omega, ?_, hret1_17⟩
        unfold Env.Live
        repeat (rw [Env.next_setMem_stack]; rotate_left; tn)
        omega
      · exact hret1_16
      · iterate 5 (refine baseM_store ?_ hC.tO (by omega) (.inl ⟨by tn, by tn⟩))
        refine baseM_callF ?_ (by tn) (by tn) hret1_14 hret1_19 hret1_15
        pro_base
  · -- `Err(NotPowerOfTwo)`
    have hlS := hC.wS.lt
    have hlT := hC.tT.2.1.lt
    have hwS := hC.wS
    have o0 : NextScalar.Out 24 regs m (regs .x10) := Or.inl ⟨Nat.le_refl _, by omega⟩
    have o8 : NextScalar.Out 24 regs m (regs .x10 + 8#64) :=
      Or.inl ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩
    refine ret_okB env p i L hp hk hpre_3 (by omega) hpre_26 hpre_27 _ _
      ⟨by rv_closeT, Tactic.frame_out (Tactic.frame_out (by rv_closeT) o0 (hwS.ne_next (Nat.le_refl _) (by omega))) o8
        (hwS.ne_next_add (o := 8) (by omega)), by rv_closeT, by rv_closeT, ⟨
        (rd_slot2 (x := top + 18446744073709551608#64) hC.oS hpre_5 (by tn) (by tn)).trans ?_,
        (rd_slot2 (x := top + 18446744073709551600#64) hC.oS hpre_5 (by tn) (by tn)).trans ?_,
        (rd_slot2 (x := top + 18446744073709551592#64) hC.oS hpre_5 (by tn) (by tn)).trans ?_,
        (rd_slot2 (x := top + 18446744073709551584#64) hC.oS hpre_5 (by tn) (by tn)).trans ?_,
        (rd_slot2 (x := top + 18446744073709551576#64) hC.oS hpre_5 (by tn) (by tn)).trans ?_,
        (rd_slot2 (x := top + 18446744073709551568#64) hC.oS hpre_5 (by tn) (by tn)).trans ?_,
        (rd_slot2 (x := top + 18446744073709551560#64) hC.oS hpre_5 (by tn) (by tn)).trans ?_,
        (rd_slot2 (x := top + 18446744073709551552#64) hC.oS hpre_5 (by tn) (by tn)).trans ?_,
        (rd_slot2 (x := top + 18446744073709551544#64) hC.oS hpre_5 (by tn) (by tn)).trans ?_,
        (rd_slot2 (x := top + 18446744073709551536#64) hC.oS hpre_5 (by tn) (by tn)).trans ?_,
        (rd_slot2 (x := top + 18446744073709551528#64) hC.oS hpre_5 (by tn) (by tn)).trans ?_,
        (rd_slot2 (x := top + 18446744073709551520#64) hC.oS hpre_5 (by tn) (by tn)).trans ?_,
        (rd_slot2 (x := top + 18446744073709551512#64) hC.oS hpre_5 (by tn) (by tn)).trans ?_⟩, ?_, ?_⟩ ?_
    iterate 13 simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq]
    · refine spongeT_err hC.wS ?_ hC.apST hlT
      exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).1.1
    · intro h
      exact absurd (by
        rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [toNat_add_ofNat (by omega)]; omega)),
          MachineState.getMem_setMem_eq]) h
    · intro _ h
      exact absurd (by
        rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [toNat_add_ofNat (by omega)]; omega)),
          MachineState.getMem_setMem_eq]) h

/-- **`sample_queries` never aborts**, from `keptB` and `TOut`'s frame (`TranscriptAtT.frameS`). -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hdata : DataRef.InData env (tables L)) {need needS needA needH : Nat} (hnS : 160 + needS ≤ need)
    (hnA : 160 + needA ≤ need) (hnH : 160 + needH ≤ need)
    (hsa : SampleB.specB env p L.sample.idx needS) (hal : AllocSpecB env p L.alloc.idx needA)
    (hhe : Aborts env p L.handleError.idx needH) : specB env p i need :=
  Isa.TContract.mono (keptB env p i L hp hL hdata hnS hnA hnH hsa hal hhe) (fun _ _ _ _ h => h)
    (fun _ top regs m _ _ ⟨⟨he, hs, _, hn, hP, _⟩, _⟩ ⟨⟨ha, hf, hst', ⟨hK, hV⟩, hg⟩, hc⟩ => by
      have hT := hP.1.1.1.frameS hK (he.2 ▸ hP.1.1.2.1) hf hn (by omega) (NextScalarT.out_miss hP.1.1).1
        (NextScalarT.out_miss hP.1.1).2
      exact ⟨⟨ha, hf, hst', ⟨hT.1, he.2 ▸ hT.2.1, hT.2.2, hV⟩, hg⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

variable {env : Env}

/-- **`sample_queries` never aborts from `PreBP`**: `total`, its precondition strengthened. -/
theorem totalP {p : Lprog (Op Reg) Reg} {i need : Nat} (h : specB env p i need) :
    HoldsT env p i need (PreBP env) (PostB env) (Spec.Whir.Transcript.TOut Layouts.ResultVecU64.byteSize) :=
  Isa.TContract.mono h
    (fun _ _ _ _ ⟨⟨he, hs, hst, hn, ⟨hP, _⟩, hal⟩, hW⟩ => ⟨⟨he, hs, hst, hn, hP, hal⟩, hW⟩)
    (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h

/-- `PreBP` at the heap end `hE = NEXT + sqBudget`: as `NextScalarB.preBP_lower`, and `Fits` there. -/
theorem preBP_lower {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreBP env) ret top regs m) (hle : (env.next m).toNat + sqBudget regs m = hE.toNat) :
    PreBP (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨⟨⟨hT, hO, hw, ha, hA1, hA2⟩, hos⟩, hf⟩, hsp⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  refine ⟨⟨⟨⟨TranscriptOkB.TranscriptAtT.lower hT hO hsp hlim hn (by omega), hO,
    Runtime.WinB.InWin.lower hw (Multilinear.OwnSliceB.placed_of_owned hos hlim) hn (by omega), ha, hA1, hA2⟩, hos⟩,
    ?_⟩, hsp⟩
  unfold Fits
  rw [Env.lowerHeap_heapEnd hhE]
  exact Nat.le_of_eq hle

/-- **`sample_queries`' heap use**: `NEXT` at most `sqBudget` higher (`HoldsT.within`). -/
theorem within {p : Lprog (Op Reg) Reg} {i need : Nat} (h : specB env p i need)
    (hl : ∀ hE, specB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreBP env)
      (fun regs m r' m' => PostB env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + sqBudget regs m)
      (Spec.Whir.Transcript.TOut Layouts.ResultVecU64.byteSize) :=
  HoldsT.within (Pre := PreBP) (totalP h) (fun hE => totalP (hl hE)) fun _ _ _ _ _ h hE => preBP_lower h hE

end Rv64mc.Proof.Whir.SampleQueriesB

/-- info: 'Rv64mc.Proof.Whir.SampleQueriesB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.SampleQueriesB.total
