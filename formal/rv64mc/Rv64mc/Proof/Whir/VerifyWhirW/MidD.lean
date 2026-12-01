/-
  Rv64mc.Proof.Whir.VerifyWhirW.MidD

  The non-final level's OOD point, its grind and the queries in `verify_whir::<verify_stacked_opening::{closure#1}>`'s
  functional proof (template steps 285 to 324), the twins of `VerifyWhirB.ro_okB`, `gc1_okB` and `sq_okB`: from
  `MidDefs.N3F` through `N4F` and `N5F` to `N6F`, each `Err` exit to `XF`.

  `read_ood(mu)` (`RoF`: `RoW` with `readOodSpec` and the open obligation `RoPay`) returns the point (a fresh vector)
  and the value where the mirror's `readOodRust` returns, the `Err` tag where it fails; `grind_check(17)` (`GcF`)
  fails exactly where the mirror's does; `sample_queries(q)` (`SqFE`: `SqW` with `SampleQueriesPE.specE`, which asks
  for a nonzero block length, `md_bl_ne`) returns the positions at the block length `x8` holds. The run steps through
  `mH`, `mO`, `mG` to `mQ`.

  The block length `1 << (mu + rate)`, which the code computes into `x8` at step 255 and passes to `sample_queries`
  (step 322) and `merkle` (step 346), is `N3F`'s `x8`; the later invariants carry it.

  The level's values (`LvC`, `SubF`, the next root) are kept by every call and spill of the level, which agree with
  the memory before on the heap below `NEXT`, on the frame's words `[top - 392, top - 216)`, on the rates' pointer
  (`sp + 0x70`) and on the root (`md_kv_keep`).
  The buffers the calls return are fresh, at or above `NEXT` at step 285, the bound `nb` these invariants use.

  ## Main definitions

  * `RoS`, `RoQ`, `RoF`, `SqS`, `SqQ`, `SqFE`, `KV`, `N4F`, `N5F`, `N6F`

  ## Main results

  * `roF_of`, `sqFE_of`, `md_bl_ne`, `md_slot_1e8`, `md_bufBelow_next`, `md_kv_keep`, `ro_okF`, `gc1_okF`, `sq_okF`
-/

import Rv64mc.Proof.Whir.VerifyWhirW.MidDefs
import Rv64mc.Proof.Whir.VerifyWhirW.RoundS
import Rv64mc.Proof.Whir.VerifyWhirW.RoundM
import Rv64mc.Proof.Whir.VerifyWhirB.MidD
import Rv64mc.Proof.Whir.SampleQueriesPE

namespace Rv64mc.Proof.Whir.VerifyWhirW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
open Rv64mc.Spec.Runtime Rv64mc.Spec.Whir
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.Transcript (getMem_setMem_off)
open Rv64mc.Proof.Whir.VerifyWhirB (CtxB N3B N4B N5B N6B RB GLen RoW SqW GcW muOf qOf leafN LOf FOf aOf rb_frame
  rb_keep_nx sub_keep wr_keep glen_keep mu_six q_pos qs_bound sp_base xb_fit roN_eq sqN_eq kR kS kP)
open Rv64mc.Proof.Whir.DeriveConfigW (foldsOf)
open Rv64mc.Proof.Whir.VerifyWhirT (NX BaseM nm_st nm_call pc_keep sl_of_vecT own_of_vecT fr_store ownSlice_mono
  HS OP)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

/-! ## The callees' functional forms -/

/-- `read_ood`'s functional precondition, sealed for the executor. -/
@[irreducible] def RoS (env : Env) (t : Model.TState) (regs : Reg → Word) (m : MachineState) : Prop :=
  Spec.Whir.Transcript.TPre env Layouts.ResultVecEE.byteSize t regs m

/-- `read_ood`'s functional postcondition, sealed for the executor. -/
@[irreducible] def RoQ (env : Env) (t : Model.TState) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  Spec.Whir.Transcript.OodPost env t regs m r' m'

/-- **`read_ood` with no abort and its values**: `RoW` with `readOodSpec` and `RoPay`. -/
def RoF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t, HoldsT env p i need
    (fun regs m => (ReadOodB.PreB env regs m ∧ RoS env t regs m) ∧ RoS env t regs m)
    (fun regs m r' m' => ((ReadOodB.PostB env regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + ReadOodB.roBudget regs m) ∧
      RoQ env t regs m r' m') ∧ ErrPay m' (regs .x10))
    (Spec.Whir.Transcript.TOut Layouts.ResultVecEE.byteSize)

theorem roF_of {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (hB : RoW env p i need)
    (hs : Spec.Whir.Transcript.readOodSpec env p i need) (hP : RoPay env p i need) : RoF env p i need := by
  intro t; unfold RoS RoQ; exact (hB.of_holds (hs t)).of_holds (hP t)

/-- `sample_queries`' functional precondition, sealed for the executor. -/
@[irreducible] def SqS (env : Env) (t : Model.TState) (regs : Reg → Word) (m : MachineState) : Prop :=
  Spec.Whir.Transcript.TPre env Layouts.ResultVecU64.byteSize t regs m

/-- `sample_queries`' functional postcondition, sealed for the executor. -/
@[irreducible] def SqQ (env : Env) (t : Model.TState) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  Spec.Whir.Transcript.QueriesPost env t regs m r' m'

/-- **`sample_queries` with no abort and its values at a nonzero block length** (`a2`): `SqW` with
    `SampleQueriesPE.specE` (`QueriesPost`, the `Err` payload not `Ok`'s niche). -/
def SqFE (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t, HoldsT env p i need
    (fun regs m => (SampleQueriesB.PreBP env regs m ∧ SqS env t regs m) ∧ regs .x12 ≠ 0#64)
    (fun regs m r' m' => ((SampleQueriesB.PostB env regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + SampleQueriesB.sqBudget regs m) ∧
      SqQ env t regs m r' m') ∧ ErrPay m' (regs .x10))
    (Spec.Whir.Transcript.TOut Layouts.ResultVecU64.byteSize)

theorem sqFE_of {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (hB : SqW env p i need)
    (hs : Proof.Whir.SampleQueriesPE.specE env p i need) : SqFE env p i need := by
  intro t; unfold SqS SqQ
  exact (hB.of_holds (hs t)).contract.mono
    (fun _ _ _ _ ⟨⟨he, hs', hst, hn, ⟨⟨hb, hq⟩, hz⟩, hal⟩, hw⟩ => ⟨⟨he, hs', hst, hn, ⟨hb, hq, hz⟩, hal⟩, hw⟩)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs', ⟨hq1, hq2, hq3⟩⟩, hc⟩ => ⟨⟨ha, hf, hs', ⟨hq1, hq2⟩, hq3⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

/-- **A block length is not zero**: `1 <<< (k % 64)`. -/
theorem md_bl_ne (k : Nat) : (1#64 <<< (k % 64)) ≠ 0#64 := by
  have hj : k % 64 < 64 := Nat.mod_lt _ (by decide)
  generalize k % 64 = j at hj ⊢
  intro h
  have h' := congrArg BitVec.toNat h
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.one_mul,
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))] at h'
  have := Nat.two_pow_pos j; omega

/-! ## The invariants -/

/-- **The level's values kept by every call of the tail**: `LvC` below `nb`, `SubF`, the next root at
    `sp + 0x1c8`. -/
def KV (env : Env) (top : Word) (regs : Reg → Word) (cfg : Model.WhirConfigRust) (lv : Nat) (s : Model.WhirLocals)
    (rate : Nat) (rest : List (ℕ × ℕ)) (c : E) (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust)
    (nb : Nat) (nr : List (BitVec 8)) (M : MachineState) : Prop :=
  LvC env top regs cfg lv s rate rest c al rs nb M ∧ SubF env top regs al sub M ∧
    DigestAt M (top + 18446744073709551368#64) nr

/-- **After `read_ood` with values** (step 296): `N4B` and its side facts; `KV`, `x25`, `x8` the block length,
    `nb` at most `NEXT`; `HighF`; on `Err` the run fails and the payload is not `Ok`'s niche, else the slot holds the
    point (live, at or above `nb`) and the value (`sp + 0x200`, `0x208`), and the run is `mO`'s. -/
def N4F (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv : Nat)
    (G : Option (Unit × Model.TState)) (cfg : Model.WhirConfigRust) (basis : List E → Option E) (R : Reg → Word)
    (M : MachineState) : Prop :=
  (N4B env ret top regs m fp N0 lv R M ∧ (M.getMem (top + 18446744073709551200#64)).toNat = muOf regs lv ∧
    (R .x9).toNat = VerifyWhirB.leafN lv (FOf (LOf regs) lv) ∧
    (vecLen M (top + 18446744073709551344#64)).toNat = FOf (LOf regs) lv) ∧
    ∃ (s : Model.WhirLocals) (rate : ℕ) (rest : List (ℕ × ℕ)) (c : E) (al : List E) (rs : List FoldRound)
      (sub : Model.SubspaceRust) (nb : Nat) (nr : List (BitVec 8)) (high : List E),
    KV env top regs cfg lv s rate rest c al rs sub nb nr M ∧ R .x25 = (Model.limbs c).1 ∧
    R .x8 = (lvd regs cfg basis lv rate rest s c al rs sub).blockLength ∧ nb ≤ (env.next M).toNat ∧
    HighF M top high ∧
    (M.getMem (slTag top) = 18446744073709551615#64 → G = none ∧ ErrPay M (slTag top)) ∧
    (M.getMem (slTag top) ≠ 18446744073709551615#64 → ∃ (op : List E) (ov : E),
      SV env EListAt 16 M (M.getMem (slTag top)) (M.getMem (slPtr top)) (M.getMem (slLen top)) nb
        (op.map Model.limbs) ∧
      M.getMem (top + 18446744073709551424#64) = (Model.limbs ov).1 ∧
      M.getMem (top + 18446744073709551432#64) = (Model.limbs ov).2 ∧
      RunAt env M (regs .x10) G (mO (lvd regs cfg basis lv rate rest s c al rs sub) nr high op ov))

/-- **After the query grind with values** (step 310): `N5B` and its side facts; `KV`, `x25`, `x8`, `nb`; `HighF`;
    the point's capacity in `x20`, its pointer and length at `sp + 0x50`, `0x58`, the value at `sp + 0x48`, `0x40`;
    unless `grind_check` returned `Ok`'s niche in `x10` the run fails, else it is `mG`'s. -/
def N5F (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv : Nat)
    (G : Option (Unit × Model.TState)) (cfg : Model.WhirConfigRust) (basis : List E → Option E) (R : Reg → Word)
    (M : MachineState) : Prop :=
  (N5B env ret top regs m fp N0 lv R M ∧ (M.getMem (top + 18446744073709551200#64)).toNat = muOf regs lv ∧
    (R .x9).toNat = VerifyWhirB.leafN lv (FOf (LOf regs) lv) ∧
    (vecLen M (top + 18446744073709551344#64)).toNat = FOf (LOf regs) lv) ∧
    ∃ (s : Model.WhirLocals) (rate : ℕ) (rest : List (ℕ × ℕ)) (c : E) (al : List E) (rs : List FoldRound)
      (sub : Model.SubspaceRust) (nb : Nat) (nr : List (BitVec 8)) (high op : List E) (ov : E),
    KV env top regs cfg lv s rate rest c al rs sub nb nr M ∧ R .x25 = (Model.limbs c).1 ∧
    R .x8 = (lvd regs cfg basis lv rate rest s c al rs sub).blockLength ∧ nb ≤ (env.next M).toNat ∧
    HighF M top high ∧
    SV env EListAt 16 M (R .x20) (M.getMem (top + 18446744073709550992#64))
      (M.getMem (top + 18446744073709551000#64)) nb (op.map Model.limbs) ∧
    M.getMem (top + 18446744073709550984#64) = (Model.limbs ov).1 ∧
    M.getMem (top + 18446744073709550976#64) = (Model.limbs ov).2 ∧
    (R .x10 ≠ 18446744073709551615#64 → G = none) ∧
    (R .x10 = 18446744073709551615#64 →
      RunAt env M (regs .x10) G (mG (lvd regs cfg basis lv rate rest s c al rs sub) nr high op ov))

/-- **After `sample_queries` with values** (step 325): `N6B` and its side facts; `KV`, `x25`, `x8`, `nb`; `HighF`,
    `OodF`; on `Err` the run fails and the payload is not `Ok`'s niche, else the slot holds the queries (live, at or
    above `nb`) and the run is `mQ`'s. -/
def N6F (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv : Nat)
    (G : Option (Unit × Model.TState)) (cfg : Model.WhirConfigRust) (basis : List E → Option E) (R : Reg → Word)
    (M : MachineState) : Prop :=
  (N6B env ret top regs m fp N0 lv R M ∧ (M.getMem (top + 18446744073709551200#64)).toNat = muOf regs lv ∧
    (R .x9).toNat = VerifyWhirB.leafN lv (FOf (LOf regs) lv) ∧
    (vecLen M (top + 18446744073709551344#64)).toNat = FOf (LOf regs) lv) ∧
    ∃ (s : Model.WhirLocals) (rate : ℕ) (rest : List (ℕ × ℕ)) (c : E) (al : List E) (rs : List FoldRound)
      (sub : Model.SubspaceRust) (nb : Nat) (nr : List (BitVec 8)) (high op : List E) (ov : E),
    KV env top regs cfg lv s rate rest c al rs sub nb nr M ∧ R .x25 = (Model.limbs c).1 ∧
    R .x8 = (lvd regs cfg basis lv rate rest s c al rs sub).blockLength ∧ nb ≤ (env.next M).toNat ∧
    HighF M top high ∧ OodF env M top nb op ov ∧
    (M.getMem (slTag top) = 18446744073709551615#64 → G = none ∧ ErrPay M (slTag top)) ∧
    (M.getMem (slTag top) ≠ 18446744073709551615#64 → ∃ qs : List (BitVec 64),
      SV env WordsAt 8 M (M.getMem (slTag top)) (M.getMem (slPtr top)) (M.getMem (slLen top)) nb qs ∧
      RunAt env M (regs .x10) G (mQ (lvd regs cfg basis lv rate rest s c al rs sub) nr high op ov qs))

/-! ## The level's values kept -/

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **The slot `sp + 0x1e8`**, `n` bytes, and the transcript as `SlotArgs` places them. -/
theorem md_slot_1e8 {env : Env} {top : Word} {regs : Reg → Word} {M : MachineState} {n : Nat} (r : Reg → Word)
    (hn : n ≤ 40) (hO : OwnedT env M top (regs .x10)) (hlim : env.stackLimit.toNat + 704 ≤ top.toNat)
    (htr : top.toNat ≤ (regs .x10).toNat) (hnM : (env.next M).toNat ≤ env.heapEnd.toNat)
    (r2 : r .x2 = top + 18446744073709550912#64)
    (r10 : r .x10 = top + 18446744073709551400#64) (r11 : r .x11 = regs .x10) :
    NextScalar.SlotArgs env n r M := by
  have hlay := env.layout
  have hq : ProofSafe env M top (regs .x10) := hO.2.1
  have h1 := hO.1.2
  have e2 : (top + 18446744073709550912#64).toNat = top.toNat - 704 := by tn
  have e10 : (top + 18446744073709551400#64).toNat = top.toNat - 216 := by tn
  unfold NextScalar.SlotArgs InFrame Apart
  rw [r2, r10, r11]
  simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at h1 ⊢
  refine ⟨⟨by omega, h1⟩, ⟨by omega, by omega⟩, hq.imp_right fun h' => by omega, .inl (by omega), ?_⟩
  unfold ProofSafe at hq
  rcases hq with hq | hq
  · unfold Env.Live at hq; simp only [Layouts.Proof.byteSize] at hq; exact .inr (by omega)
  · exact .inl (by omega)

/-- A vector's buffer ends at or below `NEXT`, unless it has no capacity. -/
theorem md_vec_below {env : Env} {M : MachineState} {h : Word} {s : Nat} (hV : VecT env M h s) :
    vecCap M h = 0#64 ∨ (vecPtr M h).toNat + s * (vecCap M h).toNat ≤ (env.next M).toNat := by
  obtain ⟨-, ⟨-, -, hb, -⟩, -⟩ := hV
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← Runtime.VecHdrT.vecCap_eq,
    ← Runtime.VecHdrT.vecPtr_eq] at hb
  rcases hb with h0 | ⟨-, hl, -⟩
  · left; exact BitVec.eq_of_toNat_eq (by simpa using h0)
  · right; unfold Env.Live at hl; rw [Nat.mul_comm]; exact hl

/-- **The three buffers end at or below `NEXT`.** -/
theorem md_bufBelow_next {env : Env} {M : MachineState} {top : Word} (hA : VecT env M (hA top) 16)
    (hR : VecT env M (hR top) 32) (hG : VecT env M (hG top) 80) : BufBelow M top (env.next M).toNat :=
  ⟨md_vec_below hA, md_vec_below hR, md_vec_below hG⟩

/-- **`BufBelow` kept** by a memory agreeing on the three headers, at a bound no lower. -/
theorem md_bufBelow_keep {M X : MachineState} {top : Word} {nb nb' : Nat} (h : BufBelow M top nb) (hle : nb ≤ nb')
    (hk : ∀ a : Word, top.toNat - 320 ≤ a.toNat → a.toNat < top.toNat - 248 → X.getMem a = M.getMem a)
    (htop : 704 ≤ top.toNat) : BufBelow X top nb' := by
  have g : ∀ c : Word, 18446744073709551296 ≤ c.toNat → c.toNat + 24 ≤ 18446744073709551368 →
      vecCap X (top + c) = vecCap M (top + c) ∧ vecPtr X (top + c) = vecPtr M (top + c) := fun c h1 h2 => by
    have e : ∀ k : Nat, k ≤ 16 → (top + c + BitVec.ofNat 64 k).toNat = top.toNat - (2 ^ 64 - c.toNat) + k :=
      fun k hk => by
        rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
        have := top.isLt; have := c.isLt; omega
    rw [Runtime.VecHdrT.vecCap_eq, Runtime.VecHdrT.vecCap_eq, Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecPtr_eq]
    have e0 := e 0 (by decide)
    have e8 := e 8 (by decide)
    simp only [BitVec.add_zero] at e0
    exact ⟨hk _ (by rw [e0]; omega) (by rw [e0]; omega),
      hk _ (by rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, e8]; omega)
        (by rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, e8]; omega)⟩
  obtain ⟨a1, a2⟩ := g 18446744073709551296#64 (by decide) (by decide)
  obtain ⟨r1, r2⟩ := g 18446744073709551344#64 (by decide) (by decide)
  obtain ⟨g1, g2⟩ := g 18446744073709551320#64 (by decide) (by decide)
  obtain ⟨hA', hR', hG'⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · simp only [VerifyWhirW.hA] at hA' ⊢; rw [a1, a2]; exact hA'.imp_right fun h => by omega
  · simp only [VerifyWhirW.hR] at hR' ⊢; rw [r1, r2]; exact hR'.imp_right fun h => by omega
  · simp only [VerifyWhirW.hG] at hG' ⊢; rw [g1, g2]; exact hG'.imp_right fun h => by omega

/-- A `Vec<u64>` of live words kept by a memory keeping its header and the heap. -/
theorem md_wvec_keep {env : Env} {M X : MachineState} {a : Word} {ws : List Word} (h : WVecAt env M a ws)
    (hH : HeapKept env M X) (ha : a.toNat + Layouts.Vec.byteSize < 2 ^ 64) (hk : Keeps M X a Layouts.Vec.byteSize) :
    WVecAt env X a ws := by
  obtain ⟨ptr, cap, hv, hl⟩ := h
  exact ⟨ptr, cap, hv.keep ha hk fun hw => keepWords hH hw hl, hH.live hl⟩

/-- **The level's values kept** by a memory agreeing on the heap below `NEXT`, the frame's words
    `[top - 392, top - 216)`, the rates' pointer (`sp + 0x70`) and the root's 32 bytes. -/
theorem md_kv_keep {env : Env} {top : Word} {regs : Reg → Word} {cfg : Model.WhirConfigRust} {lv : Nat}
    {s : Model.WhirLocals} {rate : Nat} {rest : List (ℕ × ℕ)} {c : E} {al : List E} {rs : List FoldRound}
    {sub : Model.SubspaceRust} {nb : Nat} {nr : List (BitVec 8)} {M X : MachineState}
    (h : KV env top regs cfg lv s rate rest c al rs sub nb nr M) (hVA : VecT env M (hA top) 16)
    (hVR : VecT env M (hR top) 32) (hVG : VecT env M (hG top) 80) (hH : HeapKept env M X)
    (htop : 704 ≤ top.toNat)
    (hk : ∀ a : Word, top.toNat - 392 ≤ a.toNat → a.toNat < top.toNat - 216 → X.getMem a = M.getMem a)
    (hrt : ∀ y : Word, (regs .x15).toNat ≤ y.toNat → y.toNat < (regs .x15).toNat + 32 → X.getMem y = M.getMem y)
    (h8 : (regs .x15).toNat % 8 = 0) (h70 : X.getMem (rpSlot top) = M.getMem (rpSlot top)) :
    KV env top regs cfg lv s rate rest c al rs sub nb nr X := by
  obtain ⟨⟨hRd, hc2, hbb⟩, ⟨hnew, hsr, hsi⟩, hd⟩ := h
  have e384 : (top + 18446744073709551232#64).toNat = top.toNat - 384 := by tn
  have e360 : (top + 18446744073709551256#64).toNat = top.toNat - 360 := by tn
  have e392 : (c2Slot top).toNat = top.toNat - 392 := by simp only [c2Slot]; tn
  have e248 : (top + 18446744073709551368#64).toNat = top.toNat - 248 := by tn
  have k384 : Keeps M X (top + 18446744073709551232#64) Layouts.Vec.byteSize := fun b hb => by
    unfold InRange at hb; simp only [Layouts.Vec.byteSize] at hb; rw [e384] at hb
    exact hk b (by omega) (by omega)
  have k360 : Keeps M X (top + 18446744073709551256#64) Layouts.Vec.byteSize := fun b hb => by
    unfold InRange at hb; simp only [Layouts.Vec.byteSize] at hb; rw [e360] at hb
    exact hk b (by omega) (by omega)
  have er : top + 18446744073709551232#64 + BitVec.ofNat 64 Layouts.Subspace.roots =
      top + 18446744073709551232#64 := by simp
  have ei : top + 18446744073709551232#64 + BitVec.ofNat 64 Layouts.Subspace.inverses =
      top + 18446744073709551256#64 := by
    simp only [Layouts.Subspace.inverses, BitVec.add_assoc]; rfl
  rw [er] at hsr
  rw [ei] at hsi
  refine ⟨⟨rdF_keep hRd hVA hVR hVG hH htop (fun a h1 h2 => hk a ((Nat.sub_le_sub_left (by decide) _).trans h1)
      (lt_of_lt_of_le h2 (Nat.sub_le_sub_left (by decide) _))) hrt h8 h70,
    by rw [hk _ (by omega) (by omega)]; exact hc2,
    md_bufBelow_keep hbb (Nat.le_refl _) (fun a h1 h2 => hk a ((Nat.sub_le_sub_left (by decide) _).trans h1)
      (lt_of_lt_of_le h2 (Nat.sub_le_sub_left (by decide) _))) htop⟩,
    ⟨hnew, by rw [er]; exact md_wvec_keep hsr hH (by rw [e384]; simp only [Layouts.Vec.byteSize]; omega) k384,
      by rw [ei]; exact md_wvec_keep hsi hH (by rw [e360]; simp only [Layouts.Vec.byteSize]; omega) k360⟩,
    Transcript.digest_keep hd fun y h1 h2 => ?_⟩
  rw [toNat_alignToDword, e248] at h1
  rw [e248] at h2
  exact hk y (by omega) (by omega)

/-- A vector's elements lie below `NEXT`, unless it has none. -/
theorem md_vec_live {env : Env} {M : MachineState} {h : Word} {s : Nat} (hV : VecT env M h s) :
    (vecLen M h).toNat = 0 ∨ (vecPtr M h).toNat + s * (vecLen M h).toNat ≤ (env.next M).toNat := by
  obtain ⟨-, ⟨-, -, hb, -⟩, hl⟩ := hV
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← Runtime.VecHdrT.vecCap_eq,
    ← Runtime.VecHdrT.vecPtr_eq] at hb
  rcases hb with h0 | ⟨-, hL, -⟩
  · left; omega
  · right; unfold Env.Live at hL
    have : s * (vecLen M h).toNat ≤ (vecCap M h).toNat * s := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hl
    omega

/-- Elements below `NEXT`, or none, kept by a memory keeping the heap. -/
theorem md_elist_below {env : Env} {M X : MachineState} {a : Word} {es : List (Word × Word)} (he : EListAt M a es)
    (hl : es.length = 0 ∨ a.toNat + 16 * es.length ≤ (env.next M).toNat) (hH : HeapKept env M X) :
    EListAt X a es := by
  refine he.keep fun b hb => ?_
  unfold InRange at hb; simp only [Layouts.E.byteSize] at hb
  rcases hl with h0 | h
  · rw [h0] at hb; omega
  · exact hH.2 b (by omega)

/-- **A fresh vector with elements as `SV` states it**: its header's three words, its buffer at or above `nb`. -/
theorem md_sv_of_fresh {α : Type} {env : Env} {El : MachineState → Word → List α → Prop} {sz : Nat}
    {M X : MachineState} {a ptr : Word} {cap nb : Nat} {xs : List α} (hv : VecAt El X a ptr cap xs)
    (hf : cap = 0 ∨ env.Fresh M X ptr (sz * cap)) (hpos : 0 < xs.length) (hnb : nb ≤ (env.next M).toNat) :
    SV env El sz X (X.getMem a) (X.getMem (a + 8#64)) (X.getMem (a + 16#64)) nb xs := by
  have hc := hv.cap_eq
  have hp := hv.ptr_eq
  have hn := hv.len_eq
  have hle := hv.len_le
  have hlt := hv.cap_lt
  rw [Runtime.VecHdrT.vecCap_eq] at hc
  rw [Runtime.VecHdrT.vecPtr_eq] at hp
  rw [Runtime.VecHdrT.vecLen_eq] at hn
  have ec : (X.getMem a).toNat = cap := by rw [hc, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rcases hf with h0 | ⟨h1, h2⟩
  · omega
  refine ⟨by rw [hn, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega), by omega, by omega,
    by rw [hp]; exact hv.elems, ?_, .inr (by rw [hp]; omega)⟩
  unfold Env.Live
  rw [hp]
  have : sz * xs.length ≤ sz * cap := Nat.mul_le_mul_left _ hle
  omega

/-- **`mu`**: the variables left after level `lv`'s rounds, `alphas`' length `aOf + F`. -/
theorem md_mu_eq {env : Env} {top : Word} {regs : Reg → Word} {fp : Word} {N0 lv k : Nat} {M : MachineState}
    {al : List E} (hRB : RB env top regs fp N0 lv (FOf (LOf regs) lv) k M) (hA : EVecF M (VerifyWhirW.hA top) al) :
    LOf regs - al.length = muOf regs lv := by
  have h1 := hRB.2.1
  have h2 := hA.1
  simp only [VerifyWhirW.hA] at h2
  simp only [muOf]
  omega

/-- A register of a call's register file. -/
local macro "rg" : tactic => `(tactic| simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])

theorem md_roS_of {env : Env} {t : Model.TState} {r : Reg → Word} {M : MachineState}
    (h1 : TranscriptAt env M (r .x11) t) (h2 : NextScalar.SlotArgs env Layouts.ResultVecEE.byteSize r M) :
    RoS env t r M := by
  unfold RoS Spec.Whir.Transcript.TPre; exact ⟨h1, h2⟩

/-- **`read_ood(mu)`'s postcondition read**: the `Err` tag where the mirror fails; where it returns, not the tag,
    the point a fresh vector, the value at `+ 24`, the transcript at its state. -/
theorem md_roQ_read {env : Env} {t : Model.TState} {r : Reg → Word} {M : MachineState} {r' : Reg → Word}
    {X : MachineState} {a T : Word} {mu : Nat} (h : RoQ env t r M r' X) (h10 : r .x10 = a) (h11 : r .x11 = T)
    (h12 : (r .x12).toNat = mu) :
    ((Model.readOodRust mu 15).run t = none → X.getMem a = 18446744073709551615#64) ∧
      ∀ z v t', (Model.readOodRust mu 15).run t = some ((z, v), t') →
        X.getMem a ≠ 18446744073709551615#64 ∧ Spec.Multilinear.FreshVecE env M X a z ∧
          EAt X (a + 24#64) (Model.limbs v) ∧ TranscriptAt env X T t' := by
  unfold RoQ Spec.Whir.Transcript.OodPost at h
  rw [h12, h10, h11] at h
  refine ⟨fun hn => ?_, fun z v t' hs => ?_⟩
  · rw [hn] at h
    simpa [Spec.Whir.Transcript.OodResultAt, Layouts.ResultVecEE.tagOffset, Layouts.ResultVecEE.Err.tag] using h
  · rw [hs] at h
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
    simp only [Layouts.ResultVecEE.tagOffset, Layouts.ResultVecEE.Err.tag, Layouts.ResultVecEE.Ok.f0,
      Layouts.VecEE.f0, Layouts.VecEE.f1, BitVec.add_zero, Nat.zero_add] at h1 h2 h3
    exact ⟨h1, h2, h3, h4⟩

/-! ## The run past each call -/

section Run

variable (d : LvD) (nr : List (BitVec 8)) (high : List E) (t : Model.TState)

theorem md_run_mH_none (h : (Model.readOodRust (d.logN - d.alphas.length) 15).run t = none) :
    (mH d nr high).run t = none := by
  unfold mH; exact run_none h

theorem md_run_mH {z : List E} {v : E} {t' : Model.TState}
    (h : (Model.readOodRust (d.logN - d.alphas.length) 15).run t = some ((z, v), t')) :
    (mH d nr high).run t = (mO d nr high z v).run t' := by
  unfold mH; rw [run_some h]

end Run

/-- **A vector of `SV` kept** by a memory keeping the heap, its elements read alike. -/
theorem md_sv_keep {α : Type} {env : Env} {El : MachineState → Word → List α → Prop} {sz : Nat} {M X : MachineState}
    {cap ptr len : Word} {nb : Nat} {xs : List α} (h : SV env El sz M cap ptr len nb xs) (hH : HeapKept env M X)
    (he : El M ptr xs → Keeps M X ptr (sz * xs.length) → El X ptr xs) : SV env El sz X cap ptr len nb xs := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1, h2, h3, he h4 (hH.keeps h5), hH.live h5, h6⟩

/-- **`grind_check(17)`'s postcondition read**: where it returns `Ok`'s niche the mirror returns, at a state the
    transcript holds; elsewhere the mirror fails. -/
theorem md_gcQ_read17 {env : Env} {t : Model.TState} {r : Reg → Word} {m : MachineState} {r' : Reg → Word}
    {m' : MachineState} {T : Word} (h : GcQ env t r m r' m') (h10 : r .x10 = T) (h11 : r .x11 = 17#64) :
    (r' .x10 ≠ 18446744073709551615#64 → (Model.TM.grindCheck 17).run t = none) ∧
      (r' .x10 = 18446744073709551615#64 → ∃ t', (Model.TM.grindCheck 17).run t = some ((), t') ∧
        TranscriptAt env m' T t') := by
  unfold GcQ GrindCheck.Post at h
  rw [h10, h11, show (17#64 : Word).toNat = 17 from rfl] at h
  refine ⟨fun hne => ?_, fun he => ?_⟩
  · rcases hr : (Model.TM.grindCheck 17).run t with _ | ⟨⟨⟩, t'⟩
    · rfl
    · rw [hr] at h; exact absurd h.1 hne
  · rcases hr : (Model.TM.grindCheck 17).run t with _ | ⟨⟨⟩, t'⟩
    · rw [hr] at h; exact absurd he h
    · rw [hr] at h; exact ⟨t', rfl, h.2⟩

section Run2

variable (d : LvD) (nr : List (BitVec 8)) (high op : List E) (ov : E) (t : Model.TState)

theorem md_run_mO_none (h : (Model.TM.grindCheck 17).run t = none) : (mO d nr high op ov).run t = none := by
  unfold mO; exact run_none h

theorem md_run_mO {t' : Model.TState} (h : (Model.TM.grindCheck 17).run t = some ((), t')) :
    (mO d nr high op ov).run t = (mG d nr high op ov).run t' := by
  unfold mO; rw [run_some h]

end Run2

set_option hygiene false in
/-- A word `a` that `read_ood` writes (`ha`) lies in the slot `sp + 0x1e8` or the transcript. -/
local macro "roo" : tactic => `(tactic| (
  simp only [Spec.Whir.Transcript.TOut, NextScalar.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
    InRange, Layouts.ResultVecEE.byteSize, Layouts.Sponge.byteSize, Layouts.Transcript.byteSize,
    Layouts.Transcript.stream_offset] at ha ⊢
  rw [e400] at ha
  rcases ha with h | h | h
  · exact .inl ⟨by omega, by omega⟩
  · exact .inr ⟨by omega, by omega⟩
  · have h26 := hret1_26
    simp only [Layouts.Transcript.byteSize] at h26
    subst h; rw [toNat_add_ofNat (by omega)]; exact .inr ⟨by omega, by omega⟩))

-- Two executor runs (the `Err` exit, then the call) and the values' continuation.
set_option maxHeartbeats 410000 in
set_option rv_sym.heap true in
/-- **The OOD point with values** (steps 285 to 295): `ro_okB` with the run: the coefficients spilled (`HighF`),
    `next_scalars`' `Err` to the exit with its payload, `read_ood(mu)` (`RoF`), the run past it (`mO`'s) or the
    `Err` tag and its payload. -/
theorem ro_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needR : Nat} (hnR : 704 + needR ≤ need) (hro : RoF env p L.readOod.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) (hCB : CtxB env regs m) {fp : Word} {N0 lv : Nat}
    {G : Option (Unit × Model.TState)} {cfg : Model.WhirConfigRust} {basis : List E → Option E}
    (hnf : lv + 1 < (foldsOf (LOf regs)).length)
    (hexit : ∀ R M, XF env ret top regs m G R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, N4F env ret top regs m fp N0 lv G cfg basis R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 592, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, N3F env ret top regs m fp N0 lv G cfg basis R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 570, ret, top⟩ :: rest, R, M⟩ := by
  rintro R M ⟨⟨⟨⟨⟨h2, h19, h26, h22, h27⟩, h18, hRd, hN, hV⟩, hRB, hg, hF, hsub, hGL⟩, hmu, hx9, hrl⟩,
    s, rate, rest', c, al, rs, sub, nb, nr, hLvC, hSub, h25, hnr, hx8, hErr, hOk⟩
  have hB := hN.lv.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hrt : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  by_cases hz : M.getMem (slTag top) = 18446744073709551615#64
  · -- `next_scalars`' `Err`: its payload to the exit
    obtain ⟨hGn, hPay⟩ := hErr hz
    subst hGn
    have hpay := hPay hz
    simp only [slTag, BitVec.add_assoc, BitVec.reduceAdd] at hpay hz
    clear hErr hOk hLvC hSub h25 hnr hx8 hPay
    have hP := PLift.up hpre
    clear hpre
    have hR := And.intro h2 (And.intro h19 h18)
    rv_introT hR
    have hX := PLift.up (And.intro hN (And.intro hRd (And.intro h26 (And.intro h22 (And.intro h27 hV)))))
    clear hN hRd h26 h22 h27 hV hRB hg hF hsub hmu hx9 hrl hGL
    obtain ⟨-, ⟨⟨t1, t2, t3, t4⟩, t5, t6, t7, t8, t9⟩, ⟨⟨o1, o2⟩, ⟨o3, o4⟩⟩, -⟩ := hB
    rv_symT hp stop [1250, 582] with [hL, hlim]
    all_goals
      obtain ⟨hN, hRd, h26, h22, h27, hV⟩ := hX.down
      have h704 : 704 ≤ top.toNat := by omega
      obtain ⟨n1, r1, x1⟩ := nm_st (c := 18446744073709551072#64) (v := M.getMem (top + 18446744073709551408#64))
        hN hRd hO0 hlim (by decide) (by decide) (.inr (.inl (by decide))) (by decide) (by decide)
      obtain ⟨n2, r2, x2⟩ := nm_st (c := 18446744073709551064#64) (v := M.getMem (top + 18446744073709551416#64))
        n1 r1 hO0 hlim (by decide) (by decide) (.inr (.inl (by decide))) (by decide) (by decide)
    · exact hexit _ _ ⟨rfl, n2.lv.base, hpay⟩
    · exact absurd hz hc
  obtain ⟨high, hlen, hel, tk, hGk, hTk⟩ := hOk hz
  clear hErr hOk
  have hsp := sp_base hB hpre hre hnx (by omega) hCB.sp
  have hQ := hN.lv.w.2.2.2.2.2.2.2.1
  have hmu6 := mu_six hnf (DeriveConfigW.adm hQ).1
  have hbR : (env.next M).toNat + VerifyWhirB.roN (muOf regs lv) ≤ env.heapEnd.toNat := by
    have hb := xb_fit hRB.2.2
    change _ + (VerifyWhirB.roN (muOf regs lv) + kS regs m lv) ≤ _ at hb
    generalize kS regs m lv = P at hb
    generalize VerifyWhirB.roN (muOf regs lv) = S at hb ⊢
    omega
  have hr := hro tk
  have hP := PLift.up hpre
  clear hpre
  have hR := And.intro h2 (And.intro h19 h18)
  rv_introT hR
  have hX := PLift.up (And.intro hN (And.intro hRd (And.intro h26 (And.intro h22 (And.intro h27 (And.intro hV
    (And.intro hRB (And.intro hg (And.intro hF (And.intro hsub (And.intro hmu
    (And.intro hx9 (And.intro hrl hGL)))))))))))))
  have hVl := PLift.up (And.intro hLvC (And.intro hSub (And.intro h25 (And.intro hnr (And.intro hx8 (And.intro hlen
    (And.intro hel (And.intro hGk hTk))))))))
  clear hN hRd h26 h22 h27 hV hRB hg hF hsub hmu hx9 hrl hGL hLvC hSub h25 hnr hx8 hlen hel hGk hTk
  obtain ⟨-, ⟨⟨t1, t2, t3, t4⟩, t5, t6, t7, t8, t9⟩, ⟨⟨o1, o2⟩, ⟨o3, o4⟩⟩, -⟩ := hB
  rv_symT hp stop [1250, 592] with [hL, hlim] using [hr]
  all_goals
    obtain ⟨hN, hRd, h26, h22, h27, hV, hRB, hg, hF, hsub, hmu, hx9, hrl, hGL⟩ := hX.down
    have hlay := env.layout
    have h704 : 704 ≤ top.toNat := by omega
    obtain ⟨n1, r1, x1⟩ := nm_st (c := 18446744073709551072#64) (v := M.getMem (top + 18446744073709551408#64)) hN
      hRd hO0 hlim (by decide) (by decide) (.inr (.inl (by decide))) (by decide) (by decide)
    obtain ⟨n2, r2, x2⟩ := nm_st (c := 18446744073709551064#64) (v := M.getMem (top + 18446744073709551416#64)) n1
      r1 hO0 hlim (by decide) (by decide) (.inr (.inl (by decide))) (by decide) (by decide)
    have e3 : ∀ x : Word, x.toNat + 8 ≤ top.toNat - 552 ∨ top.toNat - 536 ≤ x.toNat →
        ((M.setMem (top + 18446744073709551072#64) (M.getMem (top + 18446744073709551408#64))).setMem
          (top + 18446744073709551064#64) (M.getMem (top + 18446744073709551416#64))).getMem x = M.getMem x :=
      fun x hx => by
        rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn))]
  · exact absurd hc hz
  · have o2' := o2
    have o4' := o4
    simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at o2' o4' o3
    rw [e3 (regs .x10 + 328#64) (.inr (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
    have hq : ∀ c : Nat, c ≤ 16 → (M.getMem (regs .x10 + 328#64) + BitVec.ofNat 64 c).toNat =
        (M.getMem (regs .x10 + 328#64)).toNat + c := fun c hc => toNat_add_ofNat (by omega)
    rw [e3 (M.getMem (regs .x10 + 328#64) + 16#64)
        (by rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, hq 16 (by omega)]; omega),
      e3 (M.getMem (regs .x10 + 328#64) + 8#64)
        (by rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, hq 8 (by omega)]; omega)]
    exact t9
  · exact hg
  · exact sp_base n2.lv.base hP.down hre hnx (by omega) hCB.sp
  · unfold Fits
    rw [roN_eq (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hmu), x2,
      x1]
    exact hbR
  · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    intro h0
    rw [h0] at hmu
    change 0 = (regs .x11).toNat - (aOf (regs .x11).toNat lv + FOf (regs .x11).toNat lv) at hmu
    change aOf (regs .x11).toNat lv + FOf (regs .x11).toNat lv + 6 ≤ (regs .x11).toNat at hmu6
    omega
  all_goals try
    have ha360 : (regs .x10).toNat + Layouts.Transcript.byteSize < 2 ^ 64 := by
      have := hP.down.1.2.1; unfold Runtime.MemsetT.InWin at this; have := env.heapEnd.isLt
      simp only [Layouts.Transcript.byteSize] at *; omega
    have trM : TranscriptAt env ((M.setMem (top + 18446744073709551072#64)
        (M.getMem (top + 18446744073709551408#64))).setMem (top + 18446744073709551064#64)
        (M.getMem (top + 18446744073709551416#64))) (regs .x10) tk :=
      tr_keep hVl.down.2.2.2.2.2.2.2.2 ha360 htr hN.lv.base.2.2.1.2.1 (by rw [x2, x1]) fun b hb =>
        e3 b (hb.imp (fun h => by omega) fun h => by omega)
    refine md_roS_of (by rg; exact trM) (md_slot_1e8 _ (by decide) n2.lv.base.2.2.1 hlim htr n2.lv.base.1.1.2.1
      (by rg) (by rg) (by rg))
  have hT1 : TranscriptAtT env m1 (regs .x10) :=
    ⟨⟨hret1_16, hret1_17, hret1_18, hret1_19⟩, hret1_20, hret1_21, hret1_22, hret1_23, hret1_24⟩
  have e400 : (top + 18446744073709551400#64).toNat = top.toNat - 216 := by tn
  obtain ⟨hN1, hRd1, FH, rd1⟩ := nm_call n2 r2 hO0 hlim htr hrt hret1_14 hret1_36 hret1_15 (fun a ha => by roo)
    keep1_1 hT1 hret1_29
  have hF2 : env.Frame top Tactic.F M ((M.setMem (top + 18446744073709551072#64)
      (M.getMem (top + 18446744073709551408#64))).setMem (top + 18446744073709551064#64)
      (M.getMem (top + 18446744073709551416#64))) := by
    repeat' (first | exact Env.Frame.refl hnM | refine fr_store ?_ ?_ ?_)
    all_goals tn
  have hRB2 := rb_keep_nx (k' := kR regs m lv) hRB hN.lv.g.1 (Nat.le_of_eq (by rw [x2, x1]))
    (Nat.le_of_eq (by rw [x2, x1])) (VerifyWhirB.folds_frame hRB.2.2 hF2 fun _ h => h.elim) (fun c h1 h2 h3 => by
      rw [getMem_setMem_off (by rintro rfl; exact h3 (by decide)),
        getMem_setMem_off (by rintro rfl; exact h3 (by decide))])
    (VerifyWhirB.buf_frame hN.lv.g.1 hF2 fun _ h => h.elim)
  have k98 : m1.getMem (top + 18446744073709551064#64) = M.getMem (top + 18446744073709551416#64) := by
    rw [FH _ (by decide) (by decide), MachineState.getMem_setMem_eq]
  have ka0 : m1.getMem (top + 18446744073709551072#64) = M.getMem (top + 18446744073709551408#64) := by
    rw [FH _ (by decide) (by decide), getMem_setMem_off (by decide), MachineState.getMem_setMem_eq]
  have kpc : ∀ c : Word, (c = 18446744073709551352#64 ∨ c = 18446744073709551360#64 ∨
      c = 18446744073709551312#64 ∨ c = 18446744073709551248#64 ∨ c = 18446744073709551272#64) →
      m1.getMem (top + c) = M.getMem (top + c) := by
    rintro c (rfl | rfl | rfl | rfl | rfl) <;>
      rw [FH _ (by decide) (by decide), getMem_setMem_off (by decide), getMem_setMem_off (by decide)]
  obtain ⟨-, -, -, pe, le⟩ := Runtime.SavedT.hdr_at top 18446744073709551400#64 M
  obtain ⟨-, -, -, -, le1⟩ := Runtime.SavedT.hdr_at top 18446744073709551400#64 m1
  simp only [BitVec.reduceAdd] at pe le le1
  have hWR := wr_keep hmu hrl
    (by rw [FH _ (by decide) (by decide), getMem_setMem_off (by decide), getMem_setMem_off (by decide)])
    (by rw [FH _ (by decide) (by decide), getMem_setMem_off (by decide), getMem_setMem_off (by decide)])
  -- the values: kept by the spills and the call, the point and the value from `read_ood`'s contract
  obtain ⟨hLvC, hSub, h25, hnr, hx8, hlen, hel, hGk, hTk⟩ := hVl.down
  have hrT : Apart (regs .x15) 32 (regs .x10) Layouts.Transcript.byteSize := hP.down.2.2.2.2.2.2.2.1
  have hR8 : (regs .x15).toNat % 8 = 0 := hP.down.2.2.2.2.2.1
  have hn1 : (env.next M).toNat ≤ (env.next m1).toNat := by have := hret1_14.1; rw [x2, x1] at this; exact this
  have hH2 := HeapKept.of_frame hret1_14 n2.lv.base.1.1.2.1 fun a ha => by
    have H : (top.toNat ≤ a.toNat + 248 ∧ a.toNat + 104 < top.toNat) ∨
        InRange (regs .x10) Layouts.Transcript.byteSize a := by roo
    rcases H with h | h
    · rw [x2, x1]; omega
    · unfold InRange at h; rw [x2, x1]; omega
  have hHk : HeapKept env M m1 := ⟨hn1, fun b hb =>
    (hH2.2 b (by rw [x2, x1]; exact hb)).trans (e3 b (.inl (by omega)))⟩
  have hfr : ∀ a : Word, top.toNat - 392 ≤ a.toNat → a.toNat < top.toNat - 216 → m1.getMem a = M.getMem a :=
    fun a h1 h2 => by
      rw [rd1 a ((Nat.sub_le_sub_left (by decide) _).trans h1) fun ha => by
        have H : (top.toNat - 216 ≤ a.toNat ∧ a.toNat < top.toNat - 176) ∨
            InRange (regs .x10) Layouts.Transcript.byteSize a := by roo
        rcases H with h | h
        · omega
        · unfold InRange at h; omega]
      exact e3 a (.inr ((Nat.sub_le_sub_left (by decide) _).trans h1))
  have hrk : ∀ y : Word, (regs .x15).toNat ≤ y.toNat → y.toNat < (regs .x15).toNat + 32 →
      m1.getMem y = M.getMem y := fun y h1 h2 => by
    rw [rd1 y ((Nat.sub_le _ _).trans (hrt.trans h1)) fun ha => by
      have H : (top.toNat - 216 ≤ y.toNat ∧ y.toNat < top.toNat - 176) ∨
          InRange (regs .x10) Layouts.Transcript.byteSize y := by roo
      rcases H with h | h
      · omega
      · unfold InRange at h; unfold Apart at hrT; simp only [Layouts.Transcript.byteSize] at h hrT; omega]
    exact e3 y (.inr (by omega))
  have h70 : ∀ a : Word, a.toNat = top.toNat - 592 → m1.getMem a = M.getMem a := fun a e => by
    rw [rd1 a (by omega) fun ha => by
      have H : (top.toNat - 216 ≤ a.toNat ∧ a.toNat < top.toNat - 176) ∨
          InRange (regs .x10) Layouts.Transcript.byteSize a := by roo
      rcases H with h | h
      · omega
      · unfold InRange at h; omega]
    exact e3 a (.inl (by omega))
  have hKV1 := md_kv_keep (nb := (env.next M).toNat)
    ⟨⟨hLvC.1, hLvC.2.1, md_bufBelow_next hN.lv.aV hN.lv.rV hN.lv.g.1⟩, hSub, hnr⟩
    hN.lv.aV hN.lv.rV hN.lv.g.1 hHk h704 hfr hrk hR8 (h70 _ (by tn))
  have hmuE : LOf regs - al.length = muOf regs lv := md_mu_eq hRB hLvC.1.2.1
  have hQ := md_roQ_read (a := top + 18446744073709551400#64) (T := regs .x10) (mu := LOf regs - al.length) hret1_34
    (by rg) (by rg) (by rg; rw [hmu, hmuE])
  have hF1 : (m1.getMem (slTag top) = 18446744073709551615#64 → G = none ∧ ErrPay m1 (slTag top)) ∧
      (m1.getMem (slTag top) ≠ 18446744073709551615#64 → ∃ (op : List E) (ov : E),
        SV env EListAt 16 m1 (m1.getMem (slTag top)) (m1.getMem (slPtr top)) (m1.getMem (slLen top))
          (env.next M).toNat (op.map Model.limbs) ∧
        m1.getMem (top + 18446744073709551424#64) = (Model.limbs ov).1 ∧
        m1.getMem (top + 18446744073709551432#64) = (Model.limbs ov).2 ∧
        RunAt env m1 (regs .x10) G (mO (lvd regs cfg basis lv rate rest' s c al rs sub) nr high op ov)) := by
    rcases hrun : (Model.readOodRust (LOf regs - al.length) 15).run tk with _ | ⟨⟨z, v⟩, t'⟩
    · exact ⟨fun _ => ⟨hGk.trans (md_run_mH_none _ _ _ _ hrun), hret1_35⟩, fun h => absurd (hQ.1 hrun) h⟩
    obtain ⟨htag, ⟨ptr, cap, hv, hf⟩, hev, hT'⟩ := hQ.2 z v t' hrun
    refine ⟨fun h => absurd h htag, fun h => ⟨z, v, ?_, ?_, ?_, t', hGk.trans (md_run_mH _ _ _ _ hrun), hT'⟩⟩
    · have hl := hv.len_eq
      have hle := hv.len_le
      have hlt := hv.cap_lt
      rw [hret1_32 h] at hl
      have hl' := congrArg BitVec.toNat hl
      have hz64 : (z.map Model.limbs).length < 2 ^ 64 :=
        lt_of_le_of_lt hle (lt_trans hlt (by decide))
      rw [hmu, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hz64] at hl'
      have hpos : 0 < (z.map Model.limbs).length := by
        rw [← hl']; show 0 < LOf regs - (aOf (LOf regs) lv + FOf (LOf regs) lv); omega
      have e8 : top + 18446744073709551400#64 + 8#64 = top + 18446744073709551408#64 := by
        rw [BitVec.add_assoc]; rfl
      have e16 : top + 18446744073709551400#64 + 16#64 = top + 18446744073709551416#64 := by
        rw [BitVec.add_assoc]; rfl
      have := md_sv_of_fresh hv hf hpos (nb := (env.next M).toNat) (by rw [x2, x1])
      rw [e8, e16] at this
      exact this
    · have := hev.1
      simp only [Layouts.E.c0, BitVec.add_assoc] at this
      exact this
    · have := hev.2
      simp only [Layouts.E.c1, BitVec.add_assoc] at this
      exact this
  have hhi : EListAt m1 (M.getMem (top + 18446744073709551408#64)) (high.map Model.limbs) := by
    refine md_elist_below hel ?_ hHk
    rcases md_vec_live (hV hz) with h | h
    · left; rw [List.length_map, ← hlen]; rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc] at h; exact h
    · right; rw [List.length_map, ← hlen]
      rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc, BitVec.add_assoc] at h; exact h
  refine hok _ _ ⟨⟨⟨⟨pc_keep ⟨h2, h19, h26, h22, h27⟩ (kpc _ (.inl rfl)) (kpc _ (.inr (.inl rfl)))
    (kpc _ (.inr (.inr (.inl rfl)))) h2.symm h19.symm rfl rfl rfl, rfl, hRd1, hN1, ?_, hret1_30⟩, ?_,
    by rw [k98]; exact hF hz, fun h => ⟨hret1_31 h, by rw [← le1, hret1_32 h]; exact hmu⟩,
    sub_keep hsub (kpc _ (.inr (.inr (.inr (.inl rfl))))) (kpc _ (.inr (.inr (.inr (.inr rfl))))), ?_,
    glen_keep hGL (by rw [FH _ (by decide) (by decide), getMem_setMem_off (by decide),
      getMem_setMem_off (by decide)])⟩, hWR.1, hx9, hWR.2⟩, s, rate, rest', c, al, rs, sub, (env.next M).toNat, nr,
    high, hKV1, h25, hx8, hn1, ⟨by rw [k98]; exact hlen, by rw [ka0]; exact hhi⟩, hF1.1, hF1.2⟩
  · have hsl := sl_of_vecT (by omega) (hV hz) hnM
    rw [pe, le] at hsl
    unfold HS
    rw [k98, ka0]
    exact hsl
  · refine VerifyWhirB.rb_frame hRB2 n2.lv.g.1 hret1_14 (fun a ha => ?_) ?_ h704 fun a h1 _ h3 =>
      rd1 a ((Nat.sub_le_sub_left (by decide) _).trans h1) fun ha => ?_
    · have H : (top.toNat ≤ a.toNat + 248 ∧ a.toNat + 104 < top.toNat) ∨
          InRange (regs .x10) Layouts.Transcript.byteSize a := by roo
      rcases H with h | h
      · omega
      · unfold InRange at h; omega
    · have hb := hret1_33
      rw [roN_eq (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hmu)] at hb
      rw [x2, x1]
      change _ ≤ _ + (VerifyWhirB.roN (muOf regs lv) + kS regs m lv)
      generalize kS regs m lv = P
      generalize VerifyWhirB.roN (muOf regs lv) = S at hb ⊢
      omega
    · have H : (top.toNat ≤ a.toNat + 248 ∧ a.toNat + 104 < top.toNat) ∨
          InRange (regs .x10) Layouts.Transcript.byteSize a := by roo
      rcases H with h | h
      · omega
      · unfold InRange at h; omega
  · rw [k98, ka0, ← pe, ← le]
    obtain ⟨-, ⟨-, -, hb, -⟩, hl⟩ := hV hz
    rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← Runtime.VecHdrT.vecCap_eq,
      ← Runtime.VecHdrT.vecPtr_eq] at hb
    have hn1 := hret1_14.1
    rw [x2, x1] at hn1
    rcases hb with hb | ⟨-, hb, -⟩
    · left; omega
    · right; unfold Env.Live at hb; omega

-- Two executor runs (the `Err` exit, then the spills and the call) and the values' continuation.
set_option maxHeartbeats 340000 in
set_option rv_sym.heap true in
/-- **The OOD answer spilled with values** (steps 296 to 309): `gc1_okB` with the run: `read_ood`'s `Err` to the
    exit with its payload, the four spills, `grind_check(17)` (`GcF`) at the run's state. -/
theorem gc1_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needG : Nat} (hnG : 704 + needG ≤ need) (hgc : GcF env p L.grindCheck.idx needG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) (hCB : CtxB env regs m) {fp : Word} {N0 lv : Nat}
    {G : Option (Unit × Model.TState)} {cfg : Model.WhirConfigRust} {basis : List E → Option E}
    (hexit : ∀ R M, XF env ret top regs m G R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, N5F env ret top regs m fp N0 lv G cfg basis R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 620, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, N4F env ret top regs m fp N0 lv G cfg basis R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 592, ret, top⟩ :: rest, R, M⟩ := by
  rintro R M ⟨⟨⟨⟨⟨h2, h19, h26, h22, h27⟩, h18, hRd, hN, hS, hV⟩, hRB, hF, hU, hsub, hlive, hGL⟩, hw, hx9, hrl⟩,
    s, rate, rest', c, al, rs, sub, nb, nr, high, hKV, h25, hx8, hnb, hHi, hErr, hOk⟩
  have hB := hN.lv.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hrt : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  by_cases hz : M.getMem (slTag top) = 18446744073709551615#64
  · -- `read_ood`'s `Err`: its payload to the exit
    obtain ⟨hGn, hPay⟩ := hErr hz
    subst hGn
    have hpay := hPay hz
    simp only [slTag, BitVec.add_assoc, BitVec.reduceAdd] at hpay hz
    clear hErr hOk hKV h25 hx8 hPay hHi
    clear hpre
    have hR := And.intro h2 (And.intro h19 h18)
    rv_introT hR
    clear hRd h26 h22 h27 hV hS hRB hF hU hsub hlive hw hx9 hrl hGL
    rv_symT hp stop [1250, 600] with [hL, hlim]
    · exact hexit _ _ ⟨rfl, hB, hpay⟩
    · exact absurd hz hc
  obtain ⟨op, ov, hSV, hv1, hv2, tk, hGk, hTk⟩ := hOk hz
  clear hErr hOk
  have hg := hgc tk
  have hP := PLift.up hpre
  clear hpre
  have hR := And.intro h2 (And.intro h19 h18)
  rv_introT hR
  have hX := PLift.up (And.intro hN (And.intro hRd (And.intro h26 (And.intro h22 (And.intro h27
    (And.intro hV (And.intro hS (And.intro hRB (And.intro hF (And.intro hU
    (And.intro hsub (And.intro hlive (And.intro hw (And.intro hx9 (And.intro hrl hGL)))))))))))))))
  have hVl := PLift.up (And.intro hKV (And.intro h25 (And.intro hx8 (And.intro hnb (And.intro hHi (And.intro hSV
    (And.intro hv1 (And.intro hv2 (And.intro hGk hTk)))))))))
  clear hN hRd h26 h22 h27 hV hS hRB hF hU hsub hlive hw hx9 hrl hGL hKV h25 hx8 hnb hHi hSV hv1 hv2 hGk hTk
  obtain ⟨-, ⟨⟨t1, t2, t3, t4⟩, t5, t6, t7, t8, t9⟩, ⟨⟨o1, o2⟩, ⟨o3, o4⟩⟩, -⟩ := hB
  rv_symT hp stop [1250, 620] with [hL, hlim] using [hg]
  all_goals
    obtain ⟨hN, hRd, h26, h22, h27, hV, hS, hRB, hF, hU, hsub, hlive, hw, hx9, hrl, hGL⟩ := hX.down
    have hlay := env.layout
    have h704 : 704 ≤ top.toNat := by omega
    obtain ⟨n1, r1, x1⟩ := nm_st (c := 18446744073709550992#64) (v := M.getMem (top + 18446744073709551408#64)) hN
      hRd hO0 hlim (by decide) (by decide) (.inl (by decide)) (by decide) (by decide)
    obtain ⟨n2, r2, x2⟩ := nm_st (c := 18446744073709551000#64) (v := M.getMem (top + 18446744073709551416#64)) n1
      r1 hO0 hlim (by decide) (by decide) (.inl (by decide)) (by decide) (by decide)
    obtain ⟨n3, r3, x3⟩ := nm_st (c := 18446744073709550984#64) (v := M.getMem (top + 18446744073709551424#64)) n2
      r2 hO0 hlim (by decide) (by decide) (.inl (by decide)) (by decide) (by decide)
    obtain ⟨n4, r4, x4⟩ := nm_st (c := 18446744073709550976#64) (v := M.getMem (top + 18446744073709551432#64)) n3
      r3 hO0 hlim (by decide) (by decide) (.inl (by decide)) (by decide) (by decide)
    have e4 : ∀ x : Word, x.toNat + 8 ≤ top.toNat - 640 ∨ top.toNat - 608 ≤ x.toNat →
        ((((M.setMem (top + 18446744073709550992#64) (M.getMem (top + 18446744073709551408#64))).setMem
          (top + 18446744073709551000#64) (M.getMem (top + 18446744073709551416#64))).setMem
          (top + 18446744073709550984#64) (M.getMem (top + 18446744073709551424#64))).setMem
          (top + 18446744073709550976#64) (M.getMem (top + 18446744073709551432#64))).getMem x = M.getMem x :=
      fun x hx => by
        rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn))]
  · exact absurd hc hz
  · have o2' := o2
    have o4' := o4
    simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at o2' o4' o3
    rw [e4 (regs .x10 + 328#64) (.inr (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
    have hq : ∀ c : Nat, c ≤ 16 → (M.getMem (regs .x10 + 328#64) + BitVec.ofNat 64 c).toNat =
        (M.getMem (regs .x10 + 328#64)).toNat + c := fun c hc => toNat_add_ofNat (by omega)
    rw [e4 (M.getMem (regs .x10 + 328#64) + 16#64)
        (by rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, hq 16 (by omega)]; omega),
      e4 (M.getMem (regs .x10 + 328#64) + 8#64)
        (by rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, hq 8 (by omega)]; omega)]
    exact t9
  · exact (hU hz).1
  · exact sp_base n4.lv.base hP.down hre hnx (by omega) hCB.sp
  · have ha360 : (regs .x10).toNat + Layouts.Transcript.byteSize < 2 ^ 64 := by
      have := hP.down.1.2.1; unfold Runtime.MemsetT.InWin at this; have := env.heapEnd.isLt
      simp only [Layouts.Transcript.byteSize] at *; omega
    have e704 : (top + 18446744073709550912#64).toNat = top.toNat - 704 := by tn
    have trM := tr_keep hVl.down.2.2.2.2.2.2.2.2.2 ha360 htr hN.lv.base.2.2.1.2.1
      (by rw [x4, x3, x2, x1]) fun b hb => e4 b (hb.imp (fun h => by omega) fun h => by omega)
    refine gcS_of ⟨by rg; exact trM, by rg; exact ⟨by rw [e704]; omega, by simpa using ha360⟩,
      by rg; exact (n4.lv.base.2.2.1.2.1).imp_right fun h => le_trans (by rw [e704]; omega) h, by rg; decide⟩
  have hT1 : TranscriptAtT env m1 (regs .x10) :=
    ⟨⟨hret1_16, hret1_17, hret1_18, hret1_19⟩, hret1_20, hret1_21, hret1_22, hret1_23, hret1_24⟩
  have hgo : ∀ a, GrindCheck.Out (updReg (Tactic.rf (R Reg.x0) L.s17.hi (top + 18446744073709550912#64) (R Reg.x3)
      (R Reg.x4) (R Reg.x5) (R Reg.x6) (R Reg.x7) (R Reg.x8) (R Reg.x9) (regs Reg.x10) (17#64) (R Reg.x12) (R Reg.x13)
      (M.getMem (top + 18446744073709551408#64)) (R Reg.x15) (R Reg.x16) (R Reg.x17) (regs Reg.x10)
      (18446744073709551615#64) (M.getMem (top + 18446744073709551400#64)) (R Reg.x21) (R Reg.x22) (R Reg.x23)
      (R Reg.x24) (R Reg.x25) (R Reg.x26) (R Reg.x27) (R Reg.x28) (R Reg.x29) (R Reg.x30) (R Reg.x31))
      Reg.x1 (L.base + 1240#64))
      ((((M.setMem (top + 18446744073709550992#64) (M.getMem (top + 18446744073709551408#64))).setMem
        (top + 18446744073709551000#64) (M.getMem (top + 18446744073709551416#64))).setMem
        (top + 18446744073709550984#64) (M.getMem (top + 18446744073709551424#64))).setMem
        (top + 18446744073709550976#64) (M.getMem (top + 18446744073709551432#64))) a →
      InRange (regs .x10) Layouts.Transcript.byteSize a := fun a ha => by
    have o2' := o2
    simp only [Layouts.Transcript.byteSize] at o2'
    simp only [GrindCheck.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
      Layouts.Sponge.byteSize, Layouts.Transcript.byteSize, Layouts.Transcript.stream_offset] at ha ⊢
    rcases ha with h | h
    · exact ⟨by omega, by omega⟩
    · subst h; rw [toNat_add_ofNat (by omega)]; exact ⟨by omega, by omega⟩
  obtain ⟨hN1, hRd1, FH, rd1⟩ := nm_call n4 r4 hO0 hlim htr hrt hret1_14 hret1_33 hret1_15
    (fun a ha => .inr (hgo a ha)) keep1_1 hT1 hret1_29
  have hv := hV hz
  obtain ⟨-, -, -, pe, le⟩ := Runtime.SavedT.hdr_at top 18446744073709551400#64 M
  simp only [BitVec.reduceAdd] at pe le
  have hos := own_of_vecT (top := top) hv hnM
  rw [pe, le] at hos
  have k50 : m1.getMem (top + 18446744073709550992#64) = M.getMem (top + 18446744073709551408#64) := by
    rw [FH _ (by decide) (by decide), getMem_setMem_off (by decide), getMem_setMem_off (by decide),
      getMem_setMem_off (by decide), MachineState.getMem_setMem_eq]
  have k58 : m1.getMem (top + 18446744073709551000#64) = M.getMem (top + 18446744073709551416#64) := by
    rw [FH _ (by decide) (by decide), getMem_setMem_off (by decide), getMem_setMem_off (by decide),
      MachineState.getMem_setMem_eq]
  have k48 : m1.getMem (top + 18446744073709550984#64) = M.getMem (top + 18446744073709551424#64) := by
    rw [FH _ (by decide) (by decide), getMem_setMem_off (by decide), MachineState.getMem_setMem_eq]
  have k40 : m1.getMem (top + 18446744073709550976#64) = M.getMem (top + 18446744073709551432#64) := by
    rw [FH _ (by decide) (by decide), MachineState.getMem_setMem_eq]
  have kw : ∀ c : Word, (c = 18446744073709551352#64 ∨ c = 18446744073709551360#64 ∨
      c = 18446744073709551312#64 ∨ c = 18446744073709551064#64 ∨ c = 18446744073709551072#64 ∨
      c = 18446744073709551248#64 ∨ c = 18446744073709551272#64) →
      m1.getMem (top + c) = M.getMem (top + c) := by
    rintro c (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      rw [FH _ (by decide) (by decide), getMem_setMem_off (by decide), getMem_setMem_off (by decide),
        getMem_setMem_off (by decide), getMem_setMem_off (by decide)]
  have hn4 : env.next ((((M.setMem (top + 18446744073709550992#64) (M.getMem (top + 18446744073709551408#64))).setMem
      (top + 18446744073709551000#64) (M.getMem (top + 18446744073709551416#64))).setMem
      (top + 18446744073709550984#64) (M.getMem (top + 18446744073709551424#64))).setMem
      (top + 18446744073709550976#64) (M.getMem (top + 18446744073709551432#64))) = env.next M := by
    rw [x4, x3, x2, x1]
  have hF4 : env.Frame top Tactic.F M ((((M.setMem (top + 18446744073709550992#64)
      (M.getMem (top + 18446744073709551408#64))).setMem
      (top + 18446744073709551000#64) (M.getMem (top + 18446744073709551416#64))).setMem
      (top + 18446744073709550984#64) (M.getMem (top + 18446744073709551424#64))).setMem
      (top + 18446744073709550976#64) (M.getMem (top + 18446744073709551432#64))) := by
    repeat' (first | exact Env.Frame.refl hnM | refine fr_store ?_ ?_ ?_)
    all_goals tn
  have hRB4 := rb_frame (k' := kS regs m lv) hRB hN.lv.g.1 hF4 (fun _ h => h.elim) (Nat.le_of_eq (by rw [hn4]))
    h704 fun a h1 _ _ => by
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
  have hn1 : (env.next M).toNat ≤ (env.next m1).toNat := by have := hret1_14.1; rwa [hn4] at this
  have hWR := wr_keep hw hrl
    (by rw [FH _ (by decide) (by decide), getMem_setMem_off (by decide), getMem_setMem_off (by decide),
      getMem_setMem_off (by decide), getMem_setMem_off (by decide)])
    (by rw [FH _ (by decide) (by decide), getMem_setMem_off (by decide), getMem_setMem_off (by decide),
      getMem_setMem_off (by decide), getMem_setMem_off (by decide)])
  -- the values: kept by the spills and the call; the grind's verdict from its contract
  obtain ⟨hKV, h25, hx8, hnb, hHi, hSV, hv1, hv2, hGk, hTk⟩ := hVl.down
  have hrT : Apart (regs .x15) 32 (regs .x10) Layouts.Transcript.byteSize := hP.down.2.2.2.2.2.2.2.1
  have hR8 : (regs .x15).toNat % 8 = 0 := hP.down.2.2.2.2.2.1
  have hH2 := HeapKept.of_frame hret1_14 n4.lv.base.1.1.2.1 fun a ha => by
    have := hgo a ha; unfold InRange at this; rw [hn4]; omega
  have hHk : HeapKept env M m1 := ⟨hn1, fun b hb =>
    (hH2.2 b (by rw [hn4]; exact hb)).trans (e4 b (.inl (by omega)))⟩
  have hfr : ∀ a : Word, top.toNat - 392 ≤ a.toNat → a.toNat < top.toNat - 216 → m1.getMem a = M.getMem a :=
    fun a h1 h2 => by
      rw [rd1 a ((Nat.sub_le_sub_left (by decide) _).trans h1) fun ha => by
        have := hgo a ha; unfold InRange at this; omega]
      exact e4 a (.inr ((Nat.sub_le_sub_left (by decide) _).trans h1))
  have hrk : ∀ y : Word, (regs .x15).toNat ≤ y.toNat → y.toNat < (regs .x15).toNat + 32 →
      m1.getMem y = M.getMem y := fun y h1 h2 => by
    rw [rd1 y ((Nat.sub_le _ _).trans (hrt.trans h1)) fun ha => by
      have := hgo y ha; unfold InRange at this; unfold Apart at hrT
      simp only [Layouts.Transcript.byteSize] at this hrT; omega]
    exact e4 y (.inr (by omega))
  have h70 : ∀ a : Word, a.toNat = top.toNat - 592 → m1.getMem a = M.getMem a := fun a e => by
    rw [rd1 a (by omega) fun ha => by have := hgo a ha; unfold InRange at this; omega]
    exact e4 a (.inr (by omega))
  have hKV1 := md_kv_keep hKV hN.lv.aV hN.lv.rV hN.lv.g.1 hHk h704 hfr hrk hR8 (h70 _ (by tn))
  have hQ := md_gcQ_read17 (T := regs .x10) hret1_32 (by rg) (by rg)
  refine hok _ _ ⟨⟨⟨⟨pc_keep ⟨h2, h19, h26, h22, h27⟩ (kw _ (.inl rfl)) (kw _ (.inr (.inl rfl)))
    (kw _ (.inr (.inr (.inl rfl)))) h2.symm h19.symm rfl rfl rfl, rfl, hRd1, hN1, ?_, ?_⟩,
    rb_frame hRB4 n4.lv.g.1 hret1_14 (fun a ha => by have := hgo a ha; unfold InRange at this; omega)
      (by rw [hn4]; have := hret1_31; omega) h704 fun a h1 _ _ =>
        rd1 a ((Nat.sub_le_sub_left (by decide) _).trans h1) fun ha => by
          have := hgo a ha; unfold InRange at this; omega,
    by rw [kw _ (.inr (.inr (.inr (.inl rfl))))]; exact hF, by rw [k58]; exact (hU hz).2,
    sub_keep hsub (kw _ (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (kw _ (.inr (.inr (.inr (.inr (.inr (.inr
      rfl))))))), ?_,
    glen_keep hGL (by rw [FH _ (by decide) (by decide), getMem_setMem_off (by decide), getMem_setMem_off (by decide),
      getMem_setMem_off (by decide), getMem_setMem_off (by decide)])⟩, hWR.1, hx9, hWR.2⟩,
    s, rate, rest', c, al, rs, sub, nb, nr, high, op, ov, hKV1, h25, hx8, le_trans hnb hn1, ?_, ?_,
    by rw [k48]; exact hv1, by rw [k40]; exact hv2,
    fun h => hGk.trans (md_run_mO_none _ _ _ _ _ _ (hQ.1 h)), fun h => ?_⟩
  · unfold HS at hS ⊢
    rw [kw _ (.inr (.inr (.inr (.inl rfl)))), kw _ (.inr (.inr (.inr (.inr (.inl rfl)))))]
    exact hS
  · unfold OP
    rw [k50, k58]
    refine ownSlice_mono hos ?_
    have := hret1_14.1
    rw [x4, x3, x2, x1] at this
    exact this
  · rw [kw _ (.inr (.inr (.inr (.inl rfl)))), kw _ (.inr (.inr (.inr (.inr (.inl rfl)))))]
    rcases hlive with h | h
    · exact .inl h
    · exact .inr (by omega)
  · obtain ⟨hl, hp⟩ := hHi
    refine ⟨by rw [kw _ (.inr (.inr (.inr (.inl rfl))))]; exact hl, ?_⟩
    rw [kw _ (.inr (.inr (.inr (.inr (.inl rfl)))))]
    refine md_elist_below hp ?_ hHk
    rw [List.length_map, ← hl]
    rcases hlive with h | h
    · exact .inl h
    · exact .inr h
  · rw [k50, k58]
    exact md_sv_keep hSV hHk fun he hk => he.keep hk
  · obtain ⟨t', hrun, hT'⟩ := hQ.2 h
    exact ⟨t', hGk.trans (md_run_mO _ _ _ _ _ _ hrun), hT'⟩

/-- `derive_config`'s queries are `whir_queries`'. -/
theorem md_cfg_queries {L r : Nat} {cfg : Model.WhirConfigRust} (h : Model.deriveConfigRust L r = some cfg) :
    Model.whirQueriesRust L r = some cfg.queries := by
  unfold Model.deriveConfigRust at h
  rcases hq : Model.whirQueriesRust L r with _ | qs
  · rw [hq] at h; simp at h
  · rw [hq] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · cases h; rfl
    · cases h

/-- A slot holding a vector does not hold the `Err` niche in its first word. -/
theorem md_vecAt_tag {α : Type} {El : MachineState → Word → List α → Prop} {m : MachineState} {a ptr : Word}
    {cap : Nat} {xs : List α} (h : VecAt El m a ptr cap xs) : m.getMem a ≠ 18446744073709551615#64 := by
  intro e
  have hc := h.cap_eq
  have hl := h.cap_lt
  rw [Runtime.VecHdrT.vecCap_eq, e] at hc
  have := congrArg BitVec.toNat hc
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  simp at this; omega

theorem md_sqS_of {env : Env} {t : Model.TState} {r : Reg → Word} {M : MachineState}
    (h1 : TranscriptAt env M (r .x11) t) (h2 : NextScalar.SlotArgs env Layouts.ResultVecU64.byteSize r M) :
    SqS env t r M := by
  unfold SqS Spec.Whir.Transcript.TPre; exact ⟨h1, h2⟩

/-- **`sample_queries`' postcondition read**: the `Err` tag where the mirror fails; where it returns, the positions
    a fresh vector and the transcript at its state. -/
theorem md_sqQ_read {env : Env} {t : Model.TState} {r : Reg → Word} {M : MachineState} {r' : Reg → Word}
    {X : MachineState} {a T bl : Word} {q : Nat} (h : SqQ env t r M r' X) (h10 : r .x10 = a) (h11 : r .x11 = T)
    (h12 : r .x12 = bl) (h13 : (r .x13).toNat = q) :
    ((Model.sampleQueriesRust bl q).run t = none → X.getMem a = 18446744073709551615#64) ∧
      ∀ qs t', (Model.sampleQueriesRust bl q).run t = some (qs, t') →
        FreshVecW env M X a qs ∧ TranscriptAt env X T t' := by
  unfold SqQ Spec.Whir.Transcript.QueriesPost at h
  rw [h12, h13, h10, h11] at h
  refine ⟨fun hn => ?_, fun qs t' hs => ?_⟩
  · rw [hn] at h
    simpa [Spec.Whir.Transcript.QueriesResultAt, Layouts.ResultVecU64.tagOffset,
      Layouts.ResultVecU64.Err.tag] using h
  · rw [hs] at h
    obtain ⟨h1, h2⟩ := h
    simp only [Spec.Whir.Transcript.QueriesResultAt, Layouts.ResultVecU64.Ok.f0, BitVec.add_zero] at h1
    exact ⟨h1, h2⟩

section Run3

variable (d : LvD) (nr : List (BitVec 8)) (high op : List E) (ov : E) (t : Model.TState)

theorem md_run_mG_none
    (h : (Model.sampleQueriesRust d.blockLength (d.config.queries.getD d.level 0)).run t = none) :
    (mG d nr high op ov).run t = none := by
  unfold mG; exact run_none h

theorem md_run_mG {qs : List (BitVec 64)} {t' : Model.TState}
    (h : (Model.sampleQueriesRust d.blockLength (d.config.queries.getD d.level 0)).run t = some (qs, t')) :
    (mG d nr high op ov).run t = (mQ d nr high op ov qs).run t' := by
  unfold mG; rw [run_some h]

end Run3

set_option hygiene false in
/-- A word `a` that `sample_queries` writes (`ha`) lies in the slot `sp + 0x1e8` or the transcript. -/
local macro "sqo" : tactic => `(tactic| (
  simp only [Spec.Whir.Transcript.TOut, NextScalar.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
    InRange, Layouts.ResultVecU64.byteSize, Layouts.Sponge.byteSize, Layouts.Transcript.byteSize,
    Layouts.Transcript.stream_offset] at ha ⊢
  rw [e400] at ha
  rcases ha with h | h | h
  · exact .inl ⟨by omega, by omega⟩
  · exact .inr ⟨by omega, by omega⟩
  · have h26 := hret2_26
    simp only [Layouts.Transcript.byteSize] at h26
    subst h; rw [toNat_add_ofNat (by omega)]; exact .inr ⟨by omega, by omega⟩))

-- Two executor runs (the grind's `Err`, then the spill, the bound check and the call) and the values.
set_option maxHeartbeats 380000 in
set_option rv_sym.heap true in
/-- **The queries sampled with values** (steps 310 to 324): `sq_okB` with the run: `grind_check`'s `Err` to the
    exit (the run fails), the point's capacity spilled (`OodF`), `sample_queries(q)` (`SqFE`) at the block length in
    `x8` and `derive_config`'s count, the run past it (`mQ`'s) or the `Err` tag and its payload. -/
theorem sq_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS needP : Nat} (hnS : 704 + needS ≤ need) (hnP : 704 + needP ≤ need)
    (hsq : SqFE env p L.sampleQueries.idx needS) (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) (hCB : CtxB env regs m) {fp : Word} {N0 lv : Nat}
    {G : Option (Unit × Model.TState)} {cfg : Model.WhirConfigRust} {basis : List E → Option E}
    (hcfg : Model.deriveConfigRust (LOf regs) (regs .x12).toNat = some cfg)
    (hexit : ∀ R M, XF env ret top regs m G R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, N6F env ret top regs m fp N0 lv G cfg basis R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 650, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, N5F env ret top regs m fp N0 lv G cfg basis R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 620, ret, top⟩ :: rest, R, M⟩ := by
  rintro R M ⟨⟨⟨⟨⟨h2, h19, h26, h22, h27⟩, h18, hRd, hN, hS, hOP⟩, hRB, hF, hmu, hsub, hlive, hGL⟩, hw, hx9, hrl⟩,
    s, rate, rest', c, al, rs, sub, nb, nr, high, op, ov, hKV, h25, hx8, hnb, hHi, hSV, hv1, hv2, hErr, hOk⟩
  have hB := hN.lv.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hrt : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  by_cases hz : R .x10 = 18446744073709551615#64
  swap
  · -- `grind_check`'s `Err`: the run fails, the verdict to the exit
    have hGn := hErr hz
    subst hGn
    clear hErr hOk hKV h25 hx8 hHi hSV hv1 hv2
    clear hpre
    have hR := And.intro h2 (And.intro h19 h18)
    rv_introT hR
    clear hRd h26 h22 h27 hS hOP hRB hF hmu hsub hlive hw hx9 hrl hGL
    rv_symT hp stop [1250, 622] with [hL, hlim]
    · exact hexit _ _ ⟨rfl, hB, hc⟩
    · exact absurd hc hz
  have hGk := hOk hz
  clear hErr hOk
  obtain ⟨tk, hGk, hTk⟩ := hGk
  have hsq' := hsq tk
  have hP := PLift.up hpre
  clear hpre
  have hw8 : M.getMem (top + 18446744073709551160#64) = regs .x10 := hN.lv.w.2.2.2.2.2.2.2.2.2.2.2.1
  have hR := And.intro h2 (And.intro h19 (And.intro h18 hz))
  rv_introT hR
  have hX := PLift.up (And.intro hN (And.intro hRd (And.intro h26 (And.intro h22 (And.intro h27
    (And.intro hS (And.intro hOP (And.intro hRB (And.intro hF (And.intro hmu
    (And.intro hsub (And.intro hlive (And.intro hw (And.intro hx9 (And.intro hrl hGL)))))))))))))))
  have hVl := PLift.up (And.intro hKV (And.intro h25 (And.intro hx8 (And.intro hnb (And.intro hHi (And.intro hSV
    (And.intro hv1 (And.intro hv2 (And.intro hGk hTk)))))))))
  clear hN hRd h26 h22 h27 hS hOP hRB hF hmu hsub hlive hw hx9 hrl hGL hKV h25 hx8 hnb hHi hSV hv1 hv2 hGk hTk
  obtain ⟨-, ⟨⟨t1, t2, t3, t4⟩, t5, t6, t7, t8, t9⟩, ⟨⟨o1, o2⟩, ⟨o3, o4⟩⟩, -⟩ := hB
  rw [← hw8] at t1 t2 t3 t4 t5 t6 t7 t8 t9 o1 o2 o3 o4
  rv_symT hp stop [1250, 650] with [hL, hlim] using [hsq', hpb]
  all_goals rw [hw8] at *
  all_goals
    obtain ⟨hN, hRd, h26, h22, h27, hS, hOP, hRB, hF, hmu, hsub, hlive, hw, hx9, hrl, hGL⟩ := hX.down
    have hlay := env.layout
    have h704 : 704 ≤ top.toNat := by omega
    have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  · intro _ _ _ _ _ _
    exfalso
    obtain ⟨h152, hlv, hqc, -⟩ := hN.lv.w
    rw [h152, hqc] at hc
    rw [← hc, BitVec.toNat_ofNat] at hlv
    omega
  all_goals
    obtain ⟨-, hlv, hqc, -, -, -, -, ⟨qs, hqs, hql, hd⟩, -⟩ := hN.lv.w
    have hlt : lv < (qs.map (BitVec.ofNat 64)).length := by
      rw [List.length_map]; rw [← hqc, hql] at hlv; simp only [BitVec.toNat_ofNat] at hlv; omega
    have hq := hW.data_ok _ (hd lv hlt)
    have hqw : ((M.setMem (top + 18446744073709550968#64) (R Reg.x20)).getMem
        (M.getMem (top + 18446744073709551104#64) + M.getMem (top + 18446744073709551056#64))).toNat =
          qOf regs lv := by
      rw [hRd.1, Spec.Whir.DataWords.getMem hd (env.static_setMem_stack hs0 (by tn)) hlt, List.getElem_map]
      rw [List.length_map] at hlt
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (qs_bound hqs _ (List.getElem_mem hlt)).2]
      simp only [qOf, VerifyWhirB.qsOf, hqs, Option.getD_some, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hlt]
    have e1 : ∀ x : Word, x.toNat + 8 ≤ top.toNat - 648 ∨ top.toNat - 640 ≤ x.toNat →
        (M.setMem (top + 18446744073709550968#64) (R Reg.x20)).getMem x = M.getMem x :=
      fun x hx => by rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn))]
  · rw [hRd.1]; exact hq.1
  · rw [hRd.1]; exact hq.2
  · have o2' := o2
    have o4' := o4
    simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at o2' o4' o3
    rw [e1 (regs .x10 + 328#64) (.inr (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
    have hq : ∀ c : Nat, c ≤ 16 → (M.getMem (regs .x10 + 328#64) + BitVec.ofNat 64 c).toNat =
        (M.getMem (regs .x10 + 328#64)).toNat + c := fun c hc => toNat_add_ofNat (by omega)
    rw [e1 (M.getMem (regs .x10 + 328#64) + 16#64)
        (by rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, hq 16 (by omega)]; omega),
      e1 (M.getMem (regs .x10 + 328#64) + 8#64)
        (by rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, hq 8 (by omega)]; omega)]
    exact t9
  · rw [sqN_eq (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hqw)]
    have hb := xb_fit hRB.2.2
    change _ + (VerifyWhirB.sqN (qOf regs lv) + kP regs m lv) ≤ _ at hb
    generalize kP regs m lv = P at hb
    generalize VerifyWhirB.sqN (qOf regs lv) = S at hb ⊢
    omega
  · obtain ⟨n1, -, -⟩ := nm_st (c := 18446744073709550968#64) (v := R Reg.x20) hN hRd hO0 hlim (by decide)
      (by decide) (.inl (by decide)) (by decide) (by decide)
    exact sp_base n1.lv.base hP.down hre hnx (by omega) hCB.sp
  all_goals try
    obtain ⟨n1, -, x1⟩ := nm_st (c := 18446744073709550968#64) (v := R Reg.x20) hN hRd hO0 hlim (by decide)
      (by decide) (.inl (by decide)) (by decide) (by decide)
    have ha360 : (regs .x10).toNat + Layouts.Transcript.byteSize < 2 ^ 64 := by
      have := hP.down.1.2.1; unfold Runtime.MemsetT.InWin at this; have := env.heapEnd.isLt
      simp only [Layouts.Transcript.byteSize] at *; omega
    have trM := tr_keep hVl.down.2.2.2.2.2.2.2.2.2 ha360 htr hN.lv.base.2.2.1.2.1
      (by rw [x1]) fun b hb => e1 b (hb.imp (fun h => by omega) fun h => by omega)
    first
      | refine md_sqS_of (by rg; exact trM) (md_slot_1e8 _ (by decide) n1.lv.base.2.2.1 hlim htr
          n1.lv.base.1.1.2.1 (by rg) (by rg) (by rg))
      | (rw [hVl.down.2.2.1]; exact md_bl_ne _)
  obtain ⟨n1, r1, x1⟩ := nm_st (c := 18446744073709550968#64) (v := R Reg.x20) hN hRd hO0 hlim (by decide)
    (by decide) (.inl (by decide)) (by decide) (by decide)
  have hT2 : TranscriptAtT env m2 (regs .x10) :=
    ⟨⟨hret2_16, hret2_17, hret2_18, hret2_19⟩, hret2_20, hret2_21, hret2_22, hret2_23, hret2_24⟩
  have e400 : (top + 18446744073709551400#64).toNat = top.toNat - 216 := by tn
  obtain ⟨hN1, hRd1, FH, rd1⟩ := nm_call n1 r1 hO0 hlim htr hrt hret2_14 hret2_35 hret2_15 (fun a ha => by sqo)
    keep2_1 hT2 hret2_29
  have kw : ∀ c : Word, (c = 18446744073709551352#64 ∨ c = 18446744073709551360#64 ∨
      c = 18446744073709551312#64 ∨ c = 18446744073709551064#64 ∨ c = 18446744073709551072#64 ∨
      c = 18446744073709550992#64 ∨ c = 18446744073709551000#64 ∨ c = 18446744073709551248#64 ∨
      c = 18446744073709551272#64) →
      m2.getMem (top + c) = M.getMem (top + c) := by
    rintro c (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      rw [FH _ (by decide) (by decide), getMem_setMem_off (by decide)]
  have hF1 : env.Frame top Tactic.F M (M.setMem (top + 18446744073709550968#64) (R Reg.x20)) :=
    fr_store (Env.Frame.refl hnM) (by tn) (by tn)
  have hRB1 := rb_frame (k' := kS regs m lv) hRB hN.lv.g.1 hF1 (fun _ h => h.elim) (Nat.le_of_eq (by rw [x1]))
    h704 fun a h1 _ _ => by
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
  have hn2 : (env.next M).toNat ≤ (env.next m2).toNat := by have := hret2_14.1; rwa [x1] at this
  obtain ⟨-, -, -, -, le2⟩ := Runtime.SavedT.hdr_at top 18446744073709551400#64 m2
  simp only [BitVec.reduceAdd] at le2
  have hq0 := q_pos hN.lv.w.2.2.2.2.2.2.2.1 (VerifyWhirB.xl_get hRB.1).2.2.1
  have hWR := wr_keep hw hrl
    (by rw [FH _ (by decide) (by decide), getMem_setMem_off (by decide)])
    (by rw [FH _ (by decide) (by decide), getMem_setMem_off (by decide)])
  -- the values: kept by the spill and the call; the queries from `sample_queries`' contract
  obtain ⟨hKV, h25, hx8, hnb, hHi, hSV, hv1, hv2, hGk, hTk⟩ := hVl.down
  have hrT : Apart (regs .x15) 32 (regs .x10) Layouts.Transcript.byteSize := hP.down.2.2.2.2.2.2.2.1
  have hR8 : (regs .x15).toNat % 8 = 0 := hP.down.2.2.2.2.2.1
  have hH2 := HeapKept.of_frame hret2_14 n1.lv.base.1.1.2.1 fun a ha => by
    have H : (top.toNat - 216 ≤ a.toNat ∧ a.toNat < top.toNat - 192) ∨
        InRange (regs .x10) Layouts.Transcript.byteSize a := by sqo
    rcases H with h | h
    · rw [x1]; omega
    · unfold InRange at h; rw [x1]; omega
  have hHk : HeapKept env M m2 := ⟨hn2, fun b hb =>
    (hH2.2 b (by rw [x1]; exact hb)).trans (e1 b (.inl (by omega)))⟩
  have hfr : ∀ a : Word, top.toNat - 392 ≤ a.toNat → a.toNat < top.toNat - 216 → m2.getMem a = M.getMem a :=
    fun a h1 h2 => by
      rw [rd1 a ((Nat.sub_le_sub_left (by decide) _).trans h1) fun ha => by
        have H : (top.toNat - 216 ≤ a.toNat ∧ a.toNat < top.toNat - 192) ∨
            InRange (regs .x10) Layouts.Transcript.byteSize a := by sqo
        rcases H with h | h
        · omega
        · unfold InRange at h; omega]
      exact e1 a (.inr ((Nat.sub_le_sub_left (by decide) _).trans h1))
  have hrk : ∀ y : Word, (regs .x15).toNat ≤ y.toNat → y.toNat < (regs .x15).toNat + 32 →
      m2.getMem y = M.getMem y := fun y h1 h2 => by
    rw [rd1 y ((Nat.sub_le _ _).trans (hrt.trans h1)) fun ha => by
      have H : (top.toNat - 216 ≤ y.toNat ∧ y.toNat < top.toNat - 192) ∨
          InRange (regs .x10) Layouts.Transcript.byteSize y := by sqo
      rcases H with h | h
      · omega
      · unfold InRange at h; unfold Apart at hrT; simp only [Layouts.Transcript.byteSize] at h hrT; omega]
    exact e1 y (.inr (by omega))
  have h70 : ∀ a : Word, a.toNat = top.toNat - 592 → m2.getMem a = M.getMem a := fun a e => by
    rw [rd1 a (by omega) fun ha => by
      have H : (top.toNat - 216 ≤ a.toNat ∧ a.toNat < top.toNat - 192) ∨
          InRange (regs .x10) Layouts.Transcript.byteSize a := by sqo
      rcases H with h | h
      · omega
      · unfold InRange at h; omega]
    exact e1 a (.inr (by omega))
  have hKV1 := md_kv_keep hKV hN.lv.aV hN.lv.rV hN.lv.g.1 hHk h704 hfr hrk hR8 (h70 _ (by tn))
  have hqq : (lvd regs cfg basis lv rate rest' s c al rs sub).config.queries.getD
      (lvd regs cfg basis lv rate rest' s c al rs sub).level 0 = qOf regs lv := by
    show cfg.queries.getD lv 0 = _
    simp only [qOf, VerifyWhirB.qsOf, md_cfg_queries hcfg, Option.getD_some]
  have hQ := md_sqQ_read (a := top + 18446744073709551400#64) (T := regs .x10)
    (bl := (lvd regs cfg basis lv rate rest' s c al rs sub).blockLength)
    (q := (lvd regs cfg basis lv rate rest' s c al rs sub).config.queries.getD
      (lvd regs cfg basis lv rate rest' s c al rs sub).level 0) hret2_33 (by rg) (by rg)
    (by rg; exact hx8) (by rg; rw [hqq]; exact hqw)
  have hF1 : (m2.getMem (slTag top) = 18446744073709551615#64 → G = none ∧ ErrPay m2 (slTag top)) ∧
      (m2.getMem (slTag top) ≠ 18446744073709551615#64 → ∃ qs : List (BitVec 64),
        SV env WordsAt 8 m2 (m2.getMem (slTag top)) (m2.getMem (slPtr top)) (m2.getMem (slLen top)) nb qs ∧
        RunAt env m2 (regs .x10) G (mQ (lvd regs cfg basis lv rate rest' s c al rs sub) nr high op ov qs)) := by
    rcases hrun : (Model.sampleQueriesRust (lvd regs cfg basis lv rate rest' s c al rs sub).blockLength
      ((lvd regs cfg basis lv rate rest' s c al rs sub).config.queries.getD
        (lvd regs cfg basis lv rate rest' s c al rs sub).level 0)).run tk with _ | ⟨qs, t'⟩
    · exact ⟨fun _ => ⟨hGk.trans (md_run_mG_none _ _ _ _ _ _ hrun), hret2_34⟩, fun h => absurd (hQ.1 hrun) h⟩
    obtain ⟨⟨ptr, cap, hv, hf⟩, hT'⟩ := hQ.2 qs t' hrun
    refine ⟨fun h => absurd h (md_vecAt_tag hv), fun h => ⟨qs, ?_, t', hGk.trans (md_run_mG _ _ _ _ _ _ hrun), hT'⟩⟩
    have hl := hv.len_eq
    have hle := hv.len_le
    have hlt := hv.cap_lt
    rw [(hret2_30 h).2] at hl
    have hl' := congrArg BitVec.toNat hl
    have hz64 : qs.length < 2 ^ 64 := lt_of_le_of_lt hle (lt_trans hlt (by decide))
    rw [hqw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hz64] at hl'
    have e8 : top + 18446744073709551400#64 + 8#64 = top + 18446744073709551408#64 := by
      rw [BitVec.add_assoc]; rfl
    have e16 : top + 18446744073709551400#64 + 16#64 = top + 18446744073709551416#64 := by
      rw [BitVec.add_assoc]; rfl
    have := md_sv_of_fresh (sz := 8) hv hf (by omega) (nb := nb) (by rw [x1]; exact hnb)
    rw [e8, e16] at this
    exact this
  have k38 : m2.getMem (top + 18446744073709550968#64) = R .x20 := by
    rw [FH _ (by decide) (by decide), MachineState.getMem_setMem_eq]
  have k48 : m2.getMem (top + 18446744073709550984#64) = M.getMem (top + 18446744073709550984#64) := by
    rw [FH _ (by decide) (by decide), getMem_setMem_off (by decide)]
  have k40 : m2.getMem (top + 18446744073709550976#64) = M.getMem (top + 18446744073709550976#64) := by
    rw [FH _ (by decide) (by decide), getMem_setMem_off (by decide)]
  refine hok _ _ ⟨⟨⟨⟨pc_keep ⟨h2, h19, h26, h22, h27⟩ (kw _ (.inl rfl)) (kw _ (.inr (.inl rfl)))
    (kw _ (.inr (.inr (.inl rfl)))) h2.symm h19.symm rfl rfl rfl, rfl, hRd1, hN1, ?_, ?_, fun h => (hret2_30 h).1⟩,
    ?_, by rw [kw _ (.inr (.inr (.inr (.inl rfl))))]; exact hF,
    by rw [kw _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))]; exact hmu,
    fun h => ⟨hret2_31 (by rw [hqw]; omega) h, by rw [← le2, (hret2_30 h).2]; exact hqw⟩,
    sub_keep hsub (kw _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
      (kw _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))), ?_,
    glen_keep hGL (by rw [FH _ (by decide) (by decide), getMem_setMem_off (by decide)])⟩, hWR.1, hx9, hWR.2⟩,
    s, rate, rest', c, al, rs, sub, nb, nr, high, op, ov, hKV1, h25, hx8, le_trans hnb hn2, ?_,
    ⟨by rw [k38, kw _ (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))),
      kw _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))]; exact md_sv_keep hSV hHk fun he hk => he.keep hk,
      by rw [k48]; exact hv1, by rw [k40]; exact hv2⟩, hF1.1, hF1.2⟩
  · unfold HS at hS ⊢
    rw [kw _ (.inr (.inr (.inr (.inl rfl)))), kw _ (.inr (.inr (.inr (.inr (.inl rfl)))))]
    exact hS
  · unfold OP at hOP ⊢
    rw [kw _ (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))),
      kw _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))]
    exact ownSlice_mono hOP hn2
  · refine rb_frame hRB1 n1.lv.g.1 hret2_14 (fun a ha => ?_) ?_ h704 fun a h1 _ h3 =>
      rd1 a ((Nat.sub_le_sub_left (by decide) _).trans h1) fun ha => ?_
    · have H : (top.toNat - 216 ≤ a.toNat ∧ a.toNat < top.toNat - 192) ∨
          InRange (regs .x10) Layouts.Transcript.byteSize a := by sqo
      rcases H with h | h
      · omega
      · unfold InRange at h; omega
    · have hb := hret2_32
      rw [sqN_eq (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hqw)] at hb
      rw [x1]
      change _ ≤ _ + (VerifyWhirB.sqN (qOf regs lv) + kP regs m lv)
      generalize kP regs m lv = P
      generalize VerifyWhirB.sqN (qOf regs lv) = S at hb ⊢
      omega
    · have H : (top.toNat - 216 ≤ a.toNat ∧ a.toNat < top.toNat - 192) ∨
          InRange (regs .x10) Layouts.Transcript.byteSize a := by sqo
      rcases H with h | h
      · omega
      · unfold InRange at h; omega
  · rw [kw _ (.inr (.inr (.inr (.inl rfl)))), kw _ (.inr (.inr (.inr (.inr (.inl rfl)))))]
    rcases hlive with h | h
    · exact .inl h
    · exact .inr (by omega)
  · obtain ⟨hl, hp⟩ := hHi
    refine ⟨by rw [kw _ (.inr (.inr (.inr (.inl rfl))))]; exact hl, ?_⟩
    rw [kw _ (.inr (.inr (.inr (.inr (.inl rfl)))))]
    refine md_elist_below hp ?_ hHk
    rw [List.length_map, ← hl]
    rcases hlive with h | h
    · exact .inl h
    · exact .inr h

end Rv64mc.Proof.Whir.VerifyWhirW
