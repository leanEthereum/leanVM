/-
  Rv64mc.Proof.WalkW.S1

  `walk`'s functional part `S1` (template labels 23 to 72): `WalkT.S1` re-run with the Model carried.
  `next_scalars(8)` through its total and partial contracts (`nsSealedW`): on `Err` the whole run fails
  (`RunEq.bind_none`) and the result's `Err` is stored; on `Ok(xs)` the rest is `kChk xs` from the transcript after
  it. The high limbs' loop reads `xs`' limbs: a nonzero one fails `kChk`'s first `require`; past the loop the rest is
  `kRate xs` (`kChk_run`). After the rows' copy into the fresh block, the rate's check fails `kRate`'s `require` or
  passes to `kBuild` with `log_memory` in `s4`, the six rows from `s1` and the rate in `s2` (`I73W`).

  ## Main definitions

  * `kRate`, `NsPreW`, `NsF`, `NsPostW`, `SclF`, `L35W`, `L46W`, `LoopW`

  ## Main results

  * `nextScalars_length`, `kChk_run`, `kChk_none`, `nsSealedW`, `s1aW`, `s1loopW`, `s1cW`, `s1W`
-/

import Rv64mc.Proof.WalkW.Defs
import Rv64mc.Proof.WalkT.S1
import Rv64mc.Spec.Transcript.NextScalars

namespace Rv64mc.Proof.WalkW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.WalkT
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-! ## The Model's side -/

theorem nextScalars_length : ∀ (n : ℕ) {t t' : Model.TState} {xs : List E},
    (Model.TM.nextScalars n).run t = some (xs, t') → xs.length = n
  | 0, t, t', xs, h => by
    simp only [Model.TM.nextScalars, StateT.run, Pure.pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; rfl
  | n + 1, t, t', xs, h => by
    simp only [Model.TM.nextScalars, StateT.run, bind, StateT.bind] at h
    cases h1 : Model.TM.nextScalar t with
    | none => rw [h1] at h; cases h
    | some r =>
      rw [h1] at h
      cases h2 : Model.TM.nextScalars n r.2 with
      | none => simp only [Option.bind, h2] at h; cases h
      | some r2 =>
        simp only [Option.bind, h2, Pure.pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1, List.length_cons, nextScalars_length n (t := r.2) h2]

/-- `kChk` past its first `require`: the rate's check, then `build_layout`. -/
def kRate (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (xs : List E) : Model.TM Model.SummaryRust := do
  Model.TM.require (1#64 ≤ (Model.limbs (xs.getD 7 0)).1 ∧ (Model.limbs (xs.getD 7 0)).1 ≤ 4#64)
  kBuild bc pi (Model.limbs (xs.getD 0 0)).1 (((xs.drop 1).take 6).map fun v ↦ (Model.limbs v).1)
    (Model.limbs (xs.getD 7 0)).1

private theorem require_run {c : Prop} [Decidable c] (t : Model.TState) :
    (Model.TM.require c).run t = if c then some ((), t) else none := rfl

/-- With every high limb zero, `kChk` is `kRate`. -/
theorem kChk_run {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {xs : List E} {t : Model.TState}
    (h : (xs.all fun v ↦ (Model.limbs v).2 = 0#64) = true) : (kChk bc pi xs).run t = (kRate bc pi xs).run t :=
  run_bind_some (a := ()) (by simp only [require_run, h, ↓reduceIte])

/-- With a nonzero high limb, `kChk` fails. -/
theorem kChk_none {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {xs : List E} {t : Model.TState}
    (h : (xs.all fun v ↦ (Model.limbs v).2 = 0#64) = false) : (kChk bc pi xs).run t = none :=
  run_bind_none (by simp only [require_run, h, Bool.false_eq_true, ↓reduceIte])

/-! ## `next_scalars` -/

/-- `NsPre` and the count `8`, sealed. -/
@[irreducible] def NsPreW (top : Word) (M1 : MachineState) (r : Reg → Word) (M' : MachineState) : Prop :=
  NsPre top M1 r M' ∧ r .x12 = 8#64

/-- `next_scalars`' partial postcondition at `walk`'s first call. -/
def NsF (env : Env) (top : Word) (M1 : MachineState) (t : Model.TState) (M' : MachineState) : Prop :=
  match (Model.TM.nextScalars 8).run t with
  | some (xs, t') => Spec.Multilinear.FreshVecE env M1 M' (slot top) xs ∧ TranscriptAt env M' (tr top) t'
  | none => M'.getMem (slot top) = 18446744073709551615#64

/-- `NsPost` and `NsF`, sealed. -/
@[irreducible] def NsPostW (env : Env) (top : Word) (M1 : MachineState) (t : Model.TState) (r : Reg → Word)
    (M : MachineState) (r' : Reg → Word) (M' : MachineState) : Prop :=
  NsPost env top M1 r M r' M' ∧ NsF env top M1 t M'

/-- **`next_scalars`' total and partial contracts at `walk`'s first call** (step 27). -/
theorem nsSealedW {p : Lprog (Op Reg) Reg} {j needN : Nat} (hns : Transcript.NextScalarsT.specT env p j needN)
    (hnsF : Spec.Transcript.NextScalars.spec env p j needN)
    {top : Word} {M1 : MachineState}
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0)
    (hT : TranscriptAtT env M1 (tr top)) (hO : OwnedT env M1 (sp top) (tr top))
    (hpO : env.Owned M1 top (M1.getMem (tr top + 328#64)) Layouts.Proof.byteSize)
    {t : Model.TState} (hTF : TranscriptAt env M1 (tr top) t) :
    HoldsT env p j needN (NsPreW top M1) (NsPostW env top M1 t) (NextScalar.Out Layouts.ResultVecE.byteSize)
      (Stop := AbortStop) := by
  have hlay := env.layout
  have esp : (sp top).toNat = top.toNat - 1264 := by tn
  have es : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
  have etr : (tr top).toNat = top.toNat - 1112 := by tn
  have hboth := HoldsT.of_holds (nsSealed hns hlim htop hal hT hO hpO) (hnsF t)
  refine Isa.TContract.mono hboth (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ⟨by unfold NsPreW at hcp; exact hcp.1, ?_⟩, h6'⟩, hW'⟩)
    (fun ret' top' r M' r' M'' hpre ⟨⟨ha, hf, hst, hP1, hP2⟩, hc⟩ => ⟨⟨ha, hf, hst, ?_⟩, hc⟩)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold NsPreW at hcp
    obtain ⟨hcp, -⟩ := hcp
    unfold NsPre at hcp
    obtain ⟨e2, e10, e11, rfl⟩ := hcp
    have hnx := h4'
    unfold Spec.Transcript.NextScalars.Pre NextScalar.SlotArgs ProofSafe proofAddr
    rw [e10, e11, e2]
    simp only [Layouts.Proof.byteSize, Layouts.Transcript.byteSize, Layouts.ResultVecE.byteSize,
      Layouts.Transcript.proof] at hpO ⊢
    unfold InFrame Apart Env.Live
    rw [esp, etr, es]
    refine ⟨hTF, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_, by omega, ?_⟩
    · rcases hpO.1 with h | h <;> omega
    · rcases hpO.1 with h | h <;> omega
  · have hcp := hpre.1.2.2.2.2.1
    unfold NsPreW at hcp
    obtain ⟨hcp, e12⟩ := hcp
    unfold NsPre at hcp
    obtain ⟨e2, e10, e11, rfl⟩ := hcp
    unfold NsPostW
    refine ⟨hP1, ?_⟩
    unfold Spec.Transcript.NextScalars.Post at hP2
    have h8 : (r .x12).toNat = 8 := by rw [e12]; rfl
    unfold NsF
    rw [h8, e10, e11] at hP2
    cases hr : (Model.TM.nextScalars 8).run t with
    | none =>
      rw [hr] at hP2
      have e0 : ∀ x : Word, x + BitVec.ofNat 64 0 = x := fun x => BitVec.add_zero x
      rw [show Layouts.ResultVecE.tagOffset = 0 from rfl, e0] at hP2
      exact hP2
    | some q =>
      rw [hr] at hP2
      exact hP2

/-! ## The scalars and the result's `Err` -/

/-- **The scalars `xs` read**: the rest is `kChk xs` from `t'`, the transcript at `tr top`, eight of them (the count
    `n`), from `P` and allocated. -/
def SclF (env : Env) (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof) (top : Word) (M : MachineState)
    (P n : Word) (xs : List E) (t' : Model.TState) : Prop :=
  RunEq bc pi pf (kChk bc pi xs) t' ∧ TranscriptAt env M (tr top) t' ∧ xs.length = 8 ∧ n = 8#64 ∧
    EListAt M P (xs.map Model.limbs) ∧ env.Live M P 128

/-- The high limbs' loop's head (`L35`) with the scalars, the first `j` checked where `a1` is the `j`-th's. -/
def L35W : InvW := fun bc pi pf env ret top regs m R M =>
  L35 env ret top regs m R M ∧ ∃ xs t', SclF env bc pi pf top M (R .x21) (R .x18) xs t' ∧
    ∀ j, (R .x11).toNat = (R .x21).toNat + 16 * j → ∀ i, i < j → (Model.limbs (xs.getD i 0)).2 = 0#64

/-- After the loop (`L46`): the scalars, every high limb zero. -/
def L46W : InvW := fun bc pi pf env ret top regs m R M =>
  L46 env ret top regs m R M ∧ ∃ xs t', SclF env bc pi pf top M (R .x21) (R .x18) xs t' ∧
    (xs.all fun v ↦ (Model.limbs v).2 = 0#64) = true

private theorem add_ofNat_zero (x : Word) : x + BitVec.ofNat 64 0 = x := BitVec.add_zero x

/-- **An `Err` in two stores**: the result's tag. -/
private theorem retW_err2 {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {regs : Reg → Word}
    {M : MachineState} {v : Word} (h : ((kAnn bc pi).run (t0 bc pi pf)).isSome = false) :
    RetW bc pi pf regs ((M.setMem (regs .x10) 18446744073709551615#64).setMem (regs .x10 + 8#64) v) := by
  refine RetW.of_err h ?_
  rw [show Layouts.ResultSummary.tagOffset = 0 from rfl, add_ofNat_zero,
    MachineState.getMem_setMem_ne (by bv_omega), MachineState.getMem_setMem_eq]

/-- **An `Err` in three stores**: the result's tag. -/
private theorem retW_err3 {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {regs : Reg → Word}
    {M : MachineState} {v w : Word} (h : ((kAnn bc pi).run (t0 bc pi pf)).isSome = false) :
    RetW bc pi pf regs
      (((M.setMem (regs .x10) 18446744073709551615#64).setMem (regs .x10 + 8#64) v).setMem (regs .x10 + 16#64) w) := by
  refine RetW.of_err h ?_
  rw [show Layouts.ResultSummary.tagOffset = 0 from rfl, add_ofNat_zero,
    MachineState.getMem_setMem_ne (by bv_omega), MachineState.getMem_setMem_ne (by bv_omega),
    MachineState.getMem_setMem_eq]

/-- **`S1W` to the loop's head**: `next_scalars(8)`, its tag. -/
theorem s1aW (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needN : Nat} (hnN : 1264 + needN ≤ need) (hns : Transcript.NextScalarsT.specT env p L.nextScalars.idx needN)
    (hnsF : Spec.Transcript.NextScalars.spec env p L.nextScalars.idx needN)
    {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (g201 : Goes env p i Q ret top rest regs m 402 (X201W bc pi pf))
    (g70 : Goes env p i Q ret top rest regs m 70 (L35W bc pi pf)) :
    Goes env p i Q ret top rest regs m 46 (I23W bc pi pf) := by
  intro R M ⟨hI, hRun, hTF⟩
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨hR2, hR8, hB, hpM⟩, h19, h22, hbc⟩ := hI
  have hpO : env.Owned M top (regs .x13) Layouts.Proof.byteSize :=
    ⟨by have := hB.1.1.1; rcases hC.pO.1 with h | h <;> omega, hC.pO.2⟩
  have hns' := nsSealedW hns hnsF (M1 := M) hlim hW.top_le hal hB.2.1 hB.2.2.1 (by rw [hB.2.2.2]; exact hpO) hTF
  have hRR : R .x2 = top + 18446744073709550352#64 ∧ R .x8 = regs .x10 ∧ R .x19 = regs .x11 ∧
      R .x22 = regs .x12 := ⟨hR2, hR8, h19, h22⟩
  clear hR2 hR8 h19 h22 hTF
  have hlay := env.layout
  have htop := hW.top_le
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by omega)
  have hwS := hC.wS
  have haS := hC.aS
  have hhS := hC.hS
  unfold InWin at hwS
  simp only [Layouts.ResultSummary.byteSize] at hwS
  rv_introT hRR
  rv_symT hp stop [70, 402] with [hL, hlim] using [hns']
  · unfold NsPreW NsPre; exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩
  all_goals
    have hpost := hret1_16
    unfold NsPostW NsPost at hpost
    obtain ⟨⟨hT, hO, h328, hV⟩, hF⟩ := hpost
    obtain ⟨hB1, hA⟩ := BaseM.call hB hret1_14 (fun a ha => by have := nsOut (by omega) rfl rfl ha; omega)
      hret1_17 hret1_15 hlim hT hO h328
  · have hfalse : ((kAnn bc pi).run (t0 bc pi pf)).isSome = false := by
      unfold NsF at hF
      rcases hr : (Model.TM.nextScalars 8).run (t0 bc pi pf) with _ | ⟨xs, t'⟩
      · exact RunEq.bind_none (x := Model.TM.nextScalars 8) (f := kChk bc pi) hRun hr
      · rw [hr] at hF
        exfalso
        obtain ⟨⟨ptr, cap, hv, -⟩, -⟩ := hF
        have hcap := hv.cap_eq
        rw [show slot top = top + 18446744073709551056#64 from rfl, (Runtime.SavedT.hdr_at top _ m1).2.2.1, hc]
          at hcap
        have h2 := hv.cap_lt
        have h3 : (BitVec.ofNat 64 cap).toNat = cap := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        have h4 : (18446744073709551615#64).toNat = 18446744073709551615 := rfl
        rw [← hcap] at h3
        omega
    exact g201 _ _ ⟨⟨rfl, outs3 hB1.1 hC hlim⟩, retW_err3 hfalse⟩
  · have hS := sclV_of_vecT (hV hc)
    simp only [(Runtime.SavedT.hdr_at top _ m1).2.2.2.1, (Runtime.SavedT.hdr_at top _ m1).2.2.2.2,
      BitVec.reduceAdd] at hS
    unfold NsF at hF
    rcases hr : (Model.TM.nextScalars 8).run (t0 bc pi pf) with _ | ⟨xs, t'⟩
    · rw [hr] at hF; exact absurd hF hc
    rw [hr] at hF
    obtain ⟨⟨ptr, cap, hv, hfr⟩, hTF'⟩ := hF
    have hl := nextScalars_length 8 hr
    have hptr := hv.ptr_eq
    have hlen := hv.len_eq
    rw [show slot top = top + 18446744073709551056#64 from rfl, (Runtime.SavedT.hdr_at top _ m1).2.2.2.1]
      at hptr
    rw [show slot top = top + 18446744073709551056#64 from rfl, (Runtime.SavedT.hdr_at top _ m1).2.2.2.2,
      List.length_map, hl] at hlen
    simp only [BitVec.reduceAdd] at hptr hlen
    have hle := hv.len_le
    rw [List.length_map, hl] at hle
    have hlive : env.Live m1 ptr 128 := by
      rcases hfr with h0 | ⟨-, h2⟩
      · omega
      · unfold Env.Live; simp only [Layouts.E.byteSize] at h2; omega
    have hel := hv.elems
    rw [← hptr] at hel hlive
    refine g70 _ _ ⟨⟨⟨⟨rfl, rfl, hB1, OpeningsT.keep hpM hpO hA⟩, rfl, rfl, hbc.keep hA⟩, hS, 0, by omega, shl4 hS.1,
      by rw [Nat.mul_zero, Nat.add_zero]; rfl⟩, xs, t', ⟨RunEq.bind_some (x := Model.TM.nextScalars 8)
        (f := kChk bc pi) hRun hr, hTF', hl, hlen, hel, hlive⟩, fun j hj i hi => ?_⟩
    simp only [Tactic.rf_get_x11, Tactic.rf_get_x21] at hj
    omega

/-! ## The high limbs' loop -/

private theorem getD_eq {xs : List E} {i : Nat} (hi : i < xs.length) : xs.getD i 0 = xs[i] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- Scalar `i`'s high limb, from its address. -/
private theorem high_at {M : MachineState} {P a : Word} {xs : List E} (he : EListAt M P (xs.map Model.limbs)) {i : Nat}
    (hi : i < xs.length) (ha : a.toNat = P.toNat + 16 * i) :
    M.getMem (a + 8#64) = (Model.limbs (xs.getD i 0)).2 := by
  have hl := he.1
  simp only [List.length_map, Layouts.E.byteSize] at hl
  have hle : 16 * i + 16 ≤ 16 * xs.length := by omega
  have h := (he.2 i (by simp only [List.length_map]; exact hi)).2
  have e : a + 8#64 = P + BitVec.ofNat 64 (Layouts.E.byteSize * i) + BitVec.ofNat 64 Layouts.E.c1 := by
    apply BitVec.eq_of_toNat_eq
    simp only [Layouts.E.byteSize, Layouts.E.c1]
    rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega),
      toNat_add_ofNat (by omega)]
    omega
  rw [e, h, List.getElem_map, getD_eq hi]

private theorem all_of {xs : List E} (hl : xs.length = 8) (hz : ∀ i, i < 8 → (Model.limbs (xs.getD i 0)).2 = 0#64) :
    (xs.all fun v ↦ (Model.limbs v).2 = 0#64) = true := by
  rw [List.all_eq_true]
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  have := hz i (by omega)
  rw [getD_eq hi] at this
  simpa using this

private theorem all_false {xs : List E} {i : Nat} (hi : i < xs.length) (h : (Model.limbs (xs.getD i 0)).2 ≠ 0#64) :
    (xs.all fun v ↦ (Model.limbs v).2 = 0#64) = false := by
  rw [Bool.eq_false_iff]
  intro ha
  rw [List.all_eq_true] at ha
  have := ha _ (List.getElem_mem hi)
  rw [getD_eq hi] at h
  exact h (by simpa using this)

/-- The loop's invariant with `k` scalars left: the first `8 - k` high limbs zero. -/
def LoopW (env : Env) (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof) (ret top : Word)
    (regs : Reg → Word) (m : MachineState) (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  LoopI env ret top regs m k R M ∧ ∃ xs t', SclF env bc pi pf top M (R .x21) (R .x18) xs t' ∧
    ∀ i, i < 8 - k → (Model.limbs (xs.getD i 0)).2 = 0#64

/-- **The high limbs' loop**, from its head to step 46 or the `Err` exit. -/
theorem s1loopW (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1264 ≤ need) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) (hC : Ctx env top regs m) (g201 : Goes env p i Q ret top rest regs m 402 (X201W bc pi pf))
    (g92 : Goes env p i Q ret top rest regs m 92 (L46W bc pi pf)) :
    Goes env p i Q ret top rest regs m 70 (L35W bc pi pf) := by
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  have hlay := env.layout
  have htop := hW.top_le
  have hwS := hC.wS
  have haS := hC.aS
  have hhS := hC.hS
  unfold InWin at hwS
  simp only [Layouts.ResultSummary.byteSize] at hwS
  have hwS' : env.stackLimit.toNat ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 80 ≤ 0xc0000000 := by omega
  clear hwS
  suffices h : ∀ k R M, LoopW env bc pi pf ret top regs m k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 70, ret, top⟩ :: rest, R, M⟩ by
    intro R M ⟨⟨hI, hS, j, hj, h10, h11⟩, xs, t', hF, hz⟩
    have hn8 : (R .x18).toNat = 8 := by rw [hF.2.2.2.1]; rfl
    refine h ((R .x18).toNat - j) R M ⟨⟨hI, hS, by omega, ?_, by rw [h11]; congr 2; omega⟩, xs, t', hF,
      fun i hi => hz j h11 i (by omega)⟩
    rw [h10, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have := hS.1; omega)
  refine Total.loop (I := rvIsa) (LoopW env bc pi pf ret top regs m) fun k R M hI ih => ?_
  show rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 70, ret, top⟩ :: rest, R, M⟩
  obtain ⟨⟨⟨⟨hR2, hR8, hB, hpM⟩, h19, h22, hbc⟩, hS, hkn, h10, h11⟩, xs, t', hF, hz⟩ := hI
  have hn8 : (R .x18).toNat = 8 := by rw [hF.2.2.2.1]; rfl
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hRR : R .x2 = top + 18446744073709550352#64 ∧ R .x8 = regs .x10 ∧ R .x19 = regs .x11 ∧
      R .x22 = regs .x12 := ⟨hR2, hR8, h19, h22⟩
  clear hR2 hR8 h19 h22
  have hWM : Windows env top M := hW.after hB.1.2.1 hB.1.1.1
  have hcode := hB.1.2.1
  have hS1 := hS.1
  rcases hS.2 with h0 | ⟨hP1, hP2, hP3⟩
  · omega
  · have hP2' : (R .x21).toNat + 16 * (R .x18).toNat ≤ env.heapEnd.toNat := by omega
    clear hP2
    rv_introT hRR
    rv_symT hp stop [70, 92, 402]
    · have hk : k = 0 := by
        have h0 : R .x10 = 0#64 := by assumption
        rw [h0] at h10; simp at h10; omega
      subst hk
      exact g92 _ _ ⟨⟨⟨⟨rfl, rfl, hB, hpM⟩, rfl, rfl, hbc⟩, hS⟩, xs, t', hF, all_of hF.2.2.1 hz⟩
    all_goals
      have hx : ¬ R .x10 = 0#64 := by first | exact hc_1 | exact hc
      have hk0 : k ≠ 0 := fun h => hx (BitVec.eq_of_toNat_eq (by rw [h10, h]; rfl))
    · rw [inWindow_iff, toNat_add_ofNat (by omega)]; have := hW.heapEnd_le; omega
    · have hz0 : M.getMem (R .x11 + 8#64) = 0#64 := by assumption
      rw [high_at hF.2.2.2.2.1 (i := 8 - k) (by rw [hF.2.2.1]; omega) (by rw [h11, hn8])] at hz0
      refine ih (k - 1) _ _ (by omega) ⟨⟨⟨⟨rfl, rfl, hB, hpM⟩, rfl, rfl, hbc⟩, hS,
        show k - 1 ≤ (R .x18).toNat by omega, ?_, ?_⟩, xs, t', hF, fun i hi => ?_⟩
      · show (R .x10 + 18446744073709551600#64).toNat = _
        rw [BitVec.toNat_add, h10, BitVec.toNat_ofNat]; omega
      · show (R .x11 + 16#64).toNat = (R .x21).toNat + 16 * ((R .x18).toNat - (k - 1))
        rw [toNat_add_ofNat (by omega)]; omega
      · rcases Nat.lt_or_ge i (8 - k) with h | h
        · exact hz i h
        · rw [show i = 8 - k by omega]; exact hz0
    · have hz0 : ¬ M.getMem (R .x11 + 8#64) = 0#64 := by assumption
      rw [high_at hF.2.2.2.2.1 (i := 8 - k) (by rw [hF.2.2.1]; omega) (by rw [h11, hn8])] at hz0
      have hfalse : ((kAnn bc pi).run (t0 bc pi pf)).isSome = false := by
        have h := hF.1
        unfold RunEq at h
        rw [h, kChk_none (all_false (by rw [hF.2.2.1]; omega) hz0)]
        rfl
      exact g201 _ _ ⟨⟨rfl, outs2 hB.1 hC hlim⟩, retW_err2 hfalse⟩

/-! ## The rows' copy and the rate's check -/

/-- Scalar `i`'s low limb, from its address. -/
private theorem low_at {M : MachineState} {P a : Word} {xs : List E} (he : EListAt M P (xs.map Model.limbs)) {i : Nat}
    (hi : i < xs.length) (ha : a.toNat = P.toNat + 16 * i) : M.getMem a = (Model.limbs (xs.getD i 0)).1 := by
  have hl := he.1
  simp only [List.length_map, Layouts.E.byteSize] at hl
  have hle : 16 * i + 16 ≤ 16 * xs.length := by omega
  have h := (he.2 i (by simp only [List.length_map]; exact hi)).1
  have e : a = P + BitVec.ofNat 64 (Layouts.E.byteSize * i) + BitVec.ofNat 64 Layouts.E.c0 := by
    apply BitVec.eq_of_toNat_eq
    simp only [Layouts.E.byteSize, Layouts.E.c0]
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
    omega
  rw [e, h, List.getElem_map, getD_eq hi]

/-- A store below `r` keeps `[r, r + n)`. -/
private theorem keeps_setMem {M X : MachineState} {r a v : Word} {n : Nat} (hk : Keeps M X r n)
    (ha : a.toNat < r.toNat) : Keeps M (X.setMem a v) r n := fun b hb => by
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by unfold InRange at hb; omega))]
  exact hk b hb

/-- The six words stored from `a`, read back. -/
private theorem get6 {X : MachineState} {a v0 v1 v2 v3 v4 v5 : Word} :
    let Y := (((((X.setMem a v0).setMem (a + 8#64) v1).setMem (a + 16#64) v2).setMem (a + 24#64) v3).setMem
      (a + 32#64) v4).setMem (a + 40#64) v5
    Y.getMem a = v0 ∧ Y.getMem (a + 8#64) = v1 ∧ Y.getMem (a + 16#64) = v2 ∧ Y.getMem (a + 24#64) = v3 ∧
      Y.getMem (a + 32#64) = v4 ∧ Y.getMem (a + 40#64) = v5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [MachineState.getMem_setMem_ne (show a ≠ a + 40#64 by bv_omega),
      MachineState.getMem_setMem_ne (show a ≠ a + 32#64 by bv_omega),
      MachineState.getMem_setMem_ne (show a ≠ a + 24#64 by bv_omega),
      MachineState.getMem_setMem_ne (show a ≠ a + 16#64 by bv_omega),
      MachineState.getMem_setMem_ne (show a ≠ a + 8#64 by bv_omega), MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne (show a + 8#64 ≠ a + 40#64 by bv_omega),
      MachineState.getMem_setMem_ne (show a + 8#64 ≠ a + 32#64 by bv_omega),
      MachineState.getMem_setMem_ne (show a + 8#64 ≠ a + 24#64 by bv_omega),
      MachineState.getMem_setMem_ne (show a + 8#64 ≠ a + 16#64 by bv_omega), MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne (show a + 16#64 ≠ a + 40#64 by bv_omega),
      MachineState.getMem_setMem_ne (show a + 16#64 ≠ a + 32#64 by bv_omega),
      MachineState.getMem_setMem_ne (show a + 16#64 ≠ a + 24#64 by bv_omega), MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne (show a + 24#64 ≠ a + 40#64 by bv_omega),
      MachineState.getMem_setMem_ne (show a + 24#64 ≠ a + 32#64 by bv_omega), MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne (show a + 32#64 ≠ a + 40#64 by bv_omega), MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_eq]

/-- The six rows copied, row `k` scalar `k + 1`'s low limb. -/
private theorem rows_get {xs : List E} (hl : xs.length = 8) {k : Nat} (hk : k < 6) :
    (((xs.drop 1).take 6).map fun v ↦ (Model.limbs v).1)[k]'(by simp [hl]; omega) =
      (Model.limbs (xs.getD (k + 1) 0)).1 := by
  rw [getD_eq (show k + 1 < xs.length by omega)]
  simp only [List.getElem_map, List.getElem_take, List.getElem_drop, Nat.add_comm 1 k]

set_option rv_sym.heap true in
/-- `S1W` from step 46: the length checks, `alloc(48)`, the rows' copy, `log_inv_rate`'s check. -/
theorem s1cW (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needP needH needS : Nat} (hnA : 1264 + needA ≤ need) (hnP : 1264 + needP ≤ need)
    (hnH : 1264 + needH ≤ need) (hnS : 1264 + needS ≤ need)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx needP) (hhe : Runtime.Aborts env p L.handleError.idx needH)
    (hsf : Runtime.Aborts env p L.sliceIndexFail.idx needS)
    {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (g201 : Goes env p i Q ret top rest regs m 402 (X201W bc pi pf))
    (g146 : Goes env p i Q ret top rest regs m 146 (I73W bc pi pf)) :
    Goes env p i Q ret top rest regs m 92 (L46W bc pi pf) := by
  intro R M ⟨hI, xs, t', hF, hall⟩
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  obtain ⟨⟨⟨hR2, hR8, hB, hpM⟩, h19, h22, hbc⟩, hS⟩ := hI
  have hpO : env.Owned M top (regs .x13) Layouts.Proof.byteSize :=
    ⟨by have := hB.1.1.1; rcases hC.pO.1 with h | h <;> omega, hC.pO.2⟩
  have hRR : R .x2 = top + 18446744073709550352#64 ∧ R .x8 = regs .x10 ∧ R .x19 = regs .x11 ∧
      R .x22 = regs .x12 := ⟨hR2, hR8, h19, h22⟩
  clear hR2 hR8 h19 h22
  have hlay := env.layout
  have htop := hW.top_le
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hWM : Windows env top M := hW.after hB.1.2.1 hB.1.1.1
  have hW' : Windows env (top + 18446744073709550352#64) M := hWM.callee (by omega)
  have hwS := hC.wS
  have haS := hC.aS
  have hhS := hC.hS
  unfold InWin at hwS
  simp only [Layouts.ResultSummary.byteSize] at hwS
  have hwS' : env.stackLimit.toNat ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 80 ≤ 0xc0000000 := by omega
  clear hwS
  have hS1 := hS.1
  have hn8 : (R .x18).toNat = 8 := by rw [hF.2.2.2.1]; rfl
  obtain ⟨hRun, hTF, hl8, -, hel, hlive⟩ := hF
  rcases hS.2 with h0 | ⟨hP1, hP2, hP3⟩
  · omega
  · have hP2' : (R .x21).toNat + 16 * (R .x18).toNat ≤ env.heapEnd.toNat := by omega
    rv_introT hRR
    rv_symT hp stop [146, 402] with [hL, hlim] using [hpb, hsf, hhe, hal']
    all_goals
      obtain ⟨hB3, hA3⟩ := hB.callKeep hpO hret3_14 (fun a ha => ha.elim) hret3_19 hret3_15 hlim
      have hm : (env.next m).toNat ≤ (env.next M).toNat := hB.1.1.1
      have h48 : (r3 .x10).toNat + 48 = (env.next m3).toNat := hret3_18
      have hng := hWM.next_ge
      have hn3 := hret3_14.2.1
      have hF := fun (v0 v1 v2 v3 v4 v5 : Word) =>
        fresh6 (v0 := v0) (v1 := v1) (v2 := v2) (v3 := v3) (v4 := v4) (v5 := v5) hB3 hA3 hpO hm hret3_16 (by omega)
          hlim
    all_goals
      have ea : ∀ c, c ≤ 40 → (r3 .x10 + BitVec.ofNat 64 c).toNat = (r3 .x10).toNat + c :=
        fun c hc => toNat_add_ofNat (by omega)
      have etr : (tr top).toNat = top.toNat - 1112 := by tn
      have hRate := low_at hel (i := 7) (a := R .x21 + 112#64) (by omega)
        (by rw [toNat_add_ofNat (by omega)])
      have hR7 : RunEq bc pi pf (kRate bc pi xs) t' := by
        unfold RunEq at hRun ⊢
        rw [hRun, kChk_run hall]
    · have hbad : ¬ (1#64 ≤ M.getMem (R .x21 + 112#64) ∧ M.getMem (R .x21 + 112#64) ≤ 4#64) := by bv_omega
      rw [hRate] at hbad
      have hfalse : ((kAnn bc pi).run (t0 bc pi pf)).isSome = false :=
        RunEq.bind_none hR7 (by rw [require_run]; split <;> [exact absurd ‹_› hbad; rfl])
      exact g201 _ _ ⟨⟨rfl, outs2 (hF _ _ _ _ _ _).1.1 hC hlim⟩, retW_err2 hfalse⟩
    · obtain ⟨r1, r2⟩ := rate_of hc
      have hok : 1#64 ≤ M.getMem (R .x21 + 112#64) ∧ M.getMem (R .x21 + 112#64) ≤ 4#64 := by bv_omega
      rw [hRate] at hok
      have hRB := RunEq.bind_some hR7 (by rw [require_run]; split <;> [rfl; exact absurd hok ‹_›])
      have hk3 : Keeps M m3 (tr top) Layouts.Transcript.byteSize := fun b hb => keep3_1 b (by
        rw [BitVec.le_def, esp]; unfold InRange at hb; rw [etr] at hb; omega)
      have hlt : ∀ c, c ≤ 40 → (r3 .x10 + BitVec.ofNat 64 c).toNat < (tr top).toNat := fun c hc => by
        rw [ea c hc, etr]; omega
      have hkX := keeps_setMem (v := M.getMem (R .x21 + 96#64)) (keeps_setMem (v := M.getMem (R .x21 + 80#64))
        (keeps_setMem (v := M.getMem (R .x21 + 64#64)) (keeps_setMem (v := M.getMem (R .x21 + 48#64))
          (keeps_setMem (v := M.getMem (R .x21 + 32#64)) (keeps_setMem (v := M.getMem (R .x21 + 16#64)) hk3
            (by have := hlt 0 (by omega); rwa [add_ofNat_zero] at this)) (hlt 8 (by omega))) (hlt 16 (by omega)))
          (hlt 24 (by omega))) (hlt 32 (by omega))) (hlt 40 (by omega))
      have hAX := (hF (M.getMem (R .x21 + 16#64)) (M.getMem (R .x21 + 32#64)) (M.getMem (R .x21 + 48#64))
        (M.getMem (R .x21 + 64#64)) (M.getMem (R .x21 + 80#64)) (M.getMem (R .x21 + 96#64))).2
      have hqX : ∀ X, WalkT.Agree env top M X → Keeps M X (M.getMem (tr top + 328#64)) Layouts.Proof.byteSize :=
        fun X hA => by rw [hB.2.2.2]; exact fun b hb => hA.owned hpO b hb.1 hb.2
      have hTX := hTF.keep (by simp only [Layouts.Transcript.byteSize]; rw [etr]; omega) hkX (hqX _ hAX)
        ⟨hAX.next, hAX.below⟩
      have hLm := low_at hel (i := 0) (a := R .x21) (by omega) (by omega)
      have hlen6 : (((xs.drop 1).take 6).map fun v ↦ (Model.limbs v).1).length = 6 := by
        simp only [List.length_map, List.length_take, List.length_drop, hl8]; decide
      refine g146 _ _ ⟨⟨⟨rfl, rfl, (hF _ _ _ _ _ _).1, OpeningsT.keep hpM hpO (hF _ _ _ _ _ _).2⟩, rfl, rfl,
        hbc.keep (hF _ _ _ _ _ _).2, (show InWin env (r3 .x10) 48 from .inl ⟨by omega, by omega⟩), hret3_17, r1, r2⟩,
        _, _, _, t', ⟨hRB, hTX⟩, hLm, hlen6, ?_, ?_, hRate⟩
      rotate_left
      · have hna : ∀ c, c ≤ 40 → env.nextAddr ≠ r3 .x10 + BitVec.ofNat 64 c := fun c hc =>
          Tactic.ne_of_toNat (by rw [ea c hc]; omega)
        show (r3 .x10).toNat + 48 ≤ (env.next _).toNat
        unfold Env.next
        rw [MachineState.getMem_setMem_ne (hna 40 (by omega)), MachineState.getMem_setMem_ne (hna 32 (by omega)),
          MachineState.getMem_setMem_ne (hna 24 (by omega)), MachineState.getMem_setMem_ne (hna 16 (by omega)),
          MachineState.getMem_setMem_ne (hna 8 (by omega)),
          MachineState.getMem_setMem_ne (by have := hna 0 (by omega); rwa [add_ofNat_zero] at this)]
        unfold Env.next at h48
        omega
      have hx10 : (r3 .x10).toNat + 48 < 2 ^ 64 := by have := (env.next m3).isLt; omega
      show WordsAt _ (r3 .x10) _
      refine ⟨by rw [hlen6]; omega, fun k hk => ?_⟩
      have hk6 : k < 6 := by rw [hlen6] at hk; exact hk
      rw [rows_get hl8 hk6, ← low_at hel (i := k + 1) (a := R .x21 + BitVec.ofNat 64 (16 * (k + 1))) (by omega)
        (by rw [toNat_add_ofNat (by omega)])]
      have g := get6 (X := m3) (a := r3 .x10) (v0 := M.getMem (R .x21 + 16#64)) (v1 := M.getMem (R .x21 + 32#64))
        (v2 := M.getMem (R .x21 + 48#64)) (v3 := M.getMem (R .x21 + 64#64)) (v4 := M.getMem (R .x21 + 80#64))
        (v5 := M.getMem (R .x21 + 96#64))
      interval_cases k
      · rw [show 8 * 0 = 0 from rfl, add_ofNat_zero]; exact g.1
      · exact g.2.1
      · exact g.2.2.1
      · exact g.2.2.2.1
      · exact g.2.2.2.2.1
      · exact g.2.2.2.2.2

/-- **`S1W`**: `next_scalars(8)`, the high limbs' loop, the length checks, the rows' copy, `log_inv_rate`'s check,
    the Model's `kAnn` stepped to `kBuild` (`I73W`) or failing with the result's `Err` stored (`X201W`). -/
theorem s1W (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needN needA needP needH needS : Nat} (hnN : 1264 + needN ≤ need) (hnA : 1264 + needA ≤ need)
    (hnP : 1264 + needP ≤ need) (hnH : 1264 + needH ≤ need) (hnS : 1264 + needS ≤ need)
    (hns : Transcript.NextScalarsT.specT env p L.nextScalars.idx needN)
    (hnsF : Spec.Transcript.NextScalars.spec env p L.nextScalars.idx needN)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx needP) (hhe : Runtime.Aborts env p L.handleError.idx needH)
    (hsf : Runtime.Aborts env p L.sliceIndexFail.idx needS) : S1W env p i need := by
  intro bc pi pf Q ret top rest regs m hstop hstk h16 hW h2 hC _ _ houts
  have g146 : Goes env p i Q ret top rest regs m 146 (I73W bc pi pf) := houts (146, I73W) (by simp)
  have g201 : Goes env p i Q ret top rest regs m 402 (X201W bc pi pf) := houts (402, X201W) (by simp)
  exact s1aW p i L hp hL hnN hns hnsF hstop hstk h16 hW hC g201
    (s1loopW p i L hp hstk (by omega) h16 hW hC g201
      (s1cW p i L hp hL hnA hnP hnH hnS hal hpb hhe hsf hstop hstk h16 hW hC g201 g146))

end Rv64mc.Proof.WalkW

/-- info: 'Rv64mc.Proof.WalkW.s1W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkW.s1W
