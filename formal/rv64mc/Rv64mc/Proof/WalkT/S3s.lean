/-
  Rv64mc.Proof.WalkT.S3s

  `walk`'s part `S3` from `I138s` to `I252s` (`s3s`): `S3`'s three runs (`s3a`, `s3loop`, `s3c`) again, with `M3`
  replaced by `M3s`, `M3` and `H5` of the column claims (capacity `s7`, pointer `sp + 0x90`). `H5` is built where
  `S3` stores the bus result's words (`h5_intro`, from `I138s`'s `CF`) and kept with `M3` by every later call (the
  same agreement and frame words, `M3s.keep`). A `Part`'s statement relates no state at an end cut to its first, so
  `CF` cannot be carried across `s3` itself: the runs are repeated, their calls through `S3Keep`'s sealed contracts.

  ## Main definitions

  * `M3s`, `C3s`, `L170s`, `TabIs`

  ## Main results

  * `M3s.keep`, `s3as`, `s3loops`, `s3cs`, `s3s`
-/

import Rv64mc.Proof.WalkT.S3
import Rv64mc.Proof.WalkT.CutsA

namespace Rv64mc.Proof.WalkT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.MerkleT (OpeningsT)
open Rv64mc.Proof.Bus.GkrT (VecOk VecOk.mono)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **`M3` and `H5`** of the column claims (capacity `c`, pointer `sp + 0x90`). -/
def M3s (env : Env) (top : Word) (regs : Reg → Word) (m M : MachineState) (c p t n : Word) : Prop :=
  M3 env top regs M c p t n ∧ H5 env top regs m M c (M.getMem (top + 18446744073709550496#64))

/-- **`M3s` kept** by an agreeing memory keeping `S3`'s frame words and the `Layout`. -/
theorem M3s.keep {top : Word} {regs : Reg → Word} {m M X : MachineState} {c p t n : Word}
    (h : M3s env top regs m M c p t n) (hA : Agree env top M X) (hlim : 1264 ≤ top.toNat)
    (hs : ∀ b : Word, FrameW top b → X.getMem b = M.getMem b) : M3s env top regs m X c p t n := by
  refine ⟨h.1.keep hA hlim hs, ?_⟩
  rw [hs _ (.inl ⟨by tn, by tn⟩)]
  exact h.2.keepW hA fun b hb => hs b (by unfold W5 at hb; unfold FrameW; omega)

/-- `S3`'s state from step 163 on: `K`, the public input in `s6`, `M3s` of the claims' capacity (`s7`), the bus
    point (`s2`) and the totals (`s9`, `s10`). -/
def C3s : Inv := fun env ret top regs m R M =>
  K env ret top regs m R M ∧ R .x22 = regs .x12 ∧ M3s env top regs m M (R .x23) (R .x18) (R .x25) (R .x26)

/-- The tables' loop head (step 170, pc 340): `C3s`, `j` of the six tables done, `s3` at the next one's kind
    (`P + 72 + 80 j`), `s4` past the last. -/
def L170s (P : Word) (j : Nat) : Inv := fun env ret top regs m R M =>
  C3s env ret top regs m R M ∧ j < 6 ∧ (R .x19).toNat = P.toNat + 72 + 80 * j ∧ (R .x20).toNat = P.toNat + 552

set_option hygiene false in
/-- A word read through the stores of steps 138 to 161. -/
local macro "rd" : tactic => `(tactic| simp (disch := decide) only [stores, List.zip_cons_cons, List.zip_nil_left,
  Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq])

set_option rv_sym.heap true in
/-- `S3` to the tables' loop: the bus result's words stored (`m3_intro`), the tables' pointer. -/
theorem s3as (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1264 ≤ need)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m)
    (g340 : ∀ P, POk env P → Goes env p i Q ret top rest regs m 340 (L170s P 0)) :
    Goes env p i Q ret top rest regs m 276 I138s := by
  intro R M hI
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨⟨hR2, hR8, hB, hpM⟩, h22, h18a, h18b, hLS, hO, h23, h12, h11, -, hR⟩, hCF⟩ := hI
  have hpO : env.Owned M top (regs .x13) Layouts.Proof.byteSize :=
    ⟨by have := hB.1.1.1; rcases hC.pO.1 with h | h <;> omega, hC.pO.2⟩
  have hRR : R .x2 = top + 18446744073709550352#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 ∧
      R .x23 = M.getMem (top + 18446744073709551056#64) ∧ R .x12 = M.getMem (top + 18446744073709551064#64) ∧
      R .x11 = M.getMem (top + 18446744073709551072#64) := ⟨hR2, hR8, h22, h23, h12, h11⟩
  clear hR2 hR8 h22 h23 h12 h11
  have hX := PLift.up (And.intro hLS (And.intro hO (And.intro hR (And.intro hpM hCF))))
  clear hLS hO hR hpM hCF
  have hlay := env.layout
  have htop := hW.top_le
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by omega)
  rv_introT hRR
  rv_symT hp stop [340, 352]
  all_goals
    obtain ⟨hLS, hO, hR, hpM, hCF⟩ := hX.down
    obtain ⟨⟨lm, hLay⟩, -, -⟩ := id hLS
    have e6 : M.getMem (top + 18446744073709550880#64) = 6#64 := by
      have := hLay.1.2.2.1
      rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc] at this
      simpa only [BitVec.reduceAdd] using this
  · exact absurd (e6.symm.trans hc) (by decide)
  · obtain ⟨hB', hA⟩ := BaseM.stores (X := M)
      [18446744073709550496#64, 18446744073709550456#64, 18446744073709550464#64, 18446744073709550416#64,
        18446744073709550488#64, 18446744073709550472#64, 18446744073709550480#64, 18446744073709551280#64,
        18446744073709551288#64, 18446744073709550408#64, 18446744073709550448#64, 18446744073709550440#64,
        18446744073709550432#64, 18446744073709550424#64]
      [M.getMem (top + 18446744073709551064#64), R .x18, M.getMem (top + 18446744073709551072#64), R .x25,
        M.getMem (top + 18446744073709551120#64), M.getMem (top + 18446744073709551136#64),
        M.getMem (top + 18446744073709551144#64), M.getMem (top + 18446744073709551088#64),
        M.getMem (top + 18446744073709551096#64), M.getMem (top + 18446744073709551080#64), R .x20, R .x21, R .x24,
        R .x27] hB hpO (by frame_ok) hlim
    have hLS' := hLS.keep hA (by omega) fun b h1 h2 => stores_lay (by omega) _ _ (by off_lay) b h1 h2
    have hM3a := m3_intro hR hA hLS' (by rd; exact ⟨h18a, h18b⟩) (by rd; exact hO.mono hA.next) (by rd) (by rd)
      (by rd) (by rd) (by rd)
    have hM3 : M3s env top regs m _ _ _ _ _ := ⟨hM3a, h5_intro hC (by omega) hCF hR hA
      (fun b h1 h2 => stores_lay (by omega) _ _ (by off_lay) b h1 h2) hM3a.2.1 (by rd) (by rd) (by rd)⟩
    obtain ⟨hb, -, -⟩ := Layout.FormReprT.vecT_buf hLay.1.1
    rw [hLay.1.2.2.1, Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc] at hb
    simp only [BitVec.reduceAdd] at hb
    have hP : POk env (M.getMem (top + 18446744073709550872#64)) := by
      rcases hb with h0 | ⟨h1, h2, h3⟩
      · simp at h0
      · unfold Env.Live at h2; simp only [BitVec.toNat_ofNat] at h2; exact ⟨h1, by omega, h3⟩
    have hP' := hP
    obtain ⟨p1, p2, p3⟩ := hP'
    have := hW.heapEnd_le
    refine g340 _ hP _ _ ⟨⟨⟨rfl, rfl, hB', OpeningsT.keep hpM hpO hA⟩, rfl, hM3⟩, by decide, ?_, ?_⟩
    · show (M.getMem (top + 18446744073709550872#64) + 72#64).toNat = _
      rw [toNat_add_ofNat (by omega)]
    · show (M.getMem (top + 18446744073709550872#64) + 72#64 +
        (M.getMem (top + 18446744073709550880#64) <<< 6 + M.getMem (top + 18446744073709550880#64) <<< 4)).toNat = _
      rw [e6, show (6#64 : Word) <<< 6 + 6#64 <<< 4 = 480#64 from by decide, BitVec.add_assoc,
        show (72#64 : Word) + 480#64 = 552#64 from rfl, toNat_add_ofNat (by omega)]

/-- The tables' loop with `k` tables left. -/
def TabIs (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (P : Word) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  L170s P (6 - k) env ret top regs m R M ∧ 1 ≤ k ∧ k ≤ 6

/-- **The tables' loop** (steps 170 to 175), `n_constraints` of each table's kind, to step 176. -/
theorem s3loops (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needK : Nat} (hnK : 1264 + needK ≤ need)
    (hnc : Layout.TableT.nConstraintsSpecT env p L.nConstraints.idx needK)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) {P : Word} (hP : POk env P) (g352 : Goes env p i Q ret top rest regs m 352 C3s) :
    Goes env p i Q ret top rest regs m 340 (L170s P 0) := by
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  have hlay := env.layout
  have htop := hW.top_le
  have hhe := hW.heapEnd_le
  have hnc' := ncSealed hnc
  obtain ⟨p1, p2, p3⟩ := hP
  suffices h : ∀ k R M, TabIs env ret top regs m P k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 340, ret, top⟩ :: rest, R, M⟩ from
    fun R M hI => h 6 R M ⟨hI, by omega, by omega⟩
  refine Total.loop (I := rvIsa) (TabIs env ret top regs m P) fun k R M hI ih => ?_
  show rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 340, ret, top⟩ :: rest, R, M⟩
  obtain ⟨⟨⟨⟨hR2, hR8, hB, hpM⟩, h22, hM3⟩, hj, h19, h20⟩, hk1, hk6⟩ := hI
  have hpO : env.Owned M top (regs .x13) Layouts.Proof.byteSize :=
    ⟨by have := hB.1.1.1; rcases hC.pO.1 with h | h <;> omega, hC.pO.2⟩
  have hRR : R .x2 = top + 18446744073709550352#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 := ⟨hR2, hR8, h22⟩
  clear hR2 hR8 h22
  have hX := PLift.up (And.intro hM3 hpM)
  clear hM3 hpM
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by omega)
  rv_introT hRR
  rv_symT hp stop [340, 352] with [hL, hlim] using [hnc']
  all_goals
    obtain ⟨hM3, hpM⟩ := hX.down
    obtain ⟨hB1, hA1⟩ := hB.callKeep hpO hret1_14 (fun a ha => ha.elim) hret1_16 hret1_15 hlim
    have hM3' := hM3.keep hA1 (by omega) fun b hb =>
      keep1_1 b (Tactic.le_of_toNat (by unfold FrameW at hb; rw [esp]; omega))
  · have e : (R .x19 + 80#64).toNat = (R .x19).toNat + 80 := toNat_add_ofNat (by omega)
    have hk : 2 ≤ k := by
      refine Nat.not_lt.1 fun h => hc (BitVec.eq_of_toNat_eq ?_)
      rw [e, h19, h20]; omega
    exact ih (k - 1) _ _ (by omega) ⟨⟨⟨⟨rfl, rfl, hB1, OpeningsT.keep hpM hpO hA1⟩, rfl, hM3'⟩, by omega,
      by show (R .x19 + 80#64).toNat = _; rw [e, h19]; omega, h20⟩, by omega, by omega⟩
  · exact g352 _ _ ⟨⟨rfl, rfl, hB1, OpeningsT.keep hpM hpO hA1⟩, rfl, hM3'⟩

set_option rv_sym.heap true in
/-- `S3` from step 176: `grinding_bits`, `grind_check` (`Err` into the result, `X192`), `sample`, `powers`. -/
theorem s3cs (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needG needC needS needW : Nat} (hnG : 1264 + needG ≤ need) (hnC : 1264 + needC ≤ need)
    (hnS : 1264 + needS ≤ need) (hnW : 1264 + needW ≤ need)
    (hgb : Transcript.GrindingBitsT.specT env p L.grindingBits.idx needG)
    (hgc : Transcript.GrindCheckT.specT env p L.grindCheck.idx needC)
    (hsa : Transcript.SampleT.specT env p L.sample.idx needS) (hpw : Field.PowersT.SpecT env p L.powers.idx needW)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (g384 : Goes env p i Q ret top rest regs m 384 X192)
    (g504 : Goes env p i Q ret top rest regs m 504 I252s) : Goes env p i Q ret top rest regs m 352 C3s := by
  intro R M hI
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  have hlay := env.layout
  have htop := hW.top_le
  have hgb' := gbSealed hgb
  have hgc' := gcSealed hgc (top := top)
  have hsa' := saSealed hsa (top := top)
  have hpw' := pwSealed hpw hlim htop hal
  obtain ⟨⟨hR2, hR8, hB, hpM⟩, h22, hM3⟩ := hI
  have hpO : env.Owned M top (regs .x13) Layouts.Proof.byteSize :=
    ⟨by have := hB.1.1.1; rcases hC.pO.1 with h | h <;> omega, hC.pO.2⟩
  have hRR : R .x2 = top + 18446744073709550352#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 := ⟨hR2, hR8, h22⟩
  clear hR2 hR8 h22
  have hX := PLift.up (And.intro hM3 hpM)
  clear hM3 hpM
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by omega)
  have hwS := hC.wS
  have haS := hC.aS
  have hhS := hC.hS
  unfold InWin at hwS
  simp only [Layouts.ResultSummary.byteSize] at hwS
  have hwS' : env.stackLimit.toNat ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 80 ≤ 0xc0000000 := by omega
  clear hwS
  rv_introT hRR
  rv_symT hp stop [384, 504] with [hL, hlim] using [hgb', hgc', hsa', hpw']
  all_goals
    obtain ⟨hM3, hpM⟩ := hX.down
    obtain ⟨hB1, hA1⟩ := hB.callKeep hpO hret1_14 (fun a ha => ha.elim) hret1_16 hret1_15 hlim
    have hM31 := hM3.keep hA1 (by omega) fun b hb =>
      keep1_1 b (Tactic.le_of_toNat (by unfold FrameW at hb; rw [esp]; omega))
    have hpO1 := hA1.owned_keep hpO
  · unfold GcPre; exact ⟨rfl, rfl, hB1.2.1, hB1.2.2.1⟩
  all_goals
    have hpost := hret2_16
    unfold GcPost at hpost
    obtain ⟨hT2, hO2, h3282⟩ := hpost
    obtain ⟨hB2, hA2⟩ := BaseM.call hB1 hret2_14 (fun a ha => by have := gcOut (by omega) rfl ha; omega)
      hret2_17 hret2_15 hlim hT2 hO2 h3282
    obtain ⟨-, -, hr2⟩ := mem_call hB1.1 hret2_14 (fun a ha => by have := gcOut (by omega) rfl ha; omega)
      hret2_17 hret2_15 hlim
    have hM32 := hM31.keep hA2 (by omega) fun b hb => hr2 b (by unfold FrameW at hb; omega) fun ho => by
      have := gcOut (by omega) rfl ho; unfold FrameW at hb; omega
    have hpO2 := hA2.owned_keep hpO1
    have hnx2 : (env.next m2).toNat ≤ env.heapEnd.toNat := hB2.1.1.2.1
  · unfold SaPre; exact ⟨rfl, rfl, hB2.2.1.1, hB2.2.2.1.sponge⟩
  · unfold PwPre; exact ⟨rfl, rfl⟩
  · have hS3 := hret3_16
    unfold SaPost at hS3
    have et : (tr top).toNat = top.toNat - 1112 := by tn
    have hq := hB2.2.2.2
    have hpq : (regs .x13).toNat + 48 ≤ (env.next m2).toNat ∨ top.toNat ≤ (regs .x13).toNat := hpO2.1
    have hpq2 : (regs .x13).toNat + 48 < 2 ^ 64 := hpO2.2
    obtain ⟨hT3, hO3, h3283⟩ := hB2.2.1.frameS hS3 hB2.2.2.1 hret3_14 hnx2 (by rw [esp]; omega)
      (fun ho => by have := saOut (by omega) rfl ho; rw [toNat_add_ofNat (by omega)] at this; omega)
      (fun k hk ho => by
        have := saOut (by omega) rfl ho
        rw [hq, toNat_add_ofNat (by omega)] at this
        rcases hk with rfl | rfl <;> omega)
    obtain ⟨hB3, hA3⟩ := BaseM.call hB2 hret3_14 (fun a ha => by have := saOut (by omega) rfl ha; omega)
      hret3_17 hret3_15 hlim hT3 hO3 h3283
    obtain ⟨-, -, hr3⟩ := mem_call hB2.1 hret3_14 (fun a ha => by have := saOut (by omega) rfl ha; omega)
      hret3_17 hret3_15 hlim
    have hM33 := hM32.keep hA3 (by omega) fun b hb => hr3 b (by unfold FrameW at hb; omega) fun ho => by
      have := saOut (by omega) rfl ho; unfold FrameW at hb; omega
    have hpO3 := hA3.owned_keep hpO2
    have hpost := hret4_16
    unfold PwPost at hpost
    obtain ⟨hV, hLen⟩ := hpost
    obtain ⟨hB4, hA4⟩ := hB3.callKeep hpO3 hret4_14 (fun a ha => by have := pwOut (by omega) rfl ha; omega)
      hret4_17 hret4_15 hlim
    obtain ⟨-, -, hr4⟩ := mem_call hB3.1 hret4_14 (fun a ha => by have := pwOut (by omega) rfl ha; omega)
      hret4_17 hret4_15 hlim
    have hM34 := hM33.keep hA4 (by omega) fun b hb => hr4 b (by unfold FrameW at hb; omega) fun ho => by
      have := pwOut (by omega) rfl ho; unfold FrameW at hb; omega
    exact g504 _ _ ⟨⟨⟨rfl, rfl, hB4, OpeningsT.keep hpM hpO (hA1.trans (hA2.trans (hA3.trans hA4)))⟩, rfl, rfl,
      hM34.1.1, hM34.1.2.1, hM34.1.2.2.1, hM34.1.2.2.2.1, hM34.1.2.2.2.2, hV, hLen⟩, hM34.2⟩
  · obtain ⟨lm, hl⟩ := hM32.1.1.1
    have hBuf := hM32.1.2.1.2.2.2.2
    refine g384 _ _ ⟨⟨⟨rfl, outs3 hB2.1 hC hlim⟩, lm, hl.out3 hhS hwS'.2 (by tn) hnx2 (by omega)⟩, ?_⟩
    rw [out3_get hhS hwS'.2 (by tn), out3_get hhS hwS'.2 (by tn)]
    exact hBuf.mono (by rw [out3_next hhS hwS'.2 (by omega)])

/-- **`S3s`**: `S3` from `I138s` to `I252s`. -/
theorem s3s (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needK needG needC needS needW : Nat} (hnK : 1264 + needK ≤ need) (hnG : 1264 + needG ≤ need)
    (hnC : 1264 + needC ≤ need) (hnS : 1264 + needS ≤ need) (hnW : 1264 + needW ≤ need)
    (hnc : Layout.TableT.nConstraintsSpecT env p L.nConstraints.idx needK)
    (hgb : Transcript.GrindingBitsT.specT env p L.grindingBits.idx needG)
    (hgc : Transcript.GrindCheckT.specT env p L.grindCheck.idx needC)
    (hsa : Transcript.SampleT.specT env p L.sample.idx needS) (hpw : Field.PowersT.SpecT env p L.powers.idx needW) :
    S3s env p i need := by
  intro Q ret top rest regs m hstop hstk h16 hW h2 hC houts
  have g504 : Goes env p i Q ret top rest regs m 504 I252s := houts (504, I252s) (by simp)
  have g384 : Goes env p i Q ret top rest regs m 384 X192 := houts (384, X192) (by simp)
  exact s3as p i L hp hstk (by omega) h16 hW hC fun P hP =>
    s3loops p i L hp hL hnK hnc hstop hstk h16 hW hC hP
      (s3cs p i L hp hL hnG hnC hnS hnW hgb hgc hsa hpw hstop hstk h16 hW hC g384 g504)

end Rv64mc.Proof.WalkT

/-- info: 'Rv64mc.Proof.WalkT.s3s' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkT.s3s
