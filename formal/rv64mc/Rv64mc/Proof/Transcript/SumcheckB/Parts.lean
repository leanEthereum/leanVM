/-
  Rv64mc.Proof.Transcript.SumcheckB.Parts

  The parts of `verifier::transcript::sumcheck`'s no-abort proof (`SumcheckB`): `SumcheckT.Parts`' and
  `SumcheckT.Push`'s parts with no stopping set, each callee through its no-abort contract and its heap use, carrying
  besides `SumcheckT`'s invariants the count in `s2`, the ground tag `None`'s where the next call absorbs, and `NEXT`
  within `16 n + 7 + j S` of the entry's after `j` rounds (`LInvB`, `PInvB`, `QInvB`; `n` the rounds, `S` one round
  polynomial's budget `srpS`).

  ## Main definitions

  * `srpS`, `scBudget`, `SrpW`, `SmpW`, `PolyW`, `LInvB`, `PInvB`, `QInvB`, `FInvB`, `ERegsB`

  ## Main results

  * `srpS_eq`, `rp_fit`, `round_le`, `ent_okB`, `rp_okB`, `smp_okB`, `push_okB`
-/

import Rv64mc.Proof.Transcript.SumcheckT
import Rv64mc.Proof.Transcript.SumcheckRoundPolyB
import Rv64mc.Proof.Transcript.SampleB

namespace Rv64mc.Proof.Transcript.SumcheckB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Runtime.AllocB (allocBudget)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (StreamPlaced)
open Rv64mc.Proof.Transcript.SumcheckRoundPolyT (HdrV Blk)
open Rv64mc.Proof.Transcript.SumcheckRoundPolyB (ns srpBudget AllocW getMem_setMem_out)
open Rv64mc.Proof.Transcript.SumcheckT (Out Ctx BaseM FInv ERegs LRegs LInv PInv base_call base_none base_slot
  tr_words n_small shl4 bytes24 hdrV_at eq_elem left_step left_zero left_ne rd_hdr hdr_full push_mem ofNat_step)
open Rv64mc.Gen.Verifier.Transcript.Sumcheck (Link tmpl)

/-- One round polynomial's budget at the count `c` (`SumcheckRoundPolyB.srpBudget`). -/
def srpS (c : Nat) : Nat := ns c + 144 * c + 583

theorem srpS_eq (regs : Reg → Word) (m : MachineState) : srpBudget regs m = srpS (regs .x12).toNat := rfl

/-- `sumcheck`'s budget, from the count (`a4`) and the rounds (`a6`): the challenges' block (`16 n + 7`) and `n`
    round polynomials. -/
def scBudget (regs : Reg → Word) (_m : MachineState) : Nat :=
  16 * (regs .x16).toNat + 7 + (regs .x16).toNat * srpS (regs .x14).toNat

/-- `sumcheck_round_poly` as taken here: `SumcheckRoundPolyB.specB` (its precondition unfolded) with its heap use. -/
def SrpW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need
    (fun regs m => SumcheckRoundPolyT.PreT env regs m ∧ m.getMem (regs .x11) = 0#64 ∧ StreamPlaced env m (regs .x11) ∧
      2 ≤ (regs .x12).toNat ∧ Fits env srpBudget regs m)
    (fun regs m r' m' => SumcheckRoundPolyT.PostT env regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + srpBudget regs m)
    (NextScalar.Out Layouts.ResultVecE.byteSize)

/-- `Sponge::sample` with no abort and its heap use `0` (`BoolB1c.sampleW`, the ground tag unfolded). -/
def SmpW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (SampleT.PreT env)
    (fun r m _ m' => (SpongeT env m' (r .x10) ∧ m'.getMem (r .x10) = 0#64) ∧
      (env.next m').toNat ≤ (env.next m).toNat + 0)
    Sample.Out

/-- `poly_eval`'s safety (`PolyEvalSafeT.polySafe`) with its heap use `0`. -/
def PolyW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (fun regs m => Multilinear.OwnSliceT.OwnSlice env m (regs .x2) (regs .x10) (regs .x11).toNat)
    (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)

/-- The loop's head, `j` rounds done: `LInv`, the count in `s2`, the ground tag `None`'s, `NEXT` within the
    challenges' block and `j` round polynomials. -/
def LInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (j : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  LInv env ret top regs m j R M ∧ R .x18 = regs .x14 ∧ M.getMem (regs .x11) = 0#64 ∧
    (env.next M).toNat ≤ (env.next m).toNat + (16 * (regs .x16).toNat + 7 + j * srpS (regs .x14).toNat)

/-- After the round polynomial: `PInv`, the count in `s2`, `NEXT` within `j + 1` round polynomials. -/
def PInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (j : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  PInv env ret top regs m j R M ∧ R .x18 = regs .x14 ∧
    (env.next M).toNat ≤ (env.next m).toNat + (16 * (regs .x16).toNat + 7 + (j + 1) * srpS (regs .x14).toNat)

/-- After the sample: `PInvB`, the ground tag `None`'s. -/
def QInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (j : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  PInvB env ret top regs m j R M ∧ M.getMem (regs .x11) = 0#64

/-- The final stores' state: `FInv`, the ground tag `None`'s. -/
def FInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  FInv env ret top regs m R M ∧ M.getMem (regs .x11) = 0#64

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- Round `j + 1` of `n` within the budget. -/
theorem rp_fit {j n S a nM nm H : Nat} (hj : j < n) (hn : nM ≤ nm + (a + j * S)) (hf : nm + (a + n * S) ≤ H) :
    nM + S ≤ H :=
  calc nM + S ≤ nm + (a + (j + 1) * S) := by rw [Nat.succ_mul]; omega
    _ ≤ nm + (a + n * S) := Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_right S hj) a) nm
    _ ≤ H := hf

/-- `NEXT` after round `j`'s polynomial. -/
theorem round_le {j S a nM nm n1 : Nat} (hn : nM ≤ nm + (a + j * S)) (h1 : n1 ≤ nM + S) :
    n1 ≤ nm + (a + (j + 1) * S) := by
  rw [Nat.succ_mul]
  omega

/-- The registers after the prologue (instruction 17): `ERegs`, the count. -/
def ERegsB (top : Word) (regs : Reg → Word) (R : Reg → Word) : Prop :=
  ERegs top regs R ∧ R .x14 = regs .x14

set_option rv_sym.heap true in
/-- From the prologue (instruction 17): no rounds (to the final stores, 82), or `alloc(16 a6)` within the budget (its
    null refuted) and the challenges' header into the frame, to the loop's head (54). -/
theorem ent_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA : Nat} (hnA : 160 + needA ≤ need) (hal : AllocW env p L.alloc.idx needA)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hfit : Fits env scBudget regs m)
    (hfin : ∀ R M, FInvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 164, ret, top⟩ :: rest, R, M⟩)
    (hloop : ∀ R M, LInvB env ret top regs m 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 108, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, ERegsB top regs R ∧ BaseM env ret top regs m M ∧ M.getMem (regs .x11) = 0#64 ∧
        (env.next M).toNat ≤ (env.next m).toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 34, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB, hg, hn⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hge : 268435456 ≤ (env.next M).toNat := by have := hW.next_ge; omega
  have hwT := tr_words hC.tO hB.2.1 hB.2.2.2.1 (regs .x11) (.inl rfl)
  have hfit' := hfit
  unfold Fits scBudget at hfit'
  rv_introT hR
  have hlim : env.stackLimit.toNat + 160 ≤ top.toNat := by omega
  have hX := PLift.up hB
  clear hB
  rv_symT hp stop [164, 108] with [hL, hlim] using [hal]
  · have hB := hX.down
    obtain ⟨b1, n1⟩ := base_slot (a := top + 18446744073709551464#64) (v := 0#64) hB hC.tO hlim (by omega)
      (by tn) (by tn)
    obtain ⟨b2, n2⟩ := base_slot (a := top + 18446744073709551472#64) (v := 8#64) b1 hC.tO hlim (by omega)
      (by tn) (by tn)
    obtain ⟨b3, -⟩ := base_slot (a := top + 18446744073709551480#64) (v := 0#64) b2 hC.tO hlim (by omega)
      (by tn) (by tn)
    have hlay := env.layout
    refine hfin _ _ ⟨⟨rfl, b3, ?_⟩, ?_⟩
    · simp (disch := decide) only [SumcheckT.Hdr, getMem_setMem_off, MachineState.getMem_setMem_eq]
      exact ⟨⟨Or.inl rfl, by decide, Nat.le_refl _⟩, hc.symm⟩
    · have hT := hwT
      simp (disch := exact Tactic.ne_of_toNat (by first | (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) | omega))
        only [MachineState.getMem_setMem_ne]
      exact hg
  · rw [SumcheckT.shl4 (n_small hC hc).1]
    have := (n_small hC hc).1
    omega
  · simp only [allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    rw [SumcheckT.shl4 (n_small hC hc).1]
    omega
  · exact absurd (congrArg BitVec.toNat hc) (by simp only [BitVec.toNat_ofNat]; omega)
  · have hB := hX.down
    obtain ⟨hns, -, -⟩ := n_small hC hc_1
    have h16 := SumcheckT.shl4 hns
    obtain ⟨b0, -⟩ := base_none hB hlim hret1_14 hret1_20 hret1_15 keep1_1 keep1_2
    have hn1 := hret1_14.1
    obtain ⟨b1, n1⟩ := base_slot (a := top + 18446744073709551464#64) (v := regs .x16) b0 hC.tO hlim (by omega)
      (by tn) (by tn)
    obtain ⟨b2, n2⟩ := base_slot (a := top + 18446744073709551472#64) (v := r1 .x10) b1 hC.tO hlim (by omega)
      (by tn) (by tn)
    obtain ⟨b3, n3⟩ := base_slot (a := top + 18446744073709551480#64) (v := 0#64) b2 hC.tO hlim (by omega)
      (by tn) (by tn)
    have hpos : 0 < (regs .x16).toNat := by
      rcases Nat.eq_zero_or_pos (regs .x16).toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hc_1
      · exact h
    have hlay := env.layout
    have hsp : (top + 18446744073709551456#64).toNat = top.toNat - 160 := by tn
    have hg1 : m1.getMem (regs .x11) = 0#64 := by
      rw [keep1_2 _ (by rw [hsp]; have := hB.1.1.1; omega)]
      exact hg
    simp only [allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hret1_19
    rw [h16] at hret1_19
    refine hloop _ _ ⟨⟨⟨rfl, rfl, ?_, rfl, rfl, bytes24 hns, rfl⟩, b3, hpos, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, ?tg, ?nx⟩
    case tg =>
      have hT := hwT
      simp (disch := exact Tactic.ne_of_toNat (by first | (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) | omega))
        only [MachineState.getMem_setMem_ne]
      exact hg1
    case nx =>
      rw [n3, n2, n1, Nat.zero_mul, Nat.add_zero]
      omega
    · simp [Tactic.rf]
    all_goals try (simp (disch := decide) only [Tactic.rf, getMem_setMem_off, MachineState.getMem_setMem_eq]; done)
    all_goals simp only [Tactic.rf]
    · omega
    · rw [n3, n2, n1]; omega
    · exact hret1_17

set_option rv_sym.heap true in
/-- The round polynomial (instructions 54 to 61) into the frame (`sp + 0x20`) within round `j + 1`'s budget, then the
    branch on its tag: `Err` (instruction 92) or the sample (66). -/
theorem rp_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needR : Nat} (hnR : 160 + needR ≤ need) (hrp : SrpW env p L.sumcheckRoundPoly.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hw : inWindow (regs .x15) (24 * (regs .x16).toNat) = true) (ha : (regs .x15).toNat % 8 = 0)
    (hfit : Fits env scBudget regs m) (hc2 : 2 ≤ (regs .x14).toNat)
    (hSP : ∀ M, env.Frame top (Out regs m) m M → StreamPlaced env M (regs .x11)) {j : Nat}
    (herr : ∀ R M, R .x2 = top + 18446744073709551456#64 ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 184, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, PInvB env ret top regs m j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 132, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, LInvB env ret top regs m j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 108, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB, hj, h8, h10, h18, hK⟩, hx18, hg, hn⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hsp := hSP M hB.1.1
  have hfit' := hfit
  unfold Fits scBudget at hfit'
  obtain ⟨he1, he2⟩ := eq_elem hw ha hj
  have hR' : LRegs top regs j R ∧ R .x18 = regs .x14 := ⟨hR, hx18⟩
  rv_introT hR'
  have hlim : env.stackLimit.toNat + 160 ≤ top.toNat := by omega
  have htop := hW.top_le
  have hX := PLift.up (And.intro hB (And.intro h8 (And.intro h10 (And.intro h18 hK))))
  clear h8 h10 h18 hK
  rv_symT hp stop [184, 132] with [hL, hlim] using [hrp]
  · exact Or.inl hg
  · rw [srpS_eq]
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    exact rp_fit hj hn hfit'
  all_goals
    obtain ⟨hB, h8, h10, h18, hK⟩ := hX.down
    rw [srpS_eq] at hret1_31
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hret1_31
    have hT1 : TranscriptAtT env m1 (regs .x11) :=
      ⟨⟨hret1_16, hret1_17, hret1_18, hret1_19⟩, hret1_20, hret1_21, hret1_22, hret1_23, hret1_24⟩
    obtain ⟨hB1, rd1⟩ := base_call hB hlim hret1_14 hret1_32 hret1_15 (fun a ha => by
      simp only [NextScalar.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
        Layouts.ResultVecE.byteSize] at ha
      have e : (top + 18446744073709551488#64).toNat = top.toNat - 128 := by tn
      rcases ha with h | h | h
      · rw [e] at h; exact .inl ⟨by omega, by omega⟩
      · exact .inr (.inl h)
      · exact .inr (.inr h)) keep1_1 hT1.1
  · exact herr _ _ ⟨rfl, hB1⟩
  · have hv := hdrV_at 18446744073709551488#64 (hret1_30 hc)
    simp only [BitVec.reduceAdd] at hv
    have hn1 := hret1_14.1
    refine hok _ _ ⟨⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hB1, hj, (rd1 _ (by tn) (by tn)).trans h8,
      (rd1 _ (by tn) (by tn)).trans h10, (rd1 _ (by tn) (by tn)).trans h18, ?_⟩, _, hv.1.mono (Nat.le_refl _),
      hv.2.2⟩, rfl, round_le hn hret1_31⟩
    exact ⟨hK.1, le_trans hK.2.1 hret1_14.1, hK.2.2⟩

set_option rv_sym.heap true in
/-- The challenge's sample (instructions 66 to 68), leaving no ground challenge waiting, then the branch on the
    challenges' vector being full: never (instruction 73, `grow_one`, refuted), so to the push (37). -/
theorem smp_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS : Nat} (hnS : 160 + needS ≤ need) (hsa : SmpW env p L.sample.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hns : 24 * (regs .x16).toNat ≤ 0xc0000000) {j : Nat}
    (hok : ∀ R M, QInvB env ret top regs m j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 74, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, PInvB env ret top regs m j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 132, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨hR, hB, hj, h8, h10, h18, hK⟩, c, hb, hl⟩, hx18, hn⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hsT := hB.2.1.1
  have hoS := hB.2.2.1.sponge
  have hR' : LRegs top regs j R ∧ R .x18 = regs .x14 := ⟨hR, hx18⟩
  rv_introT hR'
  have hlim : env.stackLimit.toNat + 160 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hB (And.intro h10 (And.intro h18 (And.intro hK (And.intro hb hl)))))
  clear h10 h18 hK hb hl hB
  rv_symT hp stop [74, 146] with [hL, hlim] using [hsa]
  · exact hsT.2.2.2
  · obtain ⟨hB, h10, h18, hK, hb, hl⟩ := hX.down
    obtain ⟨hB1, rd1⟩ := base_call hB hlim hret1_14 hret1_22 hret1_15 (fun a ha => by
      simp only [Sample.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at ha
      exact .inr (.inl ha)) keep1_1 ⟨hret1_16, hret1_17, hret1_18, hret1_19⟩
    have hn1 := hret1_14.1
    refine hok _ _ ⟨⟨⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hB1, hj, (rd1 _ (by tn) (by tn)).trans h8,
      (rd1 _ (by tn) (by tn)).trans h10, (rd1 _ (by tn) (by tn)).trans h18,
      ⟨hK.1, le_trans hK.2.1 hn1, hK.2.2⟩⟩, c, hb.mono hn1, hl⟩, rfl, by omega⟩, hret1_20⟩
  · have e := congrArg BitVec.toNat (hc.trans h8)
    rw [BitVec.toNat_ofNat] at e
    omega

set_option rv_sym.heap true in
/-- The challenge pushed (instructions 37 to 42), `poly_eval` of the round polynomial at it (48), then the branch on
    the `eq_factors` left: none (to the final stores, 82) or the next round (54), the ground tag and `NEXT` kept. -/
theorem push_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needP : Nat} (hnP : 160 + needP ≤ need) (hpe : PolyW env p L.polyEval.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hns : 24 * (regs .x16).toNat ≤ 0xc0000000) {j : Nat}
    (hfin : ∀ R M, FInvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 164, ret, top⟩ :: rest, R, M⟩)
    (hloop : ∀ R M, LInvB env ret top regs m (j + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 108, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, QInvB env ret top regs m j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 74, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨⟨hR, hB, hj, h8, h10, h18, hK⟩, c, hb, hl⟩, hx18, hn⟩, hg⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hge : 268435456 ≤ (env.next m).toNat := hW.next_ge
  have hwT := tr_words hC.tO hB.2.1 hB.2.2.2.1 (regs .x11) (.inl rfl)
  obtain ⟨hk1, hk2, hk3⟩ := hK
  have h160 : 160 ≤ top.toNat := by omega
  have e16 : (R .x20 + BitVec.ofNat 64 (16 * j)).toNat = (R .x20).toNat + 16 * j := toNat_add_ofNat (by omega)
  have e8 : (R .x20 + BitVec.ofNat 64 (16 * j) + 8#64).toNat = (R .x20).toNat + 16 * j + 8 := by
    rw [toNat_add_ofNat (by omega), e16]
  have hlay := env.layout
  have hgP : (SumcheckT.PushStores M top (R .x20) j (R .x23) (R .x24) (BitVec.ofNat 64 j + 1#64)).getMem
      (regs .x11) = 0#64 := by
    rw [SumcheckT.PushStores, getMem_setMem_out (lo := (env.next m).toNat) (hi := top.toNat) hwT ⟨by tn, by tn⟩,
      getMem_setMem_out hwT ⟨by rw [e8]; omega, by rw [e8]; omega⟩,
      getMem_setMem_out hwT ⟨by rw [e16]; omega, by rw [e16]; omega⟩]
    exact hg
  have hR' : LRegs top regs j R ∧ R .x18 = regs .x14 := ⟨hR, hx18⟩
  rv_introT hR'
  have hlim : env.stackLimit.toNat + 160 ≤ top.toNat := by omega
  have hsp : (top + 18446744073709551456#64).toNat = top.toNat - 160 := by tn
  have hX := PLift.up (And.intro hB (And.intro h8 (And.intro h10 (And.intro h18 (And.intro hb hl)))))
  clear h8 h10 h18 hb hl hB
  rv_symT hp stop [164, 108] with [hL, hlim] using [hpe]
  all_goals
    obtain ⟨hB, h8, h10, h18, hb, hl⟩ := hX.down
    have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := by omega
    obtain ⟨b3, n3, r8, r10, r18⟩ := push_mem (v0 := R .x23) (v1 := R .x24) (w := BitVec.ofNat 64 j + 1#64)
      hB hC.tO hlim hnx hk1 hk2 hj
  · exact Multilinear.OwnSliceT.OwnSlice.of_bufT (hb.mono (by rw [n3])) hl (by rw [n3]; exact hnM)
  all_goals
    obtain ⟨b4, rd4⟩ := base_none b3 hlim hret1_14 hret1_17 hret1_15 keep1_1 keep1_2
    have hn4 := hret1_14.1
    rw [n3] at hn4
    have hj1 : (BitVec.ofNat 64 j + 1#64) = BitVec.ofNat 64 (j + 1) := (BitVec.ofNat_add j 1).symm
    rw [left_step hj] at hc
  all_goals
    have hg4 : m1.getMem (regs .x11) = 0#64 := by
      rw [keep1_2 _ (by rw [n3, hsp]; have := hB.1.1.1; omega)]
      exact hgP
  · obtain ⟨e8, e10, e18⟩ := rd_hdr h160 rd4
    refine hfin _ _ ⟨⟨rfl, b4, hdr_full (e8.trans (r8.trans h8)) (e10.trans (r10.trans h10))
      (e18.trans (r18.trans hj1)) (left_zero hns hc) hj hns (le_trans hge hk1) (le_trans hk2 hn4) hk3⟩, hg4⟩
  · obtain ⟨e8, e10, e18⟩ := rd_hdr h160 rd4
    refine hloop _ _ ⟨⟨⟨rfl, rfl, ?_, ofNat_step, hj1, left_step hj, rfl⟩, b4, left_ne hc,
      e8.trans (r8.trans h8), e10.trans (r10.trans h10), e18.trans (r18.trans hj1), hk1, le_trans hk2 hn4, hk3⟩,
      rfl, hg4, by omega⟩
    show regs .x15 + BitVec.ofNat 64 (24 * j) + 24#64 = _
    rw [BitVec.add_assoc, ofNat_step]

end Rv64mc.Proof.Transcript.SumcheckB
