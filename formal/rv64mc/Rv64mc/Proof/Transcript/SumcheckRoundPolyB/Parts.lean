/-
  Rv64mc.Proof.Transcript.SumcheckRoundPolyB.Parts

  The parts of `Transcript::sumcheck_round_poly`'s no-abort proof (`SumcheckRoundPolyB`): `SumcheckRoundPolyT.Parts`'
  parts with no stopping set, each callee through its no-abort contract and its heap use, carrying besides
  `SumcheckRoundPolyT.BaseM` the ground tag `None`'s and `NEXT` within a budget since the entry (`BaseB`), the count
  in the registers until `next_scalars`' call, and the result's length after it (`HRegsB`, `CInvB`).

  The budget (`srpBudget`, from the count `c`): `next_scalars`' at a count at most `c` (`ns c`, its `nsBudget`), the
  first coefficients' block (`alloc(16)` or `alloc(32)`, at most `39` with the rounding) and `concat`'s at the two
  lengths, which sum to at most `c` (`ConcatVecEB.cvBudget`, `144 c + 544`).

  ## Main definitions

  * `ns`, `srpBudget`, `NsW`, `N1W`, `AllocW`, `SumW`, `MulW`, `CatW`, `GcB`, `BaseB`, `HRegsB`, `CInvB`, `JInvB`

  ## Main results

  * `ns_mono`, `tag_keep`, `next_le`, `sub_toNat`, `lens_hdrStores`
  * the parts: `pro_okB`, `a_nsB`, `a_asB`, `a_mulB`, `a_catB`, `b_n1B`, `b_nsB`, `b_asB`, `b_catB`, `join_bB`,
    `join_cB`
-/

import Rv64mc.Proof.Transcript.SumcheckRoundPolyT
import Rv64mc.Proof.Transcript.NextScalarsB
import Rv64mc.Proof.Transcript.NextScalarB
import Rv64mc.Proof.Transcript.GrindCheckB
import Rv64mc.Proof.Runtime.ConcatVecEB

namespace Rv64mc.Proof.Transcript.SumcheckRoundPolyB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Runtime.AllocB (allocBudget)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (StreamPlaced)
open Rv64mc.Proof.Transcript.NextScalarsT (Ctx OkVec PostK)
open Rv64mc.Proof.Transcript.SumcheckRoundPolyT (Mem BaseM BRegs ARegs HdrV HRegs Blk CRegs Hdrs HdrStores PRegs
  base_call sponge_keep base_slot hdrV_of_vecT sum_pre heap2 heap4 hdr_stores keep_none frame_not_out)
open Rv64mc.Gen.Verifier.Transcript.Transcript.SumcheckRoundPoly (Link tmpl)

/-- `next_scalars`' budget at a count `c` (`NextScalarsB.nsBudget`). -/
def ns (c : Nat) : Nat := 71 + (48 * c + 151) * c

theorem ns_mono {a b : Nat} (h : a ≤ b) : ns a ≤ ns b := by
  unfold ns
  have := Nat.mul_le_mul (show 48 * a + 151 ≤ 48 * b + 151 by omega) h
  omega

/-- `sumcheck_round_poly`'s budget, from the count (`a2`): `next_scalars`' at the count, the first coefficients'
    block (at most `39`) and `concat`'s at two lengths summing to at most the count (`144 c + 544`). -/
def srpBudget (regs : Reg → Word) (_m : MachineState) : Nat :=
  ns (regs .x12).toNat + 144 * (regs .x12).toNat + 583

/-- `next_scalars` as taken here: `NextScalarsB.specBL` (the ground tag unfolded) with its heap use. -/
def NsW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need
    (fun regs m => NextScalarsT.PreT env regs m ∧ m.getMem (regs .x11) = 0#64 ∧ StreamPlaced env m (regs .x11) ∧
      Fits env NextScalarsB.nsBudget regs m)
    (fun regs m r' m' => ((NextScalarsT.PostT env regs m r' m' ∧ m'.getMem (regs .x11) = 0#64) ∧
      NextScalarsB.LenOk regs m') ∧ (env.next m').toNat ≤ (env.next m).toNat + NextScalarsB.nsBudget regs m)
    (NextScalar.Out Layouts.ResultVecE.byteSize)

/-- `next_scalar` as taken here: `NextScalarB.totalP` (the ground tag unfolded) with its heap use `0`. -/
def N1W (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need
    (fun regs m => (NextScalarT.PreT env regs m ∧ m.getMem (regs .x11) = 0#64) ∧ StreamPlaced env m (regs .x11))
    (fun regs m r' m' => (NextScalarT.PostT env regs m r' m' ∧ m'.getMem (regs .x11) = 0#64) ∧
      (env.next m').toNat ≤ (env.next m).toNat + 0)
    (NextScalar.Out Layouts.ResultE.byteSize)

/-- `alloc` with no abort and its heap use (`BoolB1a.allocW`). -/
abbrev AllocW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
    (fun regs m r' m' => AllocPost env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m)

/-- `E::sum` over a copied slice iterator with its heap use `0`. -/
def SumW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ len, HoldsT env p i need (Field.ESumCopiedSafeT.PreS env len)
    (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)

/-- `E::mul` with its heap use `0`. -/
def MulW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (fun _ _ => True)
    (fun regs m r' m' => Rv64mc.Spec.Field.EMul.Post regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)

/-- `concat` of two vectors with no abort and its heap use (`BoolB1b3.concatVecEW`, `PreB` unfolded). -/
def CatW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (fun regs m => Runtime.ConcatVecET.PreT env regs m ∧ Fits env Runtime.ConcatVecEB.cvBudget regs m)
    (fun regs m r' m' => Runtime.ConcatVecET.PostT env regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + Runtime.ConcatVecEB.cvBudget regs m)
    SretVecOut

/-- `grind_check` with no abort (`GrindCheckB.specB`, the ground tag unfolded). -/
def GcB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (fun regs m => GrindCheckT.PreT env regs m ∧ m.getMem (regs .x10) = 0#64)
    (fun regs m r' m' => GrindCheckT.PostT env regs m r' m' ∧ (regs .x11 = 0#64 → m'.getMem (regs .x10) = 0#64))
    GrindCheck.Out

/-- `BaseM`, the ground tag `None`'s, `NEXT` within `b` bytes of the entry's. -/
def BaseB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (b : Nat) (M : MachineState) : Prop :=
  BaseM env ret top regs m M ∧ M.getMem (regs .x11) = 0#64 ∧ (env.next M).toNat ≤ (env.next m).toNat + b

/-- `HRegs`, the result's length (`s10`) and `k` at most the count. -/
def HRegsB (env : Env) (top : Word) (regs : Reg → Word) (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  HRegs env top regs R M ∧ (R .x26).toNat + k ≤ (regs .x12).toNat

/-- At `concat`'s call: `CRegs`, `BaseB` within `next_scalars`' and the block's budgets, the two headers, their
    lengths summing to at most the count. -/
def CInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  CRegs top regs R ∧ BaseB env ret top regs m (ns (regs .x12).toNat + 39) M ∧ Hdrs env top M ∧
    (M.getMem (top + 18446744073709551480#64)).toNat + (M.getMem (top + 18446744073709551504#64)).toNat ≤
      (regs .x12).toNat

/-- After `concat` (instructions 117 and 122): `BRegs`, `BaseM`, the ground tag `None`'s, the polynomial at `sp`. -/
def JInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  BRegs top regs R ∧ BaseM env ret top regs m M ∧ M.getMem (regs .x11) = 0#64 ∧
    VecT env M (top + 18446744073709551440#64) 16

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **The ground tag kept by a call writing no word of the transcript**, which the caller owns. -/
theorem tag_keep {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {out' : Word → Prop}
    (hB : BaseM env ret top regs m M) (hlim : env.stackLimit.toNat + 176 ≤ top.toNat)
    (hk : ∀ a : Word, a.toNat < (env.next M).toNat ∨ (top + 18446744073709551440#64).toNat ≤ a.toNat →
      ¬ out' a → X.getMem a = M.getMem a)
    (hout : ∀ a, out' a → top.toNat - 176 ≤ a.toNat ∧ a.toNat + 104 < top.toNat) :
    X.getMem (regs .x11) = M.getMem (regs .x11) := by
  obtain ⟨hM, hT, hO, -⟩ := hB
  have hlay := env.layout
  have hnM := hM.1.2.1
  have hsp : (top + 18446744073709551440#64).toNat = top.toNat - 176 := by tn
  have hlT := hT.2.1.lt
  have hO1 := hO.1.1
  simp only [Layouts.Transcript.byteSize] at hO1 hlT
  exact hk _ (by omega) fun h => by have := hout _ h; omega

theorem ns_eq (regs : Reg → Word) (m : MachineState) : NextScalarsB.nsBudget regs m = ns (regs .x12).toNat := rfl

/-- A word minus `k`, at most its value, as a number. -/
theorem sub_toNat {x : Word} {c k : Nat} (hc : c + k = 2 ^ 64) (hk : k ≤ x.toNat) :
    (x + BitVec.ofNat 64 c).toNat = x.toNat - k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have := x.isLt
  omega

/-- The two headers' lengths after their stores: `k` and `l`. -/
theorem lens_hdrStores {M : MachineState} {top k b c q l : Word} :
    (HdrStores M top k b c q l).getMem (top + 18446744073709551480#64) = k ∧
      (HdrStores M top k b c q l).getMem (top + 18446744073709551504#64) = l := by
  unfold HdrStores
  simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq, and_self]

/-- `NEXT` across the headers' stores into the frame. -/
theorem next_hdrStores {env : Env} {M : MachineState} {top k b c q l : Word}
    (hlim : env.stackLimit.toNat + 176 ≤ top.toNat) : env.next (HdrStores M top k b c q l) = env.next M := by
  have hlay := env.layout
  unfold HdrStores
  iterate 6 rw [Env.next_setMem_stack (by tn)]

/-- A word below `lo` or from `hi` on read through a store into `[lo, hi)`. -/
theorem getMem_setMem_out {M : MachineState} {a T v : Word} {lo hi : Nat}
    (hT : T.toNat + 8 ≤ lo ∨ hi ≤ T.toNat) (ha : lo ≤ a.toNat ∧ a.toNat + 8 ≤ hi) :
    (M.setMem a v).getMem T = M.getMem T :=
  MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))

/-- `concat`'s budget within what is left of `srpBudget`. -/
theorem cat_fit {x y nM nm c n H : Nat} (hl : x + y ≤ c) (hn : nM ≤ nm + (n + 39))
    (hf : nm + (n + 144 * c + 583) ≤ H) : nM + (144 * (x + y) + 544) ≤ H :=
  calc nM + (144 * (x + y) + 544) ≤ nm + (n + 39) + (144 * c + 544) :=
        Nat.add_le_add hn (Nat.add_le_add_right (Nat.mul_le_mul_left 144 hl) 544)
    _ = nm + (n + 144 * c + 583) := by omega
    _ ≤ H := hf

set_option rv_sym.heap true in
/-- `next_scalars(count - 1)` into the frame (instruction 28), then the branch on its tag: `Err` (instruction 132)
    or the allocation (34). -/
theorem a_nsB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN : Nat} (hnN : 176 + needN ≤ need) (hns : NsW env p L.nextScalars.idx needN)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hfit : Fits env srpBudget regs m) (hc2 : 2 ≤ (regs .x12).toNat)
    (hSP : ∀ M, env.Frame top (NextScalar.Out Layouts.ResultVecE.byteSize regs m) m M → StreamPlaced env M (regs .x11))
    (herr : ∀ R M, BRegs top regs R ∧ R .x10 = 18446744073709551615#64 ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 264, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, HRegsB env top regs 1 R M ∧ BaseB env ret top regs m (ns (regs .x12).toNat) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 68, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, (ARegs top regs R ∧ R .x12 = regs .x12 + 18446744073709551615#64) ∧ BaseB env ret top regs m 0 M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 54, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB, hg, hn⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hsp := hSP M hB.1.1
  have hfit' := hfit
  unfold Fits srpBudget at hfit'
  have e12 : (regs .x12 + 18446744073709551615#64).toNat = (regs .x12).toNat - 1 := sub_toNat (by norm_num) (by omega)
  have hmono := ns_mono (show (regs .x12).toNat - 1 ≤ (regs .x12).toNat by omega)
  rv_introT hR
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  rv_symT hp stop [68, 264] with [hL, hlim] using [hns]
  · exact Or.inl hg
  · unfold Fits
    rw [ns_eq]
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    rw [e12]
    omega
  all_goals
    rw [ns_eq] at hret1_33
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hret1_33
    rw [e12] at hret1_33
    obtain ⟨hB1, -⟩ := base_call hB hlim hret1_14 hret1_34 hret1_15 (fun a ha => by
      simp only [NextScalar.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
        Layouts.ResultVecE.byteSize] at ha
      have e : (top + 18446744073709551464#64).toNat = top.toNat - 152 := by tn
      rcases ha with h | h | h
      · rw [e] at h; exact .inl ⟨by omega, by omega⟩
      · exact .inr (.inl h)
      · exact .inr (.inr h)) keep1_1 ⟨hret1_16, hret1_17, hret1_18, hret1_19⟩
  · exact herr _ _ ⟨⟨rfl, rfl, rfl⟩, rfl, hB1⟩
  · refine hok _ _ ⟨⟨⟨⟨rfl, rfl, rfl⟩, hdrV_of_vecT (hret1_30 hc)⟩, ?_⟩, hB1, hret1_31, by omega⟩
    have h := hret1_32 hc
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h
    rw [e12] at h
    simp only [Tactic.rf]
    omega

set_option rv_sym.heap true in
/-- `next_scalar` into the frame (instruction 69), then the branch on its tag: `Err` (instruction 74) or
    `next_scalars(count - 2)` (79). -/
theorem b_n1B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS : Nat} (hnS : 176 + needS ≤ need) (hn1 : N1W env p L.nextScalar.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hSP : ∀ M, env.Frame top (NextScalar.Out Layouts.ResultVecE.byteSize regs m) m M → StreamPlaced env M (regs .x11))
    (herr : ∀ R M, BRegs top regs R ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 148, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, (BRegs top regs R ∧ R .x20 = regs .x12) ∧ BaseB env ret top regs m 0 M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 158, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, (ARegs top regs R ∧ R .x20 = regs .x12) ∧ BaseB env ret top regs m 0 M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 136, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB, hg, hn⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hsp := hSP M hB.1.1
  rv_introT hR
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  rv_symT hp stop [148, 158] with [hL, hlim] using [hn1]
  all_goals try exact Or.inl hg
  all_goals
    obtain ⟨hB1, -⟩ := base_call hB hlim hret1_14 hret1_32 hret1_15 (fun a ha => by
      simp only [NextScalar.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
        Layouts.ResultE.byteSize] at ha
      have e : (top + 18446744073709551464#64).toNat = top.toNat - 152 := by tn
      rcases ha with h | h | h
      · rw [e] at h; exact .inl ⟨by omega, by omega⟩
      · exact .inr (.inl h)
      · exact .inr (.inr h)) keep1_1 ⟨hret1_16, hret1_17, hret1_18, hret1_19⟩
  · exact hok _ _ ⟨⟨⟨rfl, rfl, rfl⟩, rfl⟩, hB1, hret1_30, by omega⟩
  · exact herr _ _ ⟨⟨rfl, rfl, rfl⟩, hB1⟩

set_option rv_sym.heap true in
/-- `next_scalars(count - 2)` into the frame (instruction 79), then the branch on its tag: `Err` (instruction 132)
    or the allocation (89). -/
theorem b_nsB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN : Nat} (hnN : 176 + needN ≤ need) (hns : NsW env p L.nextScalars.idx needN)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hfit : Fits env srpBudget regs m) (hc2 : 2 ≤ (regs .x12).toNat)
    (hSP : ∀ M, env.Frame top (NextScalar.Out Layouts.ResultVecE.byteSize regs m) m M → StreamPlaced env M (regs .x11))
    (herr : ∀ R M, BRegs top regs R ∧ R .x10 = 18446744073709551615#64 ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 264, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, HRegsB env top regs 2 R M ∧ BaseB env ret top regs m (ns (regs .x12).toNat) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 178, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, (BRegs top regs R ∧ R .x20 = regs .x12) ∧ BaseB env ret top regs m 0 M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 158, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB, hg, hn⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hsp := hSP M hB.1.1
  have hfit' := hfit
  unfold Fits srpBudget at hfit'
  have e12 : (regs .x12 + 18446744073709551614#64).toNat = (regs .x12).toNat - 2 := sub_toNat (by norm_num) hc2
  have hmono := ns_mono (show (regs .x12).toNat - 2 ≤ (regs .x12).toNat by omega)
  rv_introT hR
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  rv_symT hp stop [178, 264] with [hL, hlim] using [hns]
  · exact Or.inl hg
  · unfold Fits
    rw [ns_eq]
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    rw [e12]
    omega
  all_goals
    rw [ns_eq] at hret1_33
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hret1_33
    rw [e12] at hret1_33
    obtain ⟨hB1, -⟩ := base_call hB hlim hret1_14 hret1_34 hret1_15 (fun a ha => by
      simp only [NextScalar.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
        Layouts.ResultVecE.byteSize] at ha
      have e : (top + 18446744073709551464#64).toNat = top.toNat - 152 := by tn
      rcases ha with h | h | h
      · rw [e] at h; exact .inl ⟨by omega, by omega⟩
      · exact .inr (.inl h)
      · exact .inr (.inr h)) keep1_1 ⟨hret1_16, hret1_17, hret1_18, hret1_19⟩
  · exact herr _ _ ⟨⟨rfl, rfl, rfl⟩, rfl, hB1⟩
  · refine hok _ _ ⟨⟨⟨⟨rfl, rfl, rfl⟩, hdrV_of_vecT (hret1_30 hc)⟩, ?_⟩, hB1, hret1_31, by omega⟩
    have h := hret1_32 hc
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h
    rw [e12] at h
    simp only [Tactic.rf]
    omega

set_option rv_sym.heap true in
/-- `alloc(16)` (instruction 34; the panic on a null pointer refuted), `E::sum` over `next_scalars`' result, to
    `E::mul`'s call (48). -/
theorem a_asB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needE : Nat} (hnA : 176 + needA ≤ need) (hnE : 176 + needE ≤ need)
    (hal : AllocW env p L.alloc.idx needA) (hes : SumW env p L.sumCopiedIterE.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hfit : Fits env srpBudget regs m)
    (hnext : ∀ R M, (HRegsB env top regs 1 R M ∧ Blk env m M (R .x24) 16) ∧
        BaseB env ret top regs m (ns (regs .x12).toNat + 39) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 96, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, HRegsB env top regs 1 R M ∧ BaseB env ret top regs m (ns (regs .x12).toNat) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 68, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨hR, hV⟩, hlen⟩, hB, hg, hn⟩
  have hes' := hes (R .x26)
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hge : 268435456 ≤ (env.next M).toNat := by have := hW.next_ge; omega
  have hfit' := hfit
  unfold Fits srpBudget at hfit'
  rv_introT hR
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hV hB)
  clear hV hB
  rv_symT hp stop [96] with [hL, hlim] using [hal, hes']
  · simp only [allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, BitVec.toNat_ofNat]
    omega
  · exact absurd (congrArg BitVec.toNat hc) (by simp only [BitVec.toNat_ofNat]; omega)
  · exact sum_pre hX.down.1 hret1_14.1 hret1_14.2.1
  obtain ⟨hV, hB⟩ := hX.down
  have hB1 := (base_call hB hlim hret1_14 hret1_20 hret1_15 (fun _ h => h.elim) (fun a h _ => keep1_1 a h)
    (sponge_keep (out' := fun _ => False) hB hlim (fun a h _ => keep1_2 a h) fun _ h => h.elim)).1
  have hg1 := (tag_keep (out' := fun _ => False) hB hlim (fun a h _ => keep1_2 a h) fun _ h => h.elim).trans hg
  have hB3 := (base_call hB1 hlim hret3_14 hret3_17 hret3_15 (fun _ h => h.elim) (fun a h _ => keep3_1 a h)
    (sponge_keep (out' := fun _ => False) hB1 hlim (fun a h _ => keep3_2 a h) fun _ h => h.elim)).1
  have hg3 := (tag_keep (out' := fun _ => False) hB1 hlim (fun a h _ => keep3_2 a h) fun _ h => h.elim).trans hg1
  simp only [allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, BitVec.toNat_ofNat] at hret1_19
  have h3 := hret3_14.1
  refine hnext _ _ ⟨⟨⟨⟨⟨rfl, rfl, rfl⟩, ?_⟩, by simp only [Tactic.rf]; exact hlen⟩, ?_⟩, hB3, hg3, by omega⟩
  · obtain ⟨hb, hc', hl⟩ := hV
    exact ⟨hb.mono (by have := hret1_14.1; omega), hc', hl⟩
  · show Blk env m m3 (r1 .x10) 16
    have := hB.1.1.1
    have := hret1_16
    simp only [BitVec.toNat_ofNat] at hret1_18
    exact ⟨by omega, by omega, hret1_17⟩

set_option rv_sym.heap true in
/-- `alloc(32)` (instruction 89; the panic on a null pointer refuted), `E::sum` over `next_scalars`' result, the
    polynomial's first two coefficients into the block, the two headers into the frame, to `concat`'s call (114). -/
theorem b_asB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needE : Nat} (hnA : 176 + needA ≤ need) (hnE : 176 + needE ≤ need)
    (hal : AllocW env p L.alloc.idx needA) (hes : SumW env p L.sumCopiedIterE.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hfit : Fits env srpBudget regs m)
    (hnext : ∀ R M, CInvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 228, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, HRegsB env top regs 2 R M ∧ BaseB env ret top regs m (ns (regs .x12).toNat) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 178, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨hR, hV⟩, hlen⟩, hB, hg, hn⟩
  have hes' := hes (R .x26)
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hge : 268435456 ≤ (env.next M).toNat := by have := hW.next_ge; omega
  have hge0 : 268435456 ≤ (env.next m).toNat := hW.next_ge
  have hhe := hW.heapEnd_le
  have hfit' := hfit
  unfold Fits srpBudget at hfit'
  have hwT := SumcheckRoundPolyT.tr_words hC.tO hB.2.1 hB.2.2.2 (regs .x11) (.inl rfl)
  rv_introT hR
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hV hB)
  clear hV hB
  rv_symT hp stop [228] with [hL, hlim] using [hal, hes']
  · simp only [allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, BitVec.toNat_ofNat]
    omega
  · exact absurd (congrArg BitVec.toNat hc) (by simp only [BitVec.toNat_ofNat]; omega)
  · exact sum_pre hX.down.1 hret1_14.1 hret1_14.2.1
  obtain ⟨hV, hB⟩ := hX.down
  have hB1 := (base_call hB hlim hret1_14 hret1_20 hret1_15 (fun _ h => h.elim) (fun a h _ => keep1_1 a h)
    (sponge_keep (out' := fun _ => False) hB hlim (fun a h _ => keep1_2 a h) fun _ h => h.elim)).1
  have hg1 := (tag_keep (out' := fun _ => False) hB hlim (fun a h _ => keep1_2 a h) fun _ h => h.elim).trans hg
  have hB3 := (base_call hB1 hlim hret3_14 hret3_17 hret3_15 (fun _ h => h.elim) (fun a h _ => keep3_1 a h)
    (sponge_keep (out' := fun _ => False) hB1 hlim (fun a h _ => keep3_2 a h) fun _ h => h.elim)).1
  have hg3 := (tag_keep (out' := fun _ => False) hB1 hlim (fun a h _ => keep3_2 a h) fun _ h => h.elim).trans hg1
  simp only [allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, BitVec.toNat_ofNat] at hret1_19
  have hn3 := hret3_14.1
  have hn1 := hret1_14.1
  have hnx0 : (env.next m).toNat ≤ env.heapEnd.toNat := by have := hB.1.1.1; omega
  have := hB.1.1.1
  have := hret1_16
  simp only [BitVec.toNat_ofNat] at hret1_18
  have hlay := env.layout
  obtain ⟨hbV, hcV, hlV⟩ := hV
  obtain ⟨hH1, hH2, hH3⟩ := heap4 (v0 := R .x24) (v1 := R .x23) (v2 := r3 .x10 ^^^ R .x19)
    (v3 := r3 .x11 ^^^ R .x18) hB3 hC.tO hlim hge0 ⟨by omega, by omega, hret1_17⟩
  have hS := hdr_stores hH1 hC.tO hlim hW.top_le h16 hnx0 hH2 (by decide)
    ⟨hbV.mono (by rw [hH3]; omega), hcV, hlV⟩
  refine hnext _ _ ⟨⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩, ⟨hS.1, ?tg, ?nx⟩, hS.2, ?ln⟩
  case ln =>
    rw [lens_hdrStores.1, lens_hdrStores.2]
    simp only [BitVec.toNat_ofNat]
    omega
  case nx =>
    rw [next_hdrStores hlim, hH3]
    omega
  case tg =>
    have hT := hwT
    simp (disch := exact Tactic.ne_of_toNat (by first | (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) | omega))
      only [MachineState.getMem_setMem_ne]
    exact hg3

set_option rv_sym.heap true in
/-- `E::mul` (instruction 48), the polynomial's first coefficient into the block, the two headers into the frame,
    to `concat`'s call (63). -/
theorem a_mulB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM : Nat} (hnM : 176 + needM ≤ need) (hmul : MulW env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hnext : ∀ R M, CInvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 126, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, (HRegsB env top regs 1 R M ∧ Blk env m M (R .x24) 16) ∧
        BaseB env ret top regs m (ns (regs .x12).toNat + 39) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 96, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨⟨hR, hV⟩, hlen⟩, hK⟩, hB, hg, hn⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnx := hB.1.1.2.1
  have hge : 268435456 ≤ (env.next m).toNat := hW.next_ge
  have hhe := hW.heapEnd_le
  have hwT := SumcheckRoundPolyT.tr_words hC.tO hB.2.1 hB.2.2.2 (regs .x11) (.inl rfl)
  obtain ⟨hk1, hk2, hk3⟩ := hK
  rv_introT hR
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hV hB)
  clear hV hB
  rv_symT hp stop [126] with [hL, hlim] using [hmul]
  obtain ⟨hV, hB⟩ := hX.down
  have hB1 := (base_call hB hlim hret1_14 hret1_19 hret1_15 (fun _ h => h.elim) (fun a h _ => keep1_1 a h)
    (sponge_keep (out' := fun _ => False) hB hlim (fun a h _ => keep1_2 a h) fun _ h => h.elim)).1
  have hg1 := (tag_keep (out' := fun _ => False) hB hlim (fun a h _ => keep1_2 a h) fun _ h => h.elim).trans hg
  have hn1 := hret1_14.1
  have hnx0 : (env.next m).toNat ≤ env.heapEnd.toNat := by have := hB.1.1.1; omega
  have hlay := env.layout
  obtain ⟨hbV, hcV, hlV⟩ := hV
  obtain ⟨hH1, hH2, hH3⟩ := heap2 (v0 := (Model.eMul (R .x10, R .x11) (R .x12, R .x13)).1 ^^^ R .x19)
    (v1 := (Model.eMul (R .x10, R .x11) (R .x12, R .x13)).2 ^^^ R .x18) hB1 hC.tO hlim hge
    ⟨hk1, by omega, hk3⟩
  have hS := hdr_stores hH1 hC.tO hlim hW.top_le h16 hnx0 hH2 (by decide)
    ⟨hbV.mono (by rw [hH3]; omega), hcV, hlV⟩
  refine hnext _ _ ⟨⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩, ⟨hS.1, ?tg, ?nx⟩, hS.2, ?ln⟩
  case ln =>
    rw [lens_hdrStores.1, lens_hdrStores.2]
    simp only [BitVec.toNat_ofNat]
    omega
  case nx =>
    rw [next_hdrStores hlim, hH3]
    omega
  case tg =>
    have hT := hwT
    simp (disch := exact Tactic.ne_of_toNat (by first | (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) | omega))
      only [MachineState.getMem_setMem_ne]
    exact hg1

set_option rv_sym.heap true in
/-- `concat` of the two headers into the frame (instruction 64), to the join (117). -/
theorem a_catB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC : Nat} (hnC : 176 + needC ≤ need) (hcat : CatW env p L.concat.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hfit : Fits env srpBudget regs m)
    (hnext : ∀ R M, JInvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 234, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, CInvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 126, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, ⟨hB, hg, hn⟩, hH, hlens⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hfit' := hfit
  unfold Fits srpBudget at hfit'
  rv_introT hR
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  obtain ⟨hH1, hH2⟩ := hH
  have hX := PLift.up hB
  clear hB
  have e24 : top + 18446744073709551464#64 + 24#64 = top + 18446744073709551488#64 := by rw [BitVec.add_assoc]; rfl
  have l1 := hH1.2.2
  have l2 := hH2.2.2
  simp only [vecLen, vecCap, Layouts.Vec.len, Layouts.Vec.cap, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd]
    at l1 l2
  rv_symT hp stop [234] with [hL, hlim] using [hcat]
  · rw [e24]; exact hH2.2.1.2.2.1
  · rw [e24]; exact hH2.2.1.2.2.2
  · unfold Fits Runtime.ConcatVecEB.cvBudget
    simp only [vecLen, Layouts.Vec.len, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, BitVec.add_assoc,
      BitVec.reduceAdd]
    exact cat_fit hlens hn hfit'
  have hB := hX.down
  refine hnext _ _ ⟨⟨rfl, rfl, rfl⟩, (base_call hB hlim hret1_14 hret1_25 hret1_15 (fun a ha => .inl (by
      simp only [SretVecOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
        Layouts.Vec.byteSize] at ha
      have e : (top + 18446744073709551440#64).toNat = top.toNat - 176 := by tn
      rw [e] at ha
      exact ⟨by omega, by omega⟩)) keep1_1 (sponge_keep hB hlim keep1_2 fun a ha => by
      simp only [SretVecOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
        Layouts.Vec.byteSize] at ha
      have e : (top + 18446744073709551440#64).toNat = top.toNat - 176 := by tn
      rw [e] at ha
      omega)).1, (tag_keep hB hlim keep1_2 fun a ha => by
      simp only [SretVecOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
        Layouts.Vec.byteSize] at ha
      have e : (top + 18446744073709551440#64).toNat = top.toNat - 176 := by tn
      rw [e] at ha
      omega).trans hg, ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩⟩

set_option rv_sym.heap true in
/-- `concat` of the two headers into the frame (instruction 115), to the join (117). -/
theorem b_catB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC : Nat} (hnC : 176 + needC ≤ need) (hcat : CatW env p L.concat.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hfit : Fits env srpBudget regs m)
    (hnext : ∀ R M, JInvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 234, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, CInvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 228, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, ⟨hB, hg, hn⟩, hH, hlens⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hfit' := hfit
  unfold Fits srpBudget at hfit'
  rv_introT hR
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  obtain ⟨hH1, hH2⟩ := hH
  have hX := PLift.up hB
  clear hB
  have e24 : top + 18446744073709551464#64 + 24#64 = top + 18446744073709551488#64 := by rw [BitVec.add_assoc]; rfl
  have l1 := hH1.2.2
  have l2 := hH2.2.2
  simp only [vecLen, vecCap, Layouts.Vec.len, Layouts.Vec.cap, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd]
    at l1 l2
  rv_symT hp stop [234] with [hL, hlim] using [hcat]
  · rw [e24]; exact hH2.2.1.2.2.1
  · rw [e24]; exact hH2.2.1.2.2.2
  · unfold Fits Runtime.ConcatVecEB.cvBudget
    simp only [vecLen, Layouts.Vec.len, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, BitVec.add_assoc,
      BitVec.reduceAdd]
    exact cat_fit hlens hn hfit'
  have hB := hX.down
  refine hnext _ _ ⟨⟨rfl, rfl, rfl⟩, (base_call hB hlim hret1_14 hret1_25 hret1_15 (fun a ha => .inl (by
      simp only [SretVecOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
        Layouts.Vec.byteSize] at ha
      have e : (top + 18446744073709551440#64).toNat = top.toNat - 176 := by tn
      rw [e] at ha
      exact ⟨by omega, by omega⟩)) keep1_1 (sponge_keep hB hlim keep1_2 fun a ha => by
      simp only [SretVecOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
        Layouts.Vec.byteSize] at ha
      have e : (top + 18446744073709551440#64).toNat = top.toNat - 176 := by tn
      rw [e] at ha
      omega)).1, (tag_keep hB hlim keep1_2 fun a ha => by
      simp only [SretVecOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
        Layouts.Vec.byteSize] at ha
      have e : (top + 18446744073709551440#64).toNat = top.toNat - 176 := by tn
      rw [e] at ha
      omega).trans hg, ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩⟩

set_option rv_sym.heap true in
/-- `grinding_bits` (instructions 117 to 121), to `grind_check`'s arguments (122). -/
theorem join_bB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needB : Nat} (hnB : 176 + needB ≤ need)
    (hgb : GrindingBitsT.specT env p L.grindingBits.idx needB)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hnext : ∀ R M, JInvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 244, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, JInvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 234, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB, hg, hV⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  rv_introT hR
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hV hB)
  clear hV hB
  rv_symT hp stop [244] with [hL, hlim] using [hgb]
  obtain ⟨hV, hB⟩ := hX.down
  exact hnext _ _ ⟨⟨rfl, rfl, rfl⟩, (keep_none hB hV hlim hret1_14 hret1_17 hret1_15 keep1_1 keep1_2).1,
    (tag_keep (out' := fun _ => False) hB hlim (fun a h _ => keep1_2 a h) fun _ h => h.elim).trans hg,
    (keep_none hB hV hlim hret1_14 hret1_17 hret1_15 keep1_1 keep1_2).2⟩

set_option rv_sym.heap true in
/-- `grind_check` (instructions 122 to 125), then the branch on its result: `Err` (instruction 128) or `Ok`
    (136). -/
theorem join_cB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needG : Nat} (hnG : 176 + needG ≤ need) (hgc : GcB env p L.grindCheck.idx needG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (herr : ∀ R M, BRegs top regs R ∧ R .x12 = 18446744073709551615#64 ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 256, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, BRegs top regs R ∧ BaseM env ret top regs m M ∧
      VecT env M (top + 18446744073709551440#64) 16 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 272, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, JInvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 244, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB, hg, hV⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  rv_introT hR
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  have hX := PLift.up hV
  clear hV
  rv_symT hp stop [256, 272] with [hL, hlim] using [hgc]
  all_goals try (obtain ⟨-, ⟨⟨_, _, _, _⟩, _, _, _, _, _⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩, -⟩ := hB
                 assumption)
  all_goals
    have hT1 : TranscriptAtT env m1 (regs .x11) :=
      ⟨⟨hret1_16, hret1_17, hret1_18, hret1_19⟩, hret1_20, hret1_21, hret1_22, hret1_23, hret1_24⟩
    obtain ⟨hB1, rd1⟩ := base_call hB hlim hret1_14 hret1_31 hret1_15 (fun a ha => by
      simp only [GrindCheck.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at ha
      exact Or.inr ha) keep1_1 hT1.1
    have hsp : (top + 18446744073709551440#64).toNat = top.toNat - 176 := by tn
    have hV1 := Layout.FormReprT.vecT_keep hX.down hret1_14.1 fun b h1 h2 =>
      rd1 b (by omega) (frame_not_out hB hlim (by omega) (by omega))
  · exact hok _ _ ⟨⟨rfl, rfl, rfl⟩, hB1, hV1⟩
  · exact herr _ _ ⟨⟨rfl, rfl, rfl⟩, rfl, hB1⟩

/-- The registers after the prologue's stores (instruction 14): `PRegs`, the count. -/
def PRegsB (top : Word) (regs : Reg → Word) (R : Reg → Word) : Prop :=
  PRegs top regs R ∧ R .x12 = regs .x12

set_option rv_sym.heap true in
/-- From the prologue's stores (instruction 14) to the first call: `next_scalars(count - 1)` (instruction 28) where
    the `Option<E>` is `Some`, `next_scalar` (instruction 69) where it is `None`, the count in `a2` or `s4`. -/
theorem pro_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 176 ≤ need)
    (hal : top.toNat % 16 = 0) (hw : inWindow (regs .x15) 24 = true)
    (ha : (regs .x15).toNat % 8 = 0)
    (hA : ∀ R M, (ARegs top regs R ∧ R .x12 = regs .x12 + 18446744073709551615#64) ∧ BaseB env ret top regs m 0 M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 54, ret, top⟩ :: rest, R, M⟩)
    (hB : ∀ R M, (ARegs top regs R ∧ R .x20 = regs .x12) ∧ BaseB env ret top regs m 0 M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 136, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, PRegsB top regs R ∧ BaseB env ret top regs m 0 M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 28, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB0⟩
  have hc0 := hB0.1.1.2.1
  have hn0 := hB0.1.1.1.1
  have hs0 := hB0.1.1.2.2.1
  rv_introT hR
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  have hw' := inWindow_iff.1 hw
  clear hw
  have hX := PLift.up hB0
  clear hB0
  rv_symT hp stop [54, 136] with [hlim]
  · exact hB _ _ ⟨⟨⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩, rfl⟩, hX.down⟩
  · exact hA _ _ ⟨⟨⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩, rfl⟩, hX.down⟩

end Rv64mc.Proof.Transcript.SumcheckRoundPolyB
