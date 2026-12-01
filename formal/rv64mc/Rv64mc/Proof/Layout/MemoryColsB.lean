/-
  Rv64mc.Proof.Layout.MemoryColsB

  `Flushes::memory_cols` (196) never aborts where the heap at entry holds `mcBudget`: its functional contract
  (`MemoryColsF.SpecF`) with no stopping set, under `Fits`. The budget is `218` for the `constant`s and `col`s on
  the longer path (two of each, `47` and `62`) and `memory`'s `memBudget` at its call over the Model's limbs
  (`valsM cols`), whose `pairBudget` is read at entry (`self`'s capacities kept above the stack top).

  The proof is `MemoryColsF.totalF`'s run, `constant` by `ConstBF`, `col` by `ColBF` and `memory` by `MemoryB`'s
  contract with its heap use (`MPreB`, `MPostB`).

  ## Main definitions

  * `mcBudget`, `PreB`, `SpecB`, `MPreB`, `MPostB`

  ## Main results

  * `next_finA`, `next_finB`, `mc_fits`, `total`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Layout.MemoryColsF
import Rv64mc.Proof.Layout.MemoryB

namespace Rv64mc.Proof.Layout.MemoryColsB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Layout.FormReprT (FormT vecT_lt)
open Rv64mc.Proof.Layout.PairT (FlushesT OutT)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub fkeep)
open Rv64mc.Proof.Layout.FormInKeep (formIn_move formIn_keep)
open Rv64mc.Proof.Layout.AddScaledVals (formIn_mono)
open Rv64mc.Proof.Layout.ConcatFormF (SliceV formIn_lo)
open Rv64mc.Proof.Layout.PairW (FlushesIn)
open Rv64mc.Proof.Layout.StateDerivedF (flushesIn_keep)
open Rv64mc.Proof.Layout.LayoutLimbB (ColBF ConstBF)
open Rv64mc.Proof.Layout.MemoryColsT
open Rv64mc.Proof.Layout.MemoryColsF
open Rv64mc.Gen.Verifier.Layout.Flushes.MemoryCols (Link tmpl)
open LeanVM.Protocol.Verifier (Form Flushes)

/-- **The heap `memory_cols` may use**: two `constant`s and two `col`s, and `memory`'s at its call. -/
def mcBudget (addr : Form) (c : Nat) (cols : List Word) (regs : Reg → Word) (m : MachineState) : Nat :=
  218 + MemoryB.memBudget addr c (valsM cols) regs m

/-- **The precondition with no abort**: `PreF`, and the heap at entry holding `mcBudget`. -/
def PreB (env : Env) (fl : Flushes) (addr : Form) (c : Nat) (cols : List Word) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  PreF env fl addr c cols regs m ∧ Fits env (mcBudget addr c cols) regs m

/-- **`Flushes::memory_cols` with no abort**, returning `Model.FlushesRust.memoryCols`. -/
def SpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ fl addr c cols, HoldsT env p i need (PreB env fl addr c cols) (PostF env fl addr cols) OutT

variable {env : Env}

/-- `memory`'s precondition with no abort, sealed so that the executor leaves it as one goal. -/
@[irreducible] def MPreB (env : Env) (fl : Flushes) (addr : Form) (c : Nat) (vals : List Form) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  MemoryB.PreB env fl addr c vals regs m

/-- `memory`'s functional postcondition and its heap use, sealed so that the executor keeps it as one hypothesis. -/
@[irreducible] def MPostB (env : Env) (fl : Flushes) (addr : Form) (c : Nat) (vals : List Form) (regs : Reg → Word)
    (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  MemoryF.PostF env fl addr vals regs m r' m' ∧
    (env.next m').toNat ≤ (env.next m).toNat + MemoryB.memBudget addr c vals regs m

/-- The precondition with no abort, sealed so that the executor keeps it as one hypothesis. -/
@[irreducible] def PreBS (env : Env) (fl : Flushes) (addr : Form) (c : Nat) (cols : List Word) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  PreB env fl addr c cols regs m

theorem preBS_eq {fl : Flushes} {addr : Form} {c : Nat} {cols : List Word} :
    PreBS env fl addr c cols = PreB env fl addr c cols := by unfold PreBS; rfl

theorem mPostB_F {fl : Flushes} {addr : Form} {c : Nat} {vals : List Form} {regs r' : Reg → Word}
    {m m' : MachineState} (h : MPostB env fl addr c vals regs m r' m') : MPostF env fl addr vals regs m r' m' := by
  unfold MPostB at h; unfold MPostF; exact h.1

theorem mPreB_of {fl : Flushes} {addr : Form} {c : Nat} {vals : List Form} {regs : Reg → Word} {m : MachineState}
    (h : MPreF env fl addr c vals regs m) (hf : Fits env (MemoryB.memBudget addr c vals) regs m) :
    MPreB env fl addr c vals regs m := by
  unfold MPreF at h; unfold MPreB MemoryB.PreB; exact ⟨h, hf⟩

/-- `finA`'s stores keep `NEXT`. -/
theorem next_finA {M6 M2 : MachineState} {top : Word} (hlim : env.stackLimit.toNat + 208 ≤ top.toNat) :
    env.next (finA M6 M2 top) = env.next M6 := by
  have t64 := top_sub (top := top) (c := 18446744073709551552#64) (k := 64) rfl (by omega)
  have t72 := top_sub (top := top) (c := 18446744073709551544#64) (k := 72) rfl (by omega)
  have t80 := top_sub (top := top) (c := 18446744073709551536#64) (k := 80) rfl (by omega)
  have t88 := top_sub (top := top) (c := 18446744073709551528#64) (k := 88) rfl (by omega)
  have t96 := top_sub (top := top) (c := 18446744073709551520#64) (k := 96) rfl (by omega)
  have t112 := top_sub (top := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
  have t168 := top_sub (top := top) (c := 18446744073709551448#64) (k := 168) rfl (by omega)
  have t176 := top_sub (top := top) (c := 18446744073709551440#64) (k := 176) rfl (by omega)
  have t184 := top_sub (top := top) (c := 18446744073709551432#64) (k := 184) rfl (by omega)
  have t192 := top_sub (top := top) (c := 18446744073709551424#64) (k := 192) rfl (by omega)
  have t200 := top_sub (top := top) (c := 18446744073709551416#64) (k := 200) rfl (by omega)
  have t208 := top_sub (top := top) (c := 18446744073709551408#64) (k := 208) rfl (by omega)
  unfold finA
  repeat rw [Env.next_setMem_stack (by omega)]

/-- `finB`'s stores keep `NEXT`. -/
theorem next_finB {M3 M2 : MachineState} {top : Word} (hlim : env.stackLimit.toNat + 208 ≤ top.toNat) :
    env.next (finB M3 M2 top) = env.next M3 := by
  have t64 := top_sub (top := top) (c := 18446744073709551552#64) (k := 64) rfl (by omega)
  have t72 := top_sub (top := top) (c := 18446744073709551544#64) (k := 72) rfl (by omega)
  have t80 := top_sub (top := top) (c := 18446744073709551536#64) (k := 80) rfl (by omega)
  have t88 := top_sub (top := top) (c := 18446744073709551528#64) (k := 88) rfl (by omega)
  have t96 := top_sub (top := top) (c := 18446744073709551520#64) (k := 96) rfl (by omega)
  have t112 := top_sub (top := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
  have t168 := top_sub (top := top) (c := 18446744073709551448#64) (k := 168) rfl (by omega)
  have t176 := top_sub (top := top) (c := 18446744073709551440#64) (k := 176) rfl (by omega)
  have t184 := top_sub (top := top) (c := 18446744073709551432#64) (k := 184) rfl (by omega)
  have t192 := top_sub (top := top) (c := 18446744073709551424#64) (k := 192) rfl (by omega)
  have t200 := top_sub (top := top) (c := 18446744073709551416#64) (k := 200) rfl (by omega)
  have t208 := top_sub (top := top) (c := 18446744073709551408#64) (k := 208) rfl (by omega)
  unfold finB
  repeat rw [Env.next_setMem_stack (by omega)]

/-- **`memory`'s `Fits` at its call**, from `mcBudget` at entry: `NEXT` at most `218` higher, `self`'s capacities
    kept above the stack top. -/
theorem mc_fits {addr : Form} {c : Nat} {cols : List Word} {m M : MachineState} {top : Word} {regs R : Reg → Word}
    (hP : PreT env regs m) (h2 : regs .x2 = top) (hlim : env.stackLimit.toNat + 208 ≤ top.toNat)
    (hF : env.Frame top Tactic.F m M) (hfit : Fits env (mcBudget addr c cols) regs m)
    (hn : (env.next M).toNat ≤ (env.next m).toNat + 218) (r10 : R .x10 = regs .x10) :
    Fits env (MemoryB.memBudget addr c (valsM cols)) R M := by
  obtain ⟨⟨hV1, -, ⟨ha1, -⟩, -⟩, -⟩ := hP
  rw [h2] at ha1
  have hlt := vecT_lt hV1
  have kM := ConcatFormT.keepM (by omega) hF
  have e24 : (regs .x10 + 24#64).toNat = (regs .x10).toNat + 24 := toNat_add_ofNat (by omega)
  have w0 := kM (regs .x10) (.inr (by omega))
  have w24 := kM (regs .x10 + 24#64) (.inr (by omega))
  have e : PairB.pairBudget R M = PairB.pairBudget regs m := by
    unfold PairB.pairBudget; rw [r10, w24, w0]
  unfold Fits mcBudget MemoryB.memBudget at hfit
  unfold Fits MemoryB.memBudget
  omega

set_option rv_sym.heap true in
/-- **`Flushes::memory_cols` never aborts** where the heap holds `mcBudget`, and returns
    `Model.FlushesRust.memoryCols`. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC needM : Nat} (hnK : 208 + Constant.need ≤ need) (hnC : 208 + needC ≤ need)
    (hnM : 208 + needM ≤ need)
    (hconst : ConstBF env p L.constant.idx) (hcol : ColBF env p L.col.idx needC)
    (hmem : ∀ fl addr c vals, HoldsT env p L.memory.idx needM (MemoryB.PreB env fl addr c vals)
      (fun regs m r' m' => MemoryF.PostF env fl addr vals regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + MemoryB.memBudget addr c vals regs m) OutT) :
    SpecB env p i need := by
  intro fl addr c cols
  have hmem' : HoldsT env p L.memory.idx needM (MPreB env fl addr c (valsM cols)) (MPostB env fl addr c (valsM cols))
      OutT := by
    unfold MPreB MPostB; exact hmem _ _ _ _
  suffices h : HoldsT env p i need (PreBS env fl addr c cols) (PostF env fl addr cols) OutT by
    rwa [preBS_eq] at h
  rv_autoT hp with [hL, hnK, hnC, hnM] using [hconst (Model.ofLimbsW (0#64, 0#64)), hcol, hmem']
  all_goals
    have hPB : PreB env fl addr c cols regs m := by rw [← preBS_eq]; exact hpre_6
    have hP0 := hPB.1
    have hP := hP0.1
    have hfit := hPB.2
    have hfit' := hfit
    unfold Fits mcBudget at hfit'
    have hlay := env.layout
    have hlim : env.stackLimit.toNat + 208 ≤ top.toNat := by omega
    have hc1 : 1 ≤ (regs .x14).toNat := hP.2.2.2.2.2.1
    have hcw := hP.2.2.2.2.2.2.1
    have hca : (regs .x13).toNat % 8 = 0 := hP.2.2.2.2.2.2.2
    rw [inWindow_iff] at hcw
  all_goals try (rw [inWindow_iff]; omega)
  all_goals try omega
  all_goals try
    have x8 : (regs .x13 + 8#64).toNat = (regs .x13).toNat + 8 := toNat_add_ofNat (by omega)
    have one : (1#64).toNat = 1 := rfl
    rw [BitVec.lt_def, one] at hc
    first
      | (rw [inWindow_iff, x8]; omega)
      | (rw [x8]; omega)
  all_goals try (simp only [TermB.termBudget]; omega)
  all_goals try (simp only [ColB.colBudget]; omega)
  all_goals
    obtain ⟨F2, S2, G0⟩ := at2 hpre_8 hpre_7 hlim (saved_frame (ret := ret) (regs := regs) hpre_5 hlim)
      hret1_14 rfl hret2_14 hret2_16 ⟨hret2_17, hret2_18⟩ rfl
    have hF1 := frame1 hpre_8 hlim (saved_frame (ret := ret) (regs := regs) hpre_5 hlim) hret1_14 rfl
    have hl : (regs .x14).toNat = cols.length := hP0.2.2.2.2.2.1
    have hO : ColsKept env m top (regs .x13) (8 * cols.length) := by rw [← hpre_2]; exact hP0.2.2.2.2.2.2
    have hw := hP0.2.2.2.2.1
    have hw0 : m1.getMem (regs .x13) = cols[0]'(by omega) := by
      have := col_word (k := 0) (by omega) hF1 hO hw (by omega); simpa using this
    have e0 : FormIn (env.next m1) (env.next m2) m2 (top + 18446744073709551536#64)
        (Model.colRust (cols[0]'(by omega)).toNat 0) := by
      have h := (hret2_16 : FormIn (env.next m1) (env.next m2) m2 (top + 18446744073709551536#64)
        (Model.colRust (m1.getMem (regs .x13)).toNat (0#64).toNat))
      rw [hw0] at h; exact h
  all_goals first
    | (obtain ⟨F3, S3, G1, n23, k32⟩ := at3 hpre_8 hpre_7 hlim F2 S2 hret3_14 rfl hret3_16 ⟨hret3_17, hret3_18⟩
       obtain ⟨FB, SB, PB⟩ := finB_ok hP hpre_2 hpre_8 hpre_7 hlim F3 S3 G0 G1 n23 k32
       first
         | (refine mPreB_of ?_ (mc_fits hP hpre_2 hlim FB hfit (by
              have h1 := next_finB (M3 := m3) (M2 := m2) hlim
              have := congrArg BitVec.toNat h1
              unfold finB at h1
              have := congrArg BitVec.toNat h1
              omega) rfl)
            unfold MPreF MemoryF.PreF
            have hlen : cols.length = 1 := by
              rw [BitVec.le_def] at hc; have : (1#64).toNat = 1 := rfl; omega
            have e1 : FormIn (env.next m2) (env.next m3) m3 (top + 18446744073709551408#64) (Model.constantRust 0) := by
              have h := (hret3_16 : FormIn (env.next m2) (env.next m3) m3 (top + 18446744073709551408#64)
                (Model.constantRust (Model.ofLimbsW (0#64, 0#64))))
              rw [ofLimbsW_zero] at h; exact h
            obtain ⟨v1, v2⟩ := mvals hP hpre_2 hpre_8 hlim FB hP0.2.1 hP0.2.2.1
            refine ⟨PB _ rfl rfl rfl rfl, v1, v2, hP0.2.2.2.1, ?_⟩
            rw [valsM_one hlen]
            exact finB_vals hlim F3.2.1 n23 k32 e0 e1)
         | (obtain ⟨k4, F4, hPost⟩ := post hP hpre_2 hpre_8 hlim FB hret4_14 (mPostF_post (mPostB_F hret4_16)) rfl
            obtain ⟨s8, s16, s24, s32, s40, s48, s56⟩ := saved_read (ret := ret) (regs := regs) hlim
              fun x l1 l2 => (k4 x l1 l2).trans (SB x l1 l2)
            first
              | exact s8
              | exact ⟨⟨rfl, s16, s24, s32, s40, s48, s56, rfl, rfl, rfl, rfl, rfl, rfl⟩, F4, hret4_15, hPost _,
                by have h := mPostF_flushes (mPostB_F hret4_16) rfl; unfold valsM at h; exact h⟩))
    | (obtain ⟨F5, S5, -, n25, k52⟩ := at3 hpre_8 hpre_7 hlim F2 S2 hret5_14 rfl hret5_16 ⟨hret5_17, hret5_18⟩
       obtain ⟨F6, S6, G1, n26, k62⟩ := at6 hpre_8 hpre_7 hlim F5 S5 n25 k52 hret6_14 rfl hret6_16
         ⟨hret6_17, hret6_18⟩
       obtain ⟨FA, SA, PA⟩ := finA_ok hP hpre_2 hpre_8 hpre_7 hlim F6 S6 G0 G1 n26 k62
       first
         | (refine mPreB_of ?_ (mc_fits hP hpre_2 hlim FA hfit (by
              have h1 := next_finA (M6 := m6) (M2 := m2) hlim
              have := congrArg BitVec.toNat h1
              unfold finA at h1
              have := congrArg BitVec.toNat h1
              omega) rfl)
            unfold MPreF MemoryF.PreF
            have hlen : 2 ≤ cols.length := by
              rw [BitVec.lt_def] at hc; have : (1#64).toNat = 1 := rfl; omega
            have hw1 : m5.getMem (regs .x13 + 8#64) = cols[1]'(by omega) := by
              have := col_word (k := 1) (by omega) F5 hO hw (by omega); simpa using this
            have e1 : FormIn (env.next m5) (env.next m6) m6 (top + 18446744073709551536#64)
                (Model.colRust (cols[1]'(by omega)).toNat 0) := by
              have h := (hret6_16 : FormIn (env.next m5) (env.next m6) m6 (top + 18446744073709551536#64)
                (Model.colRust (m5.getMem (regs .x13 + 8#64)).toNat (0#64).toNat))
              rw [hw1] at h; exact h
            obtain ⟨v1, v2⟩ := mvals hP hpre_2 hpre_8 hlim FA hP0.2.1 hP0.2.2.1
            refine ⟨PA _ rfl rfl rfl rfl, v1, v2, hP0.2.2.2.1, ?_⟩
            rw [valsM_two hlen]
            exact finA_vals hlim F6.2.1 n26 k62 e0 e1)
         | (obtain ⟨k7, F7, hPost⟩ := post hP hpre_2 hpre_8 hlim FA hret7_14 (mPostF_post (mPostB_F hret7_16)) rfl
            obtain ⟨s8, s16, s24, s32, s40, s48, s56⟩ := saved_read (ret := ret) (regs := regs) hlim
              fun x l1 l2 => (k7 x l1 l2).trans (SA x l1 l2)
            first
              | exact s8
              | exact ⟨⟨rfl, s16, s24, s32, s40, s48, s56, rfl, rfl, rfl, rfl, rfl, rfl⟩, F7, hret7_15, hPost _,
                by have h := mPostF_flushes (mPostB_F hret7_16) rfl; unfold valsM at h; exact h⟩))

/-! ## The heap use -/

section Lower

/-- **`PreB` at the heap end `NEXT + mcBudget`**: `self`'s headers and `address` on the stack, every buffer below
    `NEXT`; `columns` kept at a lower heap end too (`ColsKept`'s static data start at or above it). -/
theorem preB_lower {fl : Flushes} {addr : Form} {c : Nat} {cols : List Word} {need : Nat} {ret top : Word}
    {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env fl addr c cols) ret top regs m)
    (hle : (env.next m).toNat + mcBudget addr c cols regs m = hE.toNat) :
    PreB (env.lowerHeap hE) fl addr c cols regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨⟨⟨hv1, hv2, hso, hba⟩, hal, hFF, hso11, hF11, hrest⟩, hFl, hA, hc, hW, hl, hK⟩,
    hf⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  have hso1 := hso.1
  have hso2 := hso.2
  have h11 := hso11.1
  rw [ht] at hso1 h11
  refine ⟨⟨⟨⟨Runtime.WinB.VecT.lower hv1 (.inr (by omega)) hn hge,
    Runtime.WinB.VecT.lower hv2 (.inr (by
      have := vecT_lt hv1; rw [toNat_add_ofNat (by omega)]; omega)) hn hge, hso, hba⟩, hal,
    StateDerivedB.flushesFormT_lower hFF (by omega) hso2 hn hge, hso11,
    AddScaledLowerB.formT_lower hF11 (.inr (by omega)) hn hge, hrest⟩, hFl, hA, hc, hW, hl, ?_⟩, ?_⟩
  · have := env.lowerHeap_heapEnd_le hE
    unfold ColsKept at hK ⊢
    rcases hK with h | h | ⟨h1, h2⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨by omega, h2⟩)
  · unfold Fits
    rw [Env.lowerHeap_heapEnd hhE]
    exact Nat.le_of_eq hle

/-- **`memory_cols`' heap use**: `NEXT` at most `mcBudget` higher (`HoldsT.within`). -/
theorem within {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecB env p i need)
    (hl : ∀ hE, SpecB (env.lowerHeap hE) p i need) (fl : Flushes) (addr : Form) (c : Nat) (cols : List Word) :
    HoldsT env p i need (PreB env fl addr c cols)
      (fun regs m r' m' => PostF env fl addr cols regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + mcBudget addr c cols regs m)
      OutT :=
  HoldsT.within (Pre := fun e => PreB e fl addr c cols) (h fl addr c cols) (fun hE => hl hE fl addr c cols)
    fun _ _ _ _ _ h hE => preB_lower h hE

end Lower

end Rv64mc.Proof.Layout.MemoryColsB

/-- info: 'Rv64mc.Proof.Layout.MemoryColsB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.MemoryColsB.total

/-- info: 'Rv64mc.Proof.Layout.MemoryColsB.within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.MemoryColsB.within
