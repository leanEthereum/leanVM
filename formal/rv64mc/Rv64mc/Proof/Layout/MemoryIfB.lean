/-
  Rv64mc.Proof.Layout.MemoryIfB

  `Flushes::memory_if` (210) never aborts where the heap at entry holds `miBudget`: its functional contract
  (`MemoryIfF.SpecF`) with no stopping set, under `Fits`. The budget is `col`'s `62`, two `prod`s' `70`, the two
  `add`s' `asBudget` over the Model's operands, `constant`'s `47` and `counted`'s `cntBudget` at its call, a function
  of `flag`, `addr`, `c` and `vals` and of `pair`'s budget at entry (`self`'s capacities, kept to the call above the
  stack top).

  The proof is `MemoryIfF.totalF`'s run, `constant` by `ConstBF`, `col` by `ColBF`, `prod` by `ProdSBF`, both `add`s
  by `FormAddGB` and `counted` by `CountedB`'s contract with its heap use (`MemoryB.KPreB`, `MemoryB.KPostB`).

  ## Main definitions

  * `as1`, `as2`, `preBudget`, `miBudget`, `PreB`, `SpecB`

  ## Main results

  * `mi_fits`, `total`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Layout.MemoryIfF
import Rv64mc.Proof.Layout.MemoryB
import Rv64mc.Proof.Layout.FormAddGB

namespace Rv64mc.Proof.Layout.MemoryIfB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Layout.FormReprT (FormT vecT_lt)
open Rv64mc.Proof.Layout.PairT (FlushesT OutT)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub fkeep)
open Rv64mc.Proof.Layout.ConcatFormF (SliceV formIn_lo)
open Rv64mc.Proof.Layout.PairW (FlushesIn)
open Rv64mc.Proof.Layout.MemoryIfT
open Rv64mc.Proof.Layout.MemoryF (KPreF gen_eq)
open Rv64mc.Proof.Layout.MemoryB (KPreB KPostB kPostB_F kPreB_of)
open Rv64mc.Proof.Layout.MemoryIfF (PreF PostF counter ex1 ex2 kc kpre)
open Rv64mc.Proof.Layout.AddScaledVals (SelfV)
open Rv64mc.Proof.Layout.AddScaledF (Hide hide_iff)
open Rv64mc.Proof.Layout.AddScaledBudgetB (asBudget)
open Rv64mc.Proof.Layout.FormAddG (Extra)
open Rv64mc.Proof.Layout.LayoutLimbB (ColBF ProdSBF ConstBF)
open Rv64mc.Proof.Layout.ConcatFormB (ccBudget)
open Rv64mc.Gen.Verifier.Layout.Flushes.MemoryIf (Link tmpl)
open LeanVM.Protocol.Verifier (Form Flushes)

/-- The first `add`'s budget: `col(count, 0) + prod(flag, count, 1)`. -/
def as1 (flag c : Nat) : Nat := asBudget (Model.colRust c 0) (Model.prodRust flag c 1).terms

/-- The second `add`'s budget: the first sum `+ prod(flag, count, 0)`. -/
def as2 (flag c : Nat) : Nat :=
  asBudget (Model.addRust (Model.colRust c 0) (Model.prodRust flag c 1)) (Model.prodRust flag c 0).terms

/-- The heap the calls before `counted` may use: `col`, `prod`, `add`, `prod`, `add`, `constant`. -/
def preBudget (flag c : Nat) : Nat := 62 + 70 + as1 flag c + 70 + as2 flag c + 47

/-- **The heap `memory_if` may use**: the calls before `counted`, and `counted`'s at its call. -/
def miBudget (flag : Nat) (addr : Form) (c : Nat) (vals : List Form) (regs : Reg → Word) (m : MachineState) : Nat :=
  preBudget flag c + ccBudget [Model.constantRust LeanVM.Protocol.Verifier.gen, addr] [counter flag c] vals + 62 +
    ccBudget [Model.constantRust LeanVM.Protocol.Verifier.gen, addr] [Model.colRust c 0] vals +
    PairB.pairBudget regs m

/-- **The precondition with no abort**: `PreF`, and the heap at entry holding `miBudget`. -/
def PreB (env : Env) (fl : Flushes) (flag : Nat) (addr : Form) (c : Nat) (vals : List Form) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  PreF env fl flag addr c vals regs m ∧ Fits env (miBudget flag addr c vals) regs m

/-- **`Flushes::memory_if` with no abort**, returning `Model.FlushesRust.memoryIf`. -/
def SpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ fl flag addr c vals, HoldsT env p i need (PreB env fl flag addr c vals) (PostF env fl addr vals) OutT

variable {env : Env}

/-- The precondition with no abort, sealed so that the executor keeps it as one hypothesis. -/
@[irreducible] def PreBS (env : Env) (fl : Flushes) (flag : Nat) (addr : Form) (c : Nat) (vals : List Form)
    (regs : Reg → Word) (m : MachineState) : Prop :=
  PreB env fl flag addr c vals regs m

theorem preBS_eq {fl : Flushes} {flag : Nat} {addr : Form} {c : Nat} {vals : List Form} :
    PreBS env fl flag addr c vals = PreB env fl flag addr c vals := by unfold PreBS; rfl

/-- **`counted`'s `Fits` at its call**, from `miBudget` at entry: `NEXT` at most `preBudget` higher, `self`'s
    capacities kept above the stack top. -/
theorem mi_fits {flag : Nat} {addr : Form} {c : Nat} {vals : List Form} {m M : MachineState} {top : Word}
    {regs R : Reg → Word} (hP : PreT env regs m) (h2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat + 144 ≤ top.toNat) (hF : env.Frame top Tactic.F m M)
    (hfit : Fits env (miBudget flag addr c vals) regs m)
    (hn : (env.next M).toNat ≤ (env.next m).toNat + preBudget flag c) (r10 : R .x10 = regs .x10)
    (r13 : (R .x13).toNat = c) :
    Fits env (CountedB.cntBudget [Model.constantRust LeanVM.Protocol.Verifier.gen, addr] (counter flag c) vals)
      R M := by
  obtain ⟨⟨hV1, -, ⟨ha1, -⟩, -⟩, -⟩ := hP
  rw [h2] at ha1
  have hlt := vecT_lt hV1
  have kM := ConcatFormT.keepM (by omega) hF
  have w0 := kM (regs .x10) (.inr (by omega))
  have w24 := kM (regs .x10 + 24#64) (.inr (by rw [toNat_add_ofNat (by omega)]; omega))
  have e : PairB.pairBudget R M = PairB.pairBudget regs m := by
    unfold PairB.pairBudget; rw [r10, w24, w0]
  unfold Fits miBudget at hfit
  unfold Fits CountedB.cntBudget
  rw [r13]
  omega

set_option rv_sym.heap true in
/-- **`Flushes::memory_if` never aborts** where the heap holds `miBudget`, and returns `Model.FlushesRust.memoryIf`. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC needP needA needK : Nat} (hnK : 144 + Constant.need ≤ need) (hnC : 144 + needC ≤ need)
    (hnP : 144 + needP ≤ need) (hnA : 144 + needA ≤ need) (hnN : 144 + needK ≤ need)
    (hconst : ConstBF env p L.constant.idx) (hcol : ColBF env p L.col.idx needC)
    (hprod : ProdSBF env p L.prod.idx needP) (hadd : FormAddGB.SpecGB env p L.add.idx needA)
    (hcnt : ∀ fl pre counter suffix, HoldsT env p L.counted.idx needK (CountedB.PreB env fl pre counter suffix)
      (fun regs m r' m' => CountedF.PostF env fl pre counter suffix regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + CountedB.cntBudget pre counter suffix regs m) OutT) :
    SpecB env p i need := by
  intro fl flag addr c vals
  have hcnt' : HoldsT env p L.counted.idx needK
      (KPreB env fl [Model.constantRust LeanVM.Protocol.Verifier.gen, addr] (counter flag c) vals)
      (KPostB env fl [Model.constantRust LeanVM.Protocol.Verifier.gen, addr] (counter flag c) vals) OutT := by
    unfold KPreB KPostB; exact hcnt _ _ _ _
  have hadd' : ∀ lo, HoldsT env p L.add.idx needA
      (fun regs m => APre env regs m ∧
        Hide (∃ f os lo2 hi2, Extra env f os lo lo2 hi2 regs m ∧ Fits env (fun _ _ => asBudget f os) regs m))
      (fun regs m r' m' => APost env regs m r' m' ∧ Hide (∀ f os lo2 hi2, Extra env f os lo lo2 hi2 regs m →
        SelfV env lo (regs .x10) m' (Model.addRust f ⟨os⟩).terms ∧
          (env.next m').toNat ≤ (env.next m).toNat + asBudget f os)) FormAddT.OutT := hadd
  suffices h : HoldsT env p i need (PreBS env fl flag addr c vals) (PostF env fl addr vals) OutT by
    rwa [preBS_eq] at h
  rv_autoT hp with [hL, hnK, hnC, hnP, hnA, hnN]
    using [hconst (Model.ofLimbsW (2#64, 0#64)), hcol, hprod, hadd' (env.next m), hcnt']
  all_goals
    have hPB : PreB env fl flag addr c vals regs m := by rw [← preBS_eq]; exact hpre_6
    have hP0 := hPB.1
    have hP := hP0.1
    have hfit := hPB.2
    obtain ⟨-, -, hfl, -, hc, -⟩ := hP0
    subst hfl hc
    have hfit' := hfit
    unfold Fits miBudget preBudget at hfit'
    have hlay := env.layout
    have hlim : env.stackLimit.toNat + 144 ≤ top.toNat := by omega
    have htl := hpre_8.top_le
    have hE := hpre_8.heapEnd_le
    have hna := hpre_8.nextAddr_ge
    have hfw := hP.2.2.2.2.1.1.1
    have hfa : (regs .x12).toNat % 8 = 0 := hP.2.2.2.2.1.1.2.1.2.1
    unfold InWin at hfw
    simp only [Layouts.Vec.byteSize] at hfw
    have x8 : (regs .x12 + 8#64).toNat = (regs .x12).toNat + 8 := toNat_add_ofNat (by omega)
    have x16 : (regs .x12 + 16#64).toNat = (regs .x12).toNat + 16 := toNat_add_ofNat (by omega)
  all_goals try (rw [inWindow_iff]; omega)
  all_goals try omega
  all_goals try (simp only [ColB.colBudget, ProdB.prodBudget, TermB.termBudget]; omega)
  all_goals
    obtain ⟨F2, S2, A1, B2⟩ := at2 hpre_8 hpre_7 hlim (saved_frame (ret := ret) (regs := regs) hpre_5 hlim)
      hret1_14 hret1_16 ⟨hret1_17, hret1_18⟩ rfl hret2_14 hret2_16 ⟨hret2_17, hret2_18⟩ rfl
    have X1 := ex1 hpre_8 hlim (saved_frame (ret := ret) (regs := regs) hpre_5 hlim) hret1_14 rfl
      ⟨hret1_19, hret1_20⟩ hret1_16 hret2_14 rfl hret2_16 ⟨hret2_19, hret2_20⟩
  · unfold APre; exact A1 _ rfl rfl rfl rfl rfl
  · refine hide_iff.2 ⟨_, _, _, _, X1 _ rfl rfl rfl, ?_⟩
    unfold Fits
    show (env.next m2).toNat + as1 (regs .x11).toNat (regs .x13).toNat ≤ env.heapEnd.toNat
    omega
  all_goals
    have W3 := (hide_iff.1 hret3_17) _ _ _ _ (X1 _ rfl rfl rfl)
    have N3 : (env.next m3).toNat ≤ (env.next m2).toNat +
        as1 (regs .x11).toNat (regs .x13).toNat := W3.2
  all_goals try (simp only [ProdB.prodBudget]; omega)
  all_goals
    obtain ⟨F4, S4, A2, B4⟩ := at4 hpre_8 hpre_7 hlim F2 S2 B2 hret3_14 hret3_16 rfl rfl rfl hret4_14 hret4_16
      ⟨hret4_17, hret4_18⟩ rfl
    have X2 := ex2 hpre_8 hlim F2 B2 hret3_14 hret3_16 rfl rfl rfl W3.1 hret4_14 rfl hret4_16 ⟨hret4_19, hret4_20⟩
  · unfold APre; exact A2 _ rfl rfl rfl rfl rfl
  · refine hide_iff.2 ⟨_, _, _, _, X2 _ rfl rfl rfl, ?_⟩
    unfold Fits
    show (env.next m4).toNat + as2 (regs .x11).toNat (regs .x13).toNat ≤ env.heapEnd.toNat
    omega
  all_goals
    have W5 := (hide_iff.1 hret5_17) _ _ _ _ (X2 _ rfl rfl rfl)
    have N5 : (env.next m5).toNat ≤ (env.next m4).toNat +
        as2 (regs .x11).toNat (regs .x13).toNat :=
      W5.2
  all_goals try (simp only [TermB.termBudget]; omega)
  all_goals
    obtain ⟨F6, S6, C6, G6⟩ := at6 hpre_8 hpre_7 hlim F4 S4 B4 hret5_14 hret5_16 rfl rfl rfl hret6_14 hret6_16
      ⟨hret6_17, hret6_18⟩ rfl
  · have K := kc (a := regs .x12) htl hlim W5.1 hret6_14 rfl
    have c6 : FormIn (env.next m5) (env.next m6) m6 (top + 18446744073709551520#64)
        (Model.constantRust LeanVM.Protocol.Verifier.gen) := by rw [← gen_eq]; exact hret6_16
    have nC : env.next (chain m6 top (regs .x12)) = env.next m6 := chain_get (by omega) (.inl (by omega))
    refine kPreB_of ?_ (mi_fits hP hpre_2 hlim (chain_frame F6 hlim) hfit ?_ ?_ ?_)
    rotate_left
    · show (env.next (chain m6 top (regs .x12))).toNat ≤ _
      rw [nC]; unfold preBudget; omega
    · simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte]
    · simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte]
    obtain ⟨-, hFl, -, hav, -, hvv⟩ := hPB.1
    unfold KPreF CountedF.PreF
    refine ⟨(cnt_pre hP hpre_2 hpre_8 hpre_7 hlim F6 C6 G6 ?_ ?_ ?_ ?_ ?_ ?_).1,
      kpre hP hFl hav hvv hpre_2 hpre_8 hlim F6 c6 K ?_ ?_ ?_ ?_ ?_⟩
    all_goals rfl
  all_goals
    obtain ⟨k7, F7, hPost⟩ := post hP hpre_2 hpre_8 hlim (chain_frame F6 hlim) hret7_14
      (MemoryF.kPostF_post (kPostB_F hret7_16)) rfl
    obtain ⟨s8, s16, s24, s32, s40, s48⟩ := saved_read hlim S6 k7
  · exact s8
  · refine ⟨⟨rfl, s16, s24, s32, s40, s48, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, F7, hret7_15, hPost _, ?_⟩
    have h := MemoryF.kPostF_flushes (kPostB_F hret7_16) rfl rfl
    unfold Model.FlushesRust.memoryIf
    exact h

/-! ## The heap use -/

section Lower

/-- **`PreB` at the heap end `NEXT + miBudget`**: `self`'s headers and `address` on the stack, `values`' headers
    below `NEXT` or on the stack, every buffer below `NEXT`. -/
theorem preB_lower {fl : Flushes} {flag : Nat} {addr : Form} {c : Nat} {vals : List Form} {need : Nat}
    {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env fl flag addr c vals) ret top regs m)
    (hle : (env.next m).toNat + miBudget flag addr c vals regs m = hE.toNat) :
    PreB (env.lowerHeap hE) fl flag addr c vals regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨⟨⟨hv1, hv2, hso, hba⟩, hal, hFF, hso12, hF12, s4⟩, hrest⟩, hf⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  have hso1 := hso.1
  have hso2 := hso.2
  have h12 := hso12.1
  refine ⟨⟨⟨⟨Runtime.WinB.VecT.lower hv1 (.inr (by omega)) hn hge,
    Runtime.WinB.VecT.lower hv2 (.inr (by
      have := vecT_lt hv1; rw [toNat_add_ofNat (by omega)]; omega)) hn hge, hso, hba⟩, hal,
    StateDerivedB.flushesFormT_lower hFF (by omega) hso2 hn hge, hso12,
    AddScaledLowerB.formT_lower hF12 (.inr (by omega)) hn hge, ConcatFormB.sliceFT_lower s4 hlim hn hge⟩, hrest⟩,
    ?_⟩
  unfold Fits
  rw [Env.lowerHeap_heapEnd hhE]
  exact Nat.le_of_eq hle

/-- **`memory_if`'s heap use**: `NEXT` at most `miBudget` higher (`HoldsT.within`). -/
theorem within {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecB env p i need)
    (hl : ∀ hE, SpecB (env.lowerHeap hE) p i need) (fl : Flushes) (flag : Nat) (addr : Form) (c : Nat)
    (vals : List Form) :
    HoldsT env p i need (PreB env fl flag addr c vals)
      (fun regs m r' m' => PostF env fl addr vals regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + miBudget flag addr c vals regs m)
      OutT :=
  HoldsT.within (Pre := fun e => PreB e fl flag addr c vals) (h fl flag addr c vals)
    (fun hE => hl hE fl flag addr c vals) fun _ _ _ _ _ h hE => preB_lower h hE

end Lower

end Rv64mc.Proof.Layout.MemoryIfB

/-- info: 'Rv64mc.Proof.Layout.MemoryIfB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.MemoryIfB.total

/-- info: 'Rv64mc.Proof.Layout.MemoryIfB.within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.MemoryIfB.within
