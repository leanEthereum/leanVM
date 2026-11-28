/-
  Rv64mc.Proof.Layout.StateDerivedB

  `Flushes::state_derived` (194) never aborts where the heap at entry holds `sdBudget`: two `alloc`s of three `Form`
  headers (`72 + 7` each), two `constant`s (`47`), two `col`s (`62`) and `pair`'s `pairBudget` at `self`'s capacities at
  entry, which no store before `pair` changes. Its total contract (`StateDerivedT.SpecT`) with no stopping set, under
  `PreB`. The proof is `StateDerivedT.total`'s, its three segments copied (`midB`, `finB`), each callee through its
  no-abort contract with its heap use (`alloc`'s `allocW`, `LayoutLimbB.ConstBF`, `LayoutLimbB.ColBF`) and `pair`
  through `PairB.SpecB` over a `Flushes` of `Form`s (`PFB`). Each segment carries the bound on `NEXT` that the calls
  left in it owe, `NEXT + rest ≤ heapEnd`; the stores between calls keep `NEXT`. The `panic_nounwind_fmt` after each
  `alloc` is not reached: `alloc` returns at least `NEXT`, so not null.

  ## Main definitions

  * `sdBudget`, `AllocW`, `PFB`, `PreB`, `SpecB`

  ## Main results

  * `pfB_of`, `next_chain1`, `next_chain2`, `pairBudget_chain2`, `finB`, `midB`, `total`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Layout.StateDerivedT
import Rv64mc.Proof.Layout.PairB
import Rv64mc.Proof.Layout.LayoutLimbB
import Rv64mc.Proof.Layout.AddScaledLowerB

namespace Rv64mc.Proof.Layout.StateDerivedB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT VecT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.FormReprT (FormT)
open Rv64mc.Proof.Layout.ExtendTrustedT (InFoot VecFormT.foot_lt)
open Rv64mc.Proof.Layout.PairT (Slots OutT)
open Rv64mc.Proof.Layout.PairFormT (HeldT)
open Rv64mc.Proof.Layout.PairB (pairBudget)
open Rv64mc.Proof.Layout.LayoutLimbB (ColBF ConstBF)
open Rv64mc.Proof.Layout.StateDerivedT
open Rv64mc.Gen.Verifier.Layout.Flushes.StateDerived (Link tmpl)

variable {env : Env}

/-- **`state_derived`'s heap**: two `alloc`s of `72` bytes, two `constant`s, two `col`s, and `pair`'s at entry. -/
def sdBudget (regs : Reg → Word) (m : MachineState) : Nat := 376 + pairBudget regs m

/-- `alloc` with no abort and its heap use. -/
def AllocW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (fun regs m => AllocPre regs m ∧ Fits env Runtime.AllocB.allocBudget regs m)
    (fun regs m r' m' => AllocPost env regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + Runtime.AllocB.allocBudget regs m)

/-- `Flushes::pair` over a `Flushes` of `Form`s with no abort. -/
def PFB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (fun regs m => PPre env regs m ∧ Fits env pairBudget regs m) (PPost env) PairT.OutT

/-- **`pair`'s no-abort contract keeps a `Flushes` of `Form`s**, as `PairFormT.SpecT.of_pairT`. -/
theorem pfB_of {p : Lprog (Op Reg) Reg} {i need : Nat} (h : PairB.SpecB env p i need) : PFB env p i need := by
  unfold PFB PPre PPost
  exact Isa.TContract.mono h
    (fun _ _ _ _ ⟨⟨he, hs, hst, hn, ⟨hP, hf⟩, hal⟩, hw⟩ => ⟨⟨he, hs, hst, hn, ⟨hP.1, hf⟩, hal⟩, hw⟩)
    (fun _ top regs m _ _ ⟨⟨he, hs, _, hn, ⟨hP, _⟩, _⟩, _⟩ ⟨⟨ha, hfr, hst, hpost⟩, hc⟩ =>
      ⟨⟨ha, hfr, hst, hpost, PairFormT.keep hP.1 he.2 (by omega) hn hfr hP.2.1 hP.2.2.1 hP.2.2.2 hpost⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

/-- The precondition with no abort: `StateDerivedT.PreT` and `Fits` of `sdBudget`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Fits env sdBudget regs m

/-- **`Flushes::state_derived` with no abort.** -/
def SpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostT env) OutT

/-- `chain1`'s stores keep `NEXT`. -/
theorem next_chain1 {M : MachineState} {B top v0 v8 v16 w0 w8 w16 : Word} (h112 : 112 ≤ top.toNat)
    (hB : B.toNat + 72 ≤ top.toNat - 112) (hBh : B.toNat + 72 ≤ env.heapEnd.toNat)
    (hlim : env.stackLimit.toNat + 112 ≤ top.toNat) :
    env.next (chain1 M B top v0 v8 v16 w0 w8 w16) = env.next M := by
  have hlay := env.layout
  exact (chain1_get (M := M) (v0 := v0) (v8 := v8) (v16 := v16) (w0 := w0) (w8 := w8) (w16 := w16) h112 hB).1 _
    (by omega) (by omega)

/-- `chain2`'s stores keep `NEXT`. -/
theorem next_chain2 {M : MachineState} {B top : Word} (h112 : 112 ≤ top.toNat)
    (hB : B.toNat + 72 ≤ top.toNat - 112) (hBh : B.toNat + 72 ≤ env.heapEnd.toNat)
    (hlim : env.stackLimit.toNat + 112 ≤ top.toNat) : env.next (chain2 M B top) = env.next M := by
  have hlay := env.layout
  exact (chain2_get (M := M) h112 hB).1 _ (by omega) (by omega)

/-- `pair`'s budget at the `chain2` memory, `self` at or above the stack top kept since the entry. -/
theorem pairBudget_chain2 {m M : MachineState} {top B : Word} {regs R' : Reg → Word}
    (hpre : PreT env regs m) (h2 : regs .x2 = top) (hstk : env.stackLimit.toNat + 112 ≤ top.toNat)
    (hF : env.Frame top Tactic.F m M) (hB : B.toNat + 72 ≤ top.toNat - 112) (r10 : R' .x10 = regs .x10) :
    pairBudget R' (chain2 M B top) = pairBudget regs m := by
  obtain ⟨⟨-, -, ⟨ha1, ha2⟩, -⟩, -, -⟩ := hpre
  rw [h2] at ha1
  have hlay := env.layout
  have hnM := hF.2.1
  obtain ⟨cg, -⟩ := chain2_get (M := M) (B := B) (top := top) (by omega) hB
  have kM : ∀ x : Word, top.toNat ≤ x.toNat → M.getMem x = m.getMem x := fun x hx => hF.2.2 x fun hw => by
    rcases hw with hw | hw | hw | hw
    · omega
    · omega
    · rw [hw] at hx; omega
    · exact hw
  have e24 : (regs .x10 + 24#64).toNat = (regs .x10).toNat + 24 := toNat_add_ofNat (by omega)
  unfold pairBudget
  rw [r10, cg _ (by omega) (by omega), cg _ (by omega) (by omega), kM _ (by omega), kM _ (by omega)]

set_option rv_sym.heap true in
/-- **From instruction 53 to the return**, `StateDerivedT.fin` with `pair` through `PFB`. -/
theorem finB {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {needP : Nat} (hpair : PFB env p L.pair.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostT env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + 112 + needP ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) (h2 : regs .x2 = top) :
    ∀ R M, Regs top regs R → Slots M top ret regs → env.Frame top Tactic.F m M → env.Static M → M.code = m.code →
      HeldT env M (regs .x10) (top + 18446744073709551504#64) → Blk2 env m M (R .x9) top →
      (env.next M).toNat + pairBudget regs m ≤ env.heapEnd.toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 106, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hR hsl hF hS hcd hH hB hfit
  have b1 := hB.1
  have b2 := hB.2.1
  have b3 := hB.2.2.1
  have hlay := env.layout
  have hnM := hF.2.1
  have hge := hW.next_ge
  have hE := hW.heapEnd_le
  rv_introT hR
  replace hpre : True → PreT env regs m := fun _ => hpre
  replace hH : True → HeldT env M (regs .x10) (top + 18446744073709551504#64) := fun _ => hH
  replace hB : True → Blk2 env m M (R .x9) top := fun _ => hB
  replace hsl : True → Slots M top ret regs := fun _ => hsl
  replace hfit : True → (env.next M).toNat + pairBudget regs m ≤ env.heapEnd.toNat := fun _ => hfit
  rv_symT hp with [_hL] using [hpair]
  · unfold PPre
    exact pair_pre (hpre trivial) h2 hW h16 (by omega) hF (hH trivial) (hB trivial) rfl rfl rfl rfl
  · have := (hpre trivial).1.2.2.1
    rw [h2] at this
    show (env.next M).toNat + pairBudget regs (chain2 M (R .x9) top) ≤ _
    rw [pairBudget_chain2 (hpre trivial) h2 (by omega) hF (by omega) rfl]
    exact hfit trivial
  all_goals
    obtain ⟨⟨s1, s2, s3, s4, s5⟩, F2, hP⟩ :=
      fin_post (hpre trivial) h2 hW (by omega) hF (hsl trivial) (hB trivial) hret1_14 hret1_16 rfl
  · exact s1
  · exact ⟨⟨rfl, s2, s3, s4, s5, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, F2, hret1_15, hP _⟩

set_option rv_sym.heap true in
/-- **From instruction 34 to 53**, `StateDerivedT.mid` with the callees through their no-abort contracts. -/
theorem midB {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needC needP : Nat}
    (hal : AllocW env p L.alloc.idx 0) (hconst : ConstBF env p L.constant.idx) (hcol : ColBF env p L.col.idx needC)
    (hpanic : Aborts env p L.panicNounwindFmt.idx 0) (hpair : PFB env p L.pair.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostT env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + 112 + needP ≤ top.toNat) (hstC : env.stackLimit.toNat + 112 + needC ≤ top.toNat)
    (hstK : env.stackLimit.toNat + 112 + Constant.need ≤ top.toNat)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (hpre : PreT env regs m) (h2 : regs .x2 = top) :
    ∀ R M, Regs top regs R → Slots M top ret regs → env.Frame top Tactic.F m M → env.Static M → M.code = m.code →
      HeldT env M (regs .x10) (top + 18446744073709551504#64) →
      (∀ x, InFoot M (top + 18446744073709551504#64) x → x.toNat < (env.next M).toNat) →
      (env.next M).toNat + (250 + pairBudget regs m) ≤ env.heapEnd.toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 68, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hR hsl hF hS hcd hH hft hfit
  have hlay := env.layout
  have hnM := hF.2.1
  have hmM := hF.1
  have hge := hW.next_ge
  have hE := hW.heapEnd_le
  rv_introT hR
  replace hpre : True → PreT env regs m := fun _ => hpre
  replace hH : True → HeldT env M (regs .x10) (top + 18446744073709551504#64) := fun _ => hH
  replace hsl : True → Slots M top ret regs := fun _ => hsl
  replace hft : True → ∀ x, InFoot M (top + 18446744073709551504#64) x → x.toNat < (env.next M).toNat :=
    fun _ => hft
  rv_symT hp stop [106] with [hL] using [hal, hconst 1, hcol, hpanic]
  · -- `alloc`'s heap
    simp only [Runtime.AllocB.allocBudget, Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte]
    have : (72#64 : Word).toNat = 72 := rfl
    omega
  · -- `panic_nounwind_fmt`: not reached, `alloc` returns at least `NEXT`
    have h0 : (r1 .x10).toNat = 0 := by rw [hc]; rfl
    omega
  all_goals
    have n1 : (env.next m1).toNat ≤ (env.next M).toNat + 79 := hret1_19
  · show (env.next m1).toNat + 47 ≤ _
    omega
  all_goals
    have n3 : (env.next m3).toNat ≤ (env.next m1).toNat + 47 := hret3_19
  · show (env.next m3).toNat + 62 ≤ _
    omega
  all_goals
    have n4 : (env.next m4).toNat ≤ (env.next m3).toNat + 62 := hret4_21
  · show (env.next m4).toNat + 62 ≤ _
    omega
  have n5 : (env.next m5).toNat ≤ (env.next m4).toNat + 62 := hret5_21
  obtain ⟨s5, F5, hH5, hB5⟩ := blk2_of (hpre trivial) h2 hW h16 (by omega) hF (hsl trivial) (hH trivial) (hft trivial)
    hret1_14 hret1_16 hret1_17 hret1_18 hret3_14 hret3_16 ⟨hret3_17, hret3_18⟩ hret4_14 hret4_16
    ⟨hret4_17, hret4_18⟩ hret5_14 hret5_16 ⟨hret5_17, hret5_18⟩ rfl rfl rfl
  exact finB hp hL hpair hk hstk hW h16 (hpre trivial) h2 _ _
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ s5 F5 hret5_15
    (by rw [hret5_22, hret4_22, hret3_20, hret1_20, hcd]) hH5 hB5 (by omega)

/-- The precondition with no abort, sealed so that the executor keeps it as one hypothesis. -/
@[irreducible] def PreBS (env : Env) (regs : Reg → Word) (m : MachineState) : Prop := PreB env regs m

theorem preBS_eq : PreBS env = PreB env := by unfold PreBS; rfl

set_option rv_sym.heap true in
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC needP : Nat} (hnC : 112 + needC ≤ need) (hnK : 112 + Constant.need ≤ need)
    (hnP : 112 + needP ≤ need)
    (hal : AllocW env p L.alloc.idx 0) (hconst : ConstBF env p L.constant.idx) (hcol : ColBF env p L.col.idx needC)
    (hpair : PFB env p L.pair.idx needP) (hpanic : Aborts env p L.panicNounwindFmt.idx 0) : SpecB env p i need := by
  suffices h : HoldsT env p i need (PreBS env) (PostT env) OutT by rwa [preBS_eq] at h
  rv_autoT hp stop [68] with [hL, hnC, hnK, hnP] using [hal, hconst 1, hpanic]
  all_goals
    have hPB : PreB env regs m := by rw [← preBS_eq]; exact hpre_6
    have hP : PreT env regs m := hPB.1
    have hfit : (env.next m).toNat + (376 + pairBudget regs m) ≤ env.heapEnd.toNat := hPB.2
    have hlay := env.layout
    have hA := hpre_8.nextAddr_ge
    have hE := hpre_8.heapEnd_le
    have hw1 : InWin env (regs .x11) 24 := hP.2.2.2.2.2.1.1.1
    have ha1 : (regs .x11).toNat % 8 = 0 := hP.2.2.2.2.2.1.1.2.1.2.1
    have hw2 : InWin env (regs .x12) 24 := hP.2.2.2.2.2.2.1.1.1
    have ha2 : (regs .x12).toNat % 8 = 0 := hP.2.2.2.2.2.2.1.1.2.1.2.1
    unfold InWin at hw1 hw2
    have e : ∀ x : Word, ∀ k, k ≤ 16 → x.toNat + 24 ≤ 0xc0000000 → (x + BitVec.ofNat 64 k).toNat = x.toNat + k :=
      fun x k hk hx => toNat_add_ofNat (by omega)
    have e18 := e (regs .x11) 8 (by omega) (by omega)
    have e116 := e (regs .x11) 16 (by omega) (by omega)
    have e28 := e (regs .x12) 8 (by omega) (by omega)
    have e216 := e (regs .x12) 16 (by omega) (by omega)
  all_goals try (apply inWindow_iff.2; first | (simp only [e18, e116, e28, e216]; omega) | omega)
  all_goals try (first | (simp only [e18, e116, e28, e216]; omega) | omega)
  · -- `alloc`'s heap
    simp only [Runtime.AllocB.allocBudget, Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte]
    have : (72#64 : Word).toNat = 72 := rfl
    omega
  all_goals
    have n1 : (env.next m1).toNat ≤ (env.next m).toNat + 79 := hret1_19
  · show (env.next m1).toNat + 47 ≤ _
    omega
  have n3 : (env.next m3).toNat ≤ (env.next m1).toNat + 47 := hret3_19
  obtain ⟨s1, F1, S1, H1⟩ := blk1_of hP hpre_2 hpre_8 hpre_7 (by omega) hpre_5 hpre_4 hret1_14 hret1_16 hret1_17
    hret1_18 hret3_14 hret3_16 ⟨hret3_17, hret3_18⟩ hret3_15 rfl
  refine midB hp hL hal (hconst := hconst) hcol hpanic hpair hk (by omega) (by omega) (by omega) hpre_8
    hpre_7 hP hpre_2 _ _ ?_ s1 F1 S1 ?_ H1 (fun x hx => VecFormT.foot_lt H1.1 hx) ?_
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [MachineState.code_setMem, hret3_20, hret1_20]
  · have := hret1_14.2.1
    have := hret3_14.1
    have : (72#64 : Word).toNat = 72 := rfl
    show (env.next (chain1 m3 (r1 .x10) top _ _ _ _ _ _)).toNat + _ ≤ _
    rw [next_chain1 (env := env) (M := m3) (B := r1 .x10) (top := top) (by omega) (by omega) (by omega) (by omega)]
    omega

/-! ## At a lower heap end -/

section Lower

open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Layout.FromElemVecFormT (VecFormT)
open Rv64mc.Proof.Layout.PairFormT (ElemsHeldT FlushesFormT)

variable {H : Word}

/-- `n` `Form`s in a block below `NEXT` at a lower heap end. -/
theorem formsT_lower {M : MachineState} {q : Word} {n : Nat} (h : FormReprT.FormsT env M q n)
    (hq : n = 0 ∨ q.toNat + 24 * n ≤ (env.next M).toNat) (hn : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hle : (env.next M).toNat ≤ H.toNat) : FormReprT.FormsT (env.lowerHeap H) M q n := fun i hi => by
  have hq' := hq.resolve_left (by omega)
  have := (env.next M).isLt
  exact AddScaledLowerB.formT_lower (h i hi) (.inl (by rw [toNat_add_ofNat (by omega)]; omega)) hn hle

/-- A vector's elements below `NEXT`: its length `0` or its buffer's first `24 len` bytes there. -/
theorem elems_below {M : MachineState} {a : Word} (h : VecT env M a 24) :
    (vecLen M a).toNat = 0 ∨ (vecPtr M a).toNat + 24 * (vecLen M a).toNat ≤ (env.next M).toNat := by
  rcases (FormReprT.vecT_buf h).1 with h0 | ⟨-, h2, -⟩
  · exact .inl h0
  · unfold Env.Live at h2
    exact .inr (by rw [Nat.mul_comm]; exact h2)

theorem vecFormT_lower {M : MachineState} {a : Word} (h : VecFormT env M a) (hp : Placed env M a 24)
    (hn : (env.next M).toNat ≤ env.heapEnd.toNat) (hle : (env.next M).toNat ≤ H.toNat) :
    VecFormT (env.lowerHeap H) M a :=
  ⟨Runtime.WinB.VecT.lower h.1 hp hn hle, formsT_lower h.2 (elems_below h.1) hn hle⟩

theorem elemsHeldT_lower {M : MachineState} {a v : Word} (h : ElemsHeldT env M a v) (hv : VecT env M v 24)
    (hn : (env.next M).toNat ≤ env.heapEnd.toNat) (hle : (env.next M).toNat ≤ H.toNat) :
    ElemsHeldT (env.lowerHeap H) M a v := fun i hi => by
  have hb := (elems_below hv).resolve_left (by omega)
  have := (env.next M).isLt
  obtain ⟨h1, h2, h3⟩ := h i hi
  exact ⟨vecFormT_lower h1 (.inl (by rw [toNat_add_ofNat (by omega)]; omega)) hn hle, h2, h3⟩

/-- A `Flushes` of `Form`s on the stack at a lower heap end. -/
theorem flushesFormT_lower {M : MachineState} {a : Word} (h : FlushesFormT env M a)
    (hs : env.stackLimit.toNat ≤ a.toNat) (ha : a.toNat + 48 ≤ 0xc0000000)
    (hn : (env.next M).toNat ≤ env.heapEnd.toNat) (hle : (env.next M).toNat ≤ H.toNat) :
    FlushesFormT (env.lowerHeap H) M a := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have e24 : (a + 24#64).toNat = a.toNat + 24 := toNat_add_ofNat (by omega)
  exact ⟨Runtime.WinB.VecT.lower h1 (.inr hs) hn hle, Runtime.WinB.VecT.lower h2 (.inr (by omega)) hn hle, h3,
    elemsHeldT_lower h4 h1 hn hle, elemsHeldT_lower h5 h2 hn hle⟩

/-- `PreB` at the heap end `hE = NEXT + sdBudget`: `self` and the two `Form`s' headers on the stack, every buffer and
    block they reach below `NEXT`. -/
theorem preB_lower {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m)
    (hle : (env.next m).toNat + sdBudget regs m = hE.toNat) : PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨⟨hv1, hv2, hso, hba⟩, hal, hFF, hs1, hs2, hN, hP, hTN, hTP⟩, hf⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  have hso1 := hso.1
  have hso2 := hso.2
  have h11 := hs1.1
  have h12 := hs2.1
  rw [ht] at hso1 h11 h12
  have e24 : (regs .x10 + 24#64).toNat = (regs .x10).toNat + 24 := toNat_add_ofNat (by omega)
  refine ⟨⟨⟨Runtime.WinB.VecT.lower hv1 (.inr (by omega)) hn hge,
    Runtime.WinB.VecT.lower hv2 (.inr (by omega)) hn hge, hso, hba⟩, hal,
    flushesFormT_lower hFF (by omega) hso2 hn hge, hs1, hs2,
    AddScaledLowerB.formT_lower hN (.inr (by omega)) hn hge,
    AddScaledLowerB.formT_lower hP (.inr (by omega)) hn hge, hTN, hTP⟩, ?_⟩
  unfold Fits
  rw [Env.lowerHeap_heapEnd hhE]
  exact Nat.le_of_eq hle

/-- **`state_derived`'s heap use**: `NEXT` at most `sdBudget` higher (`HoldsT.within`). -/
theorem within {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecB env p i need)
    (hl : ∀ hE, SpecB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreB env)
      (fun regs m r' m' => PostT env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + sdBudget regs m)
      OutT :=
  HoldsT.within (Pre := PreB) h hl fun _ _ _ _ _ h hE => preB_lower h hE

end Lower

end Rv64mc.Proof.Layout.StateDerivedB

/-- info: 'Rv64mc.Proof.Layout.StateDerivedB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.StateDerivedB.total
