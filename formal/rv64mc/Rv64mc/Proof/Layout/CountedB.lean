/-
  Rv64mc.Proof.Layout.CountedB

  `Flushes::counted` (198) never aborts where the heap at entry holds `cntBudget`: its functional contract
  (`CountedF.SpecF`) with no stopping set, under `Fits`. The budget is `concat`'s `ccBudget` at both calls (the
  second's middle slice `col(col, 0)`'s Model value, `Model.colRust`, `col` read from `a3` at entry), `col`'s `62` and
  `pair`'s `pairBudget` at entry (`self`'s two capacities, kept to the call above the stack top).

  The proof is `CountedF`'s three parts, `concat` by `ConcatFormB`'s contract with its heap use (`CPreB`, `CPostB`),
  `col` by `ColBF`, `pair` by `PPreB` (`pairBF_lower`: `pair`'s no-abort contract and its functional ones at the
  image's heap end); each part carries the room for the calls after it.

  ## Main definitions

  * `cntBudget`, `PreB`, `SpecB`, `PPreB`, `CPreB`, `CPostB`

  ## Main results

  * `pairBF_lower`, `pair_fits`, `finB`, `midB`, `total`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Layout.CountedF
import Rv64mc.Proof.Layout.ConcatFormB
import Rv64mc.Proof.Layout.LayoutLimbB

namespace Rv64mc.Proof.Layout.CountedB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Layout.FormReprT (FormT vecT_lt)
open Rv64mc.Proof.Layout.PairT (FlushesT OutT)
open Rv64mc.Proof.Layout.PairFormT (HeldT vecT_bufCap)
open Rv64mc.Proof.Layout.PlacementNextT (StackObj)
open Rv64mc.Proof.Layout.ConcatFormT (SliceFT keepM)
open Rv64mc.Proof.Layout.FormInKeep (KeepsIn CoordsIn coordsIn_move formIn_move formIn_keep)
open Rv64mc.Proof.Layout.AddScaledVals (formIn_mono)
open Rv64mc.Proof.Layout.ConcatFormF (SliceV SlicesV sliceV_keep formIn_lo)
open Rv64mc.Proof.Layout.PairW (BufOff HeldIn FlushesIn)
open Rv64mc.Proof.Layout.StateDerivedF (flushesIn_keep bufOff_of_vecT PPreF PPostF pairF_of pPostF_post
  pPostF_flushes)
open Rv64mc.Proof.Layout.LayoutLimbB (ColBF)
open Rv64mc.Proof.Layout.ConcatFormB (ccBudget)
open Rv64mc.Proof.Layout.CountedT
open Rv64mc.Proof.Layout.CountedF
open Rv64mc.Gen.Verifier.Layout.Flushes.Counted (Link tmpl)
open LeanVM.Protocol.Verifier (Form Flushes)

/-- **The heap `counted` may use**: both `concat`s, `col`'s `62` and `pair`'s at entry. -/
def cntBudget (pre : List Form) (counter : Form) (suffix : List Form) (regs : Reg → Word) (m : MachineState) : Nat :=
  ccBudget pre [counter] suffix + 62 + ccBudget pre [Model.colRust (regs .x13).toNat 0] suffix +
    PairB.pairBudget regs m

/-- **The precondition with no abort**: `PreF`, and the heap at entry holding `cntBudget`. -/
def PreB (env : Env) (fl : Flushes) (pre : List Form) (counter : Form) (suffix : List Form) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  PreF env fl pre counter suffix regs m ∧ Fits env (cntBudget pre counter suffix) regs m

/-- **`Flushes::counted` with no abort**, returning `Model.FlushesRust.counted`. -/
def SpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ fl pre counter suffix, HoldsT env p i need (PreB env fl pre counter suffix) (PostF env fl pre counter suffix) OutT

variable {env : Env}

/-! ## `pair` -/

/-- `pair`'s functional precondition and the heap holding its budget, sealed. -/
@[irreducible] def PPreB (env : Env) (fl : Flushes) (ps qs : List Form) (regs : Reg → Word) (m : MachineState) :
    Prop :=
  PPreF env fl ps qs regs m ∧ Fits env PairB.pairBudget regs m

theorem ppre_of {fl : Flushes} {ps qs : List Form} {regs : Reg → Word} {m : MachineState}
    (h : PPreF env fl ps qs regs m) : StateDerivedT.PPre env regs m := by
  unfold PPreF at h; unfold StateDerivedT.PPre; exact h.1

/-! ### Raising `pair`'s precondition to a higher heap end -/

section Raise

variable {H : Word}

theorem formsT_raise {m : MachineState} {q : Word} {n : Nat} (h : FormReprT.FormsT (env.lowerHeap H) m q n) :
    FormReprT.FormsT env m q n := fun i hi => AddScaledLowerB.formT_raise (h i hi)

theorem heldT_raise {m : MachineState} {a s : Word} (h : HeldT (env.lowerHeap H) m a s) : HeldT env m a s :=
  ⟨⟨AddScaledLowerB.vecT_raise h.1.1, formsT_raise h.1.2⟩, h.2⟩

theorem flushesFormT_raise {m : MachineState} {a : Word} (h : PairFormT.FlushesFormT (env.lowerHeap H) m a) :
    PairFormT.FlushesFormT env m a :=
  ⟨AddScaledLowerB.vecT_raise h.1, AddScaledLowerB.vecT_raise h.2.1, h.2.2.1, fun i hi => heldT_raise (h.2.2.2.1 i hi),
    fun i hi => heldT_raise (h.2.2.2.2 i hi)⟩

theorem pairPreT_raise {regs : Reg → Word} {m : MachineState} (h : PairFormT.PreT (env.lowerHeap H) regs m) :
    PairFormT.PreT env regs m :=
  ⟨⟨⟨AddScaledLowerB.vecT_raise h.1.1.1, AddScaledLowerB.vecT_raise h.1.1.2.1, h.1.1.2.2⟩, h.1.2⟩,
    flushesFormT_raise h.2.1, heldT_raise h.2.2.1, heldT_raise h.2.2.2⟩

end Raise

/-- **`pair` with no abort and its values at a lower heap end**, from its no-abort contract there and its functional
    ones at `e₀` (whose `grow_one`s need the image's heap end), through `HoldsT.of_holds_lower`. -/
theorem pairBF_lower {e₀ : Env} {h : Word} {p : Lprog (Op Reg) Reg} {i need : Nat}
    (he : e₀.heapEnd.toNat ≤ 0x78000000) (hb : StateDerivedB.PFB (e₀.lowerHeap h) p i need)
    (hpr : PairFormT.SpecT e₀ p i need) (hpw : PairW.SpecF e₀ p i need) (fl : Flushes) (ps qs : List Form) :
    HoldsT (e₀.lowerHeap h) p i need (PPreB (e₀.lowerHeap h) fl ps qs) (PPostF (e₀.lowerHeap h) fl ps qs)
      PairT.OutT := by
  have ht : HoldsT (e₀.lowerHeap h) p i need (PPreB (e₀.lowerHeap h) fl ps qs)
      (StateDerivedT.PPost (e₀.lowerHeap h)) PairT.OutT :=
    Isa.TContract.mono hb
      (fun _ _ _ _ ⟨⟨he', hs, hst, hn, hP, hal⟩, hw⟩ => ⟨⟨he', hs, hst, hn, by
        unfold PPreB at hP; exact ⟨ppre_of hP.1, hP.2⟩, hal⟩, hw⟩)
      (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h
  refine (HoldsT.of_holds_lower ht (pairF_of hpr hpw fl ps qs).holds_abort fun regs m hP hW => ?_).mono
    (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, ⟨h1, h2⟩⟩, hc⟩ => ⟨⟨ha, hf, hs, by
      unfold StateDerivedT.PPost at h1; unfold PPostF at h2 ⊢; exact ⟨h1, h2.2⟩⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h
  unfold PPreB PPreF at hP
  unfold PPreF
  exact ⟨⟨pairPreT_raise hP.1.1, hP.1.2.1, hP.1.2.2.1, hP.1.2.2.2⟩, Windows.raise hW he⟩

/-- **`pair`'s `Fits` at its call**, from the heap holding its budget at entry: `self`'s capacities kept above the
    stack top. -/
theorem pair_fits {m M : MachineState} {top : Word} {regs : Reg → Word} (hP : PreT env regs m) (h2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat + 192 ≤ top.toNat) (hF : env.Frame top Tactic.F m M)
    (hroom : (env.next M).toNat + PairB.pairBudget regs m ≤ env.heapEnd.toNat) :
    ∀ R : Reg → Word, R .x10 = regs .x10 → Fits env PairB.pairBudget R M := by
  intro R r10
  obtain ⟨⟨hV1, -, ⟨ha1, -⟩, -⟩, -, -⟩ := hP
  rw [h2] at ha1
  have hlt := vecT_lt hV1
  have kM := keepM (by omega) hF
  have e24 : (regs .x10 + 24#64).toNat = (regs .x10).toNat + 24 := toNat_add_ofNat (by omega)
  have w0 := kM (regs .x10) (.inr (by omega))
  have w24 := kM (regs .x10 + 24#64) (.inr (by omega))
  have e : PairB.pairBudget R M = PairB.pairBudget regs m := by
    unfold PairB.pairBudget; rw [r10, w24, w0]
  unfold Fits
  omega


set_option rv_sym.heap true in
/-- **From the second `concat`'s return with no abort** (`finF`), `pair` by `PPreB`, the heap holding its
    budget at entry. -/
theorem finB {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (_hL : L.WF p)
    {needP : Nat} {fl : Flushes} {pre suffix : List Form} {counter : Form} {regs : Reg → Word}
    (hpair : HoldsT env p L.pair.idx needP (PPreB env fl (psV pre counter suffix) (qsV pre (regs .x13).toNat suffix))
      (PPostF env fl (psV pre counter suffix) (qsV pre (regs .x13).toNat suffix)) PairT.OutT)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostF env fl pre counter suffix) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hneed : env.stackLimit.toNat + 192 + needP ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h2 : regs .x2 = top) (hP : True → PreT env regs m) (hFl : True → FlushesIn env m (regs .x10) fl) :
    ∀ R M, Regs top regs R → Slots M top ret regs → env.Frame top Tactic.F m M → env.Static M → M.code = m.code →
      NewV env m M (top + 18446744073709551424#64) → NewV env m M (top + 18446744073709551448#64) →
      CoordsIn (env.next m) (env.next M) M (top + 18446744073709551424#64) (psV pre counter suffix) →
      CoordsIn (env.next m) (env.next M) M (top + 18446744073709551448#64) (qsV pre (regs .x13).toNat suffix) →
      (env.next M).toNat + PairB.pairBudget regs m ≤ env.heapEnd.toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 98, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hR hsl hF hS hcd v1 v2 c1 c2 hroom
  have hnM := hF.2.1
  obtain ⟨w1, w2, w3⟩ := pairF_vals (hP trivial) h2 hW (by omega) hF (hFl trivial) c1 c2
  have hfit := pair_fits (hP trivial) h2 (by omega) hF hroom
  clear c1 c2 hroom
  rv_introT hR
  replace hsl : True → Slots M top ret regs := fun _ => hsl
  replace v1 : True → NewV env m M (top + 18446744073709551424#64) := fun _ => v1
  replace v2 : True → NewV env m M (top + 18446744073709551448#64) := fun _ => v2
  replace w1 : True → FlushesIn env M (regs .x10) fl := fun _ => w1
  replace w2 : True → HeldIn env M (regs .x10) (top + 18446744073709551424#64) (psV pre counter suffix) :=
    fun _ => w2
  replace w3 : True → HeldIn env M (regs .x10) (top + 18446744073709551448#64)
    (qsV pre (regs .x13).toNat suffix) := fun _ => w3
  rv_symT hp with [_hL] using [hpair]
  · unfold PPreB PPreF
    exact ⟨⟨pair_pre (hP trivial) h2 hW h16 (by omega) hF (v1 trivial) (v2 trivial) rfl rfl rfl rfl, w1 trivial,
      w2 trivial, w3 trivial⟩, hfit _ rfl⟩
  all_goals
    obtain ⟨⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩, F2, hPo⟩ :=
      fin_post (hP trivial) h2 hW (by omega) hF (hsl trivial) hret1_14 (pPostF_post hret1_16) rfl
  · exact s1
  · exact ⟨⟨rfl, s2, s3, s4, s5, s6, s7, s8, s9, rfl, rfl, rfl, rfl⟩, F2, hret1_15, hPo _,
      pPostF_flushes hret1_16 rfl⟩


/-! ## `concat` -/

/-- `concat`'s precondition with no abort, sealed so that the executor leaves it as one goal. -/
@[irreducible] def CPreB (env : Env) (fs0 fs1 fs2 : List Form) (regs : Reg → Word) (m : MachineState) : Prop :=
  ConcatFormB.PreB env fs0 fs1 fs2 regs m

/-- `concat`'s functional postcondition and its heap use, sealed so that the executor keeps it as one hypothesis. -/
@[irreducible] def CPostB (env : Env) (fs0 fs1 fs2 : List Form) (regs : Reg → Word) (m : MachineState)
    (r' : Reg → Word) (m' : MachineState) : Prop :=
  ConcatFormF.PostF env fs0 fs1 fs2 regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + ccBudget fs0 fs1 fs2

theorem c_specB {p : Lprog (Op Reg) Reg} {i need : Nat}
    (h : ∀ fs0 fs1 fs2, HoldsT env p i need (ConcatFormB.PreB env fs0 fs1 fs2)
      (fun regs m r' m' => ConcatFormF.PostF env fs0 fs1 fs2 regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + ccBudget fs0 fs1 fs2) SretVecOut)
    (fs0 fs1 fs2 : List Form) :
    HoldsT env p i need (CPreB env fs0 fs1 fs2) (CPostB env fs0 fs1 fs2) SretVecOut := by
  unfold CPreB CPostB; exact h fs0 fs1 fs2

theorem cPreB_of {fs0 fs1 fs2 : List Form} {R : Reg → Word} {M : MachineState} (h : CPreF env fs0 fs1 fs2 R M)
    (hf : (env.next M).toNat + ccBudget fs0 fs1 fs2 ≤ env.heapEnd.toNat) : CPreB env fs0 fs1 fs2 R M := by
  unfold CPreF at h; unfold CPreB ConcatFormB.PreB; exact ⟨h, hf⟩

theorem cPostB_F {fs0 fs1 fs2 : List Form} {R r : Reg → Word} {M M' : MachineState}
    (h : CPostB env fs0 fs1 fs2 R M r M') : CPostF env fs0 fs1 fs2 R M r M' := by
  unfold CPostB at h; unfold CPostF; exact h.1

theorem cPostB_next {fs0 fs1 fs2 : List Form} {R r : Reg → Word} {M M' : MachineState}
    (h : CPostB env fs0 fs1 fs2 R M r M') : (env.next M').toNat ≤ (env.next M).toNat + ccBudget fs0 fs1 fs2 := by
  unfold CPostB at h; exact h.2

set_option rv_sym.heap true in
/-- **From the first `concat`'s return with no abort** (`midF`), `col` by `ColBF` and `concat` by `CPreB`, the
    heap holding their budgets and `pair`'s. -/
theorem midB {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC needL : Nat} (hnC : 192 + needC ≤ need) (hnL : 192 + needL ≤ need)
    (hc' : ∀ fs0 fs1 fs2, HoldsT env p L.concat.idx needC (CPreB env fs0 fs1 fs2) (CPostB env fs0 fs1 fs2)
      SretVecOut)
    (hcol : ColBF env p L.col.idx needL)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {pre suffix : List Form} {counter : Form}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h2 : regs .x2 = top) (hP : True → PreT env regs m)
    (hv0 : True → SliceV env m (regs .x11) 2#64 pre) (hv2 : True → SliceV env m (regs .x14) (regs .x15) suffix)
    (hfin : ∀ R M, Regs top regs R → Slots M top ret regs → env.Frame top Tactic.F m M → env.Static M →
      M.code = m.code → NewV env m M (top + 18446744073709551424#64) →
      NewV env m M (top + 18446744073709551448#64) →
      CoordsIn (env.next m) (env.next M) M (top + 18446744073709551424#64) (psV pre counter suffix) →
      CoordsIn (env.next m) (env.next M) M (top + 18446744073709551448#64) (qsV pre (regs .x13).toNat suffix) →
      (env.next M).toNat + PairB.pairBudget regs m ≤ env.heapEnd.toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 98, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, Regs top regs R → Slots M top ret regs → env.Frame top Tactic.F m M → env.Static M → M.code = m.code →
      NewV env m M (top + 18446744073709551424#64) →
      CoordsIn (env.next m) (env.next M) M (top + 18446744073709551424#64) (psV pre counter suffix) →
      (env.next M).toNat + 62 + ccBudget pre [Model.colRust (regs .x13).toNat 0] suffix + PairB.pairBudget regs m ≤
        env.heapEnd.toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 68, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hR hsl hF hS hcd hV1 hC1 hroom
  replace hroom : True → (env.next M).toNat + 62 + ccBudget pre [Model.colRust (regs .x13).toNat 0] suffix +
    PairB.pairBudget regs m ≤ env.heapEnd.toNat := fun _ => hroom
  have hlay := env.layout
  have htl := hW.top_le
  have hlim : env.stackLimit.toNat + 192 ≤ top.toNat := by omega
  replace hsl : True → Slots M top ret regs := fun _ => hsl
  replace hV1 : True → NewV env m M (top + 18446744073709551424#64) := fun _ => hV1
  replace hC1 : True → CoordsIn (env.next m) (env.next M) M (top + 18446744073709551424#64)
    (psV pre counter suffix) := fun _ => hC1
  rv_introT hR
  rv_symT hp stop [98] with [hL, hnC, hnL] using [hcol, hc' pre [Model.colRust (regs .x13).toNat 0] suffix]
  · simp only [ColB.colBudget]; have := hroom trivial; omega
  all_goals
    obtain ⟨e8, e16, e24, e32, e40, e48, e56, e64, e72, e80, e88, e96, e104, e112, e120, e128, e136, e144, e168,
      e192⟩ := offs (top := top) (by omega)
    obtain ⟨hF1, hsl1, kb1, ka1⟩ := thru hW hlim hF (hsl trivial) hret1_14 fun x hx => by
      unfold Spec.Layout.Term.Out InRange at hx
      simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false, Layouts.Form.byteSize] at hx
      omega
  · have hf1 : FormT env m1 (top + 18446744073709551520#64) :=
      TermAlT.formT_of hret1_16 ⟨hret1_17, hret1_18⟩ (by have := hW.next_ge; have := hF.1; omega) (Nat.le_refl _)
        hret1_14.2.1 hW.heapEnd_le (.inr ⟨by omega, by omega⟩) (by omega)
    have hcf : FormIn 0#64 (env.next m1) m1 (top + 18446744073709551520#64) (Model.colRust (regs .x13).toNat 0) :=
      formIn_lo hret1_16 (by simp)
    have hnB : env.next (chainB m1 top regs) = env.next m1 := chainB_get (by omega) (.inl (by
      have := hW.nextAddr_ge; omega))
    refine cPreB_of ?_ ?_
    · refine pre_call2F (hP trivial) (hv0 trivial) (hv2 trivial) h2 hW h16 hlim hF1 hf1 hcf ?_ ?_ ?_ <;> rfl
    · have h' := hnB; unfold chainB at h'; have := congrArg BitVec.toNat h'; have := hroom trivial; omega
  · have hnB : env.next (chainB m1 top regs) = env.next m1 := chainB_get (by omega) (.inl (by
      have := hW.nextAddr_ge; omega))
    have hFB := chainB_frame (regs := regs) hlim hF1
    obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9⟩ := hsl1
    have hslB : Slots (chainB m1 top regs) top ret regs :=
      ⟨by rw [chainB_get (by omega) (.inr (by omega)), t1], by rw [chainB_get (by omega) (.inr (by omega)), t2],
        by rw [chainB_get (by omega) (.inr (by omega)), t3], by rw [chainB_get (by omega) (.inr (by omega)), t4],
        by rw [chainB_get (by omega) (.inr (by omega)), t5], by rw [chainB_get (by omega) (.inr (by omega)), t6],
        by rw [chainB_get (by omega) (.inr (by omega)), t7], by rw [chainB_get (by omega) (.inr (by omega)), t8],
        by rw [chainB_get (by omega) (.inr (by omega)), t9]⟩
    obtain ⟨hF2, hsl2, kb2, ka2⟩ := thru (M := chainB m1 top regs) hW hlim hFB hslB hret2_14 fun x hx => by
      unfold SretVecOut InRange at hx
      simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false, Layouts.Vec.byteSize] at hx
      omega
    have hx1 := hret1_14.2.1
    have hk1 : ∀ b : Word, top.toNat - 192 ≤ b.toNat → b.toNat < top.toNat - 168 → m1.getMem b = M.getMem b :=
      fun b l1 l2 => ka1 b (by omega) fun hb => by
        unfold Spec.Layout.Term.Out InRange at hb
        simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false, Layouts.Form.byteSize] at hb
        omega
    have hk2 : ∀ b : Word, top.toNat - 192 ≤ b.toNat → b.toNat < top.toNat - 168 →
        m2.getMem b = (chainB m1 top regs).getMem b :=
      fun b l1 l2 => ka2 b (by omega) fun hb => by
        unfold SretVecOut InRange at hb
        simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false, Layouts.Vec.byteSize] at hb
        omega
    have v1 : NewV env m m2 (top + 18446744073709551424#64) := by
      have w1 := (hV1 trivial).keep hret1_14.1 (fun b l1 l2 => hk1 b (by omega) (by omega)) fun x l1 l2 => kb1 x l2
      have w2 := w1.keep (M' := chainB m1 top regs) (by rw [hnB]) (fun b l1 l2 => chainB_get (by omega)
        (.inl (by omega))) fun x l1 l2 => chainB_get (by omega) (.inl (by omega))
      exact w2.keep hret2_14.1 (fun b l1 l2 => hk2 b (by omega) (by omega)) fun x l1 l2 => kb2 x l2
    have hn1 : (env.next M).toNat ≤ (env.next (chainB m1 top regs)).toNat := by rw [hnB]; exact hret1_14.1
    have hM1 := hret1_14.1
    have hnM := hF.2.1
    have hmM := hF.1
    have c1 : CoordsIn (env.next m) (env.next m2) m2 (top + 18446744073709551424#64) (psV pre counter suffix) := by
      refine coordsIn_mono (coordsIn_move (hC1 trivial) (fun j hj => ?_) fun x l1 l2 => ?_)
        (hn1.trans hret2_14.1)
      · have ej : (top + 18446744073709551424#64 + BitVec.ofNat 64 (8 * j)).toNat = top.toNat - 192 + 8 * j := by
          rw [toNat_add_ofNat (by omega), e192]
        rw [hk2 _ (by omega) (by omega), chainB_get (by omega) (.inl (by omega)), hk1 _ (by omega) (by omega)]
      · rw [kb2 x (by omega), chainB_get (by omega) (.inl (by omega)), kb1 x l2]
    have v2 := newV_of (m := m) (cPostF_post (cPostB_F hret2_16)) (by
      have := hF.1; have := hret1_14.1; have h' := hnB; unfold chainB at h'; rw [h']; omega)
    have c2 : CoordsIn (env.next m) (env.next m2) m2 (top + 18446744073709551448#64)
        (qsV pre (regs .x13).toNat suffix) :=
      coordsIn_lo (cPostF_val (cPostB_F hret2_16)) (by have h' := hnB; unfold chainB at h'; rw [h']; omega)
    exact hfin _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hsl2 hF2 hret2_15
      (by rw [hret2_17]; simp only [MachineState.code_setMem]; rw [hret1_22, hcd]) v1 v2 c1 c2
      (by have := cPostB_next hret2_16; have h' := hnB; unfold chainB at h'; have := congrArg BitVec.toNat h'
          have := hroom trivial; omega)


/-! ## The entry -/

/-- `chainA`'s stores keep `NEXT`. -/
theorem next_chainA {m : MachineState} {top ret : Word} {regs : Reg → Word}
    (hlim : env.stackLimit.toNat + 192 ≤ top.toNat) : env.next (chainA m top ret regs) = env.next m := by
  obtain ⟨e8, e16, e24, e32, e40, e48, e56, e64, e72, e80, e88, e96, e104, e112, e120, e128, e136, e144, e168,
    e192⟩ := offs (top := top) (by omega)
  unfold chainA saved
  repeat rw [Env.next_setMem_stack (by omega)]

/-- The precondition with no abort, sealed so that the executor keeps it as one hypothesis. -/
@[irreducible] def PreBS (env : Env) (fl : Flushes) (pre : List Form) (counter : Form) (suffix : List Form)
    (regs : Reg → Word) (m : MachineState) : Prop :=
  PreB env fl pre counter suffix regs m

theorem preBS_eq {fl : Flushes} {pre : List Form} {counter : Form} {suffix : List Form} :
    PreBS env fl pre counter suffix = PreB env fl pre counter suffix := by unfold PreBS; rfl

/-- **`Flushes::counted` never aborts** where the heap holds `cntBudget`, and returns
    `Model.FlushesRust.counted`. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC needL needP : Nat} (hnC : 192 + needC ≤ need) (hnL : 192 + needL ≤ need) (hnP : 192 + needP ≤ need)
    (hcat : ∀ fs0 fs1 fs2, HoldsT env p L.concat.idx needC (ConcatFormB.PreB env fs0 fs1 fs2)
      (fun regs m r' m' => ConcatFormF.PostF env fs0 fs1 fs2 regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + ccBudget fs0 fs1 fs2) SretVecOut)
    (hcol : ColBF env p L.col.idx needL)
    (hpair : ∀ fl ps qs, HoldsT env p L.pair.idx needP (PPreB env fl ps qs) (PPostF env fl ps qs) PairT.OutT) :
    SpecB env p i need := by
  intro fl pre counter suffix
  have hc' := c_specB hcat
  have hc1 := hc' pre [counter] suffix
  suffices h : HoldsT env p i need (PreBS env fl pre counter suffix) (PostF env fl pre counter suffix) OutT by
    rwa [preBS_eq] at h
  rv_autoT hp stop [68] with [hL, hnC, hnL, hnP] using [hc1]
  all_goals
    have hPB : PreB env fl pre counter suffix regs m := by rw [← preBS_eq]; exact hpre_6
    have hP0 := hPB.1
    have hfit := hPB.2
    unfold Fits cntBudget at hfit
    have hP := hP0.1
    have hlay := env.layout
    have hlim : env.stackLimit.toNat + 192 ≤ top.toNat := by omega
    have hw12 := hP.2.2.2.2.2.1.1.1
    have ha12 := hP.2.2.2.2.2.1.1.2.1.2.1
    have hso := hP.2.2.2.2.1
    unfold InWin at hw12
    unfold StackObj at hso
    rw [hpre_2] at hso
    simp only [Layouts.Vec.byteSize] at hw12
    have hE := hpre_8.heapEnd_le
    have htl := hpre_8.top_le
    have hna := hpre_8.nextAddr_ge
    have x8 : (regs .x12 + 8#64).toNat = (regs .x12).toNat + 8 := toNat_add_ofNat (by omega)
    have x16 : (regs .x12 + 16#64).toNat = (regs .x12).toNat + 16 := toNat_add_ofNat (by omega)
  all_goals try (rw [inWindow_iff]; omega)
  all_goals try omega
  · refine cPreB_of ?_ ?_
    · refine pre_call1F (ret := ret) hP hP0.2.2 hpre_2 hpre_8 hpre_7 hlim hpre_5 ?_ ?_ ?_
      all_goals rfl
    · have h' := next_chainA (ret := ret) (regs := regs) (m := m) hlim
      unfold chainA saved at h'
      have := congrArg BitVec.toNat h'; omega
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, e192⟩ := offs (top := top) (by omega)
    obtain ⟨hFA, hslA, hcA⟩ := chainA_ok (ret := ret) (regs := regs) hlim hpre_5
    obtain ⟨hF1, hsl1, -, -⟩ := thru (M := chainA m top ret regs) hpre_8 hlim hFA hslA hret1_14 fun x hx => by
      unfold SretVecOut InRange at hx
      simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false, Layouts.Vec.byteSize] at hx
      omega
    have v1 := newV_of (m := m) (cPostF_post (cPostB_F hret1_16)) hFA.1
    have c1 : CoordsIn (env.next m) (env.next m1) m1 (top + 18446744073709551424#64) (psV pre counter suffix) :=
      coordsIn_lo (cPostF_val (cPostB_F hret1_16)) hFA.1
    have hpair' := hpair fl (psV pre counter suffix) (qsV pre (regs .x13).toNat suffix)
    have hfin := finB hp hL hpair' hk (by omega) hpre_8 hpre_7 hpre_2 (fun _ => hP) (fun _ => hP0.2.1)
    have hn1 := cPostB_next hret1_16
    have h' := next_chainA (ret := ret) (regs := regs) (m := m) hlim
    have hnA := congrArg BitVec.toNat h'
    unfold chainA saved at h'
    have hnA' := congrArg BitVec.toNat h'
    exact midB hp hL hnC hnL hc' hcol hpre_3 hpre_8 hpre_7 hpre_2 (fun _ => hP) (fun _ => hP0.2.2.1)
      (fun _ => hP0.2.2.2.2) hfin _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hsl1 hF1
      hret1_15 (hret1_17.trans hcA) v1 c1 (by omega)

/-! ## The heap use -/

section Lower

/-- **`PreB` at the heap end `NEXT + cntBudget`**: `self`'s headers and `form` on the stack, the slices' headers
    below `NEXT` or on the stack, every buffer below `NEXT`. -/
theorem preB_lower {fl : Flushes} {pre : List Form} {counter : Form} {suffix : List Form} {need : Nat}
    {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env fl pre counter suffix) ret top regs m)
    (hle : (env.next m).toNat + cntBudget pre counter suffix regs m = hE.toNat) :
    PreB (env.lowerHeap hE) fl pre counter suffix regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨⟨⟨hv1, hv2, hso, hba⟩, hal, hFF, s1, hso12, hF12, s2⟩, hFl, hA⟩, hf⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  have hso1 := hso.1
  have hso2 := hso.2
  have h12 := hso12.1
  refine ⟨⟨⟨⟨Runtime.WinB.VecT.lower hv1 (.inr (by omega)) hn hge,
    Runtime.WinB.VecT.lower hv2 (.inr (by
      have := vecT_lt hv1; rw [toNat_add_ofNat (by omega)]; omega)) hn hge, hso, hba⟩, hal,
    StateDerivedB.flushesFormT_lower hFF (by omega) hso2 hn hge, ConcatFormB.sliceFT_lower s1 hlim hn hge, hso12,
    AddScaledLowerB.formT_lower hF12 (.inr (by omega)) hn hge, ConcatFormB.sliceFT_lower s2 hlim hn hge⟩, hFl,
    hA⟩, ?_⟩
  unfold Fits
  rw [Env.lowerHeap_heapEnd hhE]
  exact Nat.le_of_eq hle

/-- **`counted`'s heap use**: `NEXT` at most `cntBudget` higher (`HoldsT.within`). -/
theorem within {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecB env p i need)
    (hl : ∀ hE, SpecB (env.lowerHeap hE) p i need) (fl : Flushes) (pre : List Form) (counter : Form)
    (suffix : List Form) :
    HoldsT env p i need (PreB env fl pre counter suffix)
      (fun regs m r' m' => PostF env fl pre counter suffix regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + cntBudget pre counter suffix regs m)
      OutT :=
  HoldsT.within (Pre := fun e => PreB e fl pre counter suffix) (h fl pre counter suffix)
    (fun hE => hl hE fl pre counter suffix) fun _ _ _ _ _ h hE => preB_lower h hE

end Lower

end Rv64mc.Proof.Layout.CountedB

/-- info: 'Rv64mc.Proof.Layout.CountedB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.CountedB.total

/-- info: 'Rv64mc.Proof.Layout.CountedB.within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.CountedB.within
