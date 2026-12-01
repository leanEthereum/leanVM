/-
  Rv64mc.Proof.Layout.CountedCapB

  `Flushes::counted` (198) with no abort and `self`'s capacity steps (`PairCapB.CapStep` of both vectors): its one
  `pair` call's, `self`'s header words kept from the entry to the call. The precondition is `CountedB.PreB`'s. The
  proof is `CountedB`'s: `midB` unchanged, `finB` and `total` re-run with `pair` by `PPostFC`, `pair`'s no-abort
  contract with its capacity steps (`PairCapB.SpecC`, through `pfC_of`) and its functional ones (`pairBFC_lower`).

  ## Main definitions

  * `CapSteps`, `PostC`, `SpecC`, `PFC`, `PPostFC`

  ## Main results

  * `CapStep.of_eq`, `CapStep.bound`, `capSteps_keep`, `pfC_of`, `pairBFC_lower`, `finC`, `totalC`, `withinC`
-/

import Rv64mc.Proof.Layout.CountedB
import Rv64mc.Proof.Layout.PairCapB

namespace Rv64mc.Proof.Layout.CountedCapB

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

open Rv64mc.Proof.Layout.PairCapB (CapStep)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecLen_eq)
open Rv64mc.Proof.Layout.CountedB (cntBudget PreB PreBS preBS_eq PPreB ppre_of pairPreT_raise pair_fits c_specB
  cPreB_of cPostB_F cPostB_next midB next_chainA)

/-- Both vectors' capacity steps of the `Flushes` at `a`. -/
def CapSteps (m m' : MachineState) (a : Word) : Prop := CapStep m m' a ∧ CapStep m m' (a + 24#64)

/-- `counted`'s functional postcondition and `self`'s capacity steps. -/
def PostC (env : Env) (fl : Flushes) (pre : List Form) (counter : Form) (suffix : List Form) (regs : Reg → Word)
    (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostF env fl pre counter suffix regs m r' m' ∧ CapSteps m m' (regs .x10)

/-- **`Flushes::counted` with no abort and its capacity steps.** -/
def SpecC (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ fl pre counter suffix, HoldsT env p i need (PreB env fl pre counter suffix) (PostC env fl pre counter suffix) OutT

variable {env : Env}

/-- A capacity step from `M` is one from `m` where `M` holds `m`'s capacity and length words. -/
theorem CapStep.of_eq {m M m' : MachineState} {v : Word} (h0 : M.getMem v = m.getMem v)
    (h16 : M.getMem (v + 16#64) = m.getMem (v + 16#64)) (h : CapStep M m' v) : CapStep m m' v := by
  unfold CapStep at h ⊢
  simp only [vecCap_eq, vecLen_eq] at h ⊢
  rw [h0, h16] at h
  exact h

/-- **The capacity invariant `cap ≤ C + 2 len + 8` kept by a push**: the capacity kept, or grown from a full vector
    to at most `max(2 cap, cap + 1, 8)`. -/
theorem CapStep.bound {m m' : MachineState} {v : Word} {C : Nat} (h : CapStep m m' v)
    (hc : (vecCap m v).toNat ≤ C + 2 * (vecLen m v).toNat + 8)
    (hl : (vecLen m' v).toNat = (vecLen m v).toNat + 1) :
    (vecCap m' v).toNat ≤ C + 2 * (vecLen m' v).toNat + 8 := by
  unfold CapStep Runtime.GrowAmortizedB.CapBound at h
  rcases h with h | ⟨h1, h2⟩
  · rw [h]; omega
  · omega

/-- **`self`'s header words kept** from the entry to a state in its frame: capacity steps from there are from the
    entry. -/
theorem capSteps_keep {m M : MachineState} {top : Word} {regs : Reg → Word}
    (hP : FlushesT env m (regs .x2) (regs .x10))
    (h2 : regs .x2 = top) (hlim : env.stackLimit.toNat ≤ top.toNat) (hF : env.Frame top Tactic.F m M) :
    ∀ m', CapSteps M m' (regs .x10) → CapSteps m m' (regs .x10) := by
  intro m' h
  obtain ⟨hV1, -, ⟨ha1, ha2⟩, -⟩ := hP
  rw [h2] at ha1
  have hlt := vecT_lt hV1
  have kM := ConcatFormT.keepM hlim hF
  have e : ∀ k : Nat, k ≤ 40 → (regs .x10 + BitVec.ofNat 64 k).toNat = (regs .x10).toNat + k :=
    fun k hk => toNat_add_ofNat (by omega)
  have a40 : regs .x10 + 24#64 + 16#64 = regs .x10 + 40#64 := by rw [BitVec.add_assoc]; rfl
  refine ⟨CapStep.of_eq (kM _ (.inr (by omega))) (kM _ (.inr (by rw [e 16 (by omega)]; omega))) h.1,
    CapStep.of_eq (kM _ (.inr (by rw [e 24 (by omega)]; omega))) ?_ h.2⟩
  rw [a40]; exact kM _ (.inr (by rw [e 40 (by omega)]; omega))

/-! ## `pair` -/

/-- `Flushes::pair` over a `Flushes` of `Form`s with no abort and its capacity steps. -/
def PFC (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (fun regs m => StateDerivedT.PPre env regs m ∧ Fits env PairB.pairBudget regs m)
    (fun regs m r' m' => StateDerivedT.PPost env regs m r' m' ∧ CapSteps m m' (regs .x10)) PairT.OutT

/-- **`pair`'s no-abort contract with its capacity steps keeps a `Flushes` of `Form`s**, as `StateDerivedB.pfB_of`. -/
theorem pfC_of {p : Lprog (Op Reg) Reg} {i need : Nat} (h : PairCapB.SpecC env p i need) : PFC env p i need := by
  unfold PFC StateDerivedT.PPre StateDerivedT.PPost
  exact Isa.TContract.mono h
    (fun _ _ _ _ ⟨⟨he, hs, hst, hn, ⟨hP, hf⟩, hal⟩, hw⟩ => ⟨⟨he, hs, hst, hn, ⟨hP.1, hf⟩, hal⟩, hw⟩)
    (fun _ top regs m _ _ ⟨⟨he, hs, _, hn, ⟨hP, _⟩, _⟩, _⟩ ⟨⟨ha, hfr, hst, ⟨hpost, c1, c2⟩⟩, hc⟩ =>
      ⟨⟨ha, hfr, hst, ⟨⟨hpost, PairFormT.keep hP.1 he.2 (by omega) hn hfr hP.2.1 hP.2.2.1 hP.2.2.2 hpost⟩, c1, c2⟩⟩,
        hc⟩)
    fun _ _ _ _ _ _ _ h => h

/-- `pair`'s postcondition with the values and the capacity steps, sealed. -/
@[irreducible] def PPostFC (env : Env) (fl : Flushes) (ps qs : List Form) (regs : Reg → Word) (m : MachineState)
    (r' : Reg → Word) (m' : MachineState) : Prop :=
  PPostF env fl ps qs regs m r' m' ∧ CapSteps m m' (regs .x10)

theorem pPostFC_F {fl : Flushes} {ps qs : List Form} {regs r' : Reg → Word} {m m' : MachineState}
    (h : PPostFC env fl ps qs regs m r' m') : PPostF env fl ps qs regs m r' m' := by
  unfold PPostFC at h; exact h.1

theorem pPostFC_caps {fl : Flushes} {ps qs : List Form} {regs r' : Reg → Word} {m m' : MachineState} {a : Word}
    (h : PPostFC env fl ps qs regs m r' m') (ha : regs .x10 = a) : CapSteps m m' a := by
  unfold PPostFC at h; rw [← ha]; exact h.2

/-- **`pair` with no abort, its values and its capacity steps at a lower heap end**, as `CountedB.pairBF_lower`. -/
theorem pairBFC_lower {e₀ : Env} {h : Word} {p : Lprog (Op Reg) Reg} {i need : Nat}
    (he : e₀.heapEnd.toNat ≤ 0x78000000) (hb : PFC (e₀.lowerHeap h) p i need)
    (hpr : PairFormT.SpecT e₀ p i need) (hpw : PairW.SpecF e₀ p i need) (fl : Flushes) (ps qs : List Form) :
    HoldsT (e₀.lowerHeap h) p i need (PPreB (e₀.lowerHeap h) fl ps qs) (PPostFC (e₀.lowerHeap h) fl ps qs)
      PairT.OutT := by
  have ht : HoldsT (e₀.lowerHeap h) p i need (PPreB (e₀.lowerHeap h) fl ps qs)
      (fun regs m r' m' => StateDerivedT.PPost (e₀.lowerHeap h) regs m r' m' ∧ CapSteps m m' (regs .x10))
      PairT.OutT :=
    Isa.TContract.mono hb
      (fun _ _ _ _ ⟨⟨he', hs, hst, hn, hP, hal⟩, hw⟩ => ⟨⟨he', hs, hst, hn, by
        unfold PPreB at hP; exact ⟨ppre_of hP.1, hP.2⟩, hal⟩, hw⟩)
      (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h
  refine (HoldsT.of_holds_lower ht (pairF_of hpr hpw fl ps qs).holds_abort fun regs m hP hW => ?_).mono
    (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, ⟨⟨h1, c1⟩, h2⟩⟩, hc⟩ => ⟨⟨ha, hf, hs, by
      unfold StateDerivedT.PPost at h1; unfold PPostF at h2; unfold PPostFC PPostF; exact ⟨⟨h1, h2.2⟩, c1⟩⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h
  unfold PPreB PPreF at hP
  unfold PPreF
  exact ⟨⟨pairPreT_raise hP.1.1, hP.1.2.1, hP.1.2.2.1, hP.1.2.2.2⟩, Windows.raise hW he⟩

set_option rv_sym.heap true in
/-- **From the second `concat`'s return with no abort**, `CountedB.finB` with `pair`'s capacity steps (`PPostFC`):
    `self`'s header words at the call the entry's. -/
theorem finC {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (_hL : L.WF p)
    {needP : Nat} {fl : Flushes} {pre suffix : List Form} {counter : Form} {regs : Reg → Word}
    (hpair : HoldsT env p L.pair.idx needP (PPreB env fl (psV pre counter suffix) (qsV pre (regs .x13).toNat suffix))
      (PPostFC env fl (psV pre counter suffix) (qsV pre (regs .x13).toNat suffix)) PairT.OutT)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostC env fl pre counter suffix) OutT ret top regs m r' m' →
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
  have hks := capSteps_keep (hP trivial).1 h2 (by omega) hF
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
      fin_post (hP trivial) h2 hW (by omega) hF (hsl trivial) hret1_14 (pPostF_post (pPostFC_F hret1_16)) rfl
  · exact s1
  · exact ⟨⟨rfl, s2, s3, s4, s5, s6, s7, s8, s9, rfl, rfl, rfl, rfl⟩, F2, hret1_15, ⟨hPo _,
      pPostF_flushes (pPostFC_F hret1_16) rfl⟩, hks _ (pPostFC_caps hret1_16 rfl)⟩



/-- **`Flushes::counted` with no abort and its capacity steps**: `CountedB.total`'s run, `finC` for `finB`. -/
theorem totalC (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC needL needP : Nat} (hnC : 192 + needC ≤ need) (hnL : 192 + needL ≤ need) (hnP : 192 + needP ≤ need)
    (hcat : ∀ fs0 fs1 fs2, HoldsT env p L.concat.idx needC (ConcatFormB.PreB env fs0 fs1 fs2)
      (fun regs m r' m' => ConcatFormF.PostF env fs0 fs1 fs2 regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + ccBudget fs0 fs1 fs2) SretVecOut)
    (hcol : ColBF env p L.col.idx needL)
    (hpair : ∀ fl ps qs, HoldsT env p L.pair.idx needP (PPreB env fl ps qs) (PPostFC env fl ps qs) PairT.OutT) :
    SpecC env p i need := by
  intro fl pre counter suffix
  have hc' := c_specB hcat
  have hc1 := hc' pre [counter] suffix
  suffices h : HoldsT env p i need (PreBS env fl pre counter suffix) (PostC env fl pre counter suffix) OutT by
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
    have hfin := finC hp hL hpair' hk (by omega) hpre_8 hpre_7 hpre_2 (fun _ => hP) (fun _ => hP0.2.1)
    have hn1 := cPostB_next hret1_16
    have h' := next_chainA (ret := ret) (regs := regs) (m := m) hlim
    have hnA := congrArg BitVec.toNat h'
    unfold chainA saved at h'
    have hnA' := congrArg BitVec.toNat h'
    exact midB hp hL hnC hnL hc' hcol hpre_3 hpre_8 hpre_7 hpre_2 (fun _ => hP) (fun _ => hP0.2.2.1)
      (fun _ => hP0.2.2.2.2) hfin _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hsl1 hF1
      hret1_15 (hret1_17.trans hcA) v1 c1 (by omega)

/-- **`counted`'s heap use with its capacity steps**: `NEXT` at most `cntBudget` higher (`HoldsT.within`). -/
theorem withinC {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecC env p i need)
    (hl : ∀ hE, SpecC (env.lowerHeap hE) p i need) (fl : Flushes) (pre : List Form) (counter : Form)
    (suffix : List Form) :
    HoldsT env p i need (PreB env fl pre counter suffix)
      (fun regs m r' m' => PostC env fl pre counter suffix regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + cntBudget pre counter suffix regs m)
      OutT :=
  HoldsT.within (Pre := fun e => PreB e fl pre counter suffix) (h fl pre counter suffix)
    (fun hE => hl hE fl pre counter suffix) fun _ _ _ _ _ h hE => CountedB.preB_lower h hE

end Rv64mc.Proof.Layout.CountedCapB

/-- info: 'Rv64mc.Proof.Layout.CountedCapB.totalC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.CountedCapB.totalC
