/-
  Rv64mc.Proof.Layout.CountedAb

  `Flushes::counted` keeps a lower bound on its value's regions: `CountedF`'s functional contract with `self` holding
  `fl` at `N` (`FlushesAbove.FlushesAb`) and `N` at most `NEXT` in its precondition, and `self` holding the result
  at `N` in its postcondition. The run is `CountedF`'s, with `pair` taken at `N` (`PairAb`): the pushed and pulled
  vectors are `concat`'s, fresh, so held in regions from `NEXT` at the entry, at or above `N`.

  ## Main definitions

  * `PreN`, `PostN`, `SpecN`

  ## Main results

  * `pairN_vals`, `finN`, `totalN`
-/

import Rv64mc.Proof.Layout.CountedF
import Rv64mc.Proof.Layout.PairAb

namespace Rv64mc.Proof.Layout.CountedAb

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Layout.FormReprT (vecT_lt)
open Rv64mc.Proof.Layout.PairT (OutT)
open Rv64mc.Proof.Layout.PlacementNextT (StackObj)
open Rv64mc.Proof.Layout.ConcatFormT (keepM)
open Rv64mc.Proof.Layout.FormInKeep (CoordsIn)
open Rv64mc.Proof.Layout.StateDerivedF (bufOff_of_vecT)
open Rv64mc.Proof.Layout.FlushesAbove (HeldAb FlushesAb flushesAb_keep)
open Rv64mc.Proof.Layout.PairAb (PPreN PPostN pairN_of pPostN_post pPostN_flushes)
open Rv64mc.Proof.Layout.CountedT
open Rv64mc.Proof.Layout.CountedF (PreF PostF ArgsV psV qsV c_specF cPostF_post cPostF_val midF coordsIn_lo
  pre_call1F)
open Rv64mc.Gen.Verifier.Layout.Flushes.Counted (Link tmpl)
open LeanVM.Protocol.Verifier (Form Flushes)

variable {env : Env}

/-- **The precondition at a bound**: `CountedF.PreF`, `self` holding `fl` at `N`, `N` at most `NEXT`. -/
def PreN (env : Env) (N : Nat) (fl : Flushes) (pre : List Form) (counter : Form) (suffix : List Form)
    (regs : Reg → Word) (m : MachineState) : Prop :=
  PreF env fl pre counter suffix regs m ∧ FlushesAb env N m (regs .x10) fl ∧ N ≤ (env.next m).toNat

/-- **The postcondition at a bound**: `CountedF.PostF`, `self` holding the result at `N`. -/
def PostN (env : Env) (N : Nat) (fl : Flushes) (pre : List Form) (counter : Form) (suffix : List Form)
    (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostF env fl pre counter suffix regs m r' m' ∧
    FlushesAb env N m' (regs .x10) (Model.FlushesRust.counted fl pre counter (regs .x13).toNat suffix)

/-- **`Flushes::counted`'s functional total contract at a bound.** -/
def SpecN (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ N fl pre counter suffix, HoldsT env p i need (PreN env N fl pre counter suffix)
    (PostN env N fl pre counter suffix) OutT AbortStop

/-- **`pair`'s values at its call**, at a bound: `CountedF.pairF_vals` with the regions from `NEXT` at the
    entry. -/
theorem pairN_vals {N : Nat} {m M : MachineState} {top : Word} {regs : Reg → Word} {fl : Flushes}
    {ps qs : List Form} (hP : PreT env regs m) (h2 : regs .x2 = top) (hW : Windows env top m)
    (hlim : env.stackLimit.toNat + 192 ≤ top.toNat) (hF : env.Frame top Tactic.F m M)
    (hFl : FlushesAb env N m (regs .x10) fl) (hN : N ≤ (env.next m).toNat)
    (c1 : CoordsIn (env.next m) (env.next M) M (top + 18446744073709551424#64) ps)
    (c2 : CoordsIn (env.next m) (env.next M) M (top + 18446744073709551448#64) qs) :
    FlushesAb env N M (regs .x10) fl ∧ HeldAb env N M (regs .x10) (top + 18446744073709551424#64) ps ∧
      HeldAb env N M (regs .x10) (top + 18446744073709551448#64) qs := by
  obtain ⟨⟨hV1, hV2, ⟨ha1, ha2⟩, -⟩, -, -⟩ := hP
  rw [h2] at ha1
  have hlay := env.layout
  have htl := hW.top_le
  have hlt := vecT_lt hV1
  have kM := keepM (by omega) hF
  have e24 : (regs .x10 + 24#64).toNat = (regs .x10).toNat + 24 := toNat_add_ofNat (by omega)
  have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have e32 : (regs .x10 + 24#64 + 8#64).toNat = (regs .x10).toNat + 32 := by
    rw [StateDerivedT.add_add (d := 32#64) rfl]; exact toNat_add_ofNat (by omega)
  have w0 := kM (regs .x10) (.inr (by omega))
  have w8 := kM (regs .x10 + 8#64) (.inr (by omega))
  have w24 := kM (regs .x10 + 24#64) (.inr (by omega))
  have w32 := kM (regs .x10 + 24#64 + 8#64) (.inr (by omega))
  have hA := StateDerivedF.bufOff_eq (bufOff_of_vecT (hi := env.next M) hV1 (Nat.le_refl _)) w0 w8
  have hB := StateDerivedF.bufOff_eq (bufOff_of_vecT (hi := env.next M) hV2 (Nat.le_refl _)) w24 w32
  exact ⟨flushesAb_keep hV1 hV2 hFl hF.1 (fun x hx => kM x (.inl hx)) (fun x l1 l2 => kM x (.inr (by omega))),
    ⟨env.next m, env.next M, hN, c1, Nat.le_refl _, hA, hB⟩, ⟨env.next m, env.next M, hN, c2, Nat.le_refl _, hA, hB⟩⟩

set_option rv_sym.heap true in
/-- **From the second `concat`'s return** (instruction 98), at a bound: `CountedF.finF`. -/
theorem finN {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (_hL : L.WF p)
    {needP : Nat} {N : Nat} {fl : Flushes} {pre suffix : List Form} {counter : Form} {regs : Reg → Word}
    (hpair : HoldsT env p L.pair.idx needP
      (PPreN env N fl (psV pre counter suffix) (qsV pre (regs .x13).toNat suffix))
      (PPostN env N fl (psV pre counter suffix) (qsV pre (regs .x13).toNat suffix)) PairT.OutT AbortStop)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostN env N fl pre counter suffix) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + 192 + needP ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h2 : regs .x2 = top) (hP : True → PreT env regs m) (hFl : True → FlushesAb env N m (regs .x10) fl)
    (hN : True → N ≤ (env.next m).toNat) :
    ∀ R M, Regs top regs R → Slots M top ret regs → env.Frame top Tactic.F m M → env.Static M → M.code = m.code →
      NewV env m M (top + 18446744073709551424#64) → NewV env m M (top + 18446744073709551448#64) →
      CoordsIn (env.next m) (env.next M) M (top + 18446744073709551424#64) (psV pre counter suffix) →
      CoordsIn (env.next m) (env.next M) M (top + 18446744073709551448#64) (qsV pre (regs .x13).toNat suffix) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 98, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hR hsl hF hS hcd v1 v2 c1 c2
  have hnM := hF.2.1
  obtain ⟨w1, w2, w3⟩ := pairN_vals (hP trivial) h2 hW (by omega) hF (hFl trivial) (hN trivial) c1 c2
  clear c1 c2
  rv_introT hR
  replace hsl : True → Slots M top ret regs := fun _ => hsl
  replace v1 : True → NewV env m M (top + 18446744073709551424#64) := fun _ => v1
  replace v2 : True → NewV env m M (top + 18446744073709551448#64) := fun _ => v2
  replace w1 : True → FlushesAb env N M (regs .x10) fl := fun _ => w1
  replace w2 : True → HeldAb env N M (regs .x10) (top + 18446744073709551424#64) (psV pre counter suffix) :=
    fun _ => w2
  replace w3 : True → HeldAb env N M (regs .x10) (top + 18446744073709551448#64)
    (qsV pre (regs .x13).toNat suffix) := fun _ => w3
  rv_symT hp with [_hL] using [hpair]
  · unfold PPreN
    exact ⟨pair_pre (hP trivial) h2 hW h16 (by omega) hF (v1 trivial) (v2 trivial) rfl rfl rfl rfl, w1 trivial,
      w2 trivial, w3 trivial⟩
  all_goals
    obtain ⟨⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩, F2, hPo⟩ :=
      fin_post (hP trivial) h2 hW (by omega) hF (hsl trivial) hret1_14 (pPostN_post hret1_16) rfl
  · exact s1
  · exact ⟨⟨rfl, s2, s3, s4, s5, s6, s7, s8, s9, rfl, rfl, rfl, rfl⟩, F2, hret1_15,
      ⟨hPo _, (pPostN_flushes hret1_16 rfl).toIn⟩, pPostN_flushes hret1_16 rfl⟩

/-- The precondition at a bound, sealed so that the executor keeps it as one hypothesis. -/
@[irreducible] def PreNS (env : Env) (N : Nat) (fl : Flushes) (pre : List Form) (counter : Form)
    (suffix : List Form) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreN env N fl pre counter suffix regs m

theorem preNS_eq {N : Nat} {fl : Flushes} {pre : List Form} {counter : Form} {suffix : List Form} :
    PreNS env N fl pre counter suffix = PreN env N fl pre counter suffix := by unfold PreNS; rfl

set_option rv_sym.heap true in
/-- **`Flushes::counted` returns `Model.FlushesRust.counted`, at a bound.** -/
theorem totalN (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC needL needP : Nat} (hnC : 192 + needC ≤ need) (hnL : 192 + needL ≤ need) (hnP : 192 + needP ≤ need)
    (hcat : ConcatFormF.SpecF env p L.concat.idx needC) (hcol : ColAlT.colSpecT env p L.col.idx needL)
    (hpr : PairFormT.SpecT env p L.pair.idx needP) (hpn : PairAb.SpecN env p L.pair.idx needP) :
    SpecN env p i need := by
  intro N fl pre counter suffix
  have hc' := c_specF hcat
  have hc1 := hc' pre [counter] suffix
  suffices h : HoldsT env p i need (PreNS env N fl pre counter suffix) (PostN env N fl pre counter suffix) OutT
      AbortStop by rwa [preNS_eq] at h
  rv_autoT hp stop [68] with [hL, hnC, hnL, hnP] using [hc1]
  all_goals
    have hN0 : PreN env N fl pre counter suffix regs m := by rw [← preNS_eq]; exact hpre_6
    have hP0 := hN0.1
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
  · refine pre_call1F (ret := ret) hP hP0.2.2 hpre_2 hpre_8 hpre_7 hlim hpre_5 ?_ ?_ ?_
    all_goals rfl
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, e192⟩ := offs (top := top) (by omega)
    obtain ⟨hFA, hslA, hcA⟩ := chainA_ok (ret := ret) (regs := regs) hlim hpre_5
    obtain ⟨hF1, hsl1, -, -⟩ := thru (M := chainA m top ret regs) hpre_8 hlim hFA hslA hret1_14 fun x hx => by
      unfold SretVecOut InRange at hx
      simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false, Layouts.Vec.byteSize] at hx
      omega
    have v1 := newV_of (m := m) (cPostF_post hret1_16) hFA.1
    have c1 : CoordsIn (env.next m) (env.next m1) m1 (top + 18446744073709551424#64) (psV pre counter suffix) :=
      coordsIn_lo (cPostF_val hret1_16) hFA.1
    have hpair' := pairN_of hpr hpn N fl (psV pre counter suffix) (qsV pre (regs .x13).toNat suffix)
    have hfin := finN hp hL hpair' hk hstop (by omega) hpre_8 hpre_7 hpre_2 (fun _ => hP) (fun _ => hN0.2.1)
      (fun _ => hN0.2.2)
    exact midF hp hL hnC hnL hc' hcol hstop hpre_3 hpre_8 hpre_7 hpre_2 (fun _ => hP) (fun _ => hP0.2.2.1)
      (fun _ => hP0.2.2.2.2) hfin _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hsl1 hF1
      hret1_15 (hret1_17.trans hcA) v1 c1

end Rv64mc.Proof.Layout.CountedAb

/-- info: 'Rv64mc.Proof.Layout.CountedAb.totalN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.CountedAb.totalN
