/-
  Rv64mc.Proof.Layout.CountedFootT

  `Flushes::counted`'s second contract (`SpecF`): `StateDerivedT.PostT`, and its `Flushes` grown only by memory
  allocated during the call (`PairFootT.Grows`), what `tables` needs of the builders called after it allocates its
  `Vec<Table>`'s buffer. `pair`'s second contract (`PairFootT.SpecF`) grows it by the two pushed `Vec<Form>`s'
  footprints, which are `concat`'s fresh results (`CountedT.NewV`). The proof is `CountedT.total`'s: its middle part
  (`CountedT.mid`) takes its continuation as a hypothesis and is reused; the last part (`finF`) and the first
  (`totalF`) are restated with the new postcondition.

  ## Main definitions

  * `PostF`, `SpecF`

  ## Main results

  * `SpecF.specT`, `fin_postF`, `finF`, `totalF`
-/

import Rv64mc.Proof.Layout.CountedT
import Rv64mc.Proof.Layout.StateDerivedFootT

namespace Rv64mc.Proof.Layout.CountedFootT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Layout.PairT (OutT)
open Rv64mc.Proof.Layout.PlacementNextT (StackObj)
open Rv64mc.Proof.Layout.ConcatFormT (keepM)
open Rv64mc.Proof.Layout.StateDerivedFootT (PPostF)
open Rv64mc.Proof.Layout.CountedT (PreT PreS preS_eq NewV Slots Regs offs c_spec pre_call1 chainA_ok thru newV_of
  pair_pre fin_post)
open Rv64mc.Gen.Verifier.Layout.Flushes.Counted (Link tmpl)

variable {env : Env}

/-- The postcondition: `StateDerivedT.PostT`, and `self` grown only by memory allocated during the call. -/
def PostF (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  StateDerivedT.PostT env regs m r' m' ∧ PairFootT.Grows env m m' (regs .x10)

/-- **`Flushes::counted`, with where its result lies**, or the guest's abort. -/
def SpecF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) (PostF env) OutT AbortStop

/-- **The second contract gives the first.** -/
theorem SpecF.specT {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecF env p i need) : CountedT.SpecT env p i need :=
  Isa.TContract.mono h (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ ⟨⟨ha, hfr, hst, hP, _⟩, hc⟩ =>
    ⟨⟨ha, hfr, hst, hP⟩, hc⟩) fun _ _ _ _ _ _ _ h => h

/-- **The return, from `pair`'s second postcondition**: `CountedT.fin_post`'s, and `self` grown only by fresh
    memory, both pushed vectors being fresh. -/
theorem fin_postF {m M m1 : MachineState} {top ret : Word} {regs R' r1 : Reg → Word}
    (hP : PreT env regs m) (h2 : regs .x2 = top) (hW : Windows env top m)
    (hlim : env.stackLimit.toNat + 192 ≤ top.toNat) (hF : env.Frame top Tactic.F m M) (hsl : Slots M top ret regs)
    (v1 : NewV env m M (top + 18446744073709551424#64)) (v2 : NewV env m M (top + 18446744073709551448#64))
    (hFp : env.Frame (top + 18446744073709551424#64) (PairT.OutT R' M) M m1)
    (hPo : PPostF env R' M r1 m1) (r10 : R' .x10 = regs .x10)
    (r11 : R' .x11 = top + 18446744073709551424#64) (r12 : R' .x12 = top + 18446744073709551448#64) :
    Slots m1 top ret regs ∧ env.Frame top (OutT regs m) m m1 ∧ ∀ r', PostF env regs m r' m1 := by
  unfold PPostF PairFootT.PostF at hPo
  obtain ⟨hP1, hG⟩ := hPo
  obtain ⟨s, F, hpost⟩ := fin_post hP h2 hW hlim hF hsl hFp (by unfold StateDerivedT.PPost; exact hP1) r10
  refine ⟨s, F, fun r' => ⟨hpost r', ?_⟩⟩
  obtain ⟨⟨-, -, ⟨ha1, ha2⟩, -⟩, -, hFF, -⟩ := hP
  rw [h2] at ha1
  have hlay := env.layout
  have htl := hW.top_le
  have kM := keepM (by omega) hF
  rw [r10, r11, r12] at hG
  intro x hx
  rcases hG x hx with h | h | h | h
  · exact .inl (PairFootT.FFoot.keep hFF hF.1 (fun b hb => kM b (.inl hb)) (fun b h1 h2 => kM b (.inr (by omega)))
      x h)
  · exact .inr (v1.2 x h).1
  · exact .inr (v2.2 x h).1
  · exact .inr (by have := hF.1; omega)

set_option rv_sym.heap true in
/-- **From the second `concat`'s return** (instruction 98), `CountedT.fin` with `pair`'s second contract. -/
theorem finF {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (_hL : L.WF p)
    {needP : Nat}
    (hpair : HoldsT env p L.pair.idx needP (StateDerivedT.PPre env) (PPostF env) PairT.OutT AbortStop)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostF env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + 192 + needP ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h2 : regs .x2 = top) (hP : True → PreT env regs m) :
    ∀ R M, Regs top regs R → Slots M top ret regs → env.Frame top Tactic.F m M → env.Static M → M.code = m.code →
      NewV env m M (top + 18446744073709551424#64) → NewV env m M (top + 18446744073709551448#64) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 98, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hR hsl hF hS hcd v1 v2
  have hnM := hF.2.1
  rv_introT hR
  replace hsl : True → Slots M top ret regs := fun _ => hsl
  replace v1 : True → NewV env m M (top + 18446744073709551424#64) := fun _ => v1
  replace v2 : True → NewV env m M (top + 18446744073709551448#64) := fun _ => v2
  rv_symT hp with [_hL] using [hpair]
  · unfold StateDerivedT.PPre
    exact pair_pre (hP trivial) h2 hW h16 (by omega) hF (v1 trivial) (v2 trivial) rfl rfl rfl rfl
  all_goals
    obtain ⟨⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩, F2, hPo⟩ :=
      fin_postF (hP trivial) h2 hW (by omega) hF (hsl trivial) (v1 trivial) (v2 trivial) hret1_14 hret1_16 rfl rfl
        rfl
  · exact s1
  · exact ⟨⟨rfl, s2, s3, s4, s5, s6, s7, s8, s9, rfl, rfl, rfl, rfl⟩, F2, hret1_15, hPo _⟩

set_option rv_sym.heap true in
/-- **`Flushes::counted` is total, with where its result lies.** -/
theorem totalF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC needL needP : Nat} (hnC : 192 + needC ≤ need) (hnL : 192 + needL ≤ need) (hnP : 192 + needP ≤ need)
    (hcat : ConcatFormT.SpecT env p L.concat.idx needC) (hcol : ColAlT.colSpecT env p L.col.idx needL)
    (hpr : PairFootT.SpecF env p L.pair.idx needP) : SpecF env p i need := by
  have hc' := c_spec hcat
  suffices h : HoldsT env p i need (PreS env) (PostF env) OutT AbortStop by rwa [preS_eq] at h
  rv_autoT hp stop [68] with [hL, hnC, hnL, hnP] using [hc']
  all_goals
    have hP : PreT env regs m := by rw [← preS_eq]; exact hpre_6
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
  · refine pre_call1 (ret := ret) hP hpre_2 hpre_8 hpre_7 hlim hpre_5 ?_ ?_ ?_
    all_goals rfl
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, e192⟩ := offs (top := top) (by omega)
    obtain ⟨hFA, hslA, hcA⟩ := chainA_ok (ret := ret) (regs := regs) hlim hpre_5
    obtain ⟨hF1, hsl1, -, -⟩ := thru (M := CountedT.chainA m top ret regs) hpre_8 hlim hFA hslA hret1_14
      fun x hx => by
        unfold SretVecOut InRange at hx
        simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false, Layouts.Vec.byteSize] at hx
        omega
    have v1 := newV_of (m := m) hret1_16 hFA.1
    have hpair' : HoldsT env p L.pair.idx needP (StateDerivedT.PPre env) (PPostF env) PairT.OutT AbortStop := by
      unfold StateDerivedT.PPre PPostF; exact hpr
    have hfin := finF hp hL hpair' hk hstop (by omega) hpre_8 hpre_7 hpre_2 (fun _ => hP)
    exact CountedT.mid hp hL hnC hnL hc' hcol hstop hpre_3 hpre_8 hpre_7 hpre_2 (fun _ => hP) hfin _ _
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hsl1 hF1 hret1_15 (hret1_17.trans hcA) v1

end Rv64mc.Proof.Layout.CountedFootT

/-- info: 'Rv64mc.Proof.Layout.CountedFootT.totalF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.CountedFootT.totalF
