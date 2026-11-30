/-
  Rv64mc.Proof.Layout.FlushesJumpAb

  `flushes_jump` (function 191) at its entry `NEXT`: `FlushesJumpF`'s functional contract with the `Flushes` at
  `sret` holding `Model.flushesJumpRust` at `N0 = NEXT` at the entry (`FlushesAbove.FlushesAb`). The run is
  `FlushesJumpF`'s: the first part, which builds `npc` and `nfp` and never touches the `Flushes`, is `FlushesJumpF.p41F`
  unchanged; `state_derived` is taken at `N0` (`StateDerivedAb`), from the empty `Flushes` (`flushesAb_nil`) with
  `npc` and `nfp` in their region from `N0` (`StateDerivedAb.ArgsAbN`, with `lo = N0`), and the second half is
  `FlushesJumpTailAb`'s.

  ## Main definitions

  * `PostN`, `SpecN`, `SDPreN`, `SDPostN`

  ## Main results

  * `flushesAb_nil`, `sd_specN`, `p70N`, `totalN`
-/

import Rv64mc.Proof.Layout.FlushesJumpF
import Rv64mc.Proof.Layout.FlushesJumpTailAb
import Rv64mc.Proof.Layout.StateDerivedAb

namespace Rv64mc.Proof.Layout.FlushesJumpAb

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.SavedT (MemOk)
open Rv64mc.Proof.Layout.FormReprT (FormT)
open Rv64mc.Proof.Layout.FlushesBuildT (FInv)
open Rv64mc.Proof.Layout.MemoryIfT (Fresh40)
open Rv64mc.Proof.Layout.StateDerivedF (Below)
open Rv64mc.Proof.Layout.AddScaledF (hide_iff)
open Rv64mc.Proof.Layout.PairW (FlushesIn)
open Rv64mc.Proof.Layout.FlushesInBuild (keep_call)
open Rv64mc.Proof.Layout.FlushesAbove (FlushesAb FlAb)
open Rv64mc.Proof.Layout.FlushesSetT (PreT PostT OutT cs Hi fnat self_nat ent_ok alloc_step)
open Rv64mc.Proof.Layout.FlushesJumpPartsT (SDPre Fresh40.mono cstep ckeep astep apre sd_pre sdstep)
open Rv64mc.Proof.Layout.FlushesJumpT (s48_8 s48_16 ent_next)
open Rv64mc.Proof.Layout.FlushesJumpF (npc nfp fl0 fl_eq empty_of_finv exJ J2F p41F col1_of)
open Rv64mc.Gen.Verifier.Layout.FlushesJump (Link tmpl d_c8_f13ee6ed_words d_c8_23d7f42b_words d_c8_aae89fc0_words)
open LeanVM.Protocol.Verifier (Form Flushes)

variable {env : Env}

/-- **The postcondition at the entry's `NEXT`**: `FlushesJumpF.PostF`, `sret` holding `Model.flushesJumpRust` at
    `NEXT` at the entry. -/
def PostN (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  FlushesJumpF.PostF env regs m r' m' ∧ FlushesAb env (env.next m).toNat m' (regs .x10) Model.flushesJumpRust

/-- **`flushes_jump`'s functional total contract at its entry `NEXT`.** -/
def SpecN (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) (PostN env) OutT AbortStop

/-- **The empty `Flushes` at any bound.** -/
theorem flushesAb_nil {N : Nat} {M : MachineState} {a : Word} (h : FlushesIn env M a {}) :
    FlushesAb env N M a {} :=
  ⟨h.1, h.2.1, fun i hi => by simp at hi, fun i hi => by simp at hi⟩

/-- `state_derived`'s precondition at `N` and its total one at `{}`, `npc`, `nfp`, sealed so that the executor
    leaves them as one goal. -/
@[irreducible] def SDPreN (env : Env) (N : Nat) (regs : Reg → Word) (m : MachineState) : Prop :=
  StateDerivedAb.PreN env N {} npc nfp regs m ∧ StateDerivedT.PreT env regs m

/-- `state_derived`'s postcondition at `N` and its footprint one, sealed so that the executor keeps them as one
    hypothesis. -/
@[irreducible] def SDPostN (env : Env) (N : Nat) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  StateDerivedAb.PostN env N {} npc nfp regs m r' m' ∧ StateDerivedFootT.PostF env regs m r' m'

theorem sd_specN {p : Lprog (Op Reg) Reg} {i need : Nat} (h : StateDerivedAb.SpecN env p i need)
    (h' : StateDerivedFootT.SpecF env p i need) (N : Nat) :
    HoldsT env p i need (SDPreN env N) (SDPostN env N) PairT.OutT AbortStop := by
  unfold SDPreN SDPostN; exact (h N {} npc nfp).and_both h'

set_option rv_sym.heap true in
/-- **From label 70** (pc 141), at the entry's `NEXT`: `FlushesJumpF.p70F`, `state_derived` taken at `N0`, then
    `FlushesJumpTailAb.p79N` with `self` holding `fl0` at `N0`. -/
theorem p70N {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needS needA : Nat} (hnS : 176 + needS ≤ need) (hnA : 176 + needA ≤ need)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hsd : HoldsT env p L.stateDerived.idx needS (SDPreN env (env.next m).toNat) (SDPostN env (env.next m).toNat)
      PairT.OutT AbortStop)
    (hal : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop))
    (hpanic : Runtime.Aborts env p L.panicNounwindFmt.idx 0)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h159 : ∀ R M N, R .x2 = top + 18446744073709551440#64 → R .x8 = regs .x10 → Hi regs R →
      MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M → FInv env m (top + 18446744073709551448#64) N M →
      N ≤ (R .x10).toNat → (R .x10).toNat % 8 = 0 → (R .x10).toNat + 120 = (env.next M).toNat →
      FlAb env (env.next m).toNat N M (top + 18446744073709551448#64) fl0 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 159, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, J2F env top ret regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 141, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hJ
  obtain ⟨⟨⟨r2, r8, hH, hM, hF, G1, B1⟩, G2, B2⟩, U1, U2⟩ := hJ
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  obtain ⟨k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩ := hH
  have hnM : (env.next m).toNat ≤ (env.next M).toNat := hF.2.2.2
  obtain ⟨hE, hB⟩ := empty_of_finv hF
  replace hM : True → MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M := fun _ => hM
  replace hF : True → FInv env m (top + 18446744073709551448#64) (env.next m).toNat M := fun _ => hF
  replace G1 : True → FormT env M (top + 18446744073709551496#64) := fun _ => G1
  replace B1 : True → Fresh40 M (top + 18446744073709551496#64) (env.next m).toNat (env.next M).toNat :=
    fun _ => B1
  replace G2 : True → FormT env M (top + 18446744073709551544#64) := fun _ => G2
  replace B2 : True → Fresh40 M (top + 18446744073709551544#64) (env.next m).toNat (env.next M).toNat :=
    fun _ => B2
  replace U1 : True → FormIn (env.next m) (env.next M) M (top + 18446744073709551496#64) npc := fun _ => U1
  replace U2 : True → FormIn (env.next m) (env.next M) M (top + 18446744073709551544#64) nfp := fun _ => U2
  replace hE : True → FlushesIn env M (top + 18446744073709551448#64) {} := fun _ => hE
  replace hB : True → ∀ lo : Word, Below M (top + 18446744073709551448#64) lo ∧
      Below M (top + 18446744073709551448#64 + 24#64) lo := fun _ => hB
  rv_introT r2
  rv_symT hp stop [159] with [hL, hnS, hnA] using [hsd, hal, hpanic]
  · exact (hM trivial).2.2.1
  · exact (hM trivial).1.2.1
  · unfold SDPreN StateDerivedAb.PreN StateDerivedF.PreF
    refine ⟨⟨⟨?_, hE trivial, env.next m, hnM, U1 trivial, U2 trivial, (hB trivial _).1, (hB trivial _).2⟩,
      flushesAb_nil (hE trivial), hnM, env.next m, Nat.le_refl _, hnM, U1 trivial, U2 trivial, (hB trivial _).1,
      (hB trivial _).2⟩, ?_⟩
    all_goals
      rw [show StateDerivedT.PreT env = SDPre env from by unfold SDPre; rfl]
      exact sd_pre hW h16 hlim (hF trivial) (G1 trivial) (G2 trivial) rfl rfl rfl rfl
  unfold SDPostN StateDerivedAb.PostN StateDerivedFootT.PostF at hret1_16
  obtain ⟨⟨-, hv⟩, hS, hg⟩ := hret1_16
  obtain ⟨M1, F1⟩ := sdstep hW hlim (hM trivial) (hF trivial) (G1 trivial) (B1 trivial) (G2 trivial) (B2 trivial)
    hret1_14 rfl hret1_17 hret1_15 hS.1 hg
  have fl1' := FlAb.of (env := env) (a := top + 18446744073709551448#64) hv F1.1.1 F1.1.2.1
  obtain ⟨M2, F2⟩ := alloc_step hW h16 hlim M1 F1 hret2_14 hret2_19 hret2_15
  have fl2' : FlAb env (env.next m).toNat (env.next m1).toNat m2 (top + 18446744073709551448#64) fl0 := by
    have hlay := env.layout
    have htl := hW.top_le
    obtain ⟨q168, q176⟩ := self_nat (top := top) (by omega)
    exact fl1'.keep (fun x hx => keep_call hret2_14 (by omega) (.inr hx) id)
      fun b l1 l2 => keep_call hret2_14 (by omega) (.inl (by omega)) id
  refine h159 _ _ _ rfl r8 ⟨k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩ M2 F2 hret2_16 hret2_17 ?_ fl2'
  rw [Tactic.rf_get_x10, ← hret2_18]; rfl

set_option rv_sym.heap true in
/-- **`flushes_jump` returns `Model.flushesJumpRust` at its entry `NEXT`**, total, with 176 bytes of stack beyond its
    callees'. -/
theorem totalN (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p)
    (hd1 : DataRef.InData env [(L.d_c8_f13ee6ed, d_c8_f13ee6ed_words)])
    (hd2 : DataRef.InData env [(L.d_c8_23d7f42b, d_c8_23d7f42b_words)])
    (hd3 : DataRef.InData env [(L.d_c8_aae89fc0, d_c8_aae89fc0_words)])
    (hck1 : env.heapEnd.toNat ≤ (L.d_c8_f13ee6ed.hi + L.d_c8_f13ee6ed.lo).toNat ∧
      (L.d_c8_f13ee6ed.hi + L.d_c8_f13ee6ed.lo).toNat + 8 ≤ env.nextAddr.toNat)
    (hck2 : env.heapEnd.toNat ≤ (L.d_c8_23d7f42b.hi + L.d_c8_23d7f42b.lo).toNat ∧
      (L.d_c8_23d7f42b.hi + L.d_c8_23d7f42b.lo).toNat + 8 ≤ env.nextAddr.toNat)
    (hck3 : env.heapEnd.toNat ≤ (L.d_c8_aae89fc0.hi + L.d_c8_aae89fc0.lo).toNat ∧
      (L.d_c8_aae89fc0.hi + L.d_c8_aae89fc0.lo).toNat + 8 ≤ env.nextAddr.toNat)
    {need needS needA needC needB needP needM needD : Nat} (hnS : 176 + needS ≤ need) (hnA : 176 + needA ≤ need)
    (hnK : 176 + Constant.need ≤ need) (hnC : 176 + needC ≤ need) (hnB : 176 + needB ≤ need)
    (hnP : 176 + needP ≤ need) (hnM : 176 + needM ≤ need) (hnD : 176 + needD ≤ need)
    (hprodT : ProdAlT.prodSpecT env p L.prod.idx needP) (hprodF : ProdF.prodSpecF env p L.prod.idx needP)
    (hadd : FormAddG.SpecG env p L.add.idx needD)
    (hcolT : ColAlT.colSpecT env p L.col.idx needC) (hcolF : ColF.colSpecF env p L.col.idx needC)
    (hsd : StateDerivedAb.SpecN env p L.stateDerived.idx needS)
    (hsdF : StateDerivedFootT.SpecF env p L.stateDerived.idx needS)
    (halloc : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hconst : ConstantAlT.specT env p L.constant.idx) (hbc : BytecodeAb.SpecN env p L.bytecode.idx needB)
    (hmc : MemoryColsAb.SpecN env p L.memoryCols.idx needM)
    (hmcF : MemoryColsFootT.SpecF env p L.memoryCols.idx needM)
    (hpanic : Runtime.Aborts env p L.panicNounwindFmt.idx 0) : SpecN env p i need := by
  have hprod := LayoutLimbF.prodAF_of hprodT hprodF
  have hcol := LayoutLimbF.colAF_of hcolT hcolF
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    halloc.mono_stop fun _ _ _ _ _ h => h.1
  rv_autoT hp stop [83] with [hL, hnP, hnD, hnC] using [hprod, hadd (env.next m), hcol]
  all_goals
    have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
    have htl := hpre_10.top_le
    obtain ⟨M0, F0, -⟩ := ent_ok (ret := ret) (regs := regs) hpre_10 hpre_9 hlim hpre_4 hpre_5
    obtain ⟨t120, -, -, t96, -, -, t72, -, -, t48, -, -⟩ := fnat (top := top) (by omega)
    have n0 := F0.2.2.2
    have hn0 := ent_next (ret := ret) (regs := regs) hpre_10 hlim
    have hn0' := congrArg BitVec.toNat hn0
    have e1 := hret1_16
    rw [← hn0] at e1
    have n1 := hret1_14.1
    have n2 := hret2_14.1
    obtain ⟨M1, F1, A1, BA1⟩ := cstep (d := top + 18446744073709551544#64) hpre_10 hpre_9 hlim M0 F0
      ⟨by omega, by omega⟩ (by omega) hret1_14 rfl e1 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_21
    obtain ⟨M2, F2, P2, BP2⟩ := cstep (d := top + 18446744073709551568#64) hpre_10 hpre_9 hlim M1 F1
      ⟨by omega, by omega⟩ (by omega) hret2_14 rfl hret2_16 ⟨hret2_17, hret2_18⟩ hret2_15 hret2_21
    obtain ⟨A2, BA2⟩ := ckeep (d := top + 18446744073709551568#64) hlim htl hret2_14 rfl
      A1 BA1 (Nat.le_refl _) (by omega) (by omega) (by omega)
    have X1 := exJ (a := top + 18446744073709551544#64) hlim htl ⟨by omega, by omega⟩ hret2_14 rfl
      ⟨hret1_19, hret1_20⟩ (hn0'.symm.le.trans n1) (MemoryIfT.blk_of hret1_16) hret2_16 ⟨hret2_19, hret2_20⟩
  · exact apre hlim htl (s := top + 18446744073709551520#64) ⟨by omega, by omega⟩ (by omega)
      ⟨by omega, by omega⟩ (by omega) A2 P2 BA2 BP2 rfl rfl rfl (by rw [s48_8]; rfl) (by rw [s48_16]; rfl)
  · exact hide_iff.2 ⟨_, _, _, _, X1 _ rfl rfl rfl⟩
  all_goals
    have W3 := (hide_iff.1 hret3_17) _ _ _ _ (X1 _ rfl rfl rfl)
    have n3 := hret3_14.1
    have n4 := hret4_14.1
    obtain ⟨M3, F3, C3, BC3, -⟩ := astep (s := top + 18446744073709551520#64) (f := top + 18446744073709551544#64)
      hpre_10 hpre_9 hlim M2 F2 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (Fresh40.mono BA2 (Nat.le_refl _) n2)
      n0 (by have := F2.2.2.2; omega) hret3_14 hret3_16 rfl rfl rfl hret3_15 hret3_18
    obtain ⟨M4, F4, D4, BD4⟩ := cstep (d := top + 18446744073709551568#64) hpre_10 hpre_9 hlim M3 F3
      ⟨by omega, by omega⟩ (by omega) hret4_14 rfl hret4_16 ⟨hret4_17, hret4_18⟩ hret4_15 hret4_21
    obtain ⟨C4, BC4⟩ := ckeep (d := top + 18446744073709551568#64) hlim htl hret4_14 rfl
      C3 BC3 (Nat.le_refl _) (by omega) (by omega) (by omega)
    have BC3' : Fresh40 m3 (top + 18446744073709551520#64) (env.next m).toNat (env.next m3).toNat := by
      rw [← hn0']; exact BC3
    have X2 := exJ (a := top + 18446744073709551520#64) hlim htl ⟨by omega, by omega⟩ hret4_14 rfl
      W3 (hn0'.symm.le.trans (n1.trans (n2.trans n3))) BC3' hret4_16 ⟨hret4_19, hret4_20⟩
  · exact apre hlim htl (s := top + 18446744073709551496#64) ⟨by omega, by omega⟩ (by omega)
      ⟨by omega, by omega⟩ (by omega) C4 D4 BC4 BD4 rfl rfl rfl (by rw [s48_8]; rfl) (by rw [s48_16]; rfl)
  · exact hide_iff.2 ⟨_, _, _, _, X2 _ rfl rfl rfl⟩
  · have W5 := (hide_iff.1 hret5_17) _ _ _ _ (X2 _ rfl rfl rfl)
    have n5 := hret5_14.1
    obtain ⟨M5, F5, N5, BN5, -⟩ := astep (s := top + 18446744073709551496#64) (f := top + 18446744073709551520#64)
      hpre_10 hpre_9 hlim M4 F4 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (Fresh40.mono BC4 (Nat.le_refl _) n4)
      n0 (by have := F4.2.2.2; omega) hret5_14 hret5_16 rfl rfl rfl hret5_15 hret5_18
    have hP : PreT env regs m := ⟨⟨hpre_6, hpre_7⟩, hpre_8⟩
    have c1 := col1_of hpre_10 hd1 hck1
    have c2 := col1_of hpre_10 hd2 hck2
    have c3 := col1_of hpre_10 hd3 hck3
    have h172 := FlushesJumpTailAb.p172N hp hL hnM fl_eq (FlushesBuildAb.mc_specN hmc hmcF _ _ _ 10 _) c3 hk hstop
      hpre_3 hpre_10 hpre_9 hP hpre_2
    have h158 := FlushesJumpTailAb.p158N hp hL hnM hnP (FlushesBuildAb.mc_specN hmc hmcF _ _ _ 9 _) hprodT c2
      hstop hpre_3 hpre_10 hpre_9 h172
    have h144 := FlushesJumpTailAb.p144N hp hL hnM hnP (FlushesBuildAb.mc_specN hmc hmcF _ _ _ 8 _) hprodT c1
      hstop hpre_3 hpre_10 hpre_9 h158
    have h104 := FlushesJumpTailAb.p104N hp hL hnB hnP (FlushesBuildAb.bc_specN hbc _ fl0 FlushesSetF.ops) hprodT
      hstop hpre_3 hpre_10 hpre_9 hP hpre_2 h144
    have h79 := FlushesJumpTailAb.p79N hp hL hnK hnC hconst hcolT hstop hpre_3 hpre_10 hpre_9 hP hpre_2 h104
    have h70 := p70N hp hL hnS hnA (sd_specN hsd hsdF _) hal' hpanic hstop hpre_3 hpre_10 hpre_9 h79
    have h41 := p41F hp hL hnC hnP hnD hcol hprod hadd hstop hpre_3 hpre_10 hpre_9 h70
    exact h41 _ _ ⟨⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, M5, F5, N5,
      Fresh40.mono BN5 n0 (Nat.le_refl _)⟩, W5.1⟩

end Rv64mc.Proof.Layout.FlushesJumpAb

/-- info: 'Rv64mc.Proof.Layout.FlushesJumpAb.totalN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.FlushesJumpAb.totalN
