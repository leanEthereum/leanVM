/-
  Rv64mc.Proof.Layout.FlushesJumpB

  `flushes_jump` (191) never aborts where the heap at entry holds `JT (jJ aN1 aN2 aF1 aF2)`: its functional
  contract (`FlushesJumpF.SpecF`) with no stopping set, under `Fits`. The budget is a constant: four `prod`s, two
  `col`s and four `add`s for `npc` and `nfp` (each `add`'s `asBudget` at its operands' Model values, `aN1` to `aF2`),
  `state_derived`'s (`self` empty), `alloc`'s and the second half's (`FlushesJumpTailB.JT`).

  The proof is `FlushesJumpF`'s parts (`p41B`, `p70B`, `totalB`) over the callees' no-abort contracts: `prod` and
  `col` with their `self` values and heap use (`ProdSBF`, `ColBF`), `add` with its ghosts chosen by the state and its
  heap use (`FormAddGB`), `state_derived` with its value and footprint (`SDPreB`, `SDPostB`), `alloc` by `AllocW`; the
  second half is `FlushesJumpTailB`'s. `NEXT` is carried as a bound above entry, a sum of the calls' budgets so far,
  and each `Fits` is closed by `fitJ` against `jJ`, the heap used by label 104.

  ## Main definitions

  * `aN1`, `aN2`, `aF1`, `aF2`, `jJ`, `PreB`, `SpecB`, `J1B`, `J2B`, `SDPreB`, `SDPostB`, `PreBS`

  ## Main results

  * `fitJ`, `bndJ`, `hE_of`, `k0a` to `k1e`, `sdFit`, `alFit`, `at79`, `p41B`, `p70B`, `totalB`, `sdPreT_raise`,
    `sdB_lower`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Layout.FlushesJumpF
import Rv64mc.Proof.Layout.FlushesJumpTailB
import Rv64mc.Proof.Layout.FormAddGB
import Rv64mc.Proof.Layout.StateDerivedB

namespace Rv64mc.Proof.Layout.FlushesJumpB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.SavedT (MemOk)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.FormReprT (FormT)
open Rv64mc.Proof.Layout.PairFormT (FlushesFormT)
open Rv64mc.Proof.Layout.FlushesMoveT (FFoot)
open Rv64mc.Proof.Layout.FlushesBuildT (FInv)
open Rv64mc.Proof.Layout.MemoryIfT (Fresh40 APre APost)
open Rv64mc.Proof.Layout.StateDerivedFootT (TermBlk)
open Rv64mc.Proof.Layout.StateDerivedT (top_sub)
open Rv64mc.Proof.Layout.StateDerivedF (Below ArgsIn)
open Rv64mc.Proof.Layout.LayoutLimbF (formIn_lo)
open Rv64mc.Proof.Layout.AddScaledVals (SelfV formIn_mono)
open Rv64mc.Proof.Layout.AddScaledF (Hide hide_iff)
open Rv64mc.Proof.Layout.FormAddG (Extra)
open Rv64mc.Proof.Layout.PairW (FlushesIn)
open Rv64mc.Proof.Layout.FlushesInBuild (FlIn keep_call formIn_keep')
open Rv64mc.Proof.Layout.FlushesSetT (PreT PostT OutT cs Hi fnat self_nat ent ent_ok alloc_step)
open Rv64mc.Proof.Layout.FlushesJumpPartsT (SDPre SDPost Fresh40.mono cstep ckeep astep apre sd_pre sdstep)
open Rv64mc.Proof.Layout.FlushesJumpT (J1 J2 s48_8 s48_16 ent_next)
open Rv64mc.Proof.Layout.FlushesJumpTailF (tailV PostV Col1)
open Rv64mc.Proof.Layout.FlushesJumpF (npc nfp fl0 fl_eq PostF empty_of_finv fx_term fx_add exJ col1_of)
open Rv64mc.Proof.Layout.FlushesJumpTailB (JT jtj)
open Rv64mc.Proof.Layout.FlushesSetT (alloc_step)
open Rv64mc.Proof.Layout.FlushesSetB (pb pair_le)
open Rv64mc.Proof.Layout.LayoutLimbB (ColBF ProdSBF ConstBF)
open Rv64mc.Proof.Layout.AddScaledBudgetB (asBudget)
open Rv64mc.Gen.Verifier.Layout.FlushesJump (Link tmpl d_c8_f13ee6ed_words d_c8_23d7f42b_words d_c8_aae89fc0_words)
open LeanVM.Protocol.Verifier (Form Flushes)

variable {env : Env}

/-! ## The budget -/

/-- `npc`'s first `add`'s budget. -/
def aN1 : Nat := asBudget (Model.prodRust 13 6 0) (Model.prodRust 13 0 1).terms

/-- `npc`'s second `add`'s budget. -/
def aN2 : Nat := asBudget (Model.addRust (Model.prodRust 13 6 0) (Model.prodRust 13 0 1)) (Model.colRust 0 1).terms

/-- `nfp`'s first `add`'s budget. -/
def aF1 : Nat := asBudget (Model.prodRust 13 7 0) (Model.prodRust 13 1 0).terms

/-- `nfp`'s second `add`'s budget. -/
def aF2 : Nat := asBudget (Model.addRust (Model.prodRust 13 7 0) (Model.prodRust 13 1 0)) (Model.colRust 1 0).terms

/-- **The heap used by label 104**: four `prod`s and two `col`s (`404`), the four `add`s, `state_derived`'s (`822`,
    `self` empty), `alloc`'s (`127`) and the five builders' (`280`). -/
def jJ (a1 a2 a3 a4 : Nat) : Nat := 1633 + (a1 + a2 + a3 + a4)

/-- **The precondition with no abort**: `PreT`, and the heap at entry holding `JT (jJ aN1 aN2 aF1 aF2)`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Fits env (fun _ _ => JT (jJ aN1 aN2 aF1 aF2)) regs m

/-- **`flushes_jump` with no abort**, returning `Model.flushesJumpRust`. -/
def SpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostF env) OutT

/-- **A call's `Fits`** from a bound on the heap used before it. -/
theorem fitJ {n0 n x k J E : Nat} (hn : n ≤ n0 + x) (hk : x + k ≤ J) (hE : n0 + J ≤ E) : n + k ≤ E := by omega

/-- **The heap used after a call.** -/
theorem bndJ {n0 n n' x a : Nat} (hn : n ≤ n0 + x) (h : n' ≤ n + a) : n' ≤ n0 + (x + a) := by omega

theorem hE_of {n0 E a1 a2 a3 a4 : Nat} (h : n0 + JT (jJ a1 a2 a3 a4) ≤ E) : n0 + jJ a1 a2 a3 a4 ≤ E :=
  Nat.le_trans (Nat.add_le_add_left jtj _) h

/-! ## The parts -/

section Bounds

variable {a b c d : Nat}

theorem k0a : 0 + 70 ≤ jJ a b c d := by unfold jJ; omega
theorem k0b : 0 + 70 + 70 ≤ jJ a b c d := by unfold jJ; omega
theorem k0c : 0 + 70 + 70 + a ≤ jJ a b c d := by unfold jJ; omega
theorem k0d : 0 + 70 + 70 + a + 62 ≤ jJ a b c d := by unfold jJ; omega
theorem k0e : 0 + 70 + 70 + a + 62 + b ≤ jJ a b c d := by unfold jJ; omega
theorem k1a : 0 + 70 + 70 + a + 62 + b + 70 ≤ jJ a b c d := by unfold jJ; omega
theorem k1b : 0 + 70 + 70 + a + 62 + b + 70 + 70 ≤ jJ a b c d := by unfold jJ; omega
theorem k1c : 0 + 70 + 70 + a + 62 + b + 70 + 70 + c ≤ jJ a b c d := by unfold jJ; omega
theorem k1d : 0 + 70 + 70 + a + 62 + b + 70 + 70 + c + 62 ≤ jJ a b c d := by unfold jJ; omega
theorem k1e : 0 + 70 + 70 + a + 62 + b + 70 + 70 + c + 62 + d ≤ jJ a b c d := by unfold jJ; omega

/-- **`state_derived`'s `Fits`**: `self` empty, so `pair`'s budget at most `446`. -/
theorem sdFit {n0 n p E : Nat} (hn : n ≤ n0 + (0 + 70 + 70 + a + 62 + b + 70 + 70 + c + 62 + d))
    (hp : p + 6 * n0 ≤ 6 * n0 + 446) (hE : n0 + jJ a b c d ≤ E) : n + (376 + p) ≤ E := by
  unfold jJ at hE; omega

/-- **`alloc`'s `Fits`** after `state_derived`. -/
theorem alFit {n0 n n1 p E : Nat} (hn : n ≤ n0 + (0 + 70 + 70 + a + 62 + b + 70 + 70 + c + 62 + d))
    (hp : p + 6 * n0 ≤ 6 * n0 + 446) (h1 : n1 ≤ n + (376 + p)) (hE : n0 + jJ a b c d ≤ E) : n1 + 127 ≤ E := by
  unfold jJ at hE; omega

/-- **The heap used by label 79**, the five builders' `280` left. -/
theorem at79 {n0 n n1 n2 p : Nat} (hn : n ≤ n0 + (0 + 70 + 70 + a + 62 + b + 70 + 70 + c + 62 + d))
    (hp : p + 6 * n0 ≤ 6 * n0 + 446) (h1 : n1 ≤ n + (376 + p)) (h2 : n2 ≤ n1 + 127) :
    n2 + 280 ≤ n0 + jJ a b c d := by
  unfold jJ; omega

end Bounds


/-- `J1F` and `NEXT` at most two `prod`s, a `col` and two `add`s above entry. -/
def J1B (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  FlushesJumpF.J1F env top ret regs m R M ∧ (env.next M).toNat ≤ (env.next m).toNat + (0 + 70 + 70 + aN1 + 62 + aN2)

/-- `J2F` and `NEXT` at most four `prod`s, two `col`s and four `add`s above entry. -/
def J2B (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  FlushesJumpF.J2F env top ret regs m R M ∧
    (env.next M).toNat ≤ (env.next m).toNat + (0 + 70 + 70 + aN1 + 62 + aN2 + 70 + 70 + aF1 + 62 + aF2)

set_option rv_sym.heap true in
/-- **From label 41** (pc 83): `FlushesJumpF.p41F` with no abort, `NEXT` carried across `nfp`'s builders. -/
theorem p41B {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC needP needA : Nat} (hnC : 176 + needC ≤ need) (hnP : 176 + needP ≤ need)
    (hnA : 176 + needA ≤ need)
    (hcol : ColBF env p L.col.idx needC) (hprod : ProdSBF env p L.prod.idx needP)
    (hadd : FormAddGB.SpecGB env p L.add.idx needA)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hfit : (env.next m).toNat + JT (jJ aN1 aN2 aF1 aF2) ≤ env.heapEnd.toNat)
    (h141 : ∀ R M, J2B env top ret regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 141, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, J1B env top ret regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 83, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hJ
  obtain ⟨⟨⟨r2, r8, hH, hM, hF, G0, B0⟩, U0⟩, hX⟩ := hJ
  have hE : True → (env.next m).toNat + jJ aN1 aN2 aF1 aF2 ≤ env.heapEnd.toNat := fun _ => hE_of hfit
  replace hX : True → (env.next M).toNat ≤ (env.next m).toNat + (0 + 70 + 70 + aN1 + 62 + aN2) := fun _ => hX
  clear hfit
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩ := hH
  have hadd' : HoldsT env p L.add.idx needA
      (fun regs m => APre env regs m ∧ Hide (∃ f os lo2 hi2, Extra env f os (env.next M) lo2 hi2 regs m ∧
        Fits env (fun _ _ => asBudget f os) regs m))
      (fun regs m r' m' => APost env regs m r' m' ∧ Hide (∀ f os lo2 hi2, Extra env f os (env.next M) lo2 hi2 regs m →
        SelfV env (env.next M) (regs .x10) m' (Model.addRust f ⟨os⟩).terms ∧
          (env.next m').toNat ≤ (env.next m).toNat + asBudget f os)) FormAddT.OutT :=
    hadd (env.next M)
  have hnM : (env.next m).toNat ≤ (env.next M).toNat := hF.2.2.2
  replace hM : True → MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M := fun _ => hM
  replace hF : True → FInv env m (top + 18446744073709551448#64) (env.next m).toNat M := fun _ => hF
  replace G0 : True → FormT env M (top + 18446744073709551496#64) := fun _ => G0
  replace B0 : True → Fresh40 M (top + 18446744073709551496#64) (env.next m).toNat (env.next M).toNat :=
    fun _ => B0
  replace U0 : True → FormIn (env.next m) (env.next M) M (top + 18446744073709551496#64) npc := fun _ => U0
  rv_introT r2
  rv_symT hp stop [141] with [hL, hnC, hnP, hnA] using [hcol, hprod, hadd']
  · exact (hM trivial).2.2.1
  · exact (hM trivial).1.2.1
  · exact fitJ (hX trivial) k1a (hE trivial)
  · exact fitJ (bndJ (hX trivial) hret1_21) k1b (hE trivial)
  all_goals
    obtain ⟨t120, -, -, t96, -, -, t72, -, -, t48, -, -⟩ := fnat (top := top) (by omega)
    have n1 := hret1_14.1
    have n2 := hret2_14.1
    obtain ⟨M1, F1, A1, BA1⟩ := cstep (d := top + 18446744073709551544#64) hW h16 hlim (hM trivial) (hF trivial)
      ⟨by omega, by omega⟩ (by omega) hret1_14 rfl hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_22
    obtain ⟨G1, B1⟩ := ckeep (d := top + 18446744073709551544#64) hlim htl hret1_14 rfl
      (G0 trivial) (B0 trivial) (Nat.le_refl _) (by omega) (by omega) (by omega)
    obtain ⟨M2, F2, P2, BP2⟩ := cstep (d := top + 18446744073709551568#64) hW h16 hlim M1 F1
      ⟨by omega, by omega⟩ (by omega) hret2_14 rfl hret2_16 ⟨hret2_17, hret2_18⟩ hret2_15 hret2_22
    obtain ⟨G2, B2⟩ := ckeep (d := top + 18446744073709551568#64) hlim htl hret2_14 rfl
      G1 B1 n1 (by omega) (by omega) (by omega)
    obtain ⟨A2, BA2⟩ := ckeep (d := top + 18446744073709551568#64) hlim htl hret2_14 rfl
      A1 BA1 (Nat.le_refl _) (by omega) (by omega) (by omega)
    have U1 := fx_term (d := top + 18446744073709551544#64) hlim htl hret1_14 rfl (by omega) ⟨by omega, by omega⟩
      (by omega) (Nat.le_refl _) (U0 trivial)
    have U2 := fx_term (d := top + 18446744073709551568#64) hlim htl hret2_14 rfl (by omega) ⟨by omega, by omega⟩
      (by omega) (by omega) U1
    have X1 := exJ (a := top + 18446744073709551544#64) hlim htl ⟨by omega, by omega⟩ hret2_14 rfl
      ⟨hret1_19, hret1_20⟩ n1 (MemoryIfT.blk_of hret1_16) hret2_16 ⟨hret2_19, hret2_20⟩
  · exact apre hlim htl (s := top + 18446744073709551520#64) ⟨by omega, by omega⟩ (by omega)
      ⟨by omega, by omega⟩ (by omega) A2 P2 BA2 BP2 rfl rfl rfl (by rw [s48_8]; rfl) (by rw [s48_16]; rfl)
  · refine hide_iff.2 ⟨_, _, _, _, X1 _ rfl rfl rfl, ?_⟩
    unfold Fits; beta_reduce
    exact fitJ (bndJ (bndJ (hX trivial) hret1_21) hret2_21) k1c (hE trivial)
  · have W3 := (hide_iff.1 hret3_17) _ _ _ _ (X1 _ rfl rfl rfl)
    exact fitJ (bndJ (bndJ (bndJ (hX trivial) hret1_21) hret2_21) W3.2) k1d (hE trivial)
  all_goals
    have W3 := (hide_iff.1 hret3_17) _ _ _ _ (X1 _ rfl rfl rfl)
    have n3 := hret3_14.1
    have n4 := hret4_14.1
    have hN := (hF trivial).2.2.2
    have U3 := fx_add (s := top + 18446744073709551520#64) (g := top + 18446744073709551544#64) hlim htl hret3_14
      rfl rfl (Fresh40.mono BA2 (Nat.le_refl _) n2) (by omega) (by omega) ⟨by omega, by omega⟩ (by omega)
      (by omega) (Nat.le_refl _) (by omega) U2
    obtain ⟨M3, F3, C3, BC3, K3⟩ := astep (s := top + 18446744073709551520#64) (f := top + 18446744073709551544#64)
      hW h16 hlim M2 F2 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (Fresh40.mono BA2 (Nat.le_refl _) n2) hN
      (by omega)
      hret3_14 hret3_16 rfl rfl rfl hret3_15 hret3_18
    obtain ⟨G3, B3⟩ := K3 _ _ _ G2 B2 (Nat.le_refl _) (by omega) (by omega) (by omega)
    obtain ⟨M4, F4, D4, BD4⟩ := cstep (d := top + 18446744073709551568#64) hW h16 hlim M3 F3
      ⟨by omega, by omega⟩ (by omega) hret4_14 rfl hret4_16 ⟨hret4_17, hret4_18⟩ hret4_15 hret4_22
    obtain ⟨G4, B4⟩ := ckeep (d := top + 18446744073709551568#64) hlim htl hret4_14 rfl
      G3 B3 (by omega) (by omega) (by omega) (by omega)
    obtain ⟨C4, BC4⟩ := ckeep (d := top + 18446744073709551568#64) hlim htl hret4_14 rfl
      C3 BC3 (Nat.le_refl _) (by omega) (by omega) (by omega)
    have U4 := fx_term (d := top + 18446744073709551568#64) hlim htl hret4_14 rfl (by omega) ⟨by omega, by omega⟩
      (by omega) (by omega) U3
    have X2 := exJ (a := top + 18446744073709551520#64) hlim htl ⟨by omega, by omega⟩ hret4_14 rfl
      W3.1 (by omega) BC3 hret4_16 ⟨hret4_19, hret4_20⟩
  · exact apre hlim htl (s := top + 18446744073709551544#64) ⟨by omega, by omega⟩ (by omega)
      ⟨by omega, by omega⟩ (by omega) C4 D4 BC4 BD4 rfl rfl rfl (by rw [s48_8]; rfl) (by rw [s48_16]; rfl)
  · refine hide_iff.2 ⟨_, _, _, _, X2 _ rfl rfl rfl, ?_⟩
    unfold Fits; beta_reduce
    exact fitJ (bndJ (bndJ (bndJ (bndJ (hX trivial) hret1_21) hret2_21) W3.2) hret4_21) k1e (hE trivial)
  · have W5 := (hide_iff.1 hret5_17) _ _ _ _ (X2 _ rfl rfl rfl)
    have n5 := hret5_14.1
    have U5 := fx_add (s := top + 18446744073709551544#64) (g := top + 18446744073709551520#64) hlim htl hret5_14
      rfl rfl (Fresh40.mono BC4 (Nat.le_refl _) n4) (by omega) (by omega) ⟨by omega, by omega⟩ (by omega)
      (by omega) (by omega) (by omega) U4
    obtain ⟨M5, F5, N5, BN5, K5⟩ := astep (s := top + 18446744073709551544#64) (f := top + 18446744073709551520#64)
      hW h16 hlim M4 F4 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (Fresh40.mono BC4 (Nat.le_refl _) n4) hN
      (by omega)
      hret5_14 hret5_16 rfl rfl rfl hret5_15 hret5_18
    obtain ⟨G5, B5⟩ := K5 _ _ _ G4 B4 (Nat.le_refl _) (by omega) (by omega) (by omega)
    exact h141 _ _ ⟨⟨⟨⟨rfl, r8, ⟨k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩, M5, F5, G5,
      Fresh40.mono B5 (Nat.le_refl _) (by omega)⟩, N5, Fresh40.mono BN5 hN (Nat.le_refl _)⟩,
      formIn_mono U5 (by omega), formIn_lo W5.1.1 hnM⟩,
      bndJ (bndJ (bndJ (bndJ (bndJ (hX trivial) hret1_21) hret2_21) W3.2) hret4_21) W5.2⟩


/-- `state_derived`'s no-abort and functional preconditions at `{}`, `npc`, `nfp`, sealed so that the executor leaves
    them as one goal. -/
@[irreducible] def SDPreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  StateDerivedB.PreB env regs m ∧ StateDerivedF.PreF env {} npc nfp regs m

/-- `state_derived`'s postcondition, heap use, value and footprint, sealed so that the executor keeps them as one
    hypothesis. -/
@[irreducible] def SDPostB (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  (StateDerivedT.PostT env regs m r' m' ∧
    (env.next m').toNat ≤ (env.next m).toNat + StateDerivedB.sdBudget regs m) ∧
    FlushesIn env m' (regs .x10) fl0 ∧ ∀ x : Word, FFoot m' (regs .x10) x →
      FFoot m (regs .x10) x ∨ (env.next m).toNat ≤ x.toNat ∨ TermBlk m (regs .x11) x ∨ TermBlk m (regs .x12) x

set_option rv_sym.heap true in
/-- **From label 70** (pc 141): `FlushesJumpF.p70F` with no abort, the heap left for label 79 on. -/
theorem p70B {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needS needA : Nat} (hnS : 176 + needS ≤ need) (hnA : 176 + needA ≤ need)
    (hsd : HoldsT env p L.stateDerived.idx needS (SDPreB env) (SDPostB env) PairT.OutT)
    (hal : HoldsT env p L.alloc.idx needA
      (fun regs m => AllocPre regs m ∧ BytecodeB.FitsS env Runtime.AllocB.allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Runtime.AllocB.allocBudget regs m))
    (hpanic : Runtime.Aborts env p L.panicNounwindFmt.idx 0)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hfit : (env.next m).toNat + JT (jJ aN1 aN2 aF1 aF2) ≤ env.heapEnd.toNat)
    (h159 : ∀ R M N, R .x2 = top + 18446744073709551440#64 → R .x8 = regs .x10 → Hi regs R →
      MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M → FInv env m (top + 18446744073709551448#64) N M →
      N ≤ (R .x10).toNat → (R .x10).toNat % 8 = 0 → (R .x10).toNat + 120 = (env.next M).toNat →
      FlIn env N M (top + 18446744073709551448#64) fl0 →
      (env.next M).toNat + 280 ≤ (env.next m).toNat + jJ aN1 aN2 aF1 aF2 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 159, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, J2B env top ret regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 141, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hJ
  obtain ⟨⟨⟨⟨r2, r8, hH, hM, hF, G1, B1⟩, G2, B2⟩, U1, U2⟩, hX⟩ := hJ
  have hEb : True → (env.next m).toNat + jJ aN1 aN2 aF1 aF2 ≤ env.heapEnd.toNat := fun _ => hE_of hfit
  replace hX : True → (env.next M).toNat ≤
      (env.next m).toNat + (0 + 70 + 70 + aN1 + 62 + aN2 + 70 + 70 + aF1 + 62 + aF2) := fun _ => hX
  clear hfit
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
  · unfold SDPreB StateDerivedB.PreB StateDerivedF.PreF
    refine ⟨⟨?_, ?_⟩, ?_, hE trivial, env.next m, hnM, U1 trivial, U2 trivial, (hB trivial _).1, (hB trivial _).2⟩
    rotate_left
    · unfold Fits StateDerivedB.sdBudget
      exact sdFit (hX trivial) (pair_le (hF trivial) rfl) (hEb trivial)
    all_goals
      rw [show StateDerivedT.PreT env = SDPre env from by unfold SDPre; rfl]
      exact sd_pre hW h16 hlim (hF trivial) (G1 trivial) (G2 trivial) rfl rfl rfl rfl
  · have N1 := hret1_16
    unfold SDPostB StateDerivedB.sdBudget at N1
    have := alFit (hX trivial) (pair_le (hF trivial) rfl) N1.1.2 (hEb trivial)
    rw [BytecodeB.fitsS_eq]
    simp only [Fits, Runtime.AllocB.allocBudget, Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte,
      BitVec.toNat_ofNat]
    omega
  · exfalso
    have h1 := hret2_16
    rw [hc] at h1
    have := hWM.next_ge
    have := hret1_14.1
    simp only [BitVec.toNat_ofNat, Nat.zero_mod] at h1
    omega
  have N1 := hret1_16
  unfold SDPostB StateDerivedB.sdBudget at N1
  unfold SDPostB at hret1_16
  obtain ⟨⟨hS, -⟩, hv, hg⟩ := hret1_16
  obtain ⟨M1, F1⟩ := sdstep hW hlim (hM trivial) (hF trivial) (G1 trivial) (B1 trivial) (G2 trivial) (B2 trivial)
    hret1_14 rfl hret1_17 hret1_15 hS.1 hg
  have fl1' := FlushesInBuild.FlIn.of (env := env) (a := top + 18446744073709551448#64) hv F1.1.1 F1.1.2.1
  obtain ⟨M2, F2⟩ := alloc_step hW h16 hlim M1 F1 hret2_14 hret2_20 hret2_15
  have fl2' : FlIn env (env.next m1).toNat m2 (top + 18446744073709551448#64) fl0 := by
    have hlay := env.layout
    have htl := hW.top_le
    obtain ⟨q168, q176⟩ := self_nat (top := top) (by omega)
    exact fl1'.keep (fun x hx => keep_call hret2_14 (by omega) (.inr hx) id)
      fun b l1 l2 => keep_call hret2_14 (by omega) (.inl (by omega)) id
  have N2 := hret2_19
  simp only [Runtime.AllocB.allocBudget, Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte,
    BitVec.toNat_ofNat] at N2
  have h79 := at79 (hX trivial) (pair_le (hF trivial) rfl) N1.1.2 N2
  refine h159 _ _ _ rfl r8 ⟨k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩ M2 F2 hret2_16 hret2_17 ?_ fl2' h79
  rw [Tactic.rf_get_x10, ← hret2_18]; rfl

/-- The no-abort precondition, sealed so that the executor keeps it as one hypothesis. -/
@[irreducible] def PreBS (env : Env) (regs : Reg → Word) (m : MachineState) : Prop := PreB env regs m

theorem preBS_eq : PreBS env = PreB env := by unfold PreBS; rfl

set_option rv_sym.heap true in
/-- **`flushes_jump` never aborts** where the heap holds `JT (jJ aN1 aN2 aF1 aF2)`, and returns
    `Model.flushesJumpRust`, with 176 bytes of stack beyond its callees'. -/
theorem totalB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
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
    (hprod : ProdSBF env p L.prod.idx needP) (hadd : FormAddGB.SpecGB env p L.add.idx needD)
    (hcol : ColBF env p L.col.idx needC)
    (hsd : HoldsT env p L.stateDerived.idx needS (SDPreB env) (SDPostB env) PairT.OutT)
    (hal : StateDerivedB.AllocW env p L.alloc.idx needA) (hconst : ConstBF env p L.constant.idx)
    (hbc : ∀ fl ops, HoldsT env p L.bytecode.idx needB (BytecodeB.PreB env fl ops)
      (fun regs m r' m' => BytecodeF.PostF env fl ops regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + BytecodeB.bcBudget ops regs m) PairT.OutT)
    (hmc : ∀ fl addr c cols, HoldsT env p L.memoryCols.idx needM (MemoryColsB.PreB env fl addr c cols)
      (fun regs m r' m' => (MemoryColsF.PostF env fl addr cols regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + MemoryColsB.mcBudget addr c cols regs m) ∧
        PairFootT.Grows env m m' (regs .x10)) PairT.OutT)
    (hpanic : Runtime.Aborts env p L.panicNounwindFmt.idx 0) : SpecB env p i need := by
  have hal' : HoldsT env p L.alloc.idx needA
      (fun regs m => AllocPre regs m ∧ BytecodeB.FitsS env Runtime.AllocB.allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Runtime.AllocB.allocBudget regs m) := by
    rw [BytecodeB.fitsS_eq]; exact hal
  have hbc' : HoldsT env p L.bytecode.idx needB (FlushesSetB.BCPreB env fl0 FlushesSetF.ops)
      (FlushesSetB.BCPostB env fl0 FlushesSetF.ops) PairT.OutT := by
    unfold FlushesSetB.BCPreB FlushesSetB.BCPostB; exact hbc _ _
  have hmcF : ∀ fl addr c cols, HoldsT env p L.memoryCols.idx needM (FlushesSetB.MCPreB env fl addr c cols)
      (FlushesSetB.MCPostB env fl addr c cols) PairT.OutT := by
    unfold FlushesSetB.MCPreB FlushesSetB.MCPostB; exact hmc
  suffices h : HoldsT env p i need (PreBS env) (PostF env) OutT by rwa [preBS_eq] at h
  rv_autoT hp stop [83] with [hL, hnP, hnD, hnC] using [hprod, hadd (env.next m), hcol]
  all_goals
    have hPB : PreB env regs m := by rw [← preBS_eq]; exact hpre_6
    have hEb : True → (env.next m).toNat + jJ aN1 aN2 aF1 aF2 ≤ env.heapEnd.toNat := fun _ => hE_of hPB.2
    have hfitT : True → (env.next m).toNat + JT (jJ aN1 aN2 aF1 aF2) ≤ env.heapEnd.toNat := fun _ => hPB.2
    have hP : PreT env regs m := hPB.1
    clear hPB
    have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
    have htl := hpre_8.top_le
    have hn0 := ent_next (ret := ret) (regs := regs) hpre_8 hlim
    have hn0' := congrArg BitVec.toNat hn0
    have hX0 : (env.next m).toNat ≤ (env.next m).toNat + 0 := Nat.le_refl _
  · exact fitJ hX0 k0a (hEb trivial)
  · exact fitJ (bndJ hX0 hret1_21) k0b (hEb trivial)
  all_goals
    obtain ⟨M0, F0, -⟩ := ent_ok (ret := ret) (regs := regs) hpre_8 hpre_7 hlim hpre_4 hpre_5
    obtain ⟨t120, -, -, t96, -, -, t72, -, -, t48, -, -⟩ := fnat (top := top) (by omega)
    have n0 := F0.2.2.2
    have e1 := hret1_16
    rw [← hn0] at e1
    have n1 := hret1_14.1
    have n2 := hret2_14.1
    obtain ⟨M1, F1, A1, BA1⟩ := cstep (d := top + 18446744073709551544#64) hpre_8 hpre_7 hlim M0 F0
      ⟨by omega, by omega⟩ (by omega) hret1_14 rfl e1 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_22
    obtain ⟨M2, F2, P2, BP2⟩ := cstep (d := top + 18446744073709551568#64) hpre_8 hpre_7 hlim M1 F1
      ⟨by omega, by omega⟩ (by omega) hret2_14 rfl hret2_16 ⟨hret2_17, hret2_18⟩ hret2_15 hret2_22
    obtain ⟨A2, BA2⟩ := ckeep (d := top + 18446744073709551568#64) hlim htl hret2_14 rfl
      A1 BA1 (Nat.le_refl _) (by omega) (by omega) (by omega)
    have X1 := exJ (a := top + 18446744073709551544#64) hlim htl ⟨by omega, by omega⟩ hret2_14 rfl
      ⟨hret1_19, hret1_20⟩ (hn0'.symm.le.trans n1) (MemoryIfT.blk_of hret1_16) hret2_16 ⟨hret2_19, hret2_20⟩
  · exact apre hlim htl (s := top + 18446744073709551520#64) ⟨by omega, by omega⟩ (by omega)
      ⟨by omega, by omega⟩ (by omega) A2 P2 BA2 BP2 rfl rfl rfl (by rw [s48_8]; rfl) (by rw [s48_16]; rfl)
  · refine hide_iff.2 ⟨_, _, _, _, X1 _ rfl rfl rfl, ?_⟩
    unfold Fits; beta_reduce
    exact fitJ (bndJ (bndJ hX0 hret1_21) hret2_21) k0c (hEb trivial)
  · have W3 := (hide_iff.1 hret3_17) _ _ _ _ (X1 _ rfl rfl rfl)
    exact fitJ (bndJ (bndJ (bndJ hX0 hret1_21) hret2_21) W3.2) k0d (hEb trivial)
  all_goals
    have W3 := (hide_iff.1 hret3_17) _ _ _ _ (X1 _ rfl rfl rfl)
    have n3 := hret3_14.1
    have n4 := hret4_14.1
    obtain ⟨M3, F3, C3, BC3, -⟩ := astep (s := top + 18446744073709551520#64) (f := top + 18446744073709551544#64)
      hpre_8 hpre_7 hlim M2 F2 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (Fresh40.mono BA2 (Nat.le_refl _) n2)
      n0 (by have := F2.2.2.2; omega) hret3_14 hret3_16 rfl rfl rfl hret3_15 hret3_18
    obtain ⟨M4, F4, D4, BD4⟩ := cstep (d := top + 18446744073709551568#64) hpre_8 hpre_7 hlim M3 F3
      ⟨by omega, by omega⟩ (by omega) hret4_14 rfl hret4_16 ⟨hret4_17, hret4_18⟩ hret4_15 hret4_22
    obtain ⟨C4, BC4⟩ := ckeep (d := top + 18446744073709551568#64) hlim htl hret4_14 rfl
      C3 BC3 (Nat.le_refl _) (by omega) (by omega) (by omega)
    have BC3' : Fresh40 m3 (top + 18446744073709551520#64) (env.next m).toNat (env.next m3).toNat := by
      rw [← hn0']; exact BC3
    have X2 := exJ (a := top + 18446744073709551520#64) hlim htl ⟨by omega, by omega⟩ hret4_14 rfl
      W3.1 (hn0'.symm.le.trans (n1.trans (n2.trans n3))) BC3' hret4_16 ⟨hret4_19, hret4_20⟩
  · exact apre hlim htl (s := top + 18446744073709551496#64) ⟨by omega, by omega⟩ (by omega)
      ⟨by omega, by omega⟩ (by omega) C4 D4 BC4 BD4 rfl rfl rfl (by rw [s48_8]; rfl) (by rw [s48_16]; rfl)
  · refine hide_iff.2 ⟨_, _, _, _, X2 _ rfl rfl rfl, ?_⟩
    unfold Fits; beta_reduce
    exact fitJ (bndJ (bndJ (bndJ (bndJ hX0 hret1_21) hret2_21) W3.2) hret4_21) k0e (hEb trivial)
  · have W5 := (hide_iff.1 hret5_17) _ _ _ _ (X2 _ rfl rfl rfl)
    have n5 := hret5_14.1
    obtain ⟨M5, F5, N5, BN5, -⟩ := astep (s := top + 18446744073709551496#64) (f := top + 18446744073709551520#64)
      hpre_8 hpre_7 hlim M4 F4 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (Fresh40.mono BC4 (Nat.le_refl _) n4)
      n0 (by have := F4.2.2.2; omega) hret5_14 hret5_16 rfl rfl rfl hret5_15 hret5_18
    have c1 := col1_of hpre_8 hd1 hck1
    have c2 := col1_of hpre_8 hd2 hck2
    have c3 := col1_of hpre_8 hd3 hck3
    have hpA := FlushesSetB.prodAB_of hprod
    have h172 := FlushesJumpTailB.p172B hp hL hnM fl_eq (hmcF _ _ _ _) c3 hk hpre_3 hpre_8 hpre_7 (hfitT trivial) hP
      hpre_2
    have h158 := FlushesJumpTailB.p158B hp hL hnM hnP (hmcF _ _ _ _) hpA c2 hpre_3 hpre_8 hpre_7 (hfitT trivial)
      h172
    have h144 := FlushesJumpTailB.p144B hp hL hnM hnP (hmcF _ _ _ _) hpA c1 hpre_3 hpre_8 hpre_7 (hfitT trivial)
      h158
    have h104 := FlushesJumpTailB.p104B hp hL hnB hnP hbc' hpA hpre_3 hpre_8 hpre_7 (hfitT trivial) h144
    have h79 := FlushesJumpTailB.p79B hp hL hnK hnC hconst (BytecodeB.colAB_of hcol) hpre_3 hpre_8 hpre_7
      (hfitT trivial) h104
    have h70 := p70B hp hL hnS hnA hsd hal' hpanic hpre_3 hpre_8 hpre_7 (hfitT trivial) h79
    have h41 := p41B hp hL hnC hnP hnD hcol hprod hadd hpre_3 hpre_8 hpre_7 (hfitT trivial) h70
    exact h41 _ _ ⟨⟨⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, M5, F5, N5,
      Fresh40.mono BN5 n0 (Nat.le_refl _)⟩, W5.1.1⟩,
      bndJ (bndJ (bndJ (bndJ (bndJ hX0 hret1_21) hret2_21) W3.2) hret4_21) W5.2⟩

/-! ## `state_derived` at a lower heap end, and the heap use -/

section Raise

variable {H : Word}

theorem sdPreT_raise {regs : Reg → Word} {m : MachineState} (h : StateDerivedT.PreT (env.lowerHeap H) regs m) :
    StateDerivedT.PreT env regs m :=
  ⟨⟨AddScaledLowerB.vecT_raise h.1.1, AddScaledLowerB.vecT_raise h.1.2.1, h.1.2.2⟩, h.2.1,
    CountedB.flushesFormT_raise h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, AddScaledLowerB.formT_raise h.2.2.2.2.2.1,
    AddScaledLowerB.formT_raise h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

end Raise

/-- **`state_derived` with no abort, its heap use, its value at `{}`, `npc`, `nfp` and its footprint at a lower heap
    end**: its no-abort contract there and its functional and footprint contracts at `e₀`
    (`HoldsT.of_holds_lower`); `FlushesIn`, `ArgsIn` and the footprint read only `NEXT` besides the memory. -/
theorem sdB_lower {e₀ : Env} {h : Word} {p : Lprog (Op Reg) Reg} {i need : Nat}
    (he : e₀.heapEnd.toNat ≤ 0x78000000)
    (hw : HoldsT (e₀.lowerHeap h) p i need (StateDerivedB.PreB (e₀.lowerHeap h))
      (fun regs m r' m' => StateDerivedT.PostT (e₀.lowerHeap h) regs m r' m' ∧
        ((e₀.lowerHeap h).next m').toNat ≤ ((e₀.lowerHeap h).next m).toNat + StateDerivedB.sdBudget regs m)
      PairT.OutT)
    (hf : StateDerivedF.SpecF e₀ p i need) (hft : StateDerivedFootT.SpecF e₀ p i need) :
    HoldsT (e₀.lowerHeap h) p i need (SDPreB (e₀.lowerHeap h)) (SDPostB (e₀.lowerHeap h)) PairT.OutT := by
  have hw' : HoldsT (e₀.lowerHeap h) p i need (SDPreB (e₀.lowerHeap h))
      (fun regs m r' m' => StateDerivedT.PostT (e₀.lowerHeap h) regs m r' m' ∧
        ((e₀.lowerHeap h).next m').toNat ≤ ((e₀.lowerHeap h).next m).toNat + StateDerivedB.sdBudget regs m)
      PairT.OutT :=
    hw.mono (fun _ _ _ _ ⟨⟨he', hs, hst, hn, hP, hal⟩, hW⟩ =>
      ⟨⟨he', hs, hst, hn, by unfold SDPreB at hP; exact hP.1, hal⟩, hW⟩)
      (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h
  refine (HoldsT.of_holds_lower hw' ((hf {} npc nfp).and_both hft).holds_abort fun _ _ hP hW => ?_).mono
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ ⟨⟨ha, hf', hs, hq, hq'⟩, hc⟩ => ⟨⟨ha, hf', hs, ?_⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h
  · unfold SDPreB at hP
    exact ⟨⟨⟨sdPreT_raise hP.2.1, hP.2.2.1, hP.2.2.2⟩, sdPreT_raise hP.1.1⟩, hW.raise he⟩
  · unfold SDPostB
    exact ⟨hq, hq'.1.2, hq'.2.2⟩

/-- **`PreB` at the heap end `NEXT + JT (jJ aN1 aN2 aF1 aF2)`**: `PreT` reads no heap. -/
theorem preB_lower {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m)
    (hle : (env.next m).toNat + JT (jJ aN1 aN2 aF1 aF2) = hE.toNat) : PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨-, -, -, -, ⟨hP, hf⟩, -⟩, -⟩ := h
  have hf' : (env.next m).toNat + JT (jJ aN1 aN2 aF1 aF2) ≤ env.heapEnd.toNat := hf
  have hhE : hE.toNat ≤ env.heapEnd.toNat := hle ▸ hf'
  refine ⟨hP, ?_⟩
  unfold Fits
  rw [Env.lowerHeap_heapEnd hhE]
  exact Nat.le_of_eq hle

/-- **`flushes_jump`'s heap use**: `NEXT` at most `JT (jJ aN1 aN2 aF1 aF2)` higher (`HoldsT.within`). -/
theorem within {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecB env p i need)
    (hl : ∀ hE, SpecB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreB env)
      (fun regs m r' m' => PostF env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + JT (jJ aN1 aN2 aF1 aF2))
      OutT :=
  HoldsT.within (Pre := fun e => PreB e) (B := fun _ _ => JT (jJ aN1 aN2 aF1 aF2)) h hl
    fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Layout.FlushesJumpB

/-- info: 'Rv64mc.Proof.Layout.FlushesJumpB.totalB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.FlushesJumpB.totalB

/-- info: 'Rv64mc.Proof.Layout.FlushesJumpB.within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.FlushesJumpB.within
