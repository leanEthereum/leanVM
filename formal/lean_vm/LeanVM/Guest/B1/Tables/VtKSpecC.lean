/-
  LeanVM.Guest.B1.Tables.VtKSpecC

  `verify_tables` complete by re-chosen trees decorated on their token accesses, owning them.
-/

module

public import LeanVM.Guest.B1.Tables.VtKSpec
public import LeanVM.Guest.B1.Tables.VtLoopKeccakT
public import LeanVM.Guest.B1.Tables.VtPlain
public import LeanVM.Guest.B1.Tables.VtAccs
public import LeanVM.Guest.B1.Common.KSpecBridge
import LeanVM.Guest.B1.Tables.VtC.AOracle
import LeanVM.Guest.B1.Tables.VtC.AMain
import LeanVM.Parameters.Generator
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_tables

/-!
# `verify_tables`, complete and decorated

`VtHonest.zcHp H R`: the table sumcheck's round records' token cells from `R` (`recCell R (3j)`, `j ≤ n`) hold its
states `H.zcS j`.

`verify_tables_completeAtWWRKS`: `verify_tables_completeAtWWRK`'s conclusion by trees re-chosen at `vtU` (the tail
rounds' second cells too), decorated over every heap holding `zcHp` on the cells they access as tokens, their token
parameter of state `H.S` and their returned token of state `H.S'` (`Tree.KSpecOnIO`), owning those accesses
(`Tree.TokOwn`).
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.EndExec
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

/-! ## The round records' heap -/

open Classical in
/-- **The table sumcheck's heap**: round record `j`'s token cell from `R` holds the state after round `j`. -/
noncomputable def VtHonest.zcHp (H : VtHonest) (R : E) (A : K) : Option KeccakState :=
  if h : ∃ j, j ≤ H.n ∧ A = recCell R (3 * j) then some (H.zcS h.choose) else none

variable {H : VtHonest}

theorem zcHp_support {R : E} {A : K} (h : (H.zcHp R A).isSome = true) : ∃ j ≤ H.n, A = recCell R (3 * j) := by
  unfold VtHonest.zcHp at h
  split_ifs at h with hj
  · obtain ⟨j, hj, e⟩ := hj
    exact ⟨j, hj, e⟩
  · simp at h

/-- **A heap extending the records' heap holds the Spec's states at the records**, the pointer's address nonzero
and the records' cells below the generator's order. -/
theorem zcHp_ext {R : E} (hR : R.limb 0 ≠ 0) (hn : 3 * H.n < 2 ^ 64 - 1) {Hx : K → KeccakState}
    (hx : ∀ A s, H.zcHp R A = some s → Hx A = s) : ∀ j ≤ H.n, Hx (recCell R (3 * j)) = H.zcS j := by
  intro j hj
  have he : ∃ i, i ≤ H.n ∧ recCell R (3 * j) = recCell R (3 * i) := ⟨j, hj, rfl⟩
  apply hx
  unfold VtHonest.zcHp
  rw [dite_eq_left_of_eq_true (eq_true he)]
  obtain ⟨hi, e⟩ := he.choose_spec
  have e' := mul_left_cancel₀ hR e
  have hij : 3 * j = 3 * he.choose := gpow_injOn (by simp only [Set.mem_Iio]; omega)
    (by simp only [Set.mem_Iio]; omega) e'
  rw [show he.choose = j by omega]

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **`verify_tables_completeAtWWRK` by trees re-chosen at the tail rounds too, decorated on their round
records**, the records' cells its token accesses, owning them, reading but by its token loads only in its
caller's buffers or its data off its token cells. -/
theorem verify_tables_completeAtWWRKS {κ : ℕ} (hκ : 14 ≤ κ) {H : VtHonest} (h : H.Ok) (hs : VtShape H)
    (hμ : H.μ < 32) (hn : H.n < 31) (B : VtBases) (W : VtWords fs) {ω : Opcode → FnId → ℕ}
    (Ww : VtWeights ω) :
    CompleteAtDTBR fs cert κ fn_idx% «verify_tables» (H.linL B) (H.args B) (Returns (H.retsH B))
      (fun rd t ↦ (((∀ op, Budget.WeighsLe coreProgram (ω op) (vtWeightB Ww op) t) ∧
        ∃ σ ks, t = .node fn_idx% «verify_tables» σ H.sizes ks ∧ vtQn H B rd σ) ∧
        KeccakTokFn H.VtTok t fn_idx% «verify_tables» ∧ KeccakTokFn H.LTok t fn_idx% «verify_tables_loop0») ∧
        t.KSpecOnIO coreProgram guestTk (fun A ↦ ∃ b, (b, A) ∈ t.accs coreProgram guestTk)
          (fun ins outs ↦ ins 0 = H.S ∧ outs 0 = H.S') ∧ t.TokOwn coreProgram guestTk ∧
        t.PlainIn coreProgram guestTk (RegionL (H.linL B)))
      (vtMax fs W) :=
  (verify_tables_completeAtWWRP hκ h hs hμ hn B W Ww).reout (U := vtU) (ν := H.vtNu (ofK (addressOfIndex B.cur)))
    vtU_outOnly fun rd t _ hlow hL _ hv ⟨⟨hw, σ, ks, e, hq⟩, hK⟩ => by
      have hPI := vt_tree_plainIn (ν := H.vtNu (ofK (addressOfIndex B.cur))) h hs hμ hn (hlow.mono hκ) hL hv hK
      subst e
      have hq' := hq
      obtain ⟨o, rfl, hB, -⟩ := hq
      have hm : MemLay rd (H.linL (B.at o) ++ H.ownL (B.at o)) := fun q hq ↦
        (List.mem_append.mp hq).elim (hL q) (hB q)
      have hroot : reoutVal vtU (H.vtNu (ofK (addressOfIndex B.cur))) fn_idx% «verify_tables»
          (vtσ rd (vtW H (B.at o)) (H.args B)) = vtσ rd (vtW H (B.at o)) (H.args B) :=
        funext fun v => reoutVal_eq (by simp [vtU, vtL0U])
      have hE : (Memory.Tree.node fn_idx% «verify_tables» (vtσ rd (vtW H (B.at o)) (H.args B)) H.sizes ks).Every
          (H.L0Q rd) :=
        Memory.Tree.every_node.mpr ⟨fun he => absurd he (by decide :
          ¬fn_idx% «verify_tables» = fn_idx% «verify_tables_loop0»),
          vt_kids_l0Q (B := B.at o) h hs (hlow.mono hκ) hm hv⟩
      have hT : KeccakTokFn H.LTok ((Memory.Tree.node fn_idx% «verify_tables» (vtσ rd (vtW H (B.at o)) (H.args B))
          H.sizes ks).reout vtU (H.vtNu (ofK (addressOfIndex B.cur)))) fn_idx% «verify_tables_loop0» :=
        every_reout _ hE fun g σ hq hg => by
          subst hg
          rw [reoutVal_l0 (vt_l0Agree _)]
          exact l0Q_reout hlow.free_eq hq rfl
      have hW := fun op => weighsLe_reout (ν := H.vtNu (ofK (addressOfIndex B.cur))) vtU_outOnly hv (hw op)
      have hv' := valid_reout (ν := H.vtNu (ofK (addressOfIndex B.cur))) vtU_outOnly hlow.free_eq _ hv
      -- the decoration
      obtain ⟨z0, -, -, -⟩ := vtAllocVars_Z
      have hR : vtW H (B.at o) (val% «verify_tables» "zc_rounds") =
          ofK (addressOfIndex ((H.ownB (B.at o)).getD 91 0)) := by
        rw [← z0]; exact vtW_alloc H (B.at o) (by norm_num)
      have hR0 : (vtW H (B.at o) (val% «verify_tables» "zc_rounds")).limb 0 ≠ 0 := by
        rw [hR, limb_ofK]; exact pow_ne_zero _ g_ne_zero
      have hacc := vt_accs (ν := H.vtNu (ofK (addressOfIndex B.cur))) h hs hlow.free_eq (hlow.mono hκ) hB hL hv
      have hKS : ((Memory.Tree.node fn_idx% «verify_tables» (vtσ rd (vtW H (B.at o)) (H.args B))
          H.sizes ks).reout vtU (H.vtNu (ofK (addressOfIndex B.cur)))).KSpecOnIO coreProgram guestTk
            (fun A ↦ ∃ b, (b, A) ∈ ((Memory.Tree.node fn_idx% «verify_tables» (vtσ rd (vtW H (B.at o)) (H.args B))
              H.sizes ks).reout vtU (H.vtNu (ofK (addressOfIndex B.cur)))).accs coreProgram guestTk)
            (fun ins outs ↦ ins 0 = H.S ∧ outs 0 = H.S') := by
        refine ⟨H.zcHp (vtW H (B.at o) (val% «verify_tables» "zc_rounds")), fun A hA => ?_, fun Hx hx => ?_⟩
        · obtain ⟨j, hj, rfl⟩ := zcHp_support hA
          rw [hacc]
          exact ⟨false, chainAccs_read hj⟩
        · exact vt_kspec h hs hlow.free_eq (hlow.mono hκ) hB hL hv (zcHp_ext hR0 (by omega) hx)
      have hTO :=
        vt_tokOwn (ν := H.vtNu (ofK (addressOfIndex B.cur))) h hs hlow.free_eq (hlow.mono hκ) hB hL hv hR0
      rw [reout_node', hroot] at hv' hT hW hKS hTO hPI ⊢
      exact ⟨⟨⟨hW, _, _, rfl, hq'⟩, vt_keccakTokFn h hs hB hL hv', hT⟩, hKS, hTO, hPI⟩

end
end LeanVM.Guest.B1.Tables
