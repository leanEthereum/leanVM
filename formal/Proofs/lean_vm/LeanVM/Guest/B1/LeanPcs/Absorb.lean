/-
  LeanVM.Guest.B1.LeanPcs.Absorb

  B1 for `lean_pcs_absorb_pair`, `lean_pcs_absorb` and its loop: the whole blocks of a claim's and a
  statement's hashes.
-/

module

public import LeanVM.Guest.B1.LeanPcs.AbsorbRef
public import LeanVM.Guest.B1.Common.Basic
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreData
import LeanVM.Guest.B1.Eq.RsEqRun
import LeanVM.Core.Lemmas
import LeanVM.Guest.B1.Common.Find
import LeanVM.KernelRfl
meta import LeanVM.Guest.Ref.Elab
meta import LeanVM.Guest.B1.LeanPcs.AbsorbRef

/-!
# `lean_pcs_absorb`, linked

`lean_pcs_absorb_pair`, `lean_pcs_absorb`'s loop and `lean_pcs_absorb` are each linked to their reference
functions (`ap_linked`, `al_linked`, `ab_linked`: one kernel evaluation of the link check each,
against a map computed when this module is elaborated).

* **`lean_pcs_absorb_pair_iff`**: the pair's core relation is `AbsorbPairM`.
* `lean_pcs_absorb_loop_iff`: the loop from `1`, guarded as `lean_pcs_absorb` calls it, holds exactly when
  `pairs_g = g^m` and every pair `j < m` holds (`guarded_loop_rel_iff`).
* **`lean_pcs_absorb_iff`**: `lean_pcs_absorb`'s core relation is `AbsorbM`.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM.Guest LeanVM.Core LeanVM.Guest.Ref

meta section

deriving instance Lean.ToExpr for ApName
deriving instance Lean.ToExpr for AlName
deriving instance Lean.ToExpr for AbName

/-- The core function of the stable name `s`. -/
def coreOf (s : String) : Lean.Name := Lean.Name.str (Lean.Name.str `LeanVM.Guest.Fn s) "core"

/-- `ap_map%`: the map of `lean_pcs_absorb_pair`'s core function and `apRef`, as a literal. -/
syntax (name := apMapStx) "ap_map%" : term

/-- `al_map%`: the map of `lean_pcs_absorb`'s loop and `alRef`, as a literal. -/
syntax (name := alMapStx) "al_map%" : term

/-- `ab_map%`: the map of `lean_pcs_absorb`'s core function and `abRef`, as a literal. -/
syntax (name := abMapStx) "ab_map%" : term

open Lean Elab Term in
def elabApMap : TermElab := fun _ _ => do
  return Ref.Elab.mapE (infer (← Ref.Elab.decFn (coreOf "lean_pcs_absorb_pair")) apRef)

open Lean Elab Term in
def elabAlMap : TermElab := fun _ _ => do
  return Ref.Elab.mapE (infer (← Ref.Elab.decFn (coreOf "lean_pcs_absorb_loop0"))
    (alRef 0 0 fun _ _ _ => True))

open Lean Elab Term in
def elabAbMap : TermElab := fun _ _ => do
  return Ref.Elab.mapE (infer (← Ref.Elab.decFn (coreOf "lean_pcs_absorb")) (abRef 0 fun _ _ _ => True))

end

attribute [local term_elab apMapStx] elabApMap
attribute [local term_elab alMapStx] elabAlMap
attribute [local term_elab abMapStx] elabAbMap

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.B1 LeanVM.Guest.B1.Digest
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-! ## The links -/

/-- `lean_pcs_absorb_pair`'s map, computed at elaboration. -/
noncomputable def apMap : Map ApName := ap_map%

/-- **`lean_pcs_absorb_pair`'s core function is linked to `apRef`.** -/
theorem ap_linked : apMap.check Fn.«lean_pcs_absorb_pair».core apRef = true := by decide +kernel

/-- `lean_pcs_absorb`'s loop's map, computed at elaboration. -/
noncomputable def alMap : Map AlName := al_map%

/-- **`lean_pcs_absorb`'s loop is linked to `alRef`**, calls included. -/
theorem al_linked : alMap.checkC Fn.«lean_pcs_absorb_loop0».core
    (alRef fn_idx% «lean_pcs_absorb_pair» fn_idx% «lean_pcs_absorb_loop0»
      fun rd => coreProgram.Rel rd fn_idx% «lean_pcs_absorb_loop0») = true := by
  decide +kernel

/-- `lean_pcs_absorb`'s map, computed at elaboration. -/
noncomputable def abMap : Map AbName := ab_map%

/-- **`lean_pcs_absorb`'s core function is linked to `abRef`**, calls included. -/
theorem ab_linked : abMap.checkC Fn.«lean_pcs_absorb».core
    (abRef fn_idx% «lean_pcs_absorb_loop0» fun rd => coreProgram.Rel rd fn_idx% «lean_pcs_absorb_loop0») =
      true := by
  decide +kernel

/-! ## The meanings -/

/-- **`lean_pcs_absorb_pair`'s core IR is its meaning.** -/
theorem lean_pcs_absorb_pair_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «lean_pcs_absorb_pair» args rets ↔ AbsorbPairM rd args rets :=
  ((rel_iff_sem find% «lean_pcs_absorb_pair» _ _).trans (Map.check_sem_iff ap_linked _ _)).trans
    (apRef_sem _ _)

/-- **`lean_pcs_absorb`'s loop from `1`**, guarded as `lean_pcs_absorb` calls it: `pairs_g = g^m`, and every
pair `j < m` holds. -/
theorem lean_pcs_absorb_loop_iff (rd : Reader) (pg msg chain : E) :
    (IsInK (1 + pg) ∧
        (1 + pg ≠ 0 → coreProgram.Rel rd fn_idx% «lean_pcs_absorb_loop0» [1, pg, msg, chain] [])) ↔
      ∃ m < ordG, pg = gen ^ m ∧ PairsAt rd msg chain m :=
  guarded_loop_rel_iff
    (B := fun x => AbsorbPairM rd [msg * x ^ pairCells, chain * x ^ keccakState] [])
    (fun d x h => by
      obtain ⟨hpair, hK, hnext⟩ := (alRef_semC _ _ _ x pg msg chain).mp
        ((Map.checkC_semC_iff al_linked _ _).mp
          ((relN_succ_iff find% «lean_pcs_absorb_loop0» d _ _).mp h))
      exact ⟨(lean_pcs_absorb_pair_iff rd _ _).mp (relN_le_rel _ d _ _ _ hpair), hK, hnext⟩)
    (fun x hB hK hnext => (rel_iff_sem find% «lean_pcs_absorb_loop0» _ _).mpr
      ((Map.checkC_semC_iff al_linked _ _).mpr ((alRef_semC _ _ _ x pg msg chain).mpr
        ⟨(lean_pcs_absorb_pair_iff rd _ _).mpr hB, hK, hnext⟩)))

/-- `abRef`'s call names the loop's relation. -/
theorem ab_callsOk (rd : Reader) : Cmd.CallsOk (coreProgram.Rel rd) rd
    (abRef fn_idx% «lean_pcs_absorb_loop0»
      fun rd => coreProgram.Rel rd fn_idx% «lean_pcs_absorb_loop0»).body :=
  (Cmd.callsOk_append _ _).mpr ⟨(Cmd.callsOk_append _ _).mpr ⟨⟨trivial, trivial⟩,
    (Cmd.callsOk_unroll _ _ _).mpr fun _ _ _ => ⟨trivial, trivial⟩⟩,
    ⟨trivial, fun _ _ => Iff.rfl, trivial⟩, trivial⟩

/-- **`lean_pcs_absorb`'s core IR is its meaning.** -/
theorem lean_pcs_absorb_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «lean_pcs_absorb» args rets ↔ AbsorbM rd args rets := by
  refine ((rel_iff_sem find% «lean_pcs_absorb» _ _).trans
    (Map.checkC_sem_iff ab_linked _ _ (ab_callsOk rd))).trans ((abRef_sem _ _ _ _).trans ?_)
  rcases args with _ | ⟨msg, _ | ⟨pg, _ | ⟨_, _⟩⟩⟩ <;>
    simp only [AbsorbAt, AbsorbM, exists_false, lean_pcs_absorb_loop_iff]
  constructor
  · rintro ⟨chain, hr, hz, hl, he⟩
    exact ⟨hr, chain, hz, hl, he⟩
  · rintro ⟨hr, chain, hz, hl, he⟩
    exact ⟨chain, hr, hz, hl, he⟩

end
end LeanVM.Guest.B1.LeanPcs
