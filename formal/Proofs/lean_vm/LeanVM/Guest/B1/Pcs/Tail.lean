/-
  LeanVM.Guest.B1.Pcs.Tail

  B1 for `pcs_keccak_tail` and `pcs_shake_tail`: the last blocks of a claim's and a statement's
  hashes, at every specialization.
-/

module

public import LeanVM.Guest.B1.Pcs.TailRef
public import LeanVM.Guest.B1.Common.Basic
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreData
import LeanVM.Guest.B1.Common.Find
import LeanVM.KernelRfl
import Mathlib.Tactic.IntervalCases
meta import LeanVM.Guest.Ref.Elab
meta import LeanVM.Guest.B1.Pcs.TailRef

/-!
# The tails, linked

`pcs_keccak_tail__L{sel}` and `pcs_shake_tail__L{sel}`, `sel = j + 9 odd < PCS_TAILS`, are each
linked to `ktailRef j odd` and `stailRef j odd` (`ktail_linked`, `stail_linked`: one kernel
evaluation of the link check a specialization, against a map computed when this module is
elaborated).

* `ktailFns`, `stailFns`: the specializations, by `sel`; `ktailMaps`, `stailMaps`: their maps.
* **`pcs_keccak_tail_iff`**, **`pcs_shake_tail_iff`**: from a record holding `S`, a
  specialization's core relation is `KTailM` or `STailM` at its `sel`.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM.Guest LeanVM.Core LeanVM.Guest.Ref

meta section

deriving instance Lean.ToExpr for TlName

/-- `kt_map% sel`: the map of `pcs_keccak_tail__L{sel}`'s core function and `ktailRef`, as a
literal. -/
syntax (name := ktMapStx) "kt_map% " num : term

/-- `st_map% sel`: the map of `pcs_shake_tail__L{sel}`'s core function and `stailRef`, as a
literal. -/
syntax (name := stMapStx) "st_map% " num : term

open Lean Elab Term in
def elabKtMap : TermElab := fun stx _ => do
  let s := stx[1].isNatLit?.getD 0
  let n := Name.str (Name.str `LeanVM.Guest.Fn s!"pcs_keccak_tail__L{s}") "core"
  return Ref.Elab.mapE (infer (← Ref.Elab.decFn n) (ktailRef (s % 9) (decide (9 ≤ s))))

open Lean Elab Term in
def elabStMap : TermElab := fun stx _ => do
  let s := stx[1].isNatLit?.getD 0
  let n := Name.str (Name.str `LeanVM.Guest.Fn s!"pcs_shake_tail__L{s}") "core"
  return Ref.Elab.mapE (infer (← Ref.Elab.decFn n) (stailRef (s % 9) (decide (9 ≤ s))))

end

attribute [local term_elab ktMapStx] elabKtMap
attribute [local term_elab stMapStx] elabStMap

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.B1 LeanVM.Guest.B1.Digest LeanVM.Guest.Memory
open LeanVM.Protocol

@[expose] public section

/-- **`pcs_keccak_tail`'s specializations**, by `sel`. -/
def ktailFns : List FnId :=
  [fn_idx% «pcs_keccak_tail__L0», fn_idx% «pcs_keccak_tail__L1», fn_idx% «pcs_keccak_tail__L2»,
    fn_idx% «pcs_keccak_tail__L3», fn_idx% «pcs_keccak_tail__L4», fn_idx% «pcs_keccak_tail__L5»,
    fn_idx% «pcs_keccak_tail__L6», fn_idx% «pcs_keccak_tail__L7», fn_idx% «pcs_keccak_tail__L8»,
    fn_idx% «pcs_keccak_tail__L9», fn_idx% «pcs_keccak_tail__L10», fn_idx% «pcs_keccak_tail__L11»,
    fn_idx% «pcs_keccak_tail__L12», fn_idx% «pcs_keccak_tail__L13», fn_idx% «pcs_keccak_tail__L14»,
    fn_idx% «pcs_keccak_tail__L15», fn_idx% «pcs_keccak_tail__L16», fn_idx% «pcs_keccak_tail__L17»]

/-- **`pcs_shake_tail`'s specializations**, by `sel`. -/
def stailFns : List FnId :=
  [fn_idx% «pcs_shake_tail__L0», fn_idx% «pcs_shake_tail__L1», fn_idx% «pcs_shake_tail__L2»,
    fn_idx% «pcs_shake_tail__L3», fn_idx% «pcs_shake_tail__L4», fn_idx% «pcs_shake_tail__L5»,
    fn_idx% «pcs_shake_tail__L6», fn_idx% «pcs_shake_tail__L7», fn_idx% «pcs_shake_tail__L8»,
    fn_idx% «pcs_shake_tail__L9», fn_idx% «pcs_shake_tail__L10», fn_idx% «pcs_shake_tail__L11»,
    fn_idx% «pcs_shake_tail__L12», fn_idx% «pcs_shake_tail__L13», fn_idx% «pcs_shake_tail__L14»,
    fn_idx% «pcs_shake_tail__L15», fn_idx% «pcs_shake_tail__L16», fn_idx% «pcs_shake_tail__L17»]

/-- The maps of `pcs_keccak_tail`'s specializations, computed at elaboration. -/
noncomputable def ktailMaps : List (Map TlName) :=
  [kt_map% 0, kt_map% 1, kt_map% 2, kt_map% 3, kt_map% 4, kt_map% 5,
    kt_map% 6, kt_map% 7, kt_map% 8, kt_map% 9, kt_map% 10, kt_map% 11,
    kt_map% 12, kt_map% 13, kt_map% 14, kt_map% 15, kt_map% 16, kt_map% 17]

/-- The maps of `pcs_shake_tail`'s specializations, computed at elaboration. -/
noncomputable def stailMaps : List (Map TlName) :=
  [st_map% 0, st_map% 1, st_map% 2, st_map% 3, st_map% 4, st_map% 5,
    st_map% 6, st_map% 7, st_map% 8, st_map% 9, st_map% 10, st_map% 11,
    st_map% 12, st_map% 13, st_map% 14, st_map% 15, st_map% 16, st_map% 17]

/-- **Every `pcs_keccak_tail__L{sel}` is linked to `ktailRef`** at its `sel`. -/
theorem ktail_linked : ∀ s < pcsTails, ∃ fn, coreProgram.find? (ktailFns.getD s 0) = some fn ∧
    (ktailMaps.getD s ⟨[]⟩).check fn (ktailRef (tailJ s) (tailOdd s)) = true := by
  intro s hs
  interval_cases s
  · exact ⟨_, find% «pcs_keccak_tail__L0», by decide +kernel⟩
  · exact ⟨_, find% «pcs_keccak_tail__L1», by decide +kernel⟩
  · exact ⟨_, find% «pcs_keccak_tail__L2», by decide +kernel⟩
  · exact ⟨_, find% «pcs_keccak_tail__L3», by decide +kernel⟩
  · exact ⟨_, find% «pcs_keccak_tail__L4», by decide +kernel⟩
  · exact ⟨_, find% «pcs_keccak_tail__L5», by decide +kernel⟩
  · exact ⟨_, find% «pcs_keccak_tail__L6», by decide +kernel⟩
  · exact ⟨_, find% «pcs_keccak_tail__L7», by decide +kernel⟩
  · exact ⟨_, find% «pcs_keccak_tail__L8», by decide +kernel⟩
  · exact ⟨_, find% «pcs_keccak_tail__L9», by decide +kernel⟩
  · exact ⟨_, find% «pcs_keccak_tail__L10», by decide +kernel⟩
  · exact ⟨_, find% «pcs_keccak_tail__L11», by decide +kernel⟩
  · exact ⟨_, find% «pcs_keccak_tail__L12», by decide +kernel⟩
  · exact ⟨_, find% «pcs_keccak_tail__L13», by decide +kernel⟩
  · exact ⟨_, find% «pcs_keccak_tail__L14», by decide +kernel⟩
  · exact ⟨_, find% «pcs_keccak_tail__L15», by decide +kernel⟩
  · exact ⟨_, find% «pcs_keccak_tail__L16», by decide +kernel⟩
  · exact ⟨_, find% «pcs_keccak_tail__L17», by decide +kernel⟩

/-- **Every `pcs_shake_tail__L{sel}` is linked to `stailRef`** at its `sel`. -/
theorem stail_linked : ∀ s < pcsTails, ∃ fn, coreProgram.find? (stailFns.getD s 0) = some fn ∧
    (stailMaps.getD s ⟨[]⟩).check fn (stailRef (tailJ s) (tailOdd s)) = true := by
  intro s hs
  interval_cases s
  · exact ⟨_, find% «pcs_shake_tail__L0», by decide +kernel⟩
  · exact ⟨_, find% «pcs_shake_tail__L1», by decide +kernel⟩
  · exact ⟨_, find% «pcs_shake_tail__L2», by decide +kernel⟩
  · exact ⟨_, find% «pcs_shake_tail__L3», by decide +kernel⟩
  · exact ⟨_, find% «pcs_shake_tail__L4», by decide +kernel⟩
  · exact ⟨_, find% «pcs_shake_tail__L5», by decide +kernel⟩
  · exact ⟨_, find% «pcs_shake_tail__L6», by decide +kernel⟩
  · exact ⟨_, find% «pcs_shake_tail__L7», by decide +kernel⟩
  · exact ⟨_, find% «pcs_shake_tail__L8», by decide +kernel⟩
  · exact ⟨_, find% «pcs_shake_tail__L9», by decide +kernel⟩
  · exact ⟨_, find% «pcs_shake_tail__L10», by decide +kernel⟩
  · exact ⟨_, find% «pcs_shake_tail__L11», by decide +kernel⟩
  · exact ⟨_, find% «pcs_shake_tail__L12», by decide +kernel⟩
  · exact ⟨_, find% «pcs_shake_tail__L13», by decide +kernel⟩
  · exact ⟨_, find% «pcs_shake_tail__L14», by decide +kernel⟩
  · exact ⟨_, find% «pcs_shake_tail__L15», by decide +kernel⟩
  · exact ⟨_, find% «pcs_shake_tail__L16», by decide +kernel⟩
  · exact ⟨_, find% «pcs_shake_tail__L17», by decide +kernel⟩

/-- **`pcs_keccak_tail`'s core IR is its meaning**, at every specialization, from a record holding
`S`. -/
theorem pcs_keccak_tail_iff {s : ℕ} (hs : s < pcsTails) {rd : Reader} {st blk pad0 pad1 : E}
    {S : KeccakState} (hS : RecState rd st S) (rets : List E) :
    coreProgram.Rel rd (ktailFns.getD s 0) [st, blk, pad0, pad1] rets ↔
      KTailM (tailJ s) (tailOdd s) rd S blk pad0 pad1 rets := by
  obtain ⟨fn, hf, hl⟩ := ktail_linked s hs
  exact ((rel_iff_sem hf _ _).trans (Map.check_sem_iff hl _ _)).trans
    (ktailRef_sem (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))) _ hS rets)

/-- **`pcs_shake_tail`'s core IR is its meaning**, at every specialization, from a record holding
`S`. -/
theorem pcs_shake_tail_iff {s : ℕ} (hs : s < pcsTails) {rd : Reader} {st blk pad : E}
    {S : KeccakState} (hS : RecState rd st S) (rets : List E) :
    coreProgram.Rel rd (stailFns.getD s 0) [st, blk, pad] rets ↔
      STailM (tailJ s) (tailOdd s) rd S blk pad rets := by
  obtain ⟨fn, hf, hl⟩ := stail_linked s hs
  exact ((rel_iff_sem hf _ _).trans (Map.check_sem_iff hl _ _)).trans
    (stailRef_sem (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))) _ hS rets)

end
end LeanVM.Guest.B1.Pcs
