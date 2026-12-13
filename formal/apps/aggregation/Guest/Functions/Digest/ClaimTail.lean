/-
  Guest.Functions.Digest.ClaimTail

  The function level for `claim_list_tail`: the dispatch on a claim list's rest.
-/

module

public import Guest.Functions.Digest.ClaimLast
public import Guest.Functions.Digest.Interface
public import Guest.CoreData
import Guest.Functions.Common.Find
import Common.KernelRfl

/-!
# `claim_list_tail(state, blk, rest)`, linked

`tailRef` is `claim_list_tail` of `guests/lean_ethereum.py`: a `match` on `log(rest)` whose arm `k`
calls `claim_list_last(state, blk, k)`, a call whose relation is that specialization's meaning
`ClaimLastM k` (`cl_iff`). The link check (`tail_linked`, calls included) makes its core relation
`ClaimTailM` (`claim_list_tail_iff`).
-/

namespace LeanVM.Guest.Functions.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open Common.Parameters

@[expose] public section

/-- The names of `claim_list_tail`. -/
inductive TlName where
  | st | blk | rest | d0 | d1
  deriving DecidableEq

instance : Coded TlName where
  code
    | .st => 0
    | .blk => 1
    | .rest => 2
    | .d0 => 3
    | .d1 => 4

/-- Arm `k` of the dispatch: the call of `claim_list_last__L{k}`. -/
def tailArm (k : ℕ) : List (Cmd TlName) :=
  [.call (clNames.getD k 0) (ClaimLastM k) [.v .st, .v .blk] [.v .d0, .v .d1]]

/-- **`claim_list_tail(state, blk, rest)`.** -/
def tailRef : Func TlName where
  params := [.st, .blk, .rest]
  body := [.match_ (.v .rest) ((List.range claimGroup).map tailArm)]
  rets := [.v .d0, .v .d1]

/-- **`claim_list_tail(state, blk, rest)`'s meaning**: `rest = g^k` for a `k < 17`, and the digest
is `claim_list_last`'s at `k` (`ClaimLastM`). -/
def ClaimTailM (rd : Reader) : List E → List E → Prop
  | [st, blk, rest], [d0, d1] => ∃ k < claimGroup, rest = ofK (addressOfIndex k) ∧
      ClaimLastM k rd [st, blk] [d0, d1]
  | _, _ => False

/-- **`tailRef` is its meaning.** -/
theorem tailRef_sem (rd : Reader) (args rets : List E) :
    tailRef.Sem rd args rets ↔ ClaimTailM rd args rets := by
  constructor
  · rintro ⟨ρ, rfl, hb, rfl⟩
    simp only [tailRef, Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, Tm.eval,
      Cmd.satArms_iff] at hb
    obtain ⟨i, hi, hw, ha⟩ := hb
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range, tailArm, Cmd.satList_cons, Cmd.satList_nil,
      and_true, Cmd.Sat, List.map, Tm.eval] at ha
    exact ⟨i, hi, by simpa using hw, ha⟩
  · intro hm
    obtain ⟨st, blk, rest, d0, d1, rfl, rfl⟩ : ∃ st blk rest d0 d1,
        args = [st, blk, rest] ∧ rets = [d0, d1] := by
      match args, rets, hm with
      | [st, blk, rest], [d0, d1], _ => exact ⟨st, blk, rest, d0, d1, rfl, rfl⟩
    obtain ⟨k, hk, hr, hl⟩ := hm
    let ρ : TlName → E := fun
      | .st => st | .blk => blk | .rest => rest | .d0 => d0 | .d1 => d1
    refine ⟨ρ, rfl, ?_, rfl⟩
    simp only [tailRef, Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, Tm.eval,
      Cmd.satArms_iff]
    refine ⟨k, by simpa using hk, by simpa using hr, ?_⟩
    simp only [List.getElem_map, List.getElem_range, tailArm, Cmd.satList_cons, Cmd.satList_nil,
      and_true, Cmd.Sat, List.map, Tm.eval]
    exact hl

/-- **`claim_list_tail`'s core function is linked to `tailRef`**, calls included. -/
theorem tail_linked : LinkedC Fn.«claim_list_tail».core tailRef = true := by
  decide +kernel

private theorem callsOkArms_map {C : CallRel} {rd : Reader} (f : ℕ → List (Cmd TlName)) :
    ∀ l : List ℕ, (∀ x ∈ l, Cmd.CallsOk C rd (f x)) → Cmd.CallsOkArms C rd (l.map f)
  | [], _ => trivial
  | x :: l, h => ⟨h x (by simp), callsOkArms_map f l fun y hy => h y (by simp [hy])⟩

/-- **`claim_list_tail`'s core IR is its meaning.** -/
theorem claim_list_tail_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «claim_list_tail» args rets ↔ ClaimTailM rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «claim_list_tail») (f := fn% «claim_list_tail»)
    (by kernel_rfl)) _ _).trans <|
    (Map.checkC_sem_iff tail_linked _ _
      ⟨callsOkArms_map _ _ fun k hk => ⟨cl_iff rd k (List.mem_range.mp hk), trivial⟩, trivial⟩).trans
      (tailRef_sem rd _ _)

end
end LeanVM.Guest.Functions.Digest
