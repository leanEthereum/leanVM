/-
  LeanVM.Guest.B1.Digest.ClaimTail

  B1 for `claim_list_tail`: the dispatch on a claim list's rest.
-/

module

public import LeanVM.Guest.B1.Digest.ClaimLast
public import LeanVM.Guest.B1.Digest.Interface
public import LeanVM.Guest.CoreData
import LeanVM.Guest.B1.Common.Find
import LeanVM.KernelRfl

/-!
# `claim_list_tail(state, blk, rest)`, linked

`tailRef W` is `claim_list_tail` of `guests/lean_ethereum.py`: a `match` on `log(rest)` whose arm `k`
calls `claim_list_last(state, blk, k)`, a call whose relation is that specialization's meaning
`ClaimLastM nc k` (`cl_iff`). The link check (`tail_linked5`, `tail_linked3`, calls included) makes its core relation
`ClaimTailM W.cells` (`claim_list_tail_iff`).
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

@[expose] public section

variable {nc : ℕ} {W : ListFns}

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
def tailArm (W : ListFns) (k : ℕ) : List (Cmd TlName) :=
  [.call (W.last.getD k 0) (ClaimLastM W.cells k) [.v .st, .v .blk] [.v .d0, .v .d1]]

/-- **`claim_list_tail(state, blk, rest)`.** -/
def tailRef (W : ListFns) : Func TlName where
  params := [.st, .blk, .rest]
  body := [.match_ (.v .rest) ((List.range claimGroup).map (tailArm W))]
  rets := [.v .d0, .v .d1]

/-- **`claim_list_tail(state, blk, rest)`'s meaning**: `rest = g^k` for a `k < 17`, and the digest
is `claim_list_last`'s at `k` (`ClaimLastM`). -/
def ClaimTailM (nc : ℕ) (rd : Reader) : List E → List E → Prop
  | [st, blk, rest], [d0, d1] => ∃ k < claimGroup, rest = ofK (addressOfIndex k) ∧
      ClaimLastM nc k rd [st, blk] [d0, d1]
  | _, _ => False

/-- **`tailRef` is its meaning.** -/
theorem tailRef_sem (rd : Reader) (args rets : List E) :
    (tailRef W).Sem rd args rets ↔ ClaimTailM W.cells rd args rets := by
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

/-- **`claim_list_tail__L5`'s core function is linked to `tailRef`**, calls included. -/
theorem tail_linked5 : LinkedC Fn.«claim_list_tail__L5».core (tailRef listFns5) = true := by
  decide +kernel

/-- **`claim_list_tail__L3`'s core function is linked to `tailRef`**, calls included. -/
theorem tail_linked3 : LinkedC Fn.«claim_list_tail__L3».core (tailRef listFns3) = true := by
  decide +kernel

private theorem callsOkArms_map {C : CallRel} {rd : Reader} (f : ℕ → List (Cmd TlName)) :
    ∀ l : List ℕ, (∀ x ∈ l, Cmd.CallsOk C rd (f x)) → Cmd.CallsOkArms C rd (l.map f)
  | [], _ => trivial
  | x :: l, h => ⟨h x (by simp), callsOkArms_map f l fun y hy => h y (by simp [hy])⟩

/-- **A core function linked to `tailRef W` has `ClaimTailM W.cells` as its relation.** -/
theorem claimTail_iff_of_linked (hW : W ∈ listFnsAll) {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    (h : LinkedC fn (tailRef W) = true) (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd f args rets ↔ ClaimTailM W.cells rd args rets :=
  (rel_iff_sem hf _ _).trans <|
    (Map.checkC_sem_iff h _ _
      ⟨callsOkArms_map _ _ fun k hk => ⟨cl_iff hW rd k (List.mem_range.mp hk), trivial⟩, trivial⟩).trans
      (tailRef_sem rd _ _)

/-- **`claim_list_tail`'s core IR is its meaning**, at a compiled size. -/
theorem claim_list_tail_iff (hW : W ∈ listFnsAll) (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd W.tail args rets ↔ ClaimTailM W.cells rd args rets :=
  forall_listFnsAll (p := fun W => ∀ args rets, coreProgram.Rel rd W.tail args rets ↔ ClaimTailM W.cells rd args rets)
    (claimTail_iff_of_linked listFns5_mem find% «claim_list_tail__L5» tail_linked5 rd)
    (claimTail_iff_of_linked listFns3_mem find% «claim_list_tail__L3» tail_linked3 rd) W hW args rets

end
end LeanVM.Guest.B1.Digest
