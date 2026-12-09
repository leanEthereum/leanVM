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
# `claim_list_tail__L{f}(state, blk, rest)`, linked

`tailRef f` is `claim_list_tail` of `guests/lean_ethereum.py` at `fresh = f`: a `match` on
`log(rest)` whose arm `k` calls `claim_list_last(state, blk, k, f)`, a call whose relation is that
specialization's meaning `ClaimLastM k f` (`cl_iff`). The link check (`tail_linked{f}`, calls
included) makes its core relation `ClaimTailM f` (`claim_list_tail{f}_iff`).
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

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

/-- Arm `k` of the dispatch at `fresh = f`: the call of `claim_list_last__L{k}_L{f}`. -/
def tailArm (f k : ℕ) : List (Cmd TlName) :=
  [.call (clNames.getD (17 * f + k) 0) (ClaimLastM k f) [.v .st, .v .blk] [.v .d0, .v .d1]]

/-- **`claim_list_tail(state, blk, rest, fresh)`** at `fresh = f`. -/
def tailRef (f : ℕ) : Func TlName where
  params := [.st, .blk, .rest]
  body := [.match_ (.v .rest) ((List.range claimGroup).map (tailArm f))]
  rets := [.v .d0, .v .d1]

/-- **`claim_list_tail(state, blk, rest, fresh)`'s meaning** at `fresh = f`: `rest = g^k` for a
`k < 17`, and the digest is `claim_list_last`'s at `k` (`ClaimLastM`). -/
def ClaimTailM (f : ℕ) (rd : Reader) : List E → List E → Prop
  | [st, blk, rest], [d0, d1] => ∃ k < claimGroup, rest = ofK (addressOfIndex k) ∧
      ClaimLastM k f rd [st, blk] [d0, d1]
  | _, _ => False

/-- **`tailRef` is its meaning.** -/
theorem tailRef_sem (f : ℕ) (rd : Reader) (args rets : List E) :
    (tailRef f).Sem rd args rets ↔ ClaimTailM f rd args rets := by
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

/-- **`claim_list_tail__L0`'s core function is linked to `tailRef 0`**, calls included. -/
theorem tail_linked0 : LinkedC Fn.«claim_list_tail__L0».core (tailRef 0) = true := by
  decide +kernel

/-- **`claim_list_tail__L1`'s core function is linked to `tailRef 1`**, calls included. -/
theorem tail_linked1 : LinkedC Fn.«claim_list_tail__L1».core (tailRef 1) = true := by
  decide +kernel

private theorem callsOkArms_map {C : CallRel} {rd : Reader} (f : ℕ → List (Cmd TlName)) :
    ∀ l : List ℕ, (∀ x ∈ l, Cmd.CallsOk C rd (f x)) → Cmd.CallsOkArms C rd (l.map f)
  | [], _ => trivial
  | x :: l, h => ⟨h x (by simp), callsOkArms_map f l fun y hy => h y (by simp [hy])⟩

/-- Arm `k`'s call names `claim_list_last__L{k}_L{f}`'s relation. -/
private theorem tailArm_ok (rd : Reader) {f : ℕ} (hf : f < 2) :
    ∀ k < claimGroup, Cmd.CallsOk (coreProgram.Rel rd) rd (tailArm f k) :=
  fun k hk => ⟨cl_iff rd k f hk hf, trivial⟩

/-- **`claim_list_tail__L0`'s core IR is its meaning.** -/
theorem claim_list_tail0_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «claim_list_tail__L0» args rets ↔ ClaimTailM 0 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «claim_list_tail__L0») (f := fn% «claim_list_tail__L0»)
    (by kernel_rfl)) _ _).trans <|
    (Map.checkC_sem_iff tail_linked0 _ _
      ⟨callsOkArms_map _ _ fun k hk => tailArm_ok rd (by omega) k (List.mem_range.mp hk), trivial⟩).trans
      (tailRef_sem 0 rd _ _)

/-- **`claim_list_tail__L1`'s core IR is its meaning.** -/
theorem claim_list_tail1_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «claim_list_tail__L1» args rets ↔ ClaimTailM 1 rd args rets :=
  (rel_iff_sem (coreProgram_find?_nth (j := idx% «claim_list_tail__L1») (f := fn% «claim_list_tail__L1»)
    (by kernel_rfl)) _ _).trans <|
    (Map.checkC_sem_iff tail_linked1 _ _
      ⟨callsOkArms_map _ _ fun k hk => tailArm_ok rd (by omega) k (List.mem_range.mp hk), trivial⟩).trans
      (tailRef_sem 1 rd _ _)

end
end LeanVM.Guest.B1.Digest
