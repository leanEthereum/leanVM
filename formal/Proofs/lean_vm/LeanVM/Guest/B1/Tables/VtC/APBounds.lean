/-
  LeanVM.Guest.B1.Tables.VtC.APBounds

  `verify_tables`' calls' bounds after its prefix.
-/

module

public import LeanVM.Guest.B1.Tables.VtC.AObl
import Mathlib.Data.List.GetD

/-!
# The bounds after the prefix

`vtBsW_tail`: `vtBsW`'s entries `123` and `124` are the rounds loop's run and `Kf` of
`eq_prefix_chain_rev` (`vt_tags`, by the kernel). `fs_le_total`: a valid tree takes at least its
function's frame.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Core.Value LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM.Guest.B1.Main (MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr)

@[expose] public section

/-- A call statement's kind and callee. -/
def callTag : Stmt → ℕ × FnId
  | .call f _ _ => (0, f)
  | .dispatch .. => (1, 0)
  | .callIf _ f _ => (2, f)
  | _ => (3, 0)

theorem vt_tags : ((vtPre.filter callB).drop 123).map callTag =
    [(2, fn_idx% «verify_tables_loop0»), (0, fn_idx% «eq_prefix_chain_rev»)] := by decide +kernel

variable {fs : FnId → ℕ}

theorem vtBsW_getD (W : VtWords fs) (n i : ℕ) :
    (vtBsW W n).getD i 0 = ((vtPre.filter callB)[i]?.map (vtCallBnd W.Kf W.Ksh (vtRunB fs W.K10 n))).getD 0 := by
  rw [vtBsW, vtBs, List.getD_eq_getElem?_getD, List.getElem?_map]

theorem vt_tag_at {k : ℕ} (hk : k < 2) : ∃ s, (vtPre.filter callB)[123 + k]? = some s ∧
    callTag s = ([(2, fn_idx% «verify_tables_loop0»),
      (0, fn_idx% «eq_prefix_chain_rev»)] : List (ℕ × FnId)).getD k (3, 0) := by
  have hl : ((vtPre.filter callB).drop 123).length = 2 := by
    have := congrArg List.length vt_tags; simpa using this
  have hlt : 123 + k < (vtPre.filter callB).length := by rw [List.length_drop] at hl; omega
  refine ⟨_, List.getElem?_eq_getElem hlt, ?_⟩
  have e := congrArg (fun l ↦ l.getD k (3, 0)) vt_tags
  rw [← e, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_drop]

theorem callBnd_of_tag0 {Kf : FnId → ℕ} {Ksh K10n : ℕ} {s : Stmt} {f : FnId} (h : callTag s = (0, f))
    (hf : f ≠ fn_idx% «shared_selector_tables») : vtCallBnd Kf Ksh K10n s = Kf f := by
  cases s with
  | call g a r =>
    simp only [callTag, Prod.mk.injEq, true_and] at h
    subst h
    simp [vtCallBnd, hf]
  | _ => simp [callTag] at h

theorem callBnd_of_tag2 {Kf : FnId → ℕ} {Ksh K10n : ℕ} {s : Stmt} {f : FnId} (h : callTag s = (2, f)) :
    vtCallBnd Kf Ksh K10n s = K10n := by
  cases s with
  | callIf c g a => rfl
  | _ => simp [callTag] at h

/-- **`vtBsW`'s tail entries**: the rounds loop's run, `eq_prefix_chain_rev`'s. -/
theorem vtBsW_tail (W : VtWords fs) (n : ℕ) :
    (vtBsW W n).getD 123 0 = vtRunB fs W.K10 n ∧
      (vtBsW W n).getD 124 0 = W.Kf fn_idx% «eq_prefix_chain_rev» := by
  refine ⟨?_, ?_⟩
  · obtain ⟨s, hs, ht⟩ := vt_tag_at (k := 0) (by omega)
    rw [vtBsW_getD, hs, Option.map_some, Option.getD_some, callBnd_of_tag2 ht]
  · obtain ⟨s, hs, ht⟩ := vt_tag_at (k := 1) (by omega)
    rw [vtBsW_getD, hs, Option.map_some, Option.getD_some, callBnd_of_tag0 ht (by decide)]

/-- A valid tree of `g` takes at least `g`'s frame. -/
theorem fs_le_total {rd : Reader} {g : FnId} {t : Tree} {args rets : List E} (hn : t.name = g)
    (hv : t.Valid coreProgram rd args rets) : fs g ≤ t.total fs := by
  cases t with
  | node f σ bufs ks =>
    simp only [Tree.name] at hn
    subst hn
    simp only [Tree.total]
    omega
  | phantom f σ => exact hv.elim

end
end LeanVM.Guest.B1.Tables
