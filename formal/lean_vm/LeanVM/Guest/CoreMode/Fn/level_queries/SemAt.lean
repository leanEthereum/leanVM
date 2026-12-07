/-
  LeanVM.Guest.CoreMode.Fn.level_queries.SemAt

  `level_queries`' semantic contracts' obligations for core data of a deployed specialization.
-/

module

import LeanVM.Guest.CoreMode.Fn.level_queries.Sem
import LeanVM.Guest.B1.Whir.HelperAll
public import LeanVM.Guest.CoreMode.Fn.opening_queries.Data
public import LeanVM.Guest.CoreMode.Fn.level_repeats.Data
public import LeanVM.Guest.CoreData

/-!
# `level_queries`' specializations

`lq_semAt`: the obligations (`lq_semF`) for core data of a row of `lqTable`, whose body is its template
(`lqTable_ok`), given the contracts of the row's callees and that no run is exempt from the static checks.
-/

namespace LeanVM.Guest.CoreMode.Own.level_queries

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.B1 (merkleCapName)
open LeanVM.Guest.B1.Whir
open LeanVM.Guest.CoreMode.Own.level_repeats (lrpSem)
open LeanVM.Guest.CoreMode.Own.opening_queries (oqSem)

public section

/-- **`level_queries`' obligations for a deployed specialization**, a row `e` of `lqTable`. -/
theorem lq_semAt {rd : Reader} {Cf : CFun} {σ : Val} {e : FnId × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ}
    (he : e ∈ lqTable) (hfind : coreProgram.find? e.1 = some Cf.fn) (hsm : Cf.sm e.1 = none)
    (hoq : Cf.sm (oqName e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 (e.2.2.2.2.2.1 - e.2.2.2.2.2.2.1)) = some oqSem)
    (hlrp : Cf.sm levelRepeatsName = some lrpSem) (hcap : Cf.sm (merkleCapName e.2.2.2.2.2.2.1) = none)
    (hff : Cf.sm (finalFoldsName e.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.2.1) = none)
    (hxpre : ∀ q ∈ Cf.xpre, false = true) (hxpost : ∀ q ∈ Cf.xpost, false = true)
    (hholds : ∀ es vs, walk σ Cf.fn.body = .ret es vs → ∀ e ∈ es, e.Holds rd σ) : SemF Cf rd σ := by
  obtain ⟨fn, hf, -, hb⟩ := lqTable_ok e he
  obtain rfl : fn = Cf.fn := Option.some.inj (hf.symm.trans hfind)
  exact lq_semF hb (by rw [Program.id_of_find? hfind]; exact hsm) hoq hlrp hcap hff
    (List.eq_nil_iff_forall_not_mem.mpr fun q hq ↦ Bool.false_ne_true (hxpre q hq))
    (List.eq_nil_iff_forall_not_mem.mpr fun q hq ↦ Bool.false_ne_true (hxpost q hq)) hholds

end

end LeanVM.Guest.CoreMode.Own.level_queries
