/-
  LeanVM.Guest.B1.Tables.Vt.Shared

  `verify_tables`' selector tables: the index MLE's factors, `1 + ζ`, and each table's shared
  nibble tables over the bus point above its height.
-/

module

public import LeanVM.Guest.B1.Tables.Vt.SharedT
public import LeanVM.Guest.B1.Tables.Squares
import LeanVM.Guest.B1.Eq.PlusOne
import LeanVM.Guest.B1.Selectors.SharedTables
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_tables
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.Eq.MeaningP
public import LeanVM.Guest.B1.Selectors.InterfaceP
public import LeanVM.Guest.B1.Tables.Base
import LeanVM.Guest.B1.Tables.Vt.Sort
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.IntervalCases

/-!
# The selector tables

* `vt_zeta1`: `zeta1` holds `1 + ζ_k` for the bus point's `μ` coordinates (`plus_one_run`);
* `vt_shared`: table `t`'s run `μ - τ_t` long (`shared_len[t] = g^(μ - τ_t)`) has its nibble
  tables at `shared_eq[t]`, `shared_g[t]` (`vt_sh{t}`), over the coordinates above `τ_t`, their
  complements and their shares (`shared_selector_tables`).
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.Verifier

@[expose] public section

theorem vtZeta1_check : stmtsEqb [.dispatch (.n (val% «verify_tables» "g_bus_mu")) plusOneRunNames [.n (val% «verify_tables» "zeta1"), .n (val% «verify_tables» "zeta")] [.n (val% «verify_tables» "zeta1_done")]]
    ((vtAt (pos% «verify_tables» "zeta1_done")).take 1) = true := by
  decide +kernel

theorem vt_word_g33 : vtW33 = ofK (Parameters.addressOfIndex 33) := by
  rw [vtW33, show (8589934592 : ℕ) = 2 ^ 33 by norm_num, word_two_pow (by norm_num),
    gen_pow_eq_ofK]

theorem vt_zeta1 {rd : Reader} {σ : Val} (h : VtH rd σ) {point : List E}
    (hz : ReadsAt rd (σ (.n (val% «verify_tables» "zeta"))) point) (hmu : σ (.n (val% «verify_tables» "g_bus_mu")) = gen ^ point.length)
    (hml : point.length < 34) : ReadsAt rd (σ (.n (val% «verify_tables» "zeta1"))) (point.map (1 + ·)) := by
  obtain ⟨j, hj, hjv, hrel⟩ := h.dispatchAt (pos% «verify_tables» "zeta1_done") _ _ _ _ vtZeta1_check
  have hj34 : j ≤ 33 := by simp [plusOneRunNames] at hj; omega
  rw [hmu, ← gen_pow_eq_ofK] at hjv
  obtain rfl : point.length = j := gen_pow_inj (by omega) (by omega) hjv
  have hm := (plus_one_run_holds _ hj34 rd _ _).mp
    (by rw [List.getD_eq_getElem _ _ hj]; exact hrel)
  simp only [List.map_cons, List.map_nil, MeaningPlusOneRun] at hm
  obtain ⟨⟨xs, hxl, hxs, hout⟩, -⟩ := hm
  obtain rfl := tbReadsAt_unique hxs hz hxl
  exact hout

theorem tbReadsAt_drop {rd : Reader} {p : E} {l : List E} (h : ReadsAt rd p l) (a : ℕ) :
    ReadsAt rd (p * gen ^ a) (l.drop a) := by
  rw [tbReadsAt_gen_pow_mul]
  intro k hk
  rw [List.getElem_drop]
  exact h _ _

theorem tbReadsAt_take {rd : Reader} {p : E} {l : List E} (h : ReadsAt rd p l) (a : ℕ) :
    ReadsAt rd p (l.take a) := fun k hk => by
  rw [List.getElem_take]; exact h _ _

theorem vt_shared_raw {μ : ℕ} (hμ : μ ≤ 32) (Lm : MemoryImage μ) {rd : Reader}
    (hrd : rd = Lm.read) {σ : Val} (h : VtH rd σ) {t : ℕ} (ht : t < 6) :
    σ (.n (val% «verify_tables» "g_bus_mu")) = σ (.n (vtShLen t)) * σ (.n ((val% «verify_tables» "kb[2]") + t)) ∧ (∃ d < 34, σ (.n (vtShLen t)) = gen ^ d) ∧
      coreProgram.Rel rd fn_idx% «shared_selector_tables»
        [σ (.n (vtEqV t)), σ (.n (vtGV t)), σ (.n (val% «verify_tables» "zeta")) * σ (.n ((val% «verify_tables» "kb[2]") + t)),
          σ (.n (val% «verify_tables» "zeta1")) * σ (.n ((val% «verify_tables» "kb[2]") + t)), σ (.n (val% «verify_tables» "g_squares")) * σ (.n ((val% «verify_tables» "kb[2]") + t)), σ (.n (vtShLen t))] [] := by
  have rc : ∀ {x y t1 t2 k : V}, σ k = vtW33 → (Atom.rangeCheck x y t1 t2 k).Holds rd σ →
      ∃ d < 34, σ x = gen ^ d := fun hk hr =>
    vt_rc hμ Lm hrd (K := 34) (by omega) (by norm_num) (by rw [hk]; exact vt_word_g33) hr
  interval_cases t
  · obtain ⟨a, b, c, d⟩ := vt_sh0 h; exact ⟨a, rc c b, d⟩
  · obtain ⟨a, b, c, d⟩ := vt_sh1 h; exact ⟨a, rc c b, d⟩
  · obtain ⟨a, b, c, d⟩ := vt_sh2 h; exact ⟨a, rc c b, d⟩
  · obtain ⟨a, b, c, d⟩ := vt_sh3 h; exact ⟨a, rc c b, d⟩
  · obtain ⟨a, b, c, d⟩ := vt_sh4 h; exact ⟨a, rc c b, d⟩
  · obtain ⟨a, b, c, d⟩ := vt_sh5 h; exact ⟨a, rc c b, d⟩

/-- **Table `t`'s shared tables.** -/
theorem vt_shared {μ : ℕ} (hμ : μ ≤ 32) (Lm : MemoryImage μ) {rd : Reader}
    (hrd : rd = Lm.read) {σ : Val} (h : VtH rd σ)
    {point : List E} (hz : ReadsAt rd (σ (.n (val% «verify_tables» "zeta"))) point)
    (hmu : σ (.n (val% «verify_tables» "g_bus_mu")) = gen ^ point.length) (hml : point.length < 33)
    (hz1 : ReadsAt rd (σ (.n (val% «verify_tables» "zeta1"))) (point.map (1 + ·)))
    (hsq : ReadsAt rd (σ (.n (val% «verify_tables» "g_squares"))) gSquaresList)
    {t τ : ℕ} (ht : t < 6) (hτ : τ < 33) (hkbt : σ (.n ((val% «verify_tables» "kb[2]") + t)) = gen ^ τ) :
    ∃ d, σ (.n (vtShLen t)) = gen ^ d ∧ point.length = d + τ ∧
      RunTables rd (σ (.n (vtEqV t))) (σ (.n (vtGV t))) d
        (point.drop τ) ((point.map (1 + ·)).drop τ) ((gSquaresList.drop τ).take d) := by
  obtain ⟨m1, ⟨d, hd, hdv⟩, hcall⟩ := vt_shared_raw hμ Lm hrd h ht
  have ev := hkbt
  rw [hmu, hdv, ev, ← pow_add] at m1
  have hμd := gen_pow_inj (by omega) (by omega) m1
  refine ⟨d, hdv, hμd, ?_⟩
  have hs := shared_selector_tables_holds _ _ _ hcall
  simp only [SharedSelOut] at hs
  obtain ⟨n, hn, hnv, hrun⟩ := hs
  rw [hdv] at hnv
  obtain rfl := gen_pow_inj (by omega) (by omega) hnv
  rw [ev] at hrun
  have hsql : gSquaresList.length = 34 := by simp [gSquaresList]
  exact hrun _ _ _ (by simp; omega) (by simp; omega) (by simp [hsql]; omega)
    (tbReadsAt_drop hz τ) (tbReadsAt_drop hz1 τ) (tbReadsAt_take (tbReadsAt_drop hsq τ) d)

end
end LeanVM.Guest.B1.Tables
