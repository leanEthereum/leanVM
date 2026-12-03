/-
  Rv64mcFaithful.ProofF.Whir.DeriveConfig.Table

  **What `derive_config` reads of the image's static data, and the Model's values it computes**, checked by the
  kernel over the whole window (`log_inv_rate` in `1 .. 4`, `log_n` in `16 .. 30`; outside it `whir_queries` has no
  entry and the code returns `Err` before reading the table).

  * `tableW`: `WHIR_QUERIES`' 120 words in the image (`d_c960_dba1010e`, a `&[usize]` per entry: pointer, then
    length), row `r - 1` of 15 entries, entry `log_n - 16`.
  * `slices`: the 46 slices the entries point to, each at its address with the image's words.
  * `data`: those words with their addresses, what the image theorem asks of `env.data`.
  * `entryOk_all`: every entry's length word is the Model's count of queries (`Model.whirQueriesRust`), its slice in
    `[0xa0000bb8, 0xa0001928)` and its words the Model's counts, and the ladder `(log_n - 12) / 4 + 2` levels long.
  * `configOk_all`: `Model.deriveConfigRust` is `Ok` of the closed forms the loop builds: the rates `r + 3 k`, the
    folds `6, 4, 4, …` (`ratesL`, `foldsL`).

  ## Main definitions

  * `tableW`, `slices`, `data`, `ratesL`, `foldsL`, `entryOk`, `configOk`

  ## Main results

  * `mem_tblW`, `entryOk_all`, `configOk_all`, `queries_none`
-/

import Rv64mcFaithful.ProofF.BytecodeNew.Total
import Rv64mc.GenF.Link.Verifier.Whir
import Rv64mc.Model.Whir

namespace Rv64mc.ProofF.Whir.DeriveConfig

open RiscvZkvm.Rv64
open Rv64mc.ProofF.BytecodeNew (tblW)
open Rv64mc.GenF.Verifier.Whir.DeriveConfig

/-- `WHIR_QUERIES` in the image: per entry the slice's pointer, then its length. -/
noncomputable def tableW : List Word := d_c960_dba1010e_words link

/-- The slices `WHIR_QUERIES` points to, each at its address with the image's words. -/
noncomputable def slices : List (Word × List Word) :=
  [(link.d_c24_a24ae6c5.addr, d_c24_a24ae6c5_words), (link.d_c24_94acf43e.addr, d_c24_94acf43e_words),
   (link.d_c24_918e3c41.addr, d_c24_918e3c41_words), (link.d_c24_98f1aab4.addr, d_c24_98f1aab4_words),
   (link.d_c32_d9f7c8f8.addr, d_c32_d9f7c8f8_words), (link.d_c32_53fb4583.addr, d_c32_53fb4583_words),
   (link.d_c32_ad52c2b7.addr, d_c32_ad52c2b7_words), (link.d_c32_30f1c739.addr, d_c32_30f1c739_words),
   (link.d_c40_9b986aaf.addr, d_c40_9b986aaf_words), (link.d_c40_b2cac7d8.addr, d_c40_b2cac7d8_words),
   (link.d_c40_692f889e.addr, d_c40_692f889e_words), (link.d_c48_a0e1c503.addr, d_c48_a0e1c503_words),
   (link.d_c48_164cbdb5.addr, d_c48_164cbdb5_words), (link.d_c24_7171eed6.addr, d_c24_7171eed6_words),
   (link.d_c24_73f34510.addr, d_c24_73f34510_words), (link.d_c24_12b3a40f.addr, d_c24_12b3a40f_words),
   (link.d_c24_8a89b55f.addr, d_c24_8a89b55f_words), (link.d_c32_8bab8be0.addr, d_c32_8bab8be0_words),
   (link.d_c32_df062355.addr, d_c32_df062355_words), (link.d_c32_d151d367.addr, d_c32_d151d367_words),
   (link.d_c32_1bdae698.addr, d_c32_1bdae698_words), (link.d_c40_6445a9a1.addr, d_c40_6445a9a1_words),
   (link.d_c40_f5b3cc7c.addr, d_c40_f5b3cc7c_words), (link.d_c48_38f6fee4.addr, d_c48_38f6fee4_words),
   (link.d_c24_d47472d5.addr, d_c24_d47472d5_words), (link.d_c24_ac807019.addr, d_c24_ac807019_words),
   (link.d_c24_e8452904.addr, d_c24_e8452904_words), (link.d_c24_c91268ff.addr, d_c24_c91268ff_words),
   (link.d_c32_dbb715e1.addr, d_c32_dbb715e1_words), (link.d_c32_4015afcd.addr, d_c32_4015afcd_words),
   (link.d_c32_a5694115.addr, d_c32_a5694115_words), (link.d_c40_a75b12de.addr, d_c40_a75b12de_words),
   (link.d_c40_0c772cc4.addr, d_c40_0c772cc4_words), (link.d_c48_7a6def33.addr, d_c48_7a6def33_words),
   (link.d_c48_fa85b949.addr, d_c48_fa85b949_words), (link.d_c24_867de712.addr, d_c24_867de712_words),
   (link.d_c24_04b6653c.addr, d_c24_04b6653c_words), (link.d_c24_15054df8.addr, d_c24_15054df8_words),
   (link.d_c24_c4b5e41b.addr, d_c24_c4b5e41b_words), (link.d_c32_078a227c.addr, d_c32_078a227c_words),
   (link.d_c32_79595c30.addr, d_c32_79595c30_words), (link.d_c32_56e4f837.addr, d_c32_56e4f837_words),
   (link.d_c40_5a190300.addr, d_c40_5a190300_words), (link.d_c40_1be3b9e8.addr, d_c40_1be3b9e8_words),
   (link.d_c48_91a266d8.addr, d_c48_91a266d8_words), (link.d_c48_c7c96319.addr, d_c48_c7c96319_words)]

/-- **The static words `derive_config` reads**: the table at `0xa0001928`, then every slice. -/
noncomputable def data : List (Word × Word) :=
  tblW link.d_c960_dba1010e.addr tableW ++ (slices.map fun s => tblW s.1 s.2).flatten

/-- The rates the loop builds: `r + 3 k` for `k < n`. -/
def ratesL (r n : Nat) : List Nat := (List.range n).map fun k => r + 3 * k

/-- The folds the loop builds: `6`, then `n - 1` fours. -/
def foldsL (n : Nat) : List Nat := 6 :: List.replicate (n - 1) 4

/-- **Entry `(b, a)` of the table**: its length word the Model's count, the ladder `(a + 4) / 4 + 2` levels long,
the slice inside `[0xa0000bb8, 0xa0001928)`, and its words the Model's counts in `data`. -/
noncomputable def entryOk (b a : Nat) : Bool :=
  match Model.whirQueriesRust (a + 16) (b + 1) with
  | none => false
  | some qs =>
    let ptr := tableW.getD (2 * (15 * b + a)) 0
    tableW.getD (2 * (15 * b + a) + 1) 0 == BitVec.ofNat 64 qs.length && qs.length == (a + 4) / 4 + 2 &&
      decide (0xa0000bb8 ≤ ptr.toNat) && decide (ptr.toNat + 8 * qs.length ≤ 0xa0001928) &&
      qs.all (fun q => decide (q < 2 ^ 64)) &&
      (List.range qs.length).all fun k =>
        data.contains (ptr + BitVec.ofNat 64 (8 * k), BitVec.ofNat 64 (qs.getD k 0))

theorem entryOk_all : ∀ b < 4, ∀ a < 15, entryOk b a = true := by decide +kernel

/-- **`derive_config`'s Model on the window** is `Ok` of the closed forms. -/
def configOk (b a : Nat) : Bool :=
  Model.deriveConfigRust (a + 16) (b + 1) == (Model.whirQueriesRust (a + 16) (b + 1)).map
    fun qs => ⟨ratesL (b + 1) ((a + 4) / 4 + 2), foldsL ((a + 4) / 4 + 2), qs⟩

theorem configOk_all : ∀ b < 4, ∀ a < 15, configOk b a = true := by decide +kernel

/-- **Word `j` of a table at `a`.** -/
theorem mem_tblW {a : Word} {ws : List Word} {j : Nat} (h : j < ws.length) :
    (a + BitVec.ofNat 64 (8 * j), ws[j]) ∈ tblW a ws := by
  unfold tblW
  have hl : j < (ws.mapIdx fun j w => (a + BitVec.ofNat 64 (8 * j), w)).length := by simpa using h
  have := List.getElem_mem hl
  simpa [List.getElem_mapIdx] using this

theorem tableW_length : tableW.length = 120 := by decide +kernel

/-- **A word of the table is in `data`.** -/
theorem table_mem {j : Nat} (h : j < 120) : (0xa0001928#64 + BitVec.ofNat 64 (8 * j), tableW.getD j 0) ∈ data := by
  have h' : j < tableW.length := by rw [tableW_length]; exact h
  have e : link.d_c960_dba1010e.addr = 0xa0001928#64 := rfl
  rw [List.getD_eq_getElem _ _ h']
  exact List.mem_append_left _ (e ▸ mem_tblW h')

/-- **Outside the window `whir_queries` has no entry**: a rate not in `1 .. 4` or a size not in `16 .. 30`. -/
theorem queries_none {n r : Nat} (h : ¬ (1 ≤ r ∧ r ≤ 4 ∧ 16 ≤ n ∧ n ≤ 30)) : Model.whirQueriesRust n r = none := by
  unfold Model.whirQueriesRust Model.checkedSub
  by_cases h1 : 1 ≤ r
  · by_cases h2 : r ≤ 4
    · by_cases h3 : 16 ≤ n
      · have h4 : 30 < n := by omega
        obtain ⟨b, rfl⟩ : ∃ b, r = b + 1 := ⟨r - 1, by omega⟩
        simp only [ite_eq_left h1, ite_eq_left h3, Option.bind_eq_bind, Option.bind_some, Nat.add_sub_cancel]
        have hb : b ≤ 3 := by omega
        interval_cases b <;> simp [Model.whirQueriesTable] <;> omega
      · simp [h1, h3, Option.bind_eq_bind]
    · simp only [h1, ite_true, Option.bind_eq_bind, Option.bind_some]
      rw [List.getElem?_eq_none (by simp [Model.whirQueriesTable]; omega)]
      rfl
  · simp [h1, Option.bind_eq_bind]

end Rv64mc.ProofF.Whir.DeriveConfig

/-- info: 'Rv64mc.ProofF.Whir.DeriveConfig.entryOk_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Whir.DeriveConfig.entryOk_all
