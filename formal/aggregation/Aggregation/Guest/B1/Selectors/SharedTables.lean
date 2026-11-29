/-
  Aggregation.Guest.B1.Selectors.SharedTables

  B1 for `shared_selector_tables`: a selector run's nibble tables, the full nibbles by its loop
  `shared_selector_tables_loop0` and the last partial one by `sel_partial_nibble`.
-/

module

public import Aggregation.Guest.B1.Selectors.Nibble
public import Aggregation.Guest.B1.Selectors.SelPartial
public import Aggregation.Guest.B1.Selectors.BlockSelectorTab
public import Aggregation.Guest.Data.NameStrings
public import Aggregation.Guest.CoreData
import Aggregation.Guest.ValRef
import Aggregation.Guest.Data.ValNames.«shared_selector_tables»
import Aggregation.Guest.Data.ValNames.«shared_selector_tables_loop0»
import Aggregation.Guest.StmtsAppend

/-!
# `shared_selector_tables`

`shared_selector_tables(eq_tab, g_tab, zeta_hi, zeta1_hi, gsq_hi, len_g)` hints the
six bits of `len_g`'s exponent, pins them Boolean, rebuilds `r_g = g^r` from the low two and
`q_g = g^q` from the high four, asserts `q_g^4·r_g = len_g` (so `len_g = g^n`, `n = 4q + r < 64`),
runs its loop over `x = g^j`, `j < q` (`shared_selector_tables_loop0`: nibble `j`'s eq levels and
`g` table by the inline `sel_eq_nibble`, `sel_g_nibble`), then dispatches the partial nibble `q` of
width `r` to `sel_partial_nibble__L{r}`.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-! ## The loop -/

/-- `shared_selector_tables_loop0`'s statements before its conditional call. -/
def lpPre : List Stmt :=
  [.atom (.mul (.n (val% «shared_selector_tables_loop0» "x4~0")) (.n (val% «shared_selector_tables_loop0» "xq")) (.n (val% «shared_selector_tables_loop0» "xq"))), .atom (.mul (.n (val% «shared_selector_tables_loop0» "x4")) (.n (val% «shared_selector_tables_loop0» "x4~0")) (.n (val% «shared_selector_tables_loop0» "x4~0"))),
    .atom (.mul (.n (val% «shared_selector_tables_loop0» "x16~0")) (.n (val% «shared_selector_tables_loop0» "x4")) (.n (val% «shared_selector_tables_loop0» "x4"))), .atom (.mul (.n (val% «shared_selector_tables_loop0» "x16")) (.n (val% «shared_selector_tables_loop0» "x16~0")) (.n (val% «shared_selector_tables_loop0» "x16~0"))),
    .atom (.mul (.n (val% «shared_selector_tables_loop0» "s2#0")) (.n (val% «shared_selector_tables_loop0» "eq_tab")) (.n (val% «shared_selector_tables_loop0» "x16"))), .atom (.mul (.n (val% «shared_selector_tables_loop0» "s2#1")) (.n (val% «shared_selector_tables_loop0» "s2#0")) (.n (val% «shared_selector_tables_loop0» "x16"))),
    .atom (.mul (.n (val% «shared_selector_tables_loop0» "s2#2")) (.n (val% «shared_selector_tables_loop0» "zeta_hi")) (.n (val% «shared_selector_tables_loop0» "x4"))), .atom (.mul (.n (val% «shared_selector_tables_loop0» "s2#3")) (.n (val% «shared_selector_tables_loop0» "zeta1_hi")) (.n (val% «shared_selector_tables_loop0» "x4")))] ⧺
  nbEq 15 (.n (val% «shared_selector_tables_loop0» "s2#2")) (.n (val% «shared_selector_tables_loop0» "s2#3")) (.n (val% «shared_selector_tables_loop0» "s2#1")) 4 ⧺
  [.atom (.const (.n (val% «shared_selector_tables_loop0» "s2.i4:sel_eq_nibble.s5.u30.s0#0")) (word 0 0)), .atom (.load (.n (val% «shared_selector_tables_loop0» "s2.i4:sel_eq_nibble.s5.u30.s0#0")) (.n (val% «shared_selector_tables_loop0» "s2#1")) 30),
    .atom (.const (.n (val% «shared_selector_tables_loop0» "s2.i4:sel_eq_nibble.s5.u31.s0#0")) (word 0 0)), .atom (.load (.n (val% «shared_selector_tables_loop0» "s2.i4:sel_eq_nibble.s5.u31.s0#0")) (.n (val% «shared_selector_tables_loop0» "s2#1")) 31)] ⧺
  [.atom (.mul (.n (val% «shared_selector_tables_loop0» "s3#0")) (.n (val% «shared_selector_tables_loop0» "g_tab")) (.n (val% «shared_selector_tables_loop0» "x16"))), .atom (.mul (.n (val% «shared_selector_tables_loop0» "s3#1")) (.n (val% «shared_selector_tables_loop0» "gsq_hi")) (.n (val% «shared_selector_tables_loop0» "x4")))] ⧺
  nbG 55 (.n (val% «shared_selector_tables_loop0» "s3#1")) (.n (val% «shared_selector_tables_loop0» "s3#0")) 4 ⧺
  [.atom (.const (.n (val% «shared_selector_tables_loop0» "s5#0")) (word 2 0)), .atom (.mul (.n (val% «shared_selector_tables_loop0» "s5#1")) (.n (val% «shared_selector_tables_loop0» "xq")) (.n (val% «shared_selector_tables_loop0» "s5#0"))),
    .atom (.add (.n (val% «shared_selector_tables_loop0» "s5#2")) (.n (val% «shared_selector_tables_loop0» "s5#1")) (.n (val% «shared_selector_tables_loop0» "bound"))), .atom (.const (.n (val% «shared_selector_tables_loop0» "s5#3")) (word 2 0)),
    .atom (.mul (.n (val% «shared_selector_tables_loop0» "s5#4")) (.n (val% «shared_selector_tables_loop0» "xq")) (.n (val% «shared_selector_tables_loop0» "s5#3")))]

/-- `shared_selector_tables_loop0`'s body. -/
def lpBody : List Stmt :=
  lpPre ⧺ [.callIf (.n (val% «shared_selector_tables_loop0» "s5#2")) fn_idx% «shared_selector_tables_loop0» [.n (val% «shared_selector_tables_loop0» "s5#4"), .n (val% «shared_selector_tables_loop0» "bound"), .n (val% «shared_selector_tables_loop0» "eq_tab"), .n (val% «shared_selector_tables_loop0» "zeta_hi"), .n (val% «shared_selector_tables_loop0» "zeta1_hi"),
      .n (val% «shared_selector_tables_loop0» "g_tab"), .n (val% «shared_selector_tables_loop0» "gsq_hi")], .ret []]

noncomputable def lpCheck : Bool :=
  match coreProgram.find? fn_idx% «shared_selector_tables_loop0» with
  | some fn => decide (fn.params = [.n (val% «shared_selector_tables_loop0» "xq"), .n (val% «shared_selector_tables_loop0» "bound"), .n (val% «shared_selector_tables_loop0» "eq_tab"), .n (val% «shared_selector_tables_loop0» "zeta_hi"), .n (val% «shared_selector_tables_loop0» "zeta1_hi"), .n (val% «shared_selector_tables_loop0» "g_tab"), .n (val% «shared_selector_tables_loop0» "gsq_hi")]) &&
      stmtsEqb fn.body lpBody
  | none => false

theorem lpCheck_eq : lpCheck = true := by decide +kernel

/-! ## The function -/

/-- `shared_selector_tables`'s statements before its dispatch. -/
def ssPre : List Stmt :=
  [.atom (.hint (.bitsExp (.n (val% «shared_selector_tables» "len_g")) 6 (.stack [.n (val% «shared_selector_tables» "nb[0]"), .n (val% «shared_selector_tables» "nb[1]"), .n (val% «shared_selector_tables» "nb[2]"), .n (val% «shared_selector_tables» "nb[3]"), .n (val% «shared_selector_tables» "nb[4]"), .n (val% «shared_selector_tables» "nb[5]")]))),
    .atom (.mul (.n (val% «shared_selector_tables» "nb[0]")) (.n (val% «shared_selector_tables» "nb[0]")) (.n (val% «shared_selector_tables» "nb[0]"))), .atom (.mul (.n (val% «shared_selector_tables» "nb[1]")) (.n (val% «shared_selector_tables» "nb[1]")) (.n (val% «shared_selector_tables» "nb[1]"))),
    .atom (.mul (.n (val% «shared_selector_tables» "nb[2]")) (.n (val% «shared_selector_tables» "nb[2]")) (.n (val% «shared_selector_tables» "nb[2]"))), .atom (.mul (.n (val% «shared_selector_tables» "nb[3]")) (.n (val% «shared_selector_tables» "nb[3]")) (.n (val% «shared_selector_tables» "nb[3]"))),
    .atom (.mul (.n (val% «shared_selector_tables» "nb[4]")) (.n (val% «shared_selector_tables» "nb[4]")) (.n (val% «shared_selector_tables» "nb[4]"))), .atom (.mul (.n (val% «shared_selector_tables» "nb[5]")) (.n (val% «shared_selector_tables» "nb[5]")) (.n (val% «shared_selector_tables» "nb[5]"))),
    .atom (.const (.n (val% «shared_selector_tables» "r_g~0")) (word 1 0)), .atom (.const (.n (val% «shared_selector_tables» "r_g~1")) (word (imFactor 0) 0)),
    .atom (.mul (.n (val% «shared_selector_tables» "r_g~2")) (.n (val% «shared_selector_tables» "nb[0]")) (.n (val% «shared_selector_tables» "r_g~1"))), .atom (.add (.n (val% «shared_selector_tables» "r_g~3")) (.n (val% «shared_selector_tables» "r_g~0")) (.n (val% «shared_selector_tables» "r_g~2"))),
    .atom (.const (.n (val% «shared_selector_tables» "r_g~4")) (word 1 0)), .atom (.const (.n (val% «shared_selector_tables» "r_g~5")) (word (imFactor 1) 0)),
    .atom (.mul (.n (val% «shared_selector_tables» "r_g~6")) (.n (val% «shared_selector_tables» "nb[1]")) (.n (val% «shared_selector_tables» "r_g~5"))), .atom (.add (.n (val% «shared_selector_tables» "r_g~7")) (.n (val% «shared_selector_tables» "r_g~4")) (.n (val% «shared_selector_tables» "r_g~6"))),
    .atom (.mul (.n (val% «shared_selector_tables» "r_g")) (.n (val% «shared_selector_tables» "r_g~3")) (.n (val% «shared_selector_tables» "r_g~7"))),
    .atom (.const (.n (val% «shared_selector_tables» "q_g@1~0")) (word 1 0)), .atom (.const (.n (val% «shared_selector_tables» "q_g@1~1")) (word (imFactor 0) 0)),
    .atom (.mul (.n (val% «shared_selector_tables» "q_g@1~2")) (.n (val% «shared_selector_tables» "nb[2]")) (.n (val% «shared_selector_tables» "q_g@1~1"))), .atom (.add (.n (val% «shared_selector_tables» "q_g@1")) (.n (val% «shared_selector_tables» "q_g@1~0")) (.n (val% «shared_selector_tables» "q_g@1~2"))),
    .atom (.const (.n (val% «shared_selector_tables» "q_g@2~0")) (word 1 0)), .atom (.const (.n (val% «shared_selector_tables» "q_g@2~1")) (word (imFactor 1) 0)),
    .atom (.mul (.n (val% «shared_selector_tables» "q_g@2~2")) (.n (val% «shared_selector_tables» "nb[3]")) (.n (val% «shared_selector_tables» "q_g@2~1"))), .atom (.add (.n (val% «shared_selector_tables» "q_g@2~3")) (.n (val% «shared_selector_tables» "q_g@2~0")) (.n (val% «shared_selector_tables» "q_g@2~2"))),
    .atom (.mul (.n (val% «shared_selector_tables» "q_g@2")) (.n (val% «shared_selector_tables» "q_g@1")) (.n (val% «shared_selector_tables» "q_g@2~3"))),
    .atom (.const (.n (val% «shared_selector_tables» "q_g@3~0")) (word 1 0)), .atom (.const (.n (val% «shared_selector_tables» "q_g@3~1")) (word (imFactor 2) 0)),
    .atom (.mul (.n (val% «shared_selector_tables» "q_g@3~2")) (.n (val% «shared_selector_tables» "nb[4]")) (.n (val% «shared_selector_tables» "q_g@3~1"))), .atom (.add (.n (val% «shared_selector_tables» "q_g@3~3")) (.n (val% «shared_selector_tables» "q_g@3~0")) (.n (val% «shared_selector_tables» "q_g@3~2"))),
    .atom (.mul (.n (val% «shared_selector_tables» "q_g@3")) (.n (val% «shared_selector_tables» "q_g@2")) (.n (val% «shared_selector_tables» "q_g@3~3"))),
    .atom (.const (.n (val% «shared_selector_tables» "q_g@4~0")) (word 1 0)), .atom (.const (.n (val% «shared_selector_tables» "q_g@4~1")) (word (imFactor 3) 0)),
    .atom (.mul (.n (val% «shared_selector_tables» "q_g@4~2")) (.n (val% «shared_selector_tables» "nb[5]")) (.n (val% «shared_selector_tables» "q_g@4~1"))), .atom (.add (.n (val% «shared_selector_tables» "q_g@4~3")) (.n (val% «shared_selector_tables» "q_g@4~0")) (.n (val% «shared_selector_tables» "q_g@4~2"))),
    .atom (.mul (.n (val% «shared_selector_tables» "q_g@4")) (.n (val% «shared_selector_tables» "q_g@3")) (.n (val% «shared_selector_tables» "q_g@4~3"))),
    .atom (.mul (.n (val% «shared_selector_tables» "q4~0")) (.n (val% «shared_selector_tables» "q_g@4")) (.n (val% «shared_selector_tables» "q_g@4"))), .atom (.mul (.n (val% «shared_selector_tables» "q4")) (.n (val% «shared_selector_tables» "q4~0")) (.n (val% «shared_selector_tables» "q4~0"))),
    .atom (.mul (.n (val% «shared_selector_tables» "s7#0")) (.n (val% «shared_selector_tables» "q4")) (.n (val% «shared_selector_tables» "r_g"))), .atom (.assertEq (.n (val% «shared_selector_tables» "s7#0")) (.n (val% «shared_selector_tables» "len_g"))),
    .atom (.const (.n (val% «shared_selector_tables» "s8#0")) (word 1 0)), .atom (.add (.n (val% «shared_selector_tables» "s8#1")) (.n (val% «shared_selector_tables» "s8#0")) (.n (val% «shared_selector_tables» "q_g@4"))),
    .atom (.const (.n (val% «shared_selector_tables» "s8#2")) (word 1 0)),
    .callIf (.n (val% «shared_selector_tables» "s8#1")) fn_idx% «shared_selector_tables_loop0» [.n (val% «shared_selector_tables» "s8#2"), .n (val% «shared_selector_tables» "q_g@4"), .n (val% «shared_selector_tables» "eq_tab"), .n (val% «shared_selector_tables» "zeta_hi"), .n (val% «shared_selector_tables» "zeta1_hi"), .n (val% «shared_selector_tables» "g_tab"),
        .n (val% «shared_selector_tables» "gsq_hi")],
    .atom (.mul (.n (val% «shared_selector_tables» "q16~0")) (.n (val% «shared_selector_tables» "q4")) (.n (val% «shared_selector_tables» "q4"))), .atom (.mul (.n (val% «shared_selector_tables» "q16")) (.n (val% «shared_selector_tables» "q16~0")) (.n (val% «shared_selector_tables» "q16~0"))),
    .atom (.mul (.n (val% «shared_selector_tables» "done~1")) (.n (val% «shared_selector_tables» "eq_tab")) (.n (val% «shared_selector_tables» "q16"))), .atom (.mul (.n (val% «shared_selector_tables» "done~2")) (.n (val% «shared_selector_tables» "done~1")) (.n (val% «shared_selector_tables» "q16"))),
    .atom (.mul (.n (val% «shared_selector_tables» "done~3")) (.n (val% «shared_selector_tables» "g_tab")) (.n (val% «shared_selector_tables» "q16"))), .atom (.mul (.n (val% «shared_selector_tables» "done~4")) (.n (val% «shared_selector_tables» "zeta_hi")) (.n (val% «shared_selector_tables» "q4"))),
    .atom (.mul (.n (val% «shared_selector_tables» "done~5")) (.n (val% «shared_selector_tables» "zeta1_hi")) (.n (val% «shared_selector_tables» "q4"))), .atom (.mul (.n (val% «shared_selector_tables» "done~6")) (.n (val% «shared_selector_tables» "gsq_hi")) (.n (val% «shared_selector_tables» "q4"))),
    .dispatch (.n (val% «shared_selector_tables» "r_g")) [fn_idx% «sel_partial_nibble__L0», fn_idx% «sel_partial_nibble__L1»,
      fn_idx% «sel_partial_nibble__L2», fn_idx% «sel_partial_nibble__L3»] [.n (val% «shared_selector_tables» "done~2"), .n (val% «shared_selector_tables» "done~3"), .n (val% «shared_selector_tables» "done~4"), .n (val% «shared_selector_tables» "done~5"), .n (val% «shared_selector_tables» "done~6")]
      [.n (val% «shared_selector_tables» "done")]]

noncomputable def ssCheck : Bool :=
  match coreProgram.find? fn_idx% «shared_selector_tables» with
  | some fn => decide (fn.params = [.n (val% «shared_selector_tables» "eq_tab"), .n (val% «shared_selector_tables» "g_tab"), .n (val% «shared_selector_tables» "zeta_hi"), .n (val% «shared_selector_tables» "zeta1_hi"), .n (val% «shared_selector_tables» "gsq_hi"), .n (val% «shared_selector_tables» "len_g")]) &&
      stmtsEqb fn.body (ssPre ⧺ [.ret []])
  | none => false

theorem ssCheck_eq : ssCheck = true := by decide +kernel

theorem lpFound : ∃ fn : Fn, coreProgram.find? fn_idx% «shared_selector_tables_loop0» = some fn ∧
    fn.params = [.n (val% «shared_selector_tables_loop0» "xq"), .n (val% «shared_selector_tables_loop0» "bound"), .n (val% «shared_selector_tables_loop0» "eq_tab"), .n (val% «shared_selector_tables_loop0» "zeta_hi"), .n (val% «shared_selector_tables_loop0» "zeta1_hi"), .n (val% «shared_selector_tables_loop0» "g_tab"), .n (val% «shared_selector_tables_loop0» "gsq_hi")] ∧ fn.body = lpBody := by
  have h := lpCheck_eq
  unfold lpCheck at h
  split at h
  · rename_i fn hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨fn, hf, h.1, stmtsEqb_sound h.2⟩
  · exact absurd h (by simp)

theorem ssFound : ∃ fn : Fn, coreProgram.find? fn_idx% «shared_selector_tables» = some fn ∧
    fn.params = [.n (val% «shared_selector_tables» "eq_tab"), .n (val% «shared_selector_tables» "g_tab"), .n (val% «shared_selector_tables» "zeta_hi"), .n (val% «shared_selector_tables» "zeta1_hi"), .n (val% «shared_selector_tables» "gsq_hi"), .n (val% «shared_selector_tables» "len_g")] ∧ fn.body = ssPre ⧺ [.ret []] := by
  have h := ssCheck_eq
  unfold ssCheck at h
  split at h
  · rename_i fn hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨fn, hf, h.1, stmtsEqb_sound h.2⟩
  · exact absurd h (by simp)

theorem lpPre_noRet : Stmt.noRetList lpPre = true := by
  simp only [lpPre, tb_noRetList_append, nbEq_noRet, nbG_noRet]; rfl

theorem ssPre_noRet : Stmt.noRetList ssPre = true := rfl

/-- What one iteration of `shared_selector_tables_loop0` at `x` writes: for the four coordinates,
complements and shares read at `z·x^4`, `z1·x^4`, `gsq·x^4`, their eq levels at `eqt·x^32` and their
`g` table
at `gt·x^16`. -/
def LpB (rd : Reader) (eqt z z1 gt gsq x : E) : Prop :=
  ∀ zs zs1 gs : List E, zs.length = 4 → zs1.length = 4 → gs.length = 4 →
    ReadsAt rd (z * x ^ 4) zs → ReadsAt rd (z1 * x ^ 4) zs1 → ReadsAt rd (gsq * x ^ 4) gs →
    ReadsAt rd (eqt * x ^ 32) (eqLevels zs zs1) ∧ ReadsAt rd (gt * x ^ 16) (gTable gs)

theorem lp_step {rd : Reader} {N eqt z z1 gt gsq : E} (d : ℕ) (x : E)
    (h : coreProgram.relN rd (d + 1) fn_idx% «shared_selector_tables_loop0» (x :: [N, eqt, z, z1, gt,
        gsq]) []) :
    LpB rd eqt z z1 gt gsq x ∧
      (x * gen + N ≠ 0 → coreProgram.relN rd d fn_idx% «shared_selector_tables_loop0» (x * gen :: [N,
          eqt, z, z1, gt, gsq]) []) := by
  obtain ⟨fn, hf, σ, hpar, hbody⟩ := h
  obtain ⟨fn', hf', hp, hb⟩ := lpFound
  rw [hf] at hf'
  obtain rfl := Option.some.inj hf'
  rw [hp] at hpar
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hpar
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hpar
  rw [hb, lpBody, holdsList_append, holdsList_noRet _ lpPre_noRet] at hbody
  obtain ⟨hpre, hcall⟩ := hbody
  simp only [Stmt.HoldsList, Stmt.Holds, List.map_cons, List.map_nil, and_true] at hcall
  have n0 : ∀ l : List Stmt, (∀ s ∈ l, ∃ a, s = Stmt.atom a) → Stmt.noRetList l = true := by
    intro l hl
    induction l with
    | nil => rfl
    | cons s l ih =>
      obtain ⟨a, rfl⟩ := hl s (by simp)
      simp only [Stmt.noRetList, Stmt.noRet, Bool.true_and]
      exact ih fun s hs => hl s (by simp [hs])
  rw [lpPre, tb_holdsList_append_noRet (by
      simp only [tb_noRetList_append, nbEq_noRet, nbG_noRet]; rfl),
    tb_holdsList_append_noRet (by simp only [tb_noRetList_append, nbEq_noRet]; rfl),
    tb_holdsList_append_noRet (by simp only [tb_noRetList_append, nbEq_noRet]; rfl),
    tb_holdsList_append_noRet (by simp only [tb_noRetList_append, nbEq_noRet]; rfl),
    tb_holdsList_append_noRet (n0 _ (by simp))] at hpre
  obtain ⟨⟨⟨⟨⟨hh, hEq⟩, -⟩, hm⟩, hG⟩, ht⟩ := hpre
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds, and_true] at hh hm ht
  obtain ⟨h7, h8, h9, h10, h11, h12, h13, h14⟩ := hh
  obtain ⟨h53, h54⟩ := hm
  obtain ⟨h74, h75, h76, h77, h78⟩ := ht
  have ex4 : σ (.n (val% «shared_selector_tables_loop0» "x4")) = σ (.n (val% «shared_selector_tables_loop0» "xq")) ^ 4 := by rw [h8, h7]; ring
  have ex16 : σ (.n (val% «shared_selector_tables_loop0» "x16")) = σ (.n (val% «shared_selector_tables_loop0» "xq")) ^ 16 := by rw [h10, h9, ex4]; ring
  refine ⟨fun zs zs1 gs hz hz1 hg rz rz1 rg => ?_, fun hne => ?_⟩
  · obtain ⟨zs', zs1', hl', hl1', rz', rz1', reqs⟩ := holds_nbEq (by norm_num) le_rfl hEq
    obtain ⟨gl', hlg', rg', rgs⟩ := holds_nbG (by norm_num) hG
    rw [h13, ex4] at rz'
    rw [h14, ex4] at rz1'
    rw [h54, ex4] at rg'
    rw [h12, h11, ex16, mul_assoc, ← pow_add] at reqs
    rw [h53, ex16] at rgs
    rw [tbReadsAt_unique rz rz' (by rw [hz, hl']), tbReadsAt_unique rz1 rz1' (by rw [hz1, hl1']),
      tbReadsAt_unique rg rg' (by rw [hg, hlg'])]
    exact ⟨reqs, rgs⟩
  · have := hcall.2 (by rw [h76, h75, h74, word_gen]; exact hne)
    rw [h78, h77, word_gen] at this
    exact this

theorem tbReadsAt_nib {rd : Reader} {p : E} {l : List E} (h : ReadsAt rd p l) (j : ℕ) :
    ReadsAt rd (p * gen ^ (4 * j)) (nib l j) := by
  intro k hk
  rw [loadHolds_mul_gen_pow]
  have hk' : 4 * j + k < l.length := by simp [nib] at hk; omega
  have := h (4 * j + k) hk'
  simpa [nib, List.getElem_take, List.getElem_drop] using this

theorem lName_sel_partial (j : ℕ) (hj : j < 4) :
    [fn_idx% «sel_partial_nibble__L0», fn_idx% «sel_partial_nibble__L1», fn_idx% «sel_partial_nibble__L2»,
      fn_idx% «sel_partial_nibble__L3»][j]'(by simpa using hj) = lName selPartialNibbleS j := by
  interval_cases j <;> rfl

/-- `Π (1 + b_j·(1 + g^(2^j)))` over pinned bits, as the data writes the factors. -/
theorem ss_prod {b : ℕ → E} {n : ℕ} (hn : n ≤ 4) (hb : ∀ j < n, b j * b j = b j) :
    ∏ j ∈ Finset.range n, (1 + b j * word (imFactor j) 0) =
      gen ^ bitsVal (fun j ↦ decide (b j = 1)) n := by
  rw [← prod_gen_pow_of_bool hb]
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [imFactor_eq (by have := Finset.mem_range.mp hj; omega), add_comm (1 : E) (gen ^ 2 ^ j)]

/-- **`shared_selector_tables` is sound**. -/
theorem shared_selector_tables_holds : shared_selector_tables_Spec := by
  intro rd args rets h
  obtain ⟨fn, hf, hp, hb⟩ := ssFound
  obtain ⟨σ, hpar, hpre, hret⟩ := (tb_rel_pre hf hb ssPre_noRet args rets).mp h
  rw [hp] at hpar
  simp only [List.map_cons, List.map_nil] at hpar hret
  subst hpar hret
  simp only [ssPre, Stmt.HoldsList, Stmt.Holds, Atom.Holds, true_and, and_true] at hpre
  obtain ⟨p6, p7, p8, p9, p10, p11, c12, c13, m14, a15, c16, c17, m18, a19, m20, c21, c22, m23,
    a24, c25, c26, m27, a28, m29, c30, c31, m32, a33, m34, c35, c36, m37, a38, m39, m40, m41, m42,
    e42, c43, a44, c45, -, hloop, m46, m47, m48, m49, m50, m51, m52, m53, hdisp⟩ := hpre
  -- the bits
  let f : ℕ → Bool := fun k ↦ decide (σ (.n (6 + k)) = 1)
  have pin : ∀ k < 6, σ (.n ((val% «shared_selector_tables» "nb[0]") + k)) * σ (.n ((val% «shared_selector_tables» "nb[0]") + k)) = σ (.n ((val% «shared_selector_tables» "nb[0]") + k)) := by
    intro k hk
    interval_cases k
    · exact p6.symm
    · exact p7.symm
    · exact p8.symm
    · exact p9.symm
    · exact p10.symm
    · exact p11.symm
  let r := bitsVal f 2
  let q := bitsVal (fun k ↦ f (k + 2)) 4
  have hr4 : r < 4 := bitsVal_lt f 2
  have hq16 : q < 16 := bitsVal_lt _ 4
  have hrg : σ (.n (val% «shared_selector_tables» "r_g")) = gen ^ r := by
    have := ss_prod (b := fun j ↦ σ (.n (6 + j))) (n := 2) (by norm_num)
      (fun j hj => pin j (by omega))
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.reduceAdd] at this
    rw [m20, a15, a19, c12, c16, m14, m18, c13, c17, word_one, this]
  have hqg : σ (.n (val% «shared_selector_tables» "q_g@4")) = gen ^ q := by
    have := ss_prod (b := fun j ↦ σ (.n (6 + (j + 2)))) (n := 4) le_rfl
      (fun j hj => pin (j + 2) (by omega))
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.reduceAdd] at this
    rw [m39, m34, m29, a24, a28, a33, a38, c21, c25, c30, c35, m23, m27, m32, m37, c22, c26, c31,
      c36, word_one, this]
  have hq4 : σ (.n (val% «shared_selector_tables» "q4")) = gen ^ (4 * q) := by rw [m41, m40, hqg]; ring
  have hq16' : σ (.n (val% «shared_selector_tables» "q16")) = gen ^ (16 * q) := by rw [m47, m46, hq4]; ring
  refine ⟨4 * q + r, by omega, ?_, fun zs zs1 gs hz hz1 hg rz rz1 rg j hj => ?_⟩
  · rw [← e_add_eq_zero_iff.mp e42, m42, hq4, hrg, ← pow_add]
  -- the full nibbles, by the loop
  have hfull : ∀ j < q, LpB rd (σ (.n (val% «shared_selector_tables» "eq_tab"))) (σ (.n (val% «shared_selector_tables» "zeta_hi"))) (σ (.n (val% «shared_selector_tables» "zeta1_hi"))) (σ (.n (val% «shared_selector_tables» "g_tab"))) (σ (.n (val% «shared_selector_tables» "gsq_hi"))) (gen ^ j) := by
    intro j hj'
    have hne : σ (.n (val% «shared_selector_tables» "s8#1")) ≠ 0 := by
      rw [a44, c43, word_one, hqg]
      intro h0
      have := gen_pow_inj (by omega) (by decide) ((e_add_eq_zero_iff.mp h0).symm.trans
        (pow_zero gen).symm)
      omega
    have hrun := hloop hne
    simp only [List.map_cons, List.map_nil] at hrun
    rw [c45, word_one, ← pow_zero gen] at hrun
    obtain ⟨m, hm0, hN, hall⟩ := tb_loop_sound (fun d x hx => lp_step d x hx) 0 hrun
    have hmq : q ≤ m := by
      by_contra hc
      have := gen_pow_inj (by omega) (by omega) (hqg.symm.trans hN)
      omega
    exact hall j (by omega) (by omega)
  rcases Nat.lt_or_ge j q with hjq | hjq
  · -- a full nibble
    have hlen : ∀ l : List E, l.length = 4 * q + r → (nib l j).length = 4 := fun l hl => by
      simp [nib, hl]; omega
    obtain ⟨h1, h2⟩ := hfull j hjq (nib zs j) (nib zs1 j) (nib gs j) (hlen zs hz) (hlen zs1 hz1)
      (hlen gs hg) (by rw [← pow_mul, mul_comm j 4]; exact tbReadsAt_nib rz j)
      (by rw [← pow_mul, mul_comm j 4]; exact tbReadsAt_nib rz1 j)
      (by rw [← pow_mul, mul_comm j 4]; exact tbReadsAt_nib rg j)
    rw [← pow_mul, mul_comm j 32] at h1
    rw [← pow_mul, mul_comm j 16] at h2
    exact ⟨h1, h2⟩
  · -- the partial nibble
    have hjq' : j = q := by omega
    subst hjq'
    have hr0 : 0 < r := by omega
    obtain ⟨jd, hjd, hx, nd, hcall⟩ := hdisp
    have hjd4 : jd < 4 := by simpa using hjd
    have hjr : jd = r := by
      rw [hrg, gen_pow_eq_ofK] at hx
      exact gpow_injOn (by simp only [Set.mem_Iio]; omega) (by simp only [Set.mem_Iio]; omega)
        (ofK_injective hx.symm)
    have hsp := sel_partial_nibble_holds jd hjd4 rd _ _
      (by rw [← lName_sel_partial jd hjd4]; exact ⟨nd, hcall⟩)
    simp only [List.map_cons, List.map_nil, SelPartialOut] at hsp
    obtain ⟨-, zs', zs1', gl', hl, hl1, hlg, rz', rz1', rg', reqs, rgs⟩ := hsp
    rw [hjr] at hl hl1 hlg rgs
    have hlen : ∀ l : List E, l.length = 4 * q + r → (nib l q).length = r := fun l hl => by
      simp [nib, hl]; omega
    rw [m51, hq4] at rz'
    rw [m52, hq4] at rz1'
    rw [m53, hq4] at rg'
    rw [m49, m48, hq16', mul_assoc, ← pow_add, show 16 * q + 16 * q = 32 * q by ring] at reqs
    rw [m50, hq16', ite_neg' (show ¬ r = 0 by omega)] at rgs
    rw [tbReadsAt_unique (tbReadsAt_nib rz q) rz' (by rw [hlen zs hz, hl]),
      tbReadsAt_unique (tbReadsAt_nib rz1 q) rz1' (by rw [hlen zs1 hz1, hl1]),
      tbReadsAt_unique (tbReadsAt_nib rg q) rg' (by rw [hlen gs hg, hlg])]
    exact ⟨reqs, rgs⟩

end
end LeanVM.Guest.B1.Tables
