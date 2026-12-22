/-
  LeanVM.Guest.B1.Pcs.GluedParts

  B1 for the helpers of `pcs_glued`: `pcs_vanish_invs`, `pcs_residual_slow` and `pcs_basis_row`,
  soundly.
-/

module

public import LeanVM.Guest.B1.Whir.SlowSound
public import LeanVM.Guest.B1.Whir.LrSound
public import LeanVM.Guest.B1.Whir.Bases
public import LeanVM.Guest.B1.Whir.Loops
public import LeanVM.Guest.B1.Whir.CLoop
public import LeanVM.Guest.B1.Whir.IsZero
public import LeanVM.Guest.B1.Whir.DataSpec
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Common.Family
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Guest.Vc
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.CoreLemmas
import LeanVM.Guest.StmtsAppend
import LeanVM.KernelRfl
import Mathlib.Tactic.Ring

/-!
# The helpers of `pcs_glued`

`pcs_glued` (`guests/lean_ethereum.py`) dispatches on a level's count `mu` of message variables,
from `PCS_MU_MIN`, to three families, one specialization a count, and calls `pcs_basis_row`:

* `pcs_vanish_invs__L{mu}` writes the `mu` inverses of the subspace-vanishing values of `mu`
  columns (`vanishInvs_sound`: the cells `word (vanishInv (lrVo mu + t)) 0`);
* `pcs_residual_slow__L{mu}_L{yr}` calls `level_residual_slow` on the `mu` challenges at `pts`, the
  last `yr` of them the run that function takes second (`residualSlow_sound`: it returns
  `slowVal`);
* `pcs_basis_row(pts, row, invs, scale, mu_g)` walks the `mu` challenges twice, by two loops
  (`basisRow_sound`: the row `dZv` of each challenge at the zero flag of their product, and its
  returns, `scale` times the challenges and the inverses, the challenges' product and its zero
  flag).

`vanishInvsNames`, `lrNames` and `slowNames` are the lists `pcs_glued` dispatches on.

Each has its converse on a memory holding the honest words: `vanishInvs_complete`,
`residualSlow_complete` (from the relation of the `level_residual_slow` it calls),
`brLoop0_complete`, `brLoop1_complete`, `basisRow_loops` and `basisRow_complete` (its two chains'
buffers at given pointers).
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Whir

@[expose] public section

/-! ## The dispatch lists -/

/-- The specializations `pcs_vanish_invs__L{mu}`, `mu` from `PCS_MU_MIN`. -/
def vanishInvsNames : List FnId := [
    fn_idx% «pcs_vanish_invs__L6», fn_idx% «pcs_vanish_invs__L7», fn_idx% «pcs_vanish_invs__L8»,
    fn_idx% «pcs_vanish_invs__L9», fn_idx% «pcs_vanish_invs__L10»,
    fn_idx% «pcs_vanish_invs__L11», fn_idx% «pcs_vanish_invs__L12»,
    fn_idx% «pcs_vanish_invs__L13», fn_idx% «pcs_vanish_invs__L14»,
    fn_idx% «pcs_vanish_invs__L15», fn_idx% «pcs_vanish_invs__L16»,
    fn_idx% «pcs_vanish_invs__L17», fn_idx% «pcs_vanish_invs__L18»,
    fn_idx% «pcs_vanish_invs__L19», fn_idx% «pcs_vanish_invs__L20»,
    fn_idx% «pcs_vanish_invs__L21», fn_idx% «pcs_vanish_invs__L22»,
    fn_idx% «pcs_vanish_invs__L23», fn_idx% «pcs_vanish_invs__L24»,
    fn_idx% «pcs_vanish_invs__L25», fn_idx% «pcs_vanish_invs__L26»]

/-- The specializations `level_residual__L{mu}`, `mu` from `PCS_MU_MIN`. -/
def lrNames : List FnId := [
    fn_idx% «level_residual__L6», fn_idx% «level_residual__L7», fn_idx% «level_residual__L8»,
    fn_idx% «level_residual__L9», fn_idx% «level_residual__L10», fn_idx% «level_residual__L11»,
    fn_idx% «level_residual__L12», fn_idx% «level_residual__L13», fn_idx% «level_residual__L14»,
    fn_idx% «level_residual__L15», fn_idx% «level_residual__L16», fn_idx% «level_residual__L17»,
    fn_idx% «level_residual__L18», fn_idx% «level_residual__L19», fn_idx% «level_residual__L20»,
    fn_idx% «level_residual__L21», fn_idx% «level_residual__L22», fn_idx% «level_residual__L23»,
    fn_idx% «level_residual__L24», fn_idx% «level_residual__L25», fn_idx% «level_residual__L26»]

/-- The specializations `pcs_residual_slow__L{mu}_L{yr}`, `mu` from `PCS_MU_MIN`. -/
def slowNames : List FnId := [
    fn_idx% «pcs_residual_slow__L6_L2», fn_idx% «pcs_residual_slow__L7_L3»,
    fn_idx% «pcs_residual_slow__L8_L4», fn_idx% «pcs_residual_slow__L9_L5»,
    fn_idx% «pcs_residual_slow__L10_L2», fn_idx% «pcs_residual_slow__L11_L3»,
    fn_idx% «pcs_residual_slow__L12_L4», fn_idx% «pcs_residual_slow__L13_L5»,
    fn_idx% «pcs_residual_slow__L14_L2», fn_idx% «pcs_residual_slow__L15_L3»,
    fn_idx% «pcs_residual_slow__L16_L4», fn_idx% «pcs_residual_slow__L17_L5»,
    fn_idx% «pcs_residual_slow__L18_L2», fn_idx% «pcs_residual_slow__L19_L3»,
    fn_idx% «pcs_residual_slow__L20_L4», fn_idx% «pcs_residual_slow__L21_L5»,
    fn_idx% «pcs_residual_slow__L22_L2», fn_idx% «pcs_residual_slow__L23_L3»,
    fn_idx% «pcs_residual_slow__L24_L4», fn_idx% «pcs_residual_slow__L25_L5»,
    fn_idx% «pcs_residual_slow__L26_L2»]

/-- The `level_residual_slow` each `pcs_residual_slow` calls, in `slowNames`' order. -/
def lrsNames : List FnId := [
    fn_idx% «level_residual_slow__L4_L2_L21», fn_idx% «level_residual_slow__L4_L3_L28»,
    fn_idx% «level_residual_slow__L4_L4_L36», fn_idx% «level_residual_slow__L4_L5_L45»,
    fn_idx% «level_residual_slow__L8_L2_L55», fn_idx% «level_residual_slow__L8_L3_L66»,
    fn_idx% «level_residual_slow__L8_L4_L78», fn_idx% «level_residual_slow__L8_L5_L91»,
    fn_idx% «level_residual_slow__L12_L2_L105», fn_idx% «level_residual_slow__L12_L3_L120»,
    fn_idx% «level_residual_slow__L12_L4_L136», fn_idx% «level_residual_slow__L12_L5_L153»,
    fn_idx% «level_residual_slow__L16_L2_L171», fn_idx% «level_residual_slow__L16_L3_L190»,
    fn_idx% «level_residual_slow__L16_L4_L210», fn_idx% «level_residual_slow__L16_L5_L231»,
    fn_idx% «level_residual_slow__L20_L2_L253», fn_idx% «level_residual_slow__L20_L3_L276»,
    fn_idx% «level_residual_slow__L20_L4_L300», fn_idx% «level_residual_slow__L20_L5_L325»,
    fn_idx% «level_residual_slow__L24_L2_L351»]

/-! ## `pcs_vanish_invs` -/

/-- Cell `t` of `pcs_vanish_invs__L{mu}`: the inverse, a constant, stored at `invs·g^t`. -/
def vanishInvsBlk (mu t : ℕ) : List Stmt :=
  [.atom (.const (.n (t + 1)) (word (vanishInv (lrVo mu + t)) 0)),
    .atom (.load (.n (t + 1)) (.n 0) t)]

/-- **`pcs_vanish_invs__L{mu}`'s body**: its `mu` cells, then `0` returned. -/
def vanishInvsBody (mu : ℕ) : List Stmt :=
  ((List.range mu).map (vanishInvsBlk mu)).flatten ⧺
    [.atom (.const (.n (mu + 1)) (word 0 0)), .ret [.n (mu + 1)]]

/-- The deployed `pcs_vanish_invs__L{mu}`, `6 ≤ mu ≤ 26`, are the template. -/
private theorem vanishInvs_found :
    coreRunB (idxs% «pcs_vanish_invs__L» 6 27) (vanishInvsNames.getD · 0)
      (shapeB [.n 0] fun i ↦ vanishInvsBody (i + 6)) = true := by
  decide +kernel

/-- **`pcs_vanish_invs__L{m + 6}`, soundly**: the `m + 6` cells at `invs` hold the inverses of the
subspace-vanishing values of `m + 6` columns. -/
theorem vanishInvs_sound {m : ℕ} (hm : m < 21) {rd : Reader} {invs : E} {rets : List E}
    (h : coreProgram.Rel rd (vanishInvsNames.getD m 0) [invs] rets) :
    ∀ t < m + 6, LoadHolds rd invs t (word (vanishInv (lrVo (m + 6) + t)) 0) := by
  obtain ⟨f, hf, hp, hb⟩ := coreRunB_shape vanishInvs_found (i := m) hm
  obtain ⟨σ, hσ, hh⟩ := (rel_iff_sem hf _ _).mp h
  rw [hb, vanishInvsBody, holdsList_append, holdsList_range_flatten _ _ (fun _ ↦ rfl)] at hh
  rw [hp] at hσ
  obtain rfl : σ (.n 0) = invs := by simpa using hσ
  intro t ht
  have hblk := hh.1 t ht
  simp only [vanishInvsBlk, Stmt.HoldsList, Stmt.Holds, Atom.Holds, and_true] at hblk
  rw [← hblk.1]
  exact hblk.2

/-- **`pcs_vanish_invs__L{m + 6}`, completely**: on a memory whose `m + 6` cells at `invs` hold the
inverses, it returns `0`. -/
theorem vanishInvs_complete {m : ℕ} (hm : m < 21) {rd : Reader} {invs : E}
    (h : ∀ t < m + 6, LoadHolds rd invs t (word (vanishInv (lrVo (m + 6) + t)) 0)) :
    coreProgram.Rel rd (vanishInvsNames.getD m 0) [invs] [0] := by
  obtain ⟨f, hf, hp, hb⟩ := coreRunB_shape vanishInvs_found (i := m) hm
  let σ : Val := fun v ↦ if v.idx = 0 then invs else
    if v.idx ≤ m + 6 then word (vanishInv (lrVo (m + 6) + (v.idx - 1))) 0 else 0
  have e0 : σ (.n 0) = invs := rfl
  have et : ∀ t < m + 6, σ (.n (t + 1)) = word (vanishInv (lrVo (m + 6) + t)) 0 := fun t ht ↦ by
    show (if t + 1 = 0 then invs else
      if t + 1 ≤ m + 6 then word (vanishInv (lrVo (m + 6) + (t + 1 - 1))) 0 else 0) = _
    rw [ite_eq_right (Nat.succ_ne_zero t), ite_eq_left (by omega), Nat.add_sub_cancel]
  have ez : σ (.n (m + 6 + 1)) = 0 := by
    show (if m + 6 + 1 = 0 then invs else
      if m + 6 + 1 ≤ m + 6 then word (vanishInv (lrVo (m + 6) + (m + 6 + 1 - 1))) 0 else 0) = _
    rw [ite_eq_right (Nat.succ_ne_zero _), ite_eq_right (by omega)]
  refine (rel_iff_sem hf _ _).mpr ⟨σ, by rw [hp]; rfl, ?_⟩
  rw [hb, vanishInvsBody, holdsList_append, holdsList_range_flatten _ _ (fun _ ↦ rfl)]
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · simp only [vanishInvsBlk, Stmt.HoldsList, Stmt.Holds, Atom.Holds, and_true]
    rw [et t ht, e0]
    exact ⟨rfl, h t ht⟩
  · simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons, List.map_nil]
    rw [ez, word_zero]
    exact ⟨rfl, rfl⟩

/-! ## `pcs_residual_slow` -/

/-- The variables of the run `level_residual_slow` takes second, at `mu = m + 6` variables
(`PCS_SLOW_YR`). -/
def slowYr (m : ℕ) : ℕ := 2 + m % 4

/-- **`pcs_residual_slow`'s body**: `level_residual_slow` (`lrs`) on the challenges at `pts`, the
second run from `pts·g^pre`. -/
def slowWrapBody (pre : ℕ) (lrs : FnId) : List Stmt :=
  [.atom (.const (.n 6) (gw pre)), .atom (.mul (.n 7) (.n 1) (.n 6)),
    .call lrs [.n 0, .n 1, .n 7, .n 2, .n 3, .n 4, .n 5] [.n 8], .ret [.n 8]]

/-- The deployed `pcs_residual_slow__L{mu}_L{yr}` are the template. -/
private theorem slow_found :
    coreRunB [
        idx% «pcs_residual_slow__L6_L2», idx% «pcs_residual_slow__L7_L3»,
        idx% «pcs_residual_slow__L8_L4», idx% «pcs_residual_slow__L9_L5»,
        idx% «pcs_residual_slow__L10_L2», idx% «pcs_residual_slow__L11_L3»,
        idx% «pcs_residual_slow__L12_L4», idx% «pcs_residual_slow__L13_L5»,
        idx% «pcs_residual_slow__L14_L2», idx% «pcs_residual_slow__L15_L3»,
        idx% «pcs_residual_slow__L16_L4», idx% «pcs_residual_slow__L17_L5»,
        idx% «pcs_residual_slow__L18_L2», idx% «pcs_residual_slow__L19_L3»,
        idx% «pcs_residual_slow__L20_L4», idx% «pcs_residual_slow__L21_L5»,
        idx% «pcs_residual_slow__L22_L2», idx% «pcs_residual_slow__L23_L3»,
        idx% «pcs_residual_slow__L24_L4», idx% «pcs_residual_slow__L25_L5»,
        idx% «pcs_residual_slow__L26_L2»] (slowNames.getD · 0)
      (shapeB (osParams 6) fun i ↦ slowWrapBody (i + 6 - slowYr i) (lrsNames.getD i 0)) = true := by
  decide +kernel

/-- Each called `level_residual_slow` is in the slow family's table, at its two runs and the
vanishing offset of its `m + 6` columns. -/
private theorem slow_lrs : (List.range 21).all (fun i ↦ lrsTable.any fun e ↦
    e.1 == lrsNames.getD i 0 && e.2.1 == i + 6 - slowYr i && e.2.2.1 == slowYr i &&
      e.2.2.2.1 == lrVo (i + 6)) = true := by
  decide +kernel

/-- **`pcs_residual_slow__L{m + 6}_L{yr}` is its template.** -/
theorem slowWrap_is {m : ℕ} (hm : m < 21) : ∃ f, coreProgram.find? (slowNames.getD m 0) = some f ∧
    f.params = osParams 6 ∧
    f.body = slowWrapBody (m + 6 - slowYr m) (lrsNames.getD m 0) :=
  coreRunB_shape slow_found (i := m) hm

/-- The `level_residual_slow` that `pcs_residual_slow__L{m + 6}_L{yr}` calls, in the slow family's
table. -/
theorem slow_lrs_mem {m : ℕ} (hm : m < 21) : ∃ e ∈ lrsTable, e.1 = lrsNames.getD m 0 ∧
    e.2.1 = m + 6 - slowYr m ∧ e.2.2.1 = slowYr m ∧ e.2.2.2.1 = lrVo (m + 6) := by
  obtain ⟨e, he, hE⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp slow_lrs m (List.mem_range.mpr hm))
  simp only [Bool.and_eq_true, beq_iff_eq] at hE
  exact ⟨e, he, hE.1.1.1, hE.1.1.2, hE.1.2, hE.2⟩

/-- **`pcs_residual_slow__L{m + 6}_L{yr}`, soundly**: at `Q` queries, `resBatch ≤ Q < ord g`, on the
`Q` positions at `q` and the `m + 6` challenges at `pts`, it returns `slowVal`. -/
theorem residualSlow_sound {m : ℕ} (hm : m < 21) {rd : Reader} {q pts lam z qb qr : E}
    {rets : List E} (h : coreProgram.Rel rd (slowNames.getD m 0) [q, pts, lam, z, qb, qr] rets)
    {Q : ℕ} (hQ8 : resBatch ≤ Q) (hQo : Q < ordG) (hqb : qb = gen ^ (Q / resBatch))
    (hqr : qr = gen ^ (Q % resBatch)) {pos cs : ℕ → E} (hpos : ∀ k < Q, LoadHolds rd q k (pos k))
    (hcs : ∀ t < m + 6, LoadHolds rd pts t (cs t)) :
    rets = [slowVal Q (m + 6) (lrVo (m + 6)) pos cs lam z] := by
  obtain ⟨f, hf, hp, hb⟩ := coreRunB_shape slow_found (i := m) hm
  obtain ⟨e, he, hE⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp slow_lrs m (List.mem_range.mpr hm))
  simp only [Bool.and_eq_true, beq_iff_eq] at hE
  obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ := hE
  obtain ⟨σ, hσ, hh⟩ := (rel_iff_sem hf _ _).mp h
  rw [hp] at hσ
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ : σ (.n 0) = q ∧ σ (.n 1) = pts ∧ σ (.n 2) = lam ∧
      σ (.n 3) = z ∧ σ (.n 4) = qb ∧ σ (.n 5) = qr := by
    simpa [osParams, List.range_succ] using hσ
  rw [hb, slowWrapBody] at hh
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons, List.map_nil] at hh
  obtain ⟨h6, h7, hcall, hret⟩ := hh
  have hy : slowYr m ≤ m + 6 := by unfold slowYr; omega
  have hpre : m + 6 - slowYr m < u128Bound := lt_of_le_of_lt (Nat.sub_le _ _)
    (lt_of_lt_of_le (show m + 6 < 27 by omega) (by decide))
  rw [h6, gw_eq hpre] at h7
  rw [← e1, h7] at hcall
  have hs := lrsTable_sound rd he hcall hQ8 hQo
  rw [e2, e3, e4] at hs
  have hr := hs hqb hqr pos cs hpos (fun t ht ↦ hcs t (by omega)) (fun j hj ↦ by
    have := hcs (m + 6 - slowYr m + j) (by omega)
    exact (loadHolds_mul_gen_pow rd _ _ _ _).mpr this)
  rw [Nat.sub_add_cancel hy] at hr
  rw [← hret]
  exact hr

/-- **`pcs_residual_slow__L{m + 6}_L{yr}`, completely**: it returns what the `level_residual_slow`
it calls returns on the challenges at `pts`, the second run from `pts·g^(m + 6 - yr)`. -/
theorem residualSlow_complete {m : ℕ} (hm : m < 21) {rd : Reader} {q pts lam z qb qr r : E}
    (h : coreProgram.Rel rd (lrsNames.getD m 0)
      [q, pts, pts * gen ^ (m + 6 - slowYr m), lam, z, qb, qr] [r]) :
    coreProgram.Rel rd (slowNames.getD m 0) [q, pts, lam, z, qb, qr] [r] := by
  obtain ⟨f, hf, hp, hb⟩ := coreRunB_shape slow_found (i := m) hm
  have hpre : m + 6 - slowYr m < u128Bound := lt_of_le_of_lt (Nat.sub_le _ _)
    (lt_of_lt_of_le (show m + 6 < 27 by omega) (by decide))
  refine (rel_iff_sem hf _ _).mpr ⟨fun v ↦ [q, pts, lam, z, qb, qr, gw (m + 6 - slowYr m),
    pts * gw (m + 6 - slowYr m), r].getD v.idx 0, by rw [hp]; rfl, ?_⟩
  rw [hb, slowWrapBody]
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons, List.map_nil]
  refine ⟨rfl, rfl, ?_, rfl⟩
  show coreProgram.Rel rd (lrsNames.getD m 0)
    [q, pts, pts * gw (m + 6 - slowYr m), lam, z, qb, qr] [r]
  rw [gw_eq hpre]
  exact h

/-! ## `pcs_basis_row` -/

/-- The first loop's atoms at the counter `x`: `ac[x·g] = ac[x]·pts[x]`. -/
def brLoop0A : List Stmt :=
  [osMul 4 2 0, osLd 5 4 0, osMul 6 3 0, osLd 7 6 0, osMul 8 5 7, osMul 9 2 0, osLd 8 9 1]

/-- The second loop's atoms at the counter `x`: `b = pts[x]·invs[x]`, the row's cell
`(1 + pts[x])/(b·nonzero + zero)` and `sc[x·g] = sc[x]·b`. -/
def brLoop1A : List Stmt :=
  [osMul 8 2 0, osLd 9 8 0, osMul 10 3 0, osLd 11 10 0, osMul 12 9 11, osCst 13 (word 1 0),
    osAdd 14 13 9, osCst 15 (word 1 0), osMul 16 12 5, osAdd 17 16 6, osMul 15 18 17,
    osMul 19 14 18, osMul 20 4 0, osLd 19 20 0, osMul 21 7 0, osLd 22 21 0, osMul 23 22 12,
    osMul 24 7 0, osLd 23 24 1]

/-- **The first loop of `pcs_basis_row` is its template.** -/
theorem brLoop0_is : FnIs fn_idx% «pcs_basis_row_loop0» (osParams 4)
    ((brLoop0A ⧺ osLoopTailA 10) ⧺
      [.callIf (.n 12) fn_idx% «pcs_basis_row_loop0» [.n 14, .n 1, .n 2, .n 3], .ret []]) :=
  ⟨_, find% «pcs_basis_row_loop0», rfl, by kernel_rfl⟩

/-- **The second loop of `pcs_basis_row` is its template.** -/
theorem brLoop1_is : FnIs fn_idx% «pcs_basis_row_loop1» (osParams 8)
    ((brLoop1A ⧺ osLoopTailA 25) ⧺
      [.callIf (.n 27) fn_idx% «pcs_basis_row_loop1»
        [.n 29, .n 1, .n 2, .n 3, .n 4, .n 5, .n 6, .n 7], .ret []]) :=
  ⟨_, find% «pcs_basis_row_loop1», rfl, by kernel_rfl⟩

/-- **The first loop, soundly**: entered from `1` behind its guard with the bound `g^n`,
`0 < n < ord g`, each step multiplies the chain at `ac` by the word at `pts`. -/
theorem brLoop0_sound {rd : Reader} {n : ℕ} (hn0 : 0 < n) (hn : n < ordG) (ac pts : E)
    (hg : 1 + gen ^ n ≠ 0 →
      coreProgram.Rel rd fn_idx% «pcs_basis_row_loop0» [1, gen ^ n, ac, pts] []) :
    ∀ j < n, ∃ a c, LoadHolds rd ac j a ∧ LoadHolds rd pts j c ∧
        LoadHolds rd ac (j + 1) (a * c) := by
  obtain ⟨fn, hf, hps, hb⟩ := brLoop0_is
  have key := loop_guarded (rest := [ac, pts])
    (B := fun x ↦ ∃ a c, LoadHolds rd (ac * x) 0 a ∧ LoadHolds rd (pts * x) 0 c ∧
      LoadHolds rd (ac * x) 1 (a * c)) hn0 hn rfl
    (loop_sound_flat (N := gen ^ n) (rest := [ac, pts])
      (B := fun x ↦ ∃ a c, LoadHolds rd (ac * x) 0 a ∧ LoadHolds rd (pts * x) 0 c ∧
        LoadHolds rd (ac * x) 1 (a * c)) hf (by rfl) hb ?_) hg
  · intro j hj
    obtain ⟨a, c, h1, h2, h3⟩ := key j hj
    rw [loadHolds_mul_gen_pow] at h1 h2 h3
    exact ⟨a, c, h1, h2, h3⟩
  · intro σ x hp hA
    rw [hps] at hp
    simp only [osParams, List.range_succ, List.range_zero, List.map_cons, List.map_nil,
      List.nil_append, List.cons.injEq, and_true, List.cons_append] at hp
    obtain ⟨p0, p1, p2, p3⟩ := hp
    rw [allOk_append] at hA
    obtain ⟨hA, hT⟩ := hA
    obtain ⟨t2, t4⟩ := osLoopTailA_val hT
    simp only [brLoop0A, allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_mul, holds_load,
      osMul, osLd] at hA
    obtain ⟨m4, l5, m6, l7, m8, m9, l8⟩ := hA
    rw [p0] at m4 m6 m9
    rw [p2] at m4 m9
    rw [p3] at m6
    refine ⟨⟨σ (.n 5), σ (.n 7), ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [← m4]; exact l5
    · rw [← m6]; exact l7
    · rw [← m9, ← m8]; exact l8
    · rw [t2, p0, p1]
    · simp only [List.map_cons, List.map_nil, t4, p0, p1, p2, p3]

/-- **The second loop, soundly**: entered from `1` behind its guard with the bound `g^n`,
`0 < n < ord g`, each step divides by `pts[j]·invs[j]·nz + z`, writes the row's cell and
multiplies the chain at `sc`. -/
theorem brLoop1_sound {rd : Reader} {n : ℕ} (hn0 : 0 < n) (hn : n < ordG)
    (pts invs row nz z sc : E)
    (hg : 1 + gen ^ n ≠ 0 → coreProgram.Rel rd fn_idx% «pcs_basis_row_loop1»
      [1, gen ^ n, pts, invs, row, nz, z, sc] []) :
    ∀ j < n, ∃ c iv q s, LoadHolds rd pts j c ∧ LoadHolds rd invs j iv ∧
      1 = q * (c * iv * nz + z) ∧ LoadHolds rd row j ((1 + c) * q) ∧ LoadHolds rd sc j s ∧
      LoadHolds rd sc (j + 1) (s * (c * iv)) := by
  obtain ⟨fn, hf, hps, hb⟩ := brLoop1_is
  have key := loop_guarded (rest := [pts, invs, row, nz, z, sc])
    (B := fun x ↦ ∃ c iv q s, LoadHolds rd (pts * x) 0 c ∧ LoadHolds rd (invs * x) 0 iv ∧
      1 = q * (c * iv * nz + z) ∧ LoadHolds rd (row * x) 0 ((1 + c) * q) ∧
      LoadHolds rd (sc * x) 0 s ∧ LoadHolds rd (sc * x) 1 (s * (c * iv)))
    hn0 hn rfl
    (loop_sound_flat (N := gen ^ n) (rest := [pts, invs, row, nz, z, sc])
      (B := fun x ↦ ∃ c iv q s, LoadHolds rd (pts * x) 0 c ∧ LoadHolds rd (invs * x) 0 iv ∧
        1 = q * (c * iv * nz + z) ∧ LoadHolds rd (row * x) 0 ((1 + c) * q) ∧
        LoadHolds rd (sc * x) 0 s ∧ LoadHolds rd (sc * x) 1 (s * (c * iv))) hf (by rfl) hb ?_) hg
  · intro j hj
    obtain ⟨c, iv, q, s, h1, h2, h3, h4, h5, h6⟩ := key j hj
    rw [loadHolds_mul_gen_pow] at h1 h2 h4 h5 h6
    exact ⟨c, iv, q, s, h1, h2, h3, h4, h5, h6⟩
  · intro σ x hp hA
    rw [hps] at hp
    simp only [osParams, List.range_succ, List.range_zero, List.map_cons, List.map_nil,
      List.nil_append, List.cons.injEq, and_true, List.cons_append] at hp
    obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7⟩ := hp
    rw [allOk_append] at hA
    obtain ⟨hA, hT⟩ := hA
    obtain ⟨t2, t4⟩ := osLoopTailA_val hT
    simp only [brLoop1A, allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_mul, holds_load,
      holds_add, holds_const, osMul, osLd, osAdd, osCst, word_one] at hA
    obtain ⟨m8, l9, m10, l11, m12, c13, a14, c15, m16, a17, m15, m19, m20, l19, m21, l22, m23,
      m24, l23⟩ := hA
    rw [p0] at m8 m10 m20 m21 m24
    rw [p2] at m8
    rw [p3] at m10
    rw [p4] at m20
    rw [p7] at m21 m24
    refine ⟨⟨σ (.n 9), σ (.n 11), σ (.n 18), σ (.n 22), ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [← m8]; exact l9
    · rw [← m10]; exact l11
    · rw [← p5, ← p6, ← m12, ← m16, ← a17, ← m15, c15]
    · rw [← m20, ← c13, ← a14, ← m19]; exact l19
    · rw [← m21]; exact l22
    · rw [← m24, ← m12, ← m23]; exact l23
    · rw [t2, p0, p1]
    · simp only [List.map_cons, List.map_nil, t4, p0, p1, p2, p3, p4, p5, p6, p7]

/-- **`pcs_basis_row(pts, row, invs, scale, g^mu)`, soundly**, `0 < mu < ord g`, on the challenges
`X` at `pts` and the inverses `I` at `invs`: the row's cell `t < mu` holds `dZv (X t) (I t)` at the
zero flag of the challenges' product, and it returns `scale` times the challenges and the inverses,
the challenges' product and its zero flag. -/
theorem basisRow_sound {rd : Reader} {pts row invs scale mug : E} {rets : List E} {mu : ℕ}
    (hmu0 : 0 < mu) (hmu : mu < ordG) (hmug : mug = gen ^ mu)
    (h : coreProgram.Rel rd fn_idx% «pcs_basis_row» [pts, row, invs, scale, mug] rets)
    {X I : ℕ → E} (hX : ∀ t < mu, LoadHolds rd pts t (X t))
    (hI : ∀ t < mu, LoadHolds rd invs t (I t)) :
    (∀ t < mu, LoadHolds rd row t
      (dZv (X t) (I t) (zeroOf (∏ s ∈ Finset.range mu, X s)))) ∧
    rets = [scale * ∏ t ∈ Finset.range mu, (X t * I t), ∏ t ∈ Finset.range mu, X t,
      zeroOf (∏ t ∈ Finset.range mu, X t)] := by
  subst hmug
  rw [rel_iff_fnSem (find% «pcs_basis_row»)] at h
  revert h
  vc [word_one]
  rintro ⟨ac, hac0, -, hl0, after, hafter, zero, hzero, sc, hsc0, -, hl1, r, hr, rfl⟩
  have hL0 := brLoop0_sound hmu0 hmu ac pts hl0
  have hL1 := brLoop1_sound hmu0 hmu pts invs row (1 + zero) zero sc hl1
  -- the chain of the challenges' products
  have hac : ∀ j ≤ mu, LoadHolds rd ac j (∏ t ∈ Finset.range j, X t) := by
    intro j
    induction j with
    | zero => intro _; simpa using hac0
    | succ j ih =>
      intro hj
      obtain ⟨a, c, h1, h2, h3⟩ := hL0 j (by omega)
      rw [loadHolds_unique h1 (ih (by omega)), loadHolds_unique h2 (hX j (by omega))] at h3
      rwa [Finset.prod_range_succ]
  rw [loadHolds_mul_gen_pow, Nat.add_zero] at hafter hr
  obtain rfl := loadHolds_unique hafter (hac mu le_rfl)
  obtain rfl : zero = zeroOf (∏ t ∈ Finset.range mu, X t) :=
    zeroOf_of_meaning ((is_zero_iff rd _ _).mp hzero)
  -- the chain of the scale
  have hsc : ∀ j ≤ mu, LoadHolds rd sc j (scale * ∏ t ∈ Finset.range j, (X t * I t)) := by
    intro j
    induction j with
    | zero => intro _; simpa using hsc0
    | succ j ih =>
      intro hj
      obtain ⟨c, iv, q, s, h1, h2, -, -, h5, h6⟩ := hL1 j (by omega)
      rw [loadHolds_unique h5 (ih (by omega)), loadHolds_unique h1 (hX j (by omega)),
        loadHolds_unique h2 (hI j (by omega))] at h6
      rwa [Finset.prod_range_succ, ← mul_assoc]
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · obtain ⟨c, iv, q, s, h1, h2, h3, h4, -, -⟩ := hL1 t ht
    obtain rfl := loadHolds_unique h1 (hX t ht)
    obtain rfl := loadHolds_unique h2 (hI t ht)
    have hq : q = (X t * I t * (1 + zeroOf (∏ s ∈ Finset.range mu, X s)) +
        zeroOf (∏ s ∈ Finset.range mu, X s))⁻¹ := eq_inv_of_mul_eq_one_left h3.symm
    rw [dZv, div_eq_mul_inv, ← hq]
    exact h4
  · rw [loadHolds_unique hr (hsc mu le_rfl)]

/-! ## `pcs_basis_row`, completely -/

private theorem gw_one_eq : gw 1 = gen := by rw [gw_eq (by decide), pow_one]

/-- **The first loop, completely**: on a memory holding the words `X` at `pts` and a chain `A` at
`ac` that each step multiplies, the loop runs behind its guard. -/
theorem brLoop0_complete {rd : Reader} {n : ℕ} (hn0 : 0 < n) {ac pts : E} {A X : ℕ → E}
    (hA : ∀ j ≤ n, LoadHolds rd ac j (A j)) (hX : ∀ j < n, LoadHolds rd pts j (X j))
    (hstep : ∀ j < n, A (j + 1) = A j * X j) :
    IsInK (1 + gen ^ n) ∧ (1 + gen ^ n ≠ 0 →
      coreProgram.Rel rd fn_idx% «pcs_basis_row_loop0» [1, gen ^ n, ac, pts] []) := by
  obtain ⟨fn, hf, hps, hb⟩ := brLoop0_is
  refine loop_complete (rest := [ac, pts]) hf (by rfl) hb hn0 rfl fun j hj ↦ ?_
  refine ⟨fun v ↦ [gen ^ j, gen ^ n, ac, pts, ac * gen ^ j, A j, pts * gen ^ j, X j, A j * X j,
    ac * gen ^ j, gw 1, gen ^ j * gw 1, gen ^ j * gw 1 + gen ^ n, gw 1, gen ^ j *
        gw 1].getD v.idx 0,
    by rw [hps]; rfl, ?_, ?_, ?_⟩
  · simp only [allOk_append, brLoop0A, osLoopTailA, allOk_cons, allOk_nil, and_true, stmtOk_atom,
      holds_mul, holds_load, holds_add, holds_const, osMul, osLd, osAdd, osCst]
    refine ⟨⟨rfl, ?_, rfl, ?_, rfl, rfl, ?_⟩, rfl, rfl, rfl, rfl, rfl⟩
    · show LoadHolds rd (ac * gen ^ j) 0 (A j)
      rw [loadHolds_mul_gen_pow, Nat.add_zero]
      exact hA j (by omega)
    · show LoadHolds rd (pts * gen ^ j) 0 (X j)
      rw [loadHolds_mul_gen_pow, Nat.add_zero]
      exact hX j hj
    · show LoadHolds rd (ac * gen ^ j) 1 (A j * X j)
      rw [loadHolds_mul_gen_pow, ← hstep j hj]
      exact hA (j + 1) (by omega)
  · show gen ^ j * gw 1 + gen ^ n = gen ^ j * gen + gen ^ n
    rw [gw_one_eq]
  · show [gen ^ j * gw 1, gen ^ n, ac, pts] = [gen ^ j * gen, gen ^ n, ac, pts]
    rw [gw_one_eq]

/-- **The second loop, completely**: on a memory holding the words `X` at `pts` and `I` at `invs`,
the quotients `Qv` of `1` by `X j · I j · nz + z`, the row's cells and a chain `S` at `sc` that each
step multiplies by `X j · I j`, the loop runs behind its guard. -/
theorem brLoop1_complete {rd : Reader} {n : ℕ} (hn0 : 0 < n) {pts invs row nz z sc : E}
    {X I S Qv : ℕ → E} (hX : ∀ j < n, LoadHolds rd pts j (X j))
    (hI : ∀ j < n, LoadHolds rd invs j (I j)) (hq : ∀ j < n, 1 = Qv j * (X j * I j * nz + z))
    (hrow : ∀ j < n, LoadHolds rd row j ((1 + X j) * Qv j))
    (hS : ∀ j ≤ n, LoadHolds rd sc j (S j)) (hstep : ∀ j < n, S (j + 1) = S j * (X j * I j)) :
    IsInK (1 + gen ^ n) ∧ (1 + gen ^ n ≠ 0 → coreProgram.Rel rd fn_idx% «pcs_basis_row_loop1»
      [1, gen ^ n, pts, invs, row, nz, z, sc] []) := by
  obtain ⟨fn, hf, hps, hb⟩ := brLoop1_is
  refine loop_complete (rest := [pts, invs, row, nz, z, sc]) hf (by rfl) hb hn0 rfl fun j hj ↦ ?_
  refine ⟨fun v ↦ [gen ^ j, gen ^ n, pts, invs, row, nz, z, sc, pts * gen ^ j, X j,
    invs * gen ^ j, I j, X j * I j, 1, 1 + X j, 1, X j * I j * nz, X j * I j * nz + z, Qv j,
    (1 + X j) * Qv j, row * gen ^ j, sc * gen ^ j, S j, S j * (X j * I j), sc * gen ^ j, gw 1,
    gen ^ j * gw 1, gen ^ j * gw 1 + gen ^ n, gw 1, gen ^ j * gw 1].getD v.idx 0,
    by rw [hps]; rfl, ?_, ?_, ?_⟩
  · simp only [allOk_append, brLoop1A, osLoopTailA, allOk_cons, allOk_nil, and_true, stmtOk_atom,
      holds_mul, holds_load, holds_add, holds_const, osMul, osLd, osAdd, osCst, word_one]
    refine ⟨⟨rfl, ?_, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, hq j hj, rfl, rfl, ?_, rfl, ?_, rfl,
      rfl, ?_⟩, rfl, rfl, rfl, rfl, rfl⟩
    · show LoadHolds rd (pts * gen ^ j) 0 (X j)
      rw [loadHolds_mul_gen_pow, Nat.add_zero]
      exact hX j hj
    · show LoadHolds rd (invs * gen ^ j) 0 (I j)
      rw [loadHolds_mul_gen_pow, Nat.add_zero]
      exact hI j hj
    · show LoadHolds rd (row * gen ^ j) 0 ((1 + X j) * Qv j)
      rw [loadHolds_mul_gen_pow, Nat.add_zero]
      exact hrow j hj
    · show LoadHolds rd (sc * gen ^ j) 0 (S j)
      rw [loadHolds_mul_gen_pow, Nat.add_zero]
      exact hS j (by omega)
    · show LoadHolds rd (sc * gen ^ j) 1 (S j * (X j * I j))
      rw [loadHolds_mul_gen_pow, ← hstep j hj]
      exact hS (j + 1) (by omega)
  · show gen ^ j * gw 1 + gen ^ n = gen ^ j * gen + gen ^ n
    rw [gw_one_eq]
  · show [gen ^ j * gw 1, gen ^ n, pts, invs, row, nz, z, sc] =
      [gen ^ j * gen, gen ^ n, pts, invs, row, nz, z, sc]
    rw [gw_one_eq]

/-- The divisor of a row's cell is not zero: `1` at a zero product, else the challenge times a
nonzero inverse. -/
theorem basisDen_ne {c iv P : E} (hiv : iv ≠ 0) (hc : P ≠ 0 → c ≠ 0) :
    c * iv * (1 + zeroOf P) + zeroOf P ≠ 0 := by
  by_cases hP : P = 0
  · rw [zeroOf_eq_one hP, e_add_self (1 : E), mul_zero, zero_add]
    exact one_ne_zero
  · rw [zeroOf_eq_zero hP, add_zero, add_zero, mul_one]
    exact mul_ne_zero (hc hP) hiv

/-- **The two loops of `pcs_basis_row`, completely**, `0 < mu`, on a memory holding the challenges
`X` at `pts`, nonzero inverses `I` at `invs`, the row's cells `dZv` and the two chains at `ac` and
`sc`: each runs behind its guard. -/
theorem basisRow_loops {rd : Reader} {pts row invs scale : E} {mu : ℕ} (hmu0 : 0 < mu)
    {X I : ℕ → E} (hX : ∀ t < mu, LoadHolds rd pts t (X t))
    (hI : ∀ t < mu, LoadHolds rd invs t (I t)) (hI0 : ∀ t < mu, I t ≠ 0)
    (hrow : ∀ t < mu, LoadHolds rd row t
      (dZv (X t) (I t) (zeroOf (∏ s ∈ Finset.range mu, X s))))
    {ac sc : E} (hac : ∀ j ≤ mu, LoadHolds rd ac j (∏ t ∈ Finset.range j, X t))
    (hsc : ∀ j ≤ mu, LoadHolds rd sc j (scale * ∏ t ∈ Finset.range j, (X t * I t))) :
    (IsInK (1 + gen ^ mu) ∧ (1 + gen ^ mu ≠ 0 →
      coreProgram.Rel rd fn_idx% «pcs_basis_row_loop0» [1, gen ^ mu, ac, pts] [])) ∧
    (IsInK (1 + gen ^ mu) ∧ (1 + gen ^ mu ≠ 0 → coreProgram.Rel rd fn_idx% «pcs_basis_row_loop1»
      [1, gen ^ mu, pts, invs, row, 1 + zeroOf (∏ s ∈ Finset.range mu, X s),
        zeroOf (∏ s ∈ Finset.range mu, X s), sc] [])) := by
  have hden : ∀ t < mu, X t * I t * (1 + zeroOf (∏ s ∈ Finset.range mu, X s)) +
      zeroOf (∏ s ∈ Finset.range mu, X s) ≠ 0 := fun t ht ↦
    basisDen_ne (hI0 t ht) fun hP ↦ prod_ne_factor hP ht
  exact ⟨brLoop0_complete hmu0 hac hX fun j _ ↦ Finset.prod_range_succ _ j,
    brLoop1_complete (rd := rd) (nz := 1 + zeroOf (∏ s ∈ Finset.range mu, X s))
      (z := zeroOf (∏ s ∈ Finset.range mu, X s))
      (Qv := fun t ↦ (X t * I t * (1 + zeroOf (∏ s ∈ Finset.range mu, X s)) +
        zeroOf (∏ s ∈ Finset.range mu, X s))⁻¹) hmu0 hX hI
      (fun t ht ↦ (inv_mul_cancel₀ (hden t ht)).symm)
      (fun t ht ↦ by
        have := hrow t ht
        rwa [dZv, div_eq_mul_inv] at this)
      hsc fun j _ ↦ by rw [Finset.prod_range_succ, mul_assoc]⟩

/-- **`pcs_basis_row(pts, row, invs, scale, g^mu)`, completely**, `0 < mu`, on a memory holding the
challenges `X` at `pts`, nonzero inverses `I` at `invs`, the row's cells `dZv` and, at the
pointers `ac` and `sc` of its two buffers, the chains of the challenges' products and of the scale:
it returns `scale` times the challenges and the inverses, the challenges' product and its zero
flag. -/
theorem basisRow_complete {rd : Reader} {pts row invs scale : E} {mu : ℕ} (hmu0 : 0 < mu)
    {X I : ℕ → E} (hX : ∀ t < mu, LoadHolds rd pts t (X t))
    (hI : ∀ t < mu, LoadHolds rd invs t (I t)) (hI0 : ∀ t < mu, I t ≠ 0)
    (hrow : ∀ t < mu, LoadHolds rd row t
      (dZv (X t) (I t) (zeroOf (∏ s ∈ Finset.range mu, X s))))
    {ac sc : E} (hac : ∀ j ≤ mu, LoadHolds rd ac j (∏ t ∈ Finset.range j, X t))
    (hsc : ∀ j ≤ mu, LoadHolds rd sc j (scale * ∏ t ∈ Finset.range j, (X t * I t))) :
    coreProgram.Rel rd fn_idx% «pcs_basis_row» [pts, row, invs, scale, gen ^ mu]
      [scale * ∏ t ∈ Finset.range mu, (X t * I t), ∏ t ∈ Finset.range mu, X t,
        zeroOf (∏ t ∈ Finset.range mu, X t)] := by
  obtain ⟨⟨k0, r0⟩, k1, r1⟩ := basisRow_loops hmu0 hX hI hI0 hrow hac hsc
  rw [rel_iff_fnSem (find% «pcs_basis_row»)]
  vc [word_one]
  refine ⟨ac, by simpa using hac 0 (Nat.zero_le _), k0, r0, ∏ t ∈ Finset.range mu, X t, ?_,
    zeroOf (∏ t ∈ Finset.range mu, X t), (is_zero_iff rd _ _).mpr rfl, sc,
    by simpa using hsc 0 (Nat.zero_le _), k1, r1, scale * ∏ t ∈ Finset.range mu, (X t * I t), ?_,
    rfl, rfl, rfl⟩
  · rw [loadHolds_mul_gen_pow, Nat.add_zero]
    exact hac mu le_rfl
  · rw [loadHolds_mul_gen_pow, Nat.add_zero]
    exact hsc mu le_rfl

end
end LeanVM.Guest.B1.Pcs
