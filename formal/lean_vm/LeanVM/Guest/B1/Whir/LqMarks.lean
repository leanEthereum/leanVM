/-
  LeanVM.Guest.B1.Whir.LqMarks

  A level's marks (`LevelMarks`), where `level_queries`' body holds.
-/

module

import LeanVM.Guest.B1.Whir.Sound
import LeanVM.Guest.B1.Whir.LqSound
public import LeanVM.Guest.B1.Whir.LrpSound
import LeanVM.Guest.B1.Opening.Level
public import LeanVM.Guest.B1.Opening.Marks
import LeanVM.Guest.B1.Place.LqProof
public import LeanVM.Guest.B1.Whir.OqKey
public import LeanVM.Guest.B1.Whir.HelperTables
public import LeanVM.Guest.B1.Opening.Interface
public import LeanVM.Guest.B1.Main.FramesP
public import LeanVM.Guest.CoreData
import LeanVM.Guest.B1.Whir.HelperAll
import LeanVM.Guest.Value.Bits

/-!
# The marks at `level_queries`' frame

* `queries_marks`: under `opening_queries`' meaning at the paths `ws` and `level_repeats`' meaning on
  `g^n / g^D`, `D` the opened paths, the level has `n - D` repeats and its marks (`level_marks`). The opened slots
  are distinct queries: their records hold the paths' positions, which increase strictly (`lt_of_tied`).
* `lq_marks`: where the body of an entry of `lqTable` holds at `σ`, over decoded records and the split tables,
  `level_repeats`' arguments are `queries`, `g^R` and `g^(q - 1)`, with the level's marks at `queries`. The body is
  read at a frame map naming `σ` for its call (`frameMap_at`, `lq_unfold`).
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

public section

/-- **A frame map through a valuation**: where `f`'s body holds at `σ` on a call's words, its calls of `P.Rel`,
`P.Rel` unfolds at a frame map naming `σ` for that call. -/
theorem frameMap_at {P : Program} {rd : Reader} {f : FnId} {fn : Fn} (hf : P.find? f = some fn) {σ : Val}
    {args rets : List E} (hp : fn.params.map σ = args)
    (hb : Stmt.HoldsList (P.Rel rd) rd σ fn.body False (fun rs ↦ rs = rets)) :
    ∃ V : FrameMap, UnfoldsVP P rd (P.Rel rd) V ∧ V f args rets = σ := by
  classical
  have hex : ∀ g a r, P.Rel rd g a r → ∃ τ : Val, ∃ fn', P.find? g = some fn' ∧ fn'.params.map τ = a ∧
      Stmt.HoldsList (P.Rel rd) rd τ fn'.body False (fun rs ↦ rs = r) := fun g a r h ↦ by
    obtain ⟨fn', hf', τ, hp', hb'⟩ := (rel_iff P g a r).mp h
    exact ⟨τ, fn', hf', hp', hb'⟩
  let V : FrameMap := fun g a r ↦ if g = f ∧ a = args ∧ r = rets then σ else
    if h : P.Rel rd g a r then (hex g a r h).choose else σ
  have hat : V f args rets = σ := by simp [V]
  have hne : ∀ g a r, ¬(g = f ∧ a = args ∧ r = rets) → ∀ h : P.Rel rd g a r, V g a r = (hex g a r h).choose :=
    fun g a r hn h ↦ by simp only [V, hn, h, ↓reduceIte, ↓reduceDIte]
  refine ⟨V, fun g a r h ↦ ?_, hat⟩
  by_cases he : g = f ∧ a = args ∧ r = rets
  · obtain ⟨rfl, rfl, rfl⟩ := he
    rw [hat]
    exact ⟨fn, hf, hp, hb⟩
  · rw [hne g a r he h]
    obtain ⟨fn', hf', hp', hb'⟩ := (hex g a r h).choose_spec
    exact ⟨fn', hf', hp', hb'⟩

/-- **A level's marks, from its callees' meanings**: `opening_queries` opened the paths `ws` and `level_repeats`
ran on `repG`, `g^n = repG·g^D` for `D` the opened paths. Then `D ≤ n`, `repG = g^(n - D)`, and the level of `n`
queries has its marks with `n - D` repeats. -/
theorem queries_marks {rd : Reader} {sh : OqShape} {cd n N odd : ℕ} {ws : List QW}
    {capL flagsL coefs queries tabs nG oddG nLast zeros repG : E} {rets : List E}
    (hm : MeaningOpeningQueries sh cd n N odd rd ws
      [capL, flagsL, coefs, queries, tabs, nG, oddG, nLast, zeros] rets)
    (hd : sh.pd + cd ≤ 64) (hno : n < ordG) (hall : gen ^ n = repG * gen ^ ws.length)
    (hrep : MeaningLevelRepeats n rd [queries, repG, gen ^ (n - 1)] []) :
    ws.length ≤ n ∧ repG = gen ^ (n - ws.length) ∧ LevelMarks rd queries n (n - ws.length) := by
  obtain ⟨-, -, -, -, -, -, rounds, slots, -, -, -, hopen, htie⟩ := hm
  -- the paths' positions increase strictly, below `2^64`
  have hlt : ∀ j j', j < j' → j' < ws.length → (ws.getD j default).1 < (ws.getD j' default).1 := by
    intro j j' hjj
    induction j', hjj using Nat.le_induction with
    | base => exact fun h ↦ lt_of_tied (htie j h)
    | succ m _ ih => exact fun h ↦ lt_trans (ih (by omega)) (lt_of_tied (htie m h))
  have h64 : ∀ j < ws.length, (ws.getD j default).1 < 2 ^ 64 := fun j hj ↦
    lt_of_lt_of_le (hopen j hj).2.1 (Nat.pow_le_pow_right (by norm_num) hd)
  -- the opened slots: queries marked `1`, no two one's
  have hslot : ∀ j < ws.length, slots.getD j 0 < n ∧ LoadHolds rd queries (qMark + slots.getD j 0) 1 :=
    fun j hj ↦ ⟨(hopen j hj).1, (hopen j hj).2.2.2.1⟩
  have hinj : ∀ j < ws.length, ∀ j' < ws.length, slots.getD j 0 = slots.getD j' 0 → j = j' := by
    intro j hj j' hj' h
    have h1 := (hopen j hj).2.2.1
    have h2 := (hopen j' hj').2.2.1
    rw [← h] at h2
    have e : (ws.getD j default).1 = (ws.getD j' default).1 :=
      eOfNat_inj (h64 j hj) (h64 j' hj') (loadHolds_unique h1 h2)
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hl | hl
    · exact absurd e (Nat.ne_of_lt (hlt j j' hl hj'))
    · exact absurd e.symm (Nat.ne_of_lt (hlt j' j hl hj))
  have hle : ws.length ≤ n := slots_le (o := fun j ↦ slots.getD j 0) (fun j hj ↦ (hslot j hj).1) hinj
  -- the repeats, `n - D` of them
  have hrg : repG = gen ^ (n - ws.length) := by
    refine mul_right_cancel₀ (gen_pow_ne_zero ws.length) ?_
    rw [← hall, ← pow_add, Nat.sub_add_cancel hle]
  have hR : n - ws.length < ordG := lt_of_le_of_lt (Nat.sub_le _ _) hno
  exact ⟨hle, hrg, level_marks (slot := fun j ↦ slots.getD j 0) hR hslot hinj (hrep rfl _ hR hrg) (by omega)⟩

/-- What `lq_marks` reads of an entry of `lqTable`: its `opening_queries`' path depth, the cap's, the tree's and its
queries' bounds. -/
theorem lq_shape : ∀ e ∈ lqTable,
    (oqShapeK (oqKey e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 (e.2.2.2.2.2.1 - e.2.2.2.2.2.2.1))).pd + e.2.2.2.2.2.2.1 =
        e.2.2.2.2.2.1 ∧
      2 ≤ e.2.2.2.2.2.2.1 ∧ e.2.2.2.2.2.1 ≤ 64 ∧ e.2.1 ≤ 2 ^ 11 := by
  decide +kernel

/-- An entry's queries: at least one, at most `2^11`. -/
theorem lq_queries {e : FnId × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ} (he : e ∈ lqTable) :
    1 ≤ e.2.1 ∧ e.2.1 ≤ 2 ^ 11 :=
  ⟨(lqTable_facts e he).2.2.2.2.2.2.2.1, (lq_shape e he).2.2.2⟩

/-- `level_queries`' body sets `level_repeats`' last argument. -/
theorem lq_last_mem (q base folds leaf d cd mu nhs hbits fin : ℕ) :
    osCst (lqAll base + 2) (gw (q - 1)) ∈ lqBodyA q base folds leaf d cd mu nhs hbits fin := by
  simp [lqBodyA, lqCalls]

/-- **A level's marks at `level_queries`' frame.** Where the body of an entry of `lqTable` holds at `σ`, its
queries' records decoded and its tables the split tables: `level_repeats`' bound's word is `g^R`, `R` at most the
entry's queries `q`, its last query's `g^(q - 1)`, and the level has its marks at the records. -/
theorem lq_marks {κ : ℕ} (hκ : κ ≤ 32) (hw : winTabBits ≤ κ) (L : MemoryImage κ) {rd : Reader}
    (hrd : rd.read = L.read) (hfr : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30) {C : CallRel}
    (hle : CallRel.Le C (coreProgram.Rel rd)) {e : FnId × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ}
    (he : e ∈ lqTable) {fn : Fn} (hf : coreProgram.find? e.1 = some fn) {σ : Val} {rets : List E}
    (hh : Stmt.HoldsList C rd σ fn.body False (fun rs ↦ rs = rets))
    (hrec : QueryRecsOk rd (σ (.n 3)) e.2.1 e.2.2.2.2.2.1 e.2.2.2.2.2.2.1)
    (hst : SplitTabs rd (σ (.n 5))) :
    ∃ R ≤ e.2.1, σ (.n (lqAll e.2.2.1 + 1)) = gen ^ R ∧ σ (.n (lqAll e.2.2.1 + 2)) = gen ^ (e.2.1 - 1) ∧
      LevelMarks rd (σ (.n 3)) e.2.1 R := by
  obtain ⟨hent, hbase, -, -, hcd8, -, hdig, hq1, -, -, -⟩ := lqTable_facts e he
  obtain ⟨hpd, hcd2, hd64, hq11⟩ := lq_shape e he
  have hFn := lqTable_ok e he
  obtain ⟨name, q, base, folds, leaf, d, cd, mu, nhs, hbits, fin⟩ := e
  dsimp only at hent hbase hcd8 hdig hq1 hpd hcd2 hd64 hq11 hFn hf hrec ⊢
  obtain ⟨fn', hf', hps, hb⟩ := id hFn
  obtain rfl : fn = fn' := Option.some.inj (hf.symm.trans hf')
  have hqu : q < u128Bound := lt_of_le_of_lt hq11 (by decide)
  have hh' : Stmt.HoldsList (coreProgram.Rel rd) rd σ fn.body False (fun rs ↦ rs = rets) :=
    holdsList_mono hle fn.body id (fun _ h ↦ h) hh
  -- `level_repeats`' last argument, an atom of the body
  have hlast : σ (.n (lqAll base + 2)) = gen ^ (q - 1) := by
    have hA := hh'
    rw [hb, lqBody, holdsList_flat_ret _ (lqBodyA_flat _ _ _ _ _ _ _ _ _ _)] at hA
    have := hA.1 _ (lq_last_mem q base folds leaf d cd mu nhs hbits fin)
    rw [osCst, stmtOk_atom, holds_const] at this
    rw [this, gw_eq (lt_of_le_of_lt (Nat.sub_le _ _) hqu)]
  -- the body, unfolded at a frame map naming `σ`
  obtain ⟨V, hU, hV⟩ := frameMap_at hf rfl hh'
  have hc : coreProgram.Rel rd name (fn.params.map σ) rets := (rel_iff_sem hf _ _).mpr ⟨σ, rfl, hh'⟩
  have hun := lq_unfold hU hFn hqu
    (lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (show cd + 1 ≤ 9 by omega)) (by decide)) hdig hc
  simp only [hV] at hun
  obtain ⟨ha, -, -, -, hl, hdist, -, hoq, hall, hrepC, -, -⟩ := hun
  rw [← ha 3 (by decide)] at hrepC
  rw [← ha 1 (by decide), ← ha 3 (by decide), ← ha 5 (by decide), ← ha 4 (by decide)] at hoq
  -- the callees' meanings
  have hcal := callees_of hκ hw L hrd hfr hrows (fun _ _ _ h ↦ h) (C := coreProgram.Rel rd) (σ := σ)
  have hshape : oqShapeOf (oqName base folds leaf (d - cd)) = oqShapeK (oqKey base folds leaf (d - cd)) :=
    oqShapeOf_oqName ..
  obtain ⟨N, odd, hm⟩ := hcal.oq _ (oq_mem_of_entry hent) V hU cd q hcd2 hcd8 hq1
    (lt_of_le_of_lt hq11 (by decide)) _ hoq hl (by rw [hshape, hpd]; exact hrec) hst
  set ws := oqsOf (oqShapeOf (oqName base folds leaf (d - cd))).oq odd level0RowFns level0RowsFns
    (oqFirstOf (oqName base folds leaf (d - cd))) (oqLoopOf (oqName base folds leaf (d - cd))) N rd
    (V (oqName base folds leaf (d - cd)) [σ (.n (lqCapL base)), σ (.n (lqFlagsL base)), σ (.n 1), σ (.n 3),
      σ (.n 5), σ (.n lqItersG), σ (.n (lqOddG base)), σ (.n (lqLast base)), σ (.n 4)] []) V with hws
  have hrep := hcal.lrp q hq1 hq11 _ _ hrepC
  -- the distinct positions' count is the opened paths'
  have hD : σ (.n (lqDistinct base)) = gen ^ ws.length := by
    obtain ⟨-, hnG, -, hoddG, -, hwl, -⟩ := id hm
    have hsb : (oqShapeOf (oqName base folds leaf (d - cd))).base = base := hbase
    rw [hsb] at hoddG hwl
    rw [hdist, hwl, hnG]
    unfold oqCount
    split_ifs with h1
    · rw [hoddG h1, ← pow_add, ← pow_add]
      congr 1
      omega
    · rfl
  rw [hD] at hall
  obtain ⟨hwle, hrg, hM⟩ := queries_marks hm (by rw [hshape, hpd]; exact hd64)
    (lt_of_le_of_lt hq11 (by decide)) hall hrep
  exact ⟨q - ws.length, Nat.sub_le _ _, hrg, hlast, hM⟩

end
end LeanVM.Guest.B1.Whir
