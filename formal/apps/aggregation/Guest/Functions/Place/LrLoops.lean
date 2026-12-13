/-
  Guest.Functions.Place.LrLoops

  The residual loops (`level_residual`'s and `level_residual_sum`'s) hold at their honest arguments.
-/

module

import Guest.Functions.Whir.CResLoop
public import Guest.Functions.Whir.LrSound
public import Guest.CoreData
public import Guest.Functions.Whir.DataSpec
import Guest.StmtsAppend
public import Guest.Functions.Whir.CFinRs
import Guest.Functions.Whir.CFinR
import Guest.Functions.Whir.CLoop
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.Ring

/-!
# The residual loops, honestly

Both loops advance a two-cell state over the positions by a step `F` (`ResIterF`, `RestIterF`); their buffer holds
the state after `resBatch·i` positions at pair `i` for the batches' loop and after `resBatch·nb + t` at pair `t` for
the rest's (`resAt`, `ResPair`). What a loop reads of a query is a `QRead`: its position (`posRead`), or its
position and, in its fold cell, a word `fo` of the position (`foRead`: `level_residual`'s, an honest query's fold
being a function of its position).

* `res1_iter`, `res1_complete`: a batches' loop (`resLoop1Body st`), entered at `1` with the bound `g^(q/resBatch)`,
  its steps complete (`Res1Steps`): from values holding the frame's, values of theirs hold them and leave the next
  state.
* `res2_iter`, `res2_complete`: a rest's loop (`resLoop2Body blk e`), entered at `1` with the bound `g^r`, its block
  complete (`Res2Blk`).
* `lrLoop1_complete`, `lrLoop2_complete`: `level_residual`'s, at the row `lrRow q cols nhs hbits`, the steps
  evaluated in order.
-/

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Guest.Value LeanVM.Protocol.Verifier Common.Parameters

@[expose] public section

/-- The row of a level whose residual `level_residual` computes. -/
def lrRow (q cols nhs hbits : ℕ) : OsLv :=
  { (default : OsLv) with
    queries := q
    logCols := cols
    folds := nhs
    highBits := hbits
    vanish := cols * (cols + 1) / 2 }

/-! ## The state -/

/-- The state after the first `n` positions `Pos`, from `a0`, by `F`. -/
def resAt (F : E × E → E → E × E) (a0 : E × E) (Pos : ℕ → E) (n : ℕ) : E × E :=
  ((List.range n).map Pos).foldl F a0

theorem resAt_add (F : E × E → E → E × E) (a0 : E × E) (Pos : ℕ → E) (n m : ℕ) :
    resAt F a0 Pos (n + m) = ((List.range m).map fun i ↦ Pos (n + i)).foldl F (resAt F a0 Pos n) := by
  unfold resAt
  rw [List.range_add, List.map_append, List.foldl_append, List.map_map]
  rfl

theorem resAt_succ (F : E × E → E → E × E) (a0 : E × E) (Pos : ℕ → E) (n : ℕ) :
    resAt F a0 Pos (n + 1) = F (resAt F a0 Pos n) (Pos n) := by
  rw [resAt_add]
  simp

/-- A state at pair `i` of the buffer at `X`. -/
def ResPair (rd : Reader) (X : E) (i : ℕ) (s : E × E) : Prop :=
  LoadHolds rd X (2 * i) s.1 ∧ LoadHolds rd X (2 * i + 1) s.2

theorem resPair_mul {rd : Reader} {X : E} {i t : ℕ} {s : E × E} :
    ResPair rd (X * gen ^ (2 * i)) t s ↔ ResPair rd X (i + t) s := by
  unfold ResPair
  rw [loadHolds_mul_gen_pow, loadHolds_mul_gen_pow, show 2 * i + 2 * t = 2 * (i + t) by ring,
    show 2 * i + (2 * t + 1) = 2 * (i + t) + 1 by ring]

/-! ## The batches' loop -/

/-- **A batches' loop's steps `st` at iteration `j`, completely**: from values `σ0` below their first holding the
loop's arguments `args`, the batch's positions at `σ0 (7 + batchLen)` and the state after `resBatch·j` positions at
`7 + batchLen + 3`, `+ 4`, values of theirs hold them and leave the state after `resBatch·(j + 1)`. -/
def Res1StepsG (R : QRead E) (rd : Reader) (st : List Stmt × ℕ × ℕ × ℕ) (F : E × E → E → E × E) (a0 : E × E)
    (Pos : ℕ → E) (args : List E) (j : ℕ) : Prop :=
  ∀ σ0 : ℕ → E, (∀ i < 7, σ0 i = args.getD i 0) →
    (∀ i < resBatch, R.holds (σ0 (7 + batchLen)) i (Pos (resBatch * j + i))) →
    (σ0 (7 + batchLen + 3), σ0 (7 + batchLen + 4)) = resAt F a0 Pos (resBatch * j) →
    ∃ sv : ℕ → E, ∀ σ : Val, (∀ i < 7 + batchLen + 5, σ (.n i) = σ0 i) →
      (∀ i, 7 + batchLen + 5 ≤ i → i < st.2.2.2 → σ (.n i) = sv i) →
      AllOk (coreProgram.Rel rd) rd σ st.1 ∧
        (σ (.n st.2.1), σ (.n st.2.2.1)) = resAt F a0 Pos (resBatch * (j + 1))

/-- `Res1StepsG` over the queries' positions. -/
abbrev Res1Steps (rd : Reader) (st : List Stmt × ℕ × ℕ × ℕ) (F : E × E → E → E × E) (a0 : E × E) (Pos : ℕ → E)
    (args : List E) (j : ℕ) : Prop :=
  Res1StepsG (posRead rd) rd st F a0 Pos args j

/-- A query's position and, in its fold cell, the word `fo` of the position. -/
def foRead (rd : Reader) (fo : E → E) : QRead E where
  holds p i v := LoadHolds rd p i v ∧ LoadHolds rd p (qFold + i) (fo v)
  shift p j i v := by
    rw [loadHolds_mul_gen_pow, loadHolds_mul_gen_pow, show j + (qFold + i) = qFold + (j + i) by omega]
  unique h h' := loadHolds_unique h.1 h'.1

/-- **One iteration of a batches' loop, honestly**, at `x = g^j`: the frame evaluated in order, the steps by
`Res1StepsG`, the next state stored. -/
theorem res1_iter {R : QRead E} {st : List Stmt × ℕ × ℕ × ℕ} {F : E × E → E → E × E} {a0 : E × E}
    {rd : Reader}
    {P CH a b c N : E} {Pos : ℕ → E} {q j : ℕ} (hj : j < q / resBatch) (hw : 7 + batchLen + 5 ≤ st.2.2.2)
    (hpos : ∀ k < q, R.holds P k (Pos k))
    (hrc : ∀ i ≤ q / resBatch, ResPair rd CH i (resAt F a0 Pos (resBatch * i)))
    (hst : Res1StepsG R rd st F a0 Pos [gen ^ j, N, P, CH, a, b, c] j) :
    ∃ σ : Val, (osParams 7).map σ = [gen ^ j, N, P, CH, a, b, c] ∧
      AllOk (coreProgram.Rel rd) rd σ (res1A st ++ osLoopTailA st.2.2.2) ∧
      σ (.n (st.2.2.2 + 2)) = gen ^ j * gen + N ∧
      (.n (st.2.2.2 + 4) :: (List.range (7 - 1)).map fun i ↦ V.n (i + 1)).map σ =
        gen ^ j * gen :: [N, P, CH, a, b, c] := by
  unfold res1A
  unfold Res1StepsG at hst
  obtain ⟨hB, hBl⟩ := osBatchPow_ssaP 7 (by omega)
  generalize hy : 7 + batchLen = y at hB hBl hw hst ⊢
  generalize hr : st.2.2.2 = r at hw hst ⊢
  have hy7 : 7 ≤ y := hB.le
  have hS1 : SsaP 7 ((osBatchPow 7).1 ++ [osMul y 2 (osBatchPow 7).2, osMul (y + 1) 3 0,
      osMul (y + 2) (y + 1) 0]) (y + 3) :=
    hB.append (.mul le_rfl (by omega) hBl (.mul (by omega) (by omega) (by omega)
      (.mul (by omega) (by omega) (by omega) .nil)))
  have hS2 : SsaP (y + 3) [osLd (y + 3) (y + 2) 0, osLd (y + 4) (y + 2) 1] (y + 5) :=
    .load le_rfl (by omega) (.load (by omega) (by omega) .nil)
  have hFr := hS1.append hS2
  have hS4 : SsaP r (osLoopTailA r) (r + 5) :=
    .const le_rfl (.mul (by omega) (by omega) (by omega) (.add (by omega) (by omega) (by omega)
      (.const (by omega) (.mul (by omega) (by omega) (by omega) .nil))))
  set A1 : List Stmt := (osBatchPow 7).1 ++ [osMul y 2 (osBatchPow 7).2, osMul (y + 1) 3 0,
    osMul (y + 2) (y + 1) 0] with hA1
  set L2 : List Stmt := [osLd (y + 3) (y + 2) 0, osLd (y + 4) (y + 2) 1] with hL2
  set v0 : ℕ → E := fun i ↦ [gen ^ j, N, P, CH, a, b, c].getD i 0 with hv0
  set M := rdMem rd with hM
  set σ0 : Val := fun v ↦ evalV M (fun _ ↦ 0) 7 v0 (A1 ++ L2) v.idx with hσ0
  have k0 : ∀ i < 7, σ0 (.n i) = v0 i := fun i hi ↦ hFr.toSsa.keep v0 i hi
  -- the frame's values
  have okA1 : AllOk (coreProgram.Rel rd) rd σ0 A1 :=
    ssa_allOk (M := M) (Pt := fun _ ↦ 0) hS1.toSsa v0 σ0 (fun i hi ↦ hS1.toSsa.evalV_lt hS2.toSsa v0 hi)
      (hS1.sidesOk fun p o hpo ↦ by simp [hA1, loadsOf_append, osBatchPow_loads, loadsOf] at hpo)
  simp only [hA1, allOk_append, allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_mul, osMul] at okA1
  obtain ⟨hpw, m3, m4, m5⟩ := okA1
  have e0 : σ0 (.n 0) = gen ^ j := k0 0 (by omega)
  have e2 : σ0 (.n 2) = P := k0 2 (by omega)
  have e3 : σ0 (.n 3) = CH := k0 3 (by omega)
  have hX : σ0 (.n y) = P * gen ^ (resBatch * j) := by
    rw [m3, osBatchPow_val _ hpw, e0, e2, ← pow_mul, Nat.mul_comm j]
  have hC : σ0 (.n (y + 2)) = CH * gen ^ (2 * j) := by rw [m5, m4, e3, e0]; ring
  have hQ : resBatch * j + resBatch ≤ q := by
    have := Nat.div_mul_le_self q resBatch
    have : (j + 1) * resBatch ≤ q / resBatch * resBatch := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm j] at this; omega
  have hpq : ∀ i < resBatch, R.holds (σ0 (.n y)) i (Pos (resBatch * j + i)) := fun i hi ↦ by
    rw [hX, R.shift]; exact hpos _ (by omega)
  have hc0 : ResPair rd (σ0 (.n (y + 2))) 0 (resAt F a0 Pos (resBatch * j)) := by
    rw [hC, resPair_mul, Nat.add_zero]; exact hrc j hj.le
  have hc1 : ResPair rd (σ0 (.n (y + 2))) 1 (resAt F a0 Pos (resBatch * (j + 1))) := by
    rw [hC, resPair_mul]; exact hrc (j + 1) (by omega)
  have hside : ∀ σ : Val, σ (.n (y + 2)) = σ0 (.n (y + 2)) →
      SidesOk M (fun _ ↦ 0) (coreProgram.Rel rd) rd σ 7 (A1 ++ L2) := fun σ hσ ↦
    hFr.sidesOk fun p o hpo ↦ by
      simp only [hA1, hL2, loadsOf_append, osBatchPow_loads, loadsOf, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false, Prod.mk.injEq] at hpo
      rcases hpo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hσ]; exact (rdMem_of hc0.1).2
      · rw [hσ]; exact (rdMem_of hc0.2).2
  have okL := (allOk_append.mp (ssa_allOk hFr.toSsa v0 σ0 (fun i _ ↦ rfl) (hside σ0 rfl))).2
  simp only [hL2, allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_load, osLd] at okL
  have hs0 : (σ0 (.n (y + 3)), σ0 (.n (y + 4))) = resAt F a0 Pos (resBatch * j) :=
    Prod.ext (loadHolds_unique okL.1 hc0.1) (loadHolds_unique okL.2 hc0.2)
  -- the steps' values, then the tail's
  obtain ⟨sv, hsv⟩ := hst (fun i ↦ σ0 (.n i)) k0 hpq hs0
  set σ1 : ℕ → E := fun i ↦ if i < y + 5 then σ0 (.n i) else sv i with hσ1d
  set σ : Val := fun v ↦ evalV M (fun _ ↦ 0) r σ1 (osLoopTailA r) v.idx with hσd
  have hσ1 : ∀ i < r, σ (.n i) = σ1 i := fun i hi ↦ hS4.toSsa.keep σ1 i hi
  have hσ0' : ∀ i < y + 5, σ (.n i) = σ0 (.n i) := fun i hi ↦ by rw [hσ1 i (by omega)]; exact ite_eq_left hi
  obtain ⟨okSt, hnext⟩ := hsv σ hσ0' fun i hi1 hi2 ↦ by rw [hσ1 i hi2]; exact ite_eq_right (by omega)
  have okFr := ssa_allOk hFr.toSsa v0 σ (fun i hi ↦ hσ0' i hi) (hside σ (hσ0' _ (by omega)))
  have okS3 : AllOk (coreProgram.Rel rd) rd σ [osLd st.2.1 (y + 2) 2, osLd st.2.2.1 (y + 2) 3] := by
    simp only [allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_load, osLd]
    rw [hσ0' _ (by omega), show σ (.n st.2.1) = _ from congrArg Prod.fst hnext,
      show σ (.n st.2.2.1) = _ from congrArg Prod.snd hnext]
    exact ⟨hc1.1, hc1.2⟩
  have okT := ssa_allOk hS4.toSsa σ1 σ (fun i _ ↦ rfl)
    (hS4.sidesOk (C := coreProgram.Rel rd) (rd := rd) fun p o hpo ↦ by simp [osLoopTailA, loadsOf] at hpo)
  obtain ⟨tr2, tr4⟩ := osLoopTailA_val okT
  have hv : ∀ i < 7, σ (.n i) = v0 i := fun i hi ↦ (hσ0' i (by omega)).trans (k0 i hi)
  refine ⟨σ, ?_, ?_, ?_, ?_⟩
  · simp only [osParams, List.range_succ, List.range_zero, List.map_cons, List.map_nil,
      List.nil_append, List.cons_append]
    rw [hv 0 (by omega), hv 1 (by omega), hv 2 (by omega), hv 3 (by omega), hv 4 (by omega),
      hv 5 (by omega), hv 6 (by omega)]
    rfl
  · have h := allOk_append.mpr ⟨allOk_append.mpr ⟨allOk_append.mpr ⟨okFr, okSt⟩, okS3⟩, okT⟩
    convert h using 2
    simp only [hA1, hL2, List.append_assoc, List.cons_append, List.nil_append]
  · rw [tr2, hv 0 (by omega), hv 1 (by omega)]; rfl
  · simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.nil_append,
      List.cons_append, Nat.zero_add, tr4]
    rw [hv 0 (by omega), hv 1 (by omega), hv 2 (by omega), hv 3 (by omega), hv 4 (by omega),
      hv 5 (by omega), hv 6 (by omega)]
    rfl

/-- **A batches' loop holds at its honest arguments**: entered at `1` with the bound `g^(q/resBatch)`, on memory
holding the positions and the states at the buffer's pairs, its steps complete at every iteration. -/
theorem res1_completeG {R : QRead E} {name : FnId} {st : List Stmt × ℕ × ℕ × ℕ}
    (hfn : FnIs name (osParams 7) (resLoop1Body st name))
    (hflat : (res1A st ++ osLoopTailA st.2.2.2).all Stmt.flat = true) (hw : 7 + batchLen + 5 ≤ st.2.2.2)
    {F : E × E → E → E × E} {a0 : E × E} {rd : Reader}
    {P CH a b c : E} {Pos : ℕ → E} {q : ℕ} (hn0 : 0 < q / resBatch) (hpos : ∀ k < q, R.holds P k (Pos k))
    (hrc : ∀ i ≤ q / resBatch, ResPair rd CH i (resAt F a0 Pos (resBatch * i)))
    (hst : ∀ j < q / resBatch, Res1StepsG R rd st F a0 Pos [gen ^ j, gen ^ (q / resBatch), P, CH, a, b, c] j) :
    1 + gen ^ (q / resBatch) ≠ 0 → coreProgram.Rel rd name [1, gen ^ (q / resBatch), P, CH, a, b, c] [] := by
  obtain ⟨fn, hf, hps, hb⟩ := hfn
  rw [resLoop1Body_split] at hb
  exact (loop_complete (rd := rd) hf hflat hb (N := gen ^ (q / resBatch)) (rest := [P, CH, a, b, c]) hn0 rfl
    fun j hj ↦ by
      obtain ⟨σ, e1, e2, e3, e4⟩ := res1_iter hj hw hpos hrc (hst j hj)
      exact ⟨σ, by rw [hps]; exact e1, e2, e3, e4⟩).2

/-- `res1_completeG` over the queries' positions. -/
theorem res1_complete {name : FnId} {st : List Stmt × ℕ × ℕ × ℕ}
    (hfn : FnIs name (osParams 7) (resLoop1Body st name))
    (hflat : (res1A st ++ osLoopTailA st.2.2.2).all Stmt.flat = true) (hw : 7 + batchLen + 5 ≤ st.2.2.2)
    {F : E × E → E → E × E} {a0 : E × E} {rd : Reader}
    {P CH a b c : E} {Pos : ℕ → E} {q : ℕ} (hn0 : 0 < q / resBatch) (hpos : ∀ k < q, LoadHolds rd P k (Pos k))
    (hrc : ∀ i ≤ q / resBatch, ResPair rd CH i (resAt F a0 Pos (resBatch * i)))
    (hst : ∀ j < q / resBatch, Res1Steps rd st F a0 Pos [gen ^ j, gen ^ (q / resBatch), P, CH, a, b, c] j) :
    1 + gen ^ (q / resBatch) ≠ 0 → coreProgram.Rel rd name [1, gen ^ (q / resBatch), P, CH, a, b, c] [] :=
  res1_completeG (R := posRead rd) hfn hflat hw hn0 hpos hrc hst

/-! ## The rest's loop -/

/-- **A rest's loop's block `blk` (values `11 ..< e`) at the state after `n` positions, completely**: from values
`σ0` below `11` holding the loop's arguments `args`, the position `Pos n` at `10` and the states after `n` and
`n + 1` positions at pairs `0` and `1` of `σ0 8`, values of its own hold it. -/
def Res2Blk (rd : Reader) (blk : List Stmt) (e : ℕ) (F : E × E → E → E × E) (a0 : E × E) (Pos : ℕ → E)
    (args : List E) (n : ℕ) : Prop :=
  ∀ σ0 : ℕ → E, (∀ i < 7, σ0 i = args.getD i 0) → σ0 10 = Pos n →
    ResPair rd (σ0 8) 0 (resAt F a0 Pos n) → ResPair rd (σ0 8) 1 (resAt F a0 Pos (n + 1)) →
    ∃ sv : ℕ → E, ∀ σ : Val, (∀ i < 11, σ (.n i) = σ0 i) → (∀ i, 11 ≤ i → i < e → σ (.n i) = sv i) →
      AllOk (coreProgram.Rel rd) rd σ blk

/-- `Res2Blk` reading the query at value `9` through `R`. -/
def Res2BlkG (R : QRead E) (rd : Reader) (blk : List Stmt) (e : ℕ) (F : E × E → E → E × E) (a0 : E × E)
    (Pos : ℕ → E) (args : List E) (n : ℕ) : Prop :=
  ∀ σ0 : ℕ → E, (∀ i < 7, σ0 i = args.getD i 0) → σ0 10 = Pos n → R.holds (σ0 9) 0 (Pos n) →
    ResPair rd (σ0 8) 0 (resAt F a0 Pos n) → ResPair rd (σ0 8) 1 (resAt F a0 Pos (n + 1)) →
    ∃ sv : ℕ → E, ∀ σ : Val, (∀ i < 11, σ (.n i) = σ0 i) → (∀ i, 11 ≤ i → i < e → σ (.n i) = sv i) →
      AllOk (coreProgram.Rel rd) rd σ blk

/-- **One iteration of a rest's loop, honestly**, at `x = g^j`. -/
theorem res2_iter {R : QRead E} {blk : List Stmt} {e : ℕ} {F : E × E → E → E × E} {a0 : E × E}
    {rd : Reader} (hRp : ∀ {p : E} {i : ℕ} {v : E}, R.holds p i v → LoadHolds rd p i v)
    {RS T a b c N : E} {Pos : ℕ → E} {nb r j : ℕ} (hj : j < r) (he : 11 ≤ e)
    (hpos : ∀ k < r, R.holds T k (Pos (resBatch * nb + k)))
    (hrs : ∀ t ≤ r, ResPair rd RS t (resAt F a0 Pos (resBatch * nb + t)))
    (hblk : Res2BlkG R rd blk e F a0 Pos [gen ^ j, N, RS, T, a, b, c] (resBatch * nb + j)) :
    ∃ σ : Val, (osParams 7).map σ = [gen ^ j, N, RS, T, a, b, c] ∧
      AllOk (coreProgram.Rel rd) rd σ (res2A blk ++ osLoopTailA e) ∧
      σ (.n (e + 2)) = gen ^ j * gen + N ∧
      (.n (e + 4) :: (List.range (7 - 1)).map fun i ↦ V.n (i + 1)).map σ =
        gen ^ j * gen :: [N, RS, T, a, b, c] := by
  have hA3 : SsaP 7 [osMul 7 2 0, osMul 8 7 0, osMul 9 3 0] 10 :=
    .mul le_rfl (by omega) (by omega) (.mul (by omega) (by omega) (by omega) (.mul (by omega)
      (by omega) (by omega) .nil))
  have hld : SsaP 10 [osLd 10 9 0] 11 := .load le_rfl (by omega) .nil
  have hA := hA3.append hld
  have hT : SsaP e (osLoopTailA e) (e + 5) :=
    .const le_rfl (.mul (by omega) (by omega) (by omega) (.add (by omega) (by omega) (by omega)
      (.const (by omega) (.mul (by omega) (by omega) (by omega) .nil))))
  set v0 : ℕ → E := fun i ↦ [gen ^ j, N, RS, T, a, b, c].getD i 0 with hv0
  set M := rdMem rd with hM
  set σ0 : Val := fun v ↦
    evalV M (fun _ ↦ 0) 7 v0 ([osMul 7 2 0, osMul 8 7 0, osMul 9 3 0] ++ [osLd 10 9 0]) v.idx with hσ0
  have k0 : ∀ i < 7, σ0 (.n i) = v0 i := fun i hi ↦ hA.toSsa.keep v0 i hi
  have ok3 : AllOk (coreProgram.Rel rd) rd σ0 [osMul 7 2 0, osMul 8 7 0, osMul 9 3 0] :=
    ssa_allOk (M := M) (Pt := fun _ ↦ 0) hA3.toSsa v0 σ0 (fun i hi ↦ hA3.toSsa.evalV_lt hld.toSsa v0 hi)
      (hA3.sidesOk fun p o hpo ↦ by simp [loadsOf] at hpo)
  simp only [allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_mul, osMul] at ok3
  obtain ⟨m7, m8, m9⟩ := ok3
  have e0 : σ0 (.n 0) = gen ^ j := k0 0 (by omega)
  have h8 : σ0 (.n 8) = RS * gen ^ (2 * j) := by
    rw [m8, m7, show σ0 (.n 2) = RS from k0 2 (by omega), e0]; ring
  have h9 : σ0 (.n 9) = T * gen ^ j := by rw [m9, show σ0 (.n 3) = T from k0 3 (by omega), e0]
  have hR9 : R.holds (σ0 (.n 9)) 0 (Pos (resBatch * nb + j)) := by
    rw [h9, R.shift, Nat.add_zero]; exact hpos j hj
  have hp9 : LoadHolds rd (σ0 (.n 9)) 0 (Pos (resBatch * nb + j)) := hRp hR9
  have hside : ∀ σ : Val, σ (.n 9) = σ0 (.n 9) →
      SidesOk M (fun _ ↦ 0) (coreProgram.Rel rd) rd σ 7 ([osMul 7 2 0, osMul 8 7 0, osMul 9 3 0] ++ [osLd 10 9 0]) :=
    fun σ hσ ↦ hA.sidesOk fun p o hpo ↦ by
      simp only [loadsOf, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq] at hpo
      obtain ⟨rfl, rfl⟩ := hpo
      rw [hσ]; exact (rdMem_of hp9).2
  have ok0 := ssa_allOk hA.toSsa v0 σ0 (fun i _ ↦ rfl) (hside σ0 rfl)
  simp only [List.cons_append, List.nil_append, allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_load, osLd]
    at ok0
  have h10 : σ0 (.n 10) = Pos (resBatch * nb + j) := loadHolds_unique ok0.2.2.2 hp9
  have hr0 : ResPair rd (σ0 (.n 8)) 0 (resAt F a0 Pos (resBatch * nb + j)) := by
    rw [h8, resPair_mul, Nat.add_zero]; exact hrs j hj.le
  have hr1 : ResPair rd (σ0 (.n 8)) 1 (resAt F a0 Pos (resBatch * nb + j + 1)) := by
    rw [h8, resPair_mul]; exact hrs (j + 1) hj
  obtain ⟨sv, hsv⟩ := hblk (fun i ↦ σ0 (.n i)) k0 h10 hR9 hr0 hr1
  set σ1 : ℕ → E := fun i ↦ if i < 11 then σ0 (.n i) else sv i with hσ1d
  set σ : Val := fun v ↦ evalV M (fun _ ↦ 0) e σ1 (osLoopTailA e) v.idx with hσd
  have hσ1 : ∀ i < e, σ (.n i) = σ1 i := fun i hi ↦ hT.toSsa.keep σ1 i hi
  have hσ0' : ∀ i < 11, σ (.n i) = σ0 (.n i) := fun i hi ↦ by rw [hσ1 i (by omega)]; exact ite_eq_left hi
  have okB := hsv σ hσ0' fun i hi1 hi2 ↦ by rw [hσ1 i hi2]; exact ite_eq_right (by omega)
  have okA := ssa_allOk hA.toSsa v0 σ (fun i hi ↦ hσ0' i hi) (hside σ (hσ0' 9 (by omega)))
  have okT := ssa_allOk hT.toSsa σ1 σ (fun i _ ↦ rfl)
    (hT.sidesOk (C := coreProgram.Rel rd) (rd := rd) fun p o hpo ↦ by simp [osLoopTailA, loadsOf] at hpo)
  obtain ⟨tr2, tr4⟩ := osLoopTailA_val okT
  have hv : ∀ i < 7, σ (.n i) = v0 i := fun i hi ↦ (hσ0' i (by omega)).trans (k0 i hi)
  refine ⟨σ, ?_, ?_, ?_, ?_⟩
  · simp only [osParams, List.range_succ, List.range_zero, List.map_cons, List.map_nil,
      List.nil_append, List.cons_append]
    rw [hv 0 (by omega), hv 1 (by omega), hv 2 (by omega), hv 3 (by omega), hv 4 (by omega),
      hv 5 (by omega), hv 6 (by omega)]
    rfl
  · rw [res2A, allOk_append, allOk_append]
    exact ⟨⟨okA, okB⟩, okT⟩
  · rw [tr2, hv 0 (by omega), hv 1 (by omega)]; rfl
  · simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.nil_append,
      List.cons_append, Nat.zero_add, tr4]
    rw [hv 0 (by omega), hv 1 (by omega), hv 2 (by omega), hv 3 (by omega), hv 4 (by omega),
      hv 5 (by omega), hv 6 (by omega)]
    rfl

/-- **A rest's loop holds at its honest arguments**: entered at `1` with the bound `g^r`, on memory holding the
rest's positions at `tail` and the states at the buffer's pairs, its block complete at every iteration. -/
theorem res2_completeG {R : QRead E} {name : FnId} {blk : List Stmt} {e : ℕ}
    (hfn : FnIs name (osParams 7) (resLoop2Body blk e name))
    (hflat : (res2A blk ++ osLoopTailA e).all Stmt.flat = true) (he : 11 ≤ e) {F : E × E → E → E × E}
    {a0 : E × E} {rd : Reader} (hRp : ∀ {p : E} {i : ℕ} {v : E}, R.holds p i v → LoadHolds rd p i v)
    {RS T a b c : E} {Pos : ℕ → E} {nb r : ℕ} (hr0 : 0 < r)
    (hpos : ∀ k < r, R.holds T k (Pos (resBatch * nb + k)))
    (hrs : ∀ t ≤ r, ResPair rd RS t (resAt F a0 Pos (resBatch * nb + t)))
    (hblk : ∀ j < r, Res2BlkG R rd blk e F a0 Pos [gen ^ j, gen ^ r, RS, T, a, b, c] (resBatch * nb + j)) :
    1 + gen ^ r ≠ 0 → coreProgram.Rel rd name [1, gen ^ r, RS, T, a, b, c] [] := by
  obtain ⟨fn, hf, hps, hb⟩ := hfn
  rw [resLoop2Body_split] at hb
  exact (loop_complete (rd := rd) hf hflat hb (N := gen ^ r) (rest := [RS, T, a, b, c]) hr0 rfl fun j hj ↦ by
    obtain ⟨σ, e1, e2, e3, e4⟩ := res2_iter hRp hj he hpos hrs (hblk j hj)
    exact ⟨σ, by rw [hps]; exact e1, e2, e3, e4⟩).2

/-- `res2_completeG` over the queries' positions. -/
theorem res2_complete {name : FnId} {blk : List Stmt} {e : ℕ}
    (hfn : FnIs name (osParams 7) (resLoop2Body blk e name))
    (hflat : (res2A blk ++ osLoopTailA e).all Stmt.flat = true) (he : 11 ≤ e) {F : E × E → E → E × E}
    {a0 : E × E} {rd : Reader} {RS T a b c : E} {Pos : ℕ → E} {nb r : ℕ} (hr0 : 0 < r)
    (hpos : ∀ k < r, LoadHolds rd T k (Pos (resBatch * nb + k)))
    (hrs : ∀ t ≤ r, ResPair rd RS t (resAt F a0 Pos (resBatch * nb + t)))
    (hblk : ∀ j < r, Res2Blk rd blk e F a0 Pos [gen ^ j, gen ^ r, RS, T, a, b, c] (resBatch * nb + j)) :
    1 + gen ^ r ≠ 0 → coreProgram.Rel rd name [1, gen ^ r, RS, T, a, b, c] [] :=
  res2_completeG (R := posRead rd) hfn hflat he (fun h ↦ h) hr0 hpos hrs
    fun j hj σ0 h0 h10 _ hp0 hp1 ↦ hblk j hj σ0 h0 h10 hp0 hp1

/-! ## `level_residual`'s loops -/

/-- `level_residual`'s state step at the basis row `D`, the high part `hsv`, the folds `fo` of the positions
and `μ`. -/
abbrev lrF (cols nhs hbits : ℕ) (D : ℕ → E) (hsv : List E) (fo : E → E) (mu : E) : E × E → E → E × E :=
  fun a p ↦ resStep (lrP cols D) (lrH cols nhs hbits hsv) mu a (p, fo p)

/-- **`level_residual`'s batches' loop holds at its honest arguments**: entered at `1` with the bound
`g^(q/resBatch)`. -/
theorem lrLoop1_complete {name : FnId} {q cols nhs hbits : ℕ}
    (hfn : FnIs name (osParams 7) (lrLoop1Body cols nhs hbits name)) {hsv : List E}
    (hst : ResStatic (lrRow q cols nhs hbits) hsv) (hn0 : 0 < q / resBatch)
    {rd : Reader} {P CH BD HS mu : E} {D Pos : ℕ → E} {fo : E → E}
    (hpos : ∀ k < q, LoadHolds rd P k (Pos k))
    (hfold : ∀ k < q, LoadHolds rd P (qFold + k) (fo (Pos k)))
    (hD : ∀ t < cols, LoadHolds rd BD t (D t))
    (hhs : ∀ c < nhs, LoadHolds rd HS c (hsv.getD c 0))
    (hrc : ∀ i ≤ q / resBatch,
      ResPair rd CH i (resAt (lrF cols nhs hbits D hsv fo mu) (0, 0) Pos (resBatch * i))) :
    1 + gen ^ (q / resBatch) ≠ 0 → coreProgram.Rel rd name [1, gen ^ (q / resBatch), P, CH, BD, HS, mu] [] := by
  have hc1 : 1 ≤ cols := hst.cols
  have hn1 : 1 ≤ nhs := hst.nhs
  have hb3 : hbits ≤ 3 := hst.b3
  have hbn : hbits ≤ cols + 1 := hst.bn
  have hy : 7 ≤ 7 + batchLen := by omega
  obtain ⟨t1, -, -, t4⟩ := osResSteps_ssa (7 + batchLen) 4 0 5 0 (lrVo cols) cols nhs hbits 6 (by omega)
    (by omega) (List.range resBatch) (7 + batchLen + 3) (7 + batchLen + 4) (7 + batchLen + 5) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  refine res1_completeG (R := foRead rd fo) (st := lr1St cols nhs hbits) hfn (lr1A_flat cols nhs hbits) t1.le
    hn0 (fun k hk ↦ ⟨hpos k hk, hfold k hk⟩) hrc fun j _ σ0 h0 hp hs ↦ ?_
  refine ⟨evalV (rdMem rd) (fun _ ↦ 0) (7 + batchLen + 5) σ0 (lr1St cols nhs hbits).1, fun σ hb ha ↦ ?_⟩
  have hσ : ∀ i < (lr1St cols nhs hbits).2.2.2, σ (.n i) =
      evalV (rdMem rd) (fun _ ↦ 0) (7 + batchLen + 5) σ0 (lr1St cols nhs hbits).1 i := fun i hi ↦ by
    by_cases h : i < 7 + batchLen + 5
    · exact (hb i h).trans (t1.toSsa.keep σ0 i h).symm
    · exact ha i (by omega) hi
  have e4 : σ (.n 4) = BD := (hb 4 (by omega)).trans (h0 4 (by omega))
  have e5 : σ (.n 5) = HS := (hb 5 (by omega)).trans (h0 5 (by omega))
  have e6 : σ (.n 6) = mu := (hb 6 (by omega)).trans (h0 6 (by omega))
  have ey : σ (.n (7 + batchLen)) = σ0 (7 + batchLen) := hb _ (by omega)
  have hok := ssa_allOk (C := coreProgram.Rel rd) t1.toSsa σ0 σ hσ (t1.sidesOk fun p o hpo ↦ by
    rcases t4 p o hpo with ⟨rfl, ho | ⟨j', hj', rfl⟩⟩ | ⟨rfl, s', hs', rfl⟩ | ⟨rfl, c', hc', rfl⟩
    · rw [List.mem_range] at ho; rw [ey]; exact (rdMem_of (hp o ho).1).2
    · rw [List.mem_range] at hj'; rw [ey]; exact (rdMem_of (hp j' hj').2).2
    · rw [e4, Nat.zero_add]; exact (rdMem_of (hD s' hs')).2
    · rw [e5, Nat.zero_add]; exact (rdMem_of (hhs c' hc')).2)
  refine ⟨hok, ?_⟩
  obtain ⟨qs, hF, hres⟩ := osResSteps_val (σ := σ) hc1 hn1 hb3 hbn (by rw [e4]; simpa using hD) hst.len
    (by rw [e5]; simpa using hhs) _ _ _ _ hok
  have eqs : qs = (List.range resBatch).map fun i ↦
      (Pos (resBatch * j + i), fo (Pos (resBatch * j + i))) :=
    (foldRead rd).eq_map hF fun i hi ↦ by rw [ey]; exact hp i hi
  rw [show resBatch * (j + 1) = resBatch * j + resBatch by ring, resAt_add, ← hs]
  unfold lr1St
  rw [hres, eqs, e6, hb _ (by omega), hb _ (by omega), resFold, List.foldl_map, List.foldl_map]
  rfl

/-- **`level_residual`'s rest's block, completely**: the query's inline `residual_query`, its fold read, the
state advanced. -/
theorem lr2Blk_ok {q cols nhs hbits : ℕ} {hsv : List E} (hst : ResStatic (lrRow q cols nhs hbits) hsv)
    {rd : Reader} {BD HS mu : E} {D Pos : ℕ → E} {fo : E → E} (args : List E) (n : ℕ)
    (h4 : args.getD 4 0 = BD) (h5 : args.getD 5 0 = HS) (h6 : args.getD 6 0 = mu)
    (hD : ∀ t < cols, LoadHolds rd BD t (D t)) (hhs : ∀ c < nhs, LoadHolds rd HS c (hsv.getD c 0)) :
    Res2BlkG (foRead rd fo) rd (lr2Blk cols nhs hbits) ((lr2Q cols nhs hbits).2.2.2 + 8)
      (lrF cols nhs hbits D hsv fo mu) (0, 0) Pos args n := by
  have hc1 : 1 ≤ cols := hst.cols
  have hn1 : 1 ≤ nhs := hst.nhs
  have hb3 : hbits ≤ 3 := hst.b3
  have hbn : hbits ≤ cols + 1 := hst.bn
  obtain ⟨q1, q2, q3, q4⟩ := osResQuery_ssa 10 4 0 5 0 (lrVo cols) cols nhs hbits 11 (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have hqv := fun (σ : Val) (C : CallRel)
      (hD' : ∀ s < cols, LoadHolds rd (σ (.n 4)) (0 + s) (D s))
      (hH' : ∀ c < nhs, LoadHolds rd (σ (.n 5)) (0 + c) (hsv.getD c 0)) ↦
    osResQuery_val (C := C) (σ := σ) (pos := 10) (bd := 4) (ro := 0) (hp := 5) (ho := 0)
      (vo := lrVo cols) (k := 11) hc1 hn1 hb3 hbn hD' hst.len hH'
  unfold Res2BlkG
  simp only [lr2Blk, lr2Q] at q1 q2 q3 q4 hqv ⊢
  generalize hqd : osResQuery 10 4 0 5 0 (lrVo cols) cols nhs hbits 11 = qq at q1 q2 q3 q4 hqv ⊢
  generalize he : qq.2.2.2 = e at q1 q2 q3 ⊢
  intro σ0 h0 h10 hq9 hp0 hp1
  have hq1 := q1.le
  have hR1 : SsaP e [osLd e 8 0, osAdd (e + 1) e qq.2.1, osMul (e + 2) (e + 1) 6] (e + 3) :=
    .load le_rfl (by omega) (.add (by omega) (by omega) (by omega) (.mul (by omega) (by omega)
      (by omega) .nil))
  have hW1 : Ssa (e + 3) [osLd (e + 2) 8 2] (e + 3) := .cons (.store (by omega) (by omega)) .nil
  have hR2 : SsaP (e + 3) [osLd (e + 3) 8 1, osAdd (e + 4) (e + 3) qq.2.2.1, osLd (e + 5) 9 qFold,
      osAdd (e + 6) (e + 4) (e + 5), osMul (e + 7) (e + 6) 6] (e + 8) :=
    .load le_rfl (by omega) (.add (by omega) (by omega) (by omega) (.load (by omega) (by omega)
      (.add (by omega) (by omega) (by omega) (.mul (by omega) (by omega) (by omega) .nil))))
  have hW2 : Ssa (e + 8) [osLd (e + 7) 8 3] (e + 8) := .cons (.store (by omega) (by omega)) .nil
  set R1 : List Stmt := [osLd e 8 0, osAdd (e + 1) e qq.2.1, osMul (e + 2) (e + 1) 6] with hR1d
  set W1 : List Stmt := [osLd (e + 2) 8 2] with hW1d
  set R2 : List Stmt := [osLd (e + 3) 8 1, osAdd (e + 4) (e + 3) qq.2.2.1, osLd (e + 5) 9 qFold,
    osAdd (e + 6) (e + 4) (e + 5), osMul (e + 7) (e + 6) 6] with hR2d
  set W2 : List Stmt := [osLd (e + 7) 8 3] with hW2d
  set P' : List Stmt := qq.1 ++ R1 with hPd
  have hP : SsaP 11 P' (e + 3) := q1.append hR1
  have hPW := hP.toSsa.append hW1
  have hPWR := hPW.append hR2.toSsa
  have hPWRW := hPWR.append hW2
  set M := rdMem rd with hM
  set L : List Stmt := ((P' ++ W1) ++ R2) ++ W2 with hLd
  refine ⟨evalV M (fun _ ↦ 0) 11 σ0 L, fun σ hb ha ↦ ?_⟩
  have hσ : ∀ i < e + 8, σ (.n i) = evalV M (fun _ ↦ 0) 11 σ0 L i := fun i hi ↦ by
    by_cases h : i < 11
    · rw [hb i h, hPWRW.keep σ0 i h]
    · exact ha i (by omega) hi
  have hσP : ∀ i < e + 3, σ (.n i) = evalV M (fun _ ↦ 0) 11 σ0 P' i := fun i hi ↦ by
    rw [hσ i (by omega), hPWR.evalV_lt hW2 _ (by omega), hPW.evalV_lt hR2.toSsa _ (by omega),
      hP.toSsa.evalV_lt hW1 _ hi]
  have hσR : ∀ i < e + 8, σ (.n i) = evalV M (fun _ ↦ 0) (e + 3)
      (evalV M (fun _ ↦ 0) 11 σ0 (P' ++ W1)) R2 i := fun i hi ↦ by
    rw [hσ i hi, hPWR.evalV_lt hW2 _ hi, hPW.evalV_append]
  have e4 : σ (.n 4) = BD := (hb 4 (by omega)).trans ((h0 4 (by omega)).trans h4)
  have e5 : σ (.n 5) = HS := (hb 5 (by omega)).trans ((h0 5 (by omega)).trans h5)
  have e6 : σ (.n 6) = mu := (hb 6 (by omega)).trans ((h0 6 (by omega)).trans h6)
  have e8 : σ (.n 8) = σ0 8 := hb 8 (by omega)
  have e9 : σ (.n 9) = σ0 9 := hb 9 (by omega)
  have e10 : σ (.n 10) = Pos n := (hb 10 (by omega)).trans h10
  have hf9 : LoadHolds rd (σ0 9) qFold (fo (Pos n)) := hq9.2
  -- the pure part
  have okP : AllOk (coreProgram.Rel rd) rd σ P' := by
    refine ssa_allOk (M := M) (Pt := fun _ ↦ 0) hP.toSsa σ0 σ hσP (hP.sidesOk fun p o hpo ↦ ?_)
    simp only [hPd, hR1d, loadsOf_append, loadsOf, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at hpo
    rcases hpo with hpo | ⟨rfl, rfl⟩
    · rcases q4 p o hpo with ⟨rfl, s', hs', hne, rfl⟩ | ⟨rfl, c', hc', rfl⟩
      · rw [e4, Nat.zero_add]; exact (rdMem_of (hD s' (by omega))).2
      · rw [e5, Nat.zero_add]; exact (rdMem_of (hhs c' hc')).2
    · rw [e8]; exact (rdMem_of hp0.1).2
  have okP' := okP
  simp only [hPd, hR1d, allOk_append, allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_load, holds_add,
    holds_mul, osLd, osAdd, osMul] at okP'
  obtain ⟨hq, le0, a1, u1⟩ := okP'
  obtain ⟨p1, p2⟩ := hqv σ (coreProgram.Rel rd) (by rw [e4]; simpa using hD) (by rw [e5]; simpa using hhs) hq
  have ve : σ (.n e) = (resAt (lrF cols nhs hbits D hsv fo mu) (0, 0) Pos n).1 := by
    rw [e8] at le0; exact loadHolds_unique le0 hp0.1
  have ve2 : σ (.n (e + 2)) = (resAt (lrF cols nhs hbits D hsv fo mu) (0, 0) Pos (n + 1)).1 := by
    rw [resAt_succ, u1, a1, ve, e6, p1, e10]; rfl
  have okW1 : AllOk (coreProgram.Rel rd) rd σ W1 := by
    simp only [hW1d, allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_load, osLd]
    rw [ve2, e8]; exact hp1.1
  -- the second chain
  have okR2 : AllOk (coreProgram.Rel rd) rd σ R2 := by
    refine ssa_allOk (M := M) (Pt := fun _ ↦ 0) hR2.toSsa (evalV M (fun _ ↦ 0) 11 σ0 (P' ++ W1)) σ
      (fun i hi ↦ hσR i hi) (hR2.sidesOk fun p o hpo ↦ ?_)
    simp only [hR2d, loadsOf, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hpo
    rcases hpo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [e8]; exact (rdMem_of hp0.2).2
    · rw [e9]; exact (rdMem_of hf9).2
  have okR2' := okR2
  simp only [hR2d, allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_load, holds_add, holds_mul,
    osLd, osAdd, osMul] at okR2'
  obtain ⟨le3, a2, lf5, a3, u2⟩ := okR2'
  have ve3 : σ (.n (e + 3)) = (resAt (lrF cols nhs hbits D hsv fo mu) (0, 0) Pos n).2 := by
    rw [e8] at le3; exact loadHolds_unique le3 hp0.2
  have vf : σ (.n (e + 5)) = fo (Pos n) := by rw [e9] at lf5; exact loadHolds_unique lf5 hf9
  have ve7 : σ (.n (e + 7)) = (resAt (lrF cols nhs hbits D hsv fo mu) (0, 0) Pos (n + 1)).2 := by
    rw [resAt_succ, u2, a3, a2, ve3, vf, e6, p2, e10]; rfl
  have okW2 : AllOk (coreProgram.Rel rd) rd σ W2 := by
    simp only [hW2d, allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_load, osLd]
    rw [ve7, e8]; exact hp1.2
  have h := allOk_append.mpr ⟨allOk_append.mpr ⟨allOk_append.mpr ⟨okP, okW1⟩, okR2⟩, okW2⟩
  simp only [hPd, hR1d, hW1d, hR2d, hW2d, List.append_assoc, List.cons_append, List.nil_append] at h
  exact h

/-- **`level_residual`'s rest's loop holds at its honest arguments**: entered at `1` with the bound `g^r`. -/
theorem lrLoop2_complete {name : FnId} {q cols nhs hbits : ℕ}
    (hfn : FnIs name (osParams 7) (lrLoop2Body cols nhs hbits name)) {hsv : List E}
    (hst : ResStatic (lrRow q cols nhs hbits) hsv) {nb r : ℕ} (hr0 : 0 < r)
    {rd : Reader} {RS T BD HS mu : E} {D Pos : ℕ → E} {fo : E → E}
    (hpos : ∀ k < r, LoadHolds rd T k (Pos (resBatch * nb + k)))
    (hfold : ∀ k < r, LoadHolds rd T (qFold + k) (fo (Pos (resBatch * nb + k))))
    (hD : ∀ t < cols, LoadHolds rd BD t (D t))
    (hhs : ∀ c < nhs, LoadHolds rd HS c (hsv.getD c 0))
    (hrs : ∀ t ≤ r,
      ResPair rd RS t (resAt (lrF cols nhs hbits D hsv fo mu) (0, 0) Pos (resBatch * nb + t))) :
    1 + gen ^ r ≠ 0 → coreProgram.Rel rd name [1, gen ^ r, RS, T, BD, HS, mu] [] := by
  have hq1 := (osResQuery_ssa 10 4 0 5 0 (lrVo cols) cols nhs hbits 11 hst.nhs hst.cols (by omega) (by omega)
    (by omega)).1.le
  rw [show lrLoop2Body cols nhs hbits name =
    resLoop2Body (lr2Blk cols nhs hbits) ((lr2Q cols nhs hbits).2.2.2 + 8) name from rfl] at hfn
  exact res2_completeG (R := foRead rd fo) (blk := lr2Blk cols nhs hbits) hfn (lr2A_flat cols nhs hbits)
    (by simp only [lr2Q, lrVo] at hq1 ⊢; omega) (fun h ↦ h.1) hr0 (fun k hk ↦ ⟨hpos k hk, hfold k hk⟩) hrs
    fun j _ ↦ lr2Blk_ok hst _ _ rfl rfl rfl hD hhs

end
end LeanVM.Guest.Functions.Whir
