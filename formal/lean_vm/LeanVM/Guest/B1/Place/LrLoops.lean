/-
  LeanVM.Guest.B1.Place.LrLoops

  The residual loops (`level_residual`'s and `level_residual_sum`'s) hold at their honest arguments.
-/

module

import LeanVM.Guest.B1.Whir.CResLoop
public import LeanVM.Guest.B1.Whir.LrSound
public import LeanVM.Guest.CoreData
public import LeanVM.Guest.B1.Whir.DataSpec
import LeanVM.Guest.StmtsAppend
public import LeanVM.Guest.B1.Whir.CFinRs
import LeanVM.Guest.B1.Whir.CFinR
import LeanVM.Guest.B1.Whir.CLoop
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.Ring

/-!
# The residual loops, honestly

Both loops advance a two-cell state over the positions by a step `F` (`ResIterF`, `RestIterF`); their buffer holds
the state after `resBatch·i` positions at pair `i` for the batches' loop and after `resBatch·nb + t` at pair `t` for
the rest's (`resAt`, `ResPair`). What a loop reads of a query is a `QRead`: its position (`posRead`), or its
position and, in its fold cell, a word `fo` of the position (`foRead`: `level_residual`'s, an honest query's fold
being a function of its position).

* `res1_iter`, `res1_complete`: a batches' loop of `np` parameters (`resLoop1Body np st`), entered at `1` with the
  bound `g^(q/resBatch)`, its steps complete (`Res1Steps`): from values holding the frame's, values of theirs hold
  them and leave the next state.
* `res2_iter`, `res2_complete`: the slow sum's rest's loop (`resLoop2Body 7 blk e`), entered at `1` with the bound
  `g^r`, its block complete (`Res2Blk`).
* `lr2_iter`, `lrLoop1_complete`, `lrLoop2_complete`: `level_residual`'s, the steps evaluated in order.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Protocol.Verifier

@[expose] public section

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

/-! ## The frames' parameters -/

/-- The parameters at values holding the words `l`, one each, map to `l`. -/
theorem params_map_of {σ : Val} {np : ℕ} {l : List E} (hl : l.length = np)
    (h : ∀ i < np, σ (.n i) = l.getD i 0) : (osParams np).map σ = l := by
  refine List.ext_getElem (by simp [osParams, hl]) fun i h1 h2 ↦ ?_
  simp only [osParams, List.length_map, List.length_range] at h1
  simp only [osParams, List.map_map, List.getElem_map, List.getElem_range, Function.comp_apply, h i h1,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

/-! ## The batches' loop -/

/-- **A batches' loop's steps `st` at iteration `j`, completely**: from values `σ0` below their first holding the
loop's `np` arguments `args`, the batch's positions at `σ0 (np + batchLen)` and the state after `resBatch·j` positions
at `np + batchLen + 3`, `+ 4`, values of theirs hold them and leave the state after `resBatch·(j + 1)`. -/
def Res1StepsG (np : ℕ) (R : QRead E) (rd : Reader) (st : List Stmt × ℕ × ℕ × ℕ)
    (F : E × E → E → E × E) (a0 : E × E) (Pos : ℕ → E) (args : List E) (j : ℕ) : Prop :=
  ∀ σ0 : ℕ → E, (∀ i < np, σ0 i = args.getD i 0) →
    (∀ i < resBatch, R.holds (σ0 (np + batchLen)) i (Pos (resBatch * j + i))) →
    (σ0 (np + batchLen + 3), σ0 (np + batchLen + 4)) = resAt F a0 Pos (resBatch * j) →
    ∃ sv : ℕ → E, ∀ σ : Val, (∀ i < np + batchLen + 5, σ (.n i) = σ0 i) →
      (∀ i, np + batchLen + 5 ≤ i → i < st.2.2.2 → σ (.n i) = sv i) →
      AllOk (coreProgram.Rel rd) rd σ st.1 ∧
        (σ (.n st.2.1), σ (.n st.2.2.1)) = resAt F a0 Pos (resBatch * (j + 1))

/-- `Res1StepsG` over the queries' positions. -/
abbrev Res1Steps (np : ℕ) (rd : Reader) (st : List Stmt × ℕ × ℕ × ℕ) (F : E × E → E → E × E)
    (a0 : E × E) (Pos : ℕ → E) (args : List E) (j : ℕ) : Prop :=
  Res1StepsG np (posRead rd) rd st F a0 Pos args j

/-- A query's position and, in its fold cell, the word `fo` of the position. -/
def foRead (rd : Reader) (fo : E → E) : QRead E where
  holds p i v := LoadHolds rd p i v ∧ LoadHolds rd p (qFold + i) (fo v)
  shift p j i v := by
    rw [loadHolds_mul_gen_pow, loadHolds_mul_gen_pow, show j + (qFold + i) = qFold + (j + i) by omega]
  unique h h' := loadHolds_unique h.1 h'.1

/-- **One iteration of a batches' loop, honestly**, at `x = g^j`: the frame evaluated in order, the steps by
`Res1StepsG`, the next state stored. -/
theorem res1_iter {np : ℕ} {R : QRead E} {st : List Stmt × ℕ × ℕ × ℕ} {F : E × E → E → E × E}
    {a0 : E × E} {rd : Reader} {P CH N : E} {args : List E} (hl : args.length + 4 = np) {Pos : ℕ → E}
    {q j : ℕ}
    (hj : j < q / resBatch) (hw : np + batchLen + 5 ≤ st.2.2.2)
    (hpos : ∀ k < q, R.holds P k (Pos k))
    (hrc : ∀ i ≤ q / resBatch, ResPair rd CH i (resAt F a0 Pos (resBatch * i)))
    (hst : Res1StepsG np R rd st F a0 Pos (gen ^ j :: N :: P :: CH :: args) j) :
    ∃ σ : Val, (osParams np).map σ = gen ^ j :: N :: P :: CH :: args ∧
      AllOk (coreProgram.Rel rd) rd σ (res1A np st ++ osLoopTailA st.2.2.2) ∧
      σ (.n (st.2.2.2 + 2)) = gen ^ j * gen + N ∧
      (.n (st.2.2.2 + 4) :: (List.range (np - 1)).map fun i ↦ V.n (i + 1)).map σ =
        gen ^ j * gen :: N :: P :: CH :: args := by
  unfold res1A
  unfold Res1StepsG at hst
  obtain ⟨hB, hBl⟩ := osBatchPow_ssaP np (by omega)
  generalize hy : np + batchLen = y at hB hBl hw hst ⊢
  generalize hr : st.2.2.2 = r at hw hst ⊢
  have hy7 : np ≤ y := hB.le
  have hS1 : SsaP np ((osBatchPow np).1 ++ [osMul y 2 (osBatchPow np).2, osMul (y + 1) 3 0,
      osMul (y + 2) (y + 1) 0]) (y + 3) :=
    hB.append (.mul le_rfl (by omega) hBl (.mul (by omega) (by omega) (by omega)
      (.mul (by omega) (by omega) (by omega) .nil)))
  have hS2 : SsaP (y + 3) [osLd (y + 3) (y + 2) 0, osLd (y + 4) (y + 2) 1] (y + 5) :=
    .load le_rfl (by omega) (.load (by omega) (by omega) .nil)
  have hFr := hS1.append hS2
  have hS4 : SsaP r (osLoopTailA r) (r + 5) :=
    .const le_rfl (.mul (by omega) (by omega) (by omega) (.add (by omega) (by omega) (by omega)
      (.const (by omega) (.mul (by omega) (by omega) (by omega) .nil))))
  set A1 : List Stmt := (osBatchPow np).1 ++ [osMul y 2 (osBatchPow np).2, osMul (y + 1) 3 0,
    osMul (y + 2) (y + 1) 0] with hA1
  set L2 : List Stmt := [osLd (y + 3) (y + 2) 0, osLd (y + 4) (y + 2) 1] with hL2
  set v0 : ℕ → E := fun i ↦ (gen ^ j :: N :: P :: CH :: args).getD i 0 with hv0
  set M := rdMem rd with hM
  set σ0 : Val := fun v ↦ evalV M (fun _ ↦ 0) np v0 (A1 ++ L2) v.idx with hσ0
  have k0 : ∀ i < np, σ0 (.n i) = v0 i := fun i hi ↦ hFr.toSsa.keep v0 i hi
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
      SidesOk M (fun _ ↦ 0) (coreProgram.Rel rd) rd σ np (A1 ++ L2) := fun σ hσ ↦
    hFr.sidesOk fun p o hpo ↦ by
      simp only [hA1, hL2, loadsOf_append, osBatchPow_loads, loadsOf, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false, Prod.mk.injEq] at hpo
      rcases hpo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hσ]; exact (rdMem_of hc0.1).2
      · rw [hσ]; exact (rdMem_of hc0.2).2
  have okL := (allOk_append.mp (ssa_allOk hFr.toSsa v0 σ0 (fun i _ ↦ rfl) (hside σ0 rfl))).2
  simp only [hL2, allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_load, osLd] at okL
  have hs3 : σ0 (.n (y + 3)) = (resAt F a0 Pos (resBatch * j)).1 := loadHolds_unique okL.1 hc0.1
  have hs4 : σ0 (.n (y + 4)) = (resAt F a0 Pos (resBatch * j)).2 := loadHolds_unique okL.2 hc0.2
  have hs0 : (σ0 (.n (y + 3)), σ0 (.n (y + 4))) = resAt F a0 Pos (resBatch * j) := by rw [hs3, hs4]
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
  have hv : ∀ i < np, σ (.n i) = v0 i := fun i hi ↦ (hσ0' i (by omega)).trans (k0 i hi)
  have hpm : (osParams np).map σ = gen ^ j :: N :: P :: CH :: args :=
    params_map_of (by simp only [List.length_cons]; omega) hv
  refine ⟨σ, hpm, ?_, ?_, ?_⟩
  · have h := allOk_append.mpr ⟨allOk_append.mpr ⟨allOk_append.mpr ⟨okFr, okSt⟩, okS3⟩, okT⟩
    simpa only [hA1, hL2, List.append_assoc, List.cons_append, List.nil_append] using h
  · rw [tr2, hv 0 (by omega), hv 1 (by omega)]; rfl
  · rw [List.map_cons, tr4, hv 0 (by omega), params_tail hpm]; rfl

/-- **A batches' loop holds at its honest arguments**: entered at `1` with the bound `g^(q/resBatch)`, on memory
holding the positions and the states at the buffer's pairs, its steps complete at every iteration. -/
theorem res1_completeG {np : ℕ} {R : QRead E} {name : FnId} {st : List Stmt × ℕ × ℕ × ℕ}
    (hfn : FnIs name (osParams np) (resLoop1Body np st name))
    (hflat : (res1A np st ++ osLoopTailA st.2.2.2).all Stmt.flat = true) (hw : np + batchLen + 5 ≤ st.2.2.2)
    {F : E × E → E → E × E} {a0 : E × E} {rd : Reader} {P CH : E} {args : List E} (hl : args.length + 4 = np)
    {Pos : ℕ → E} {q : ℕ} (hn0 : 0 < q / resBatch) (hpos : ∀ k < q, R.holds P k (Pos k))
    (hrc : ∀ i ≤ q / resBatch, ResPair rd CH i (resAt F a0 Pos (resBatch * i)))
    (hst : ∀ j < q / resBatch,
      Res1StepsG np R rd st F a0 Pos (gen ^ j :: gen ^ (q / resBatch) :: P :: CH :: args) j) :
    1 + gen ^ (q / resBatch) ≠ 0 → coreProgram.Rel rd name (1 :: gen ^ (q / resBatch) :: P :: CH :: args) [] := by
  obtain ⟨fn, hf, hps, hb⟩ := hfn
  rw [resLoop1Body_split] at hb
  exact (loop_complete (rd := rd) hf hflat hb (N := gen ^ (q / resBatch)) (rest := P :: CH :: args) hn0 rfl
    fun j hj ↦ by
      obtain ⟨σ, e1, e2, e3, e4⟩ := res1_iter hl hj hw hpos hrc (hst j hj)
      exact ⟨σ, by rw [hps]; exact e1, e2, e3, e4⟩).2

/-- `res1_completeG` over the queries' positions. -/
theorem res1_complete {np : ℕ} {name : FnId} {st : List Stmt × ℕ × ℕ × ℕ}
    (hfn : FnIs name (osParams np) (resLoop1Body np st name))
    (hflat : (res1A np st ++ osLoopTailA st.2.2.2).all Stmt.flat = true) (hw : np + batchLen + 5 ≤ st.2.2.2)
    {F : E × E → E → E × E} {a0 : E × E} {rd : Reader} {P CH : E} {args : List E} (hl : args.length + 4 = np)
    {Pos : ℕ → E} {q : ℕ} (hn0 : 0 < q / resBatch) (hpos : ∀ k < q, LoadHolds rd P k (Pos k))
    (hrc : ∀ i ≤ q / resBatch, ResPair rd CH i (resAt F a0 Pos (resBatch * i)))
    (hst : ∀ j < q / resBatch,
      Res1Steps np rd st F a0 Pos (gen ^ j :: gen ^ (q / resBatch) :: P :: CH :: args) j) :
    1 + gen ^ (q / resBatch) ≠ 0 → coreProgram.Rel rd name (1 :: gen ^ (q / resBatch) :: P :: CH :: args) [] :=
  res1_completeG (R := posRead rd) hfn hflat hw hl hn0 hpos hrc hst

/-! ## The slow sum's rest's loop -/

/-- **A rest's loop's block `blk` (values `11 ..< e`) at the state after `n` positions, completely**: from values
`σ0` below `11` holding the loop's arguments `args`, the position `Pos n` at `10` and the states after `n` and
`n + 1` positions at pairs `0` and `1` of `σ0 8`, values of its own hold it. -/
def Res2Blk (rd : Reader) (blk : List Stmt) (e : ℕ) (F : E × E → E → E × E) (a0 : E × E) (Pos : ℕ → E)
    (args : List E) (n : ℕ) : Prop :=
  ∀ σ0 : ℕ → E, (∀ i < 7, σ0 i = args.getD i 0) → σ0 10 = Pos n →
    ResPair rd (σ0 8) 0 (resAt F a0 Pos n) → ResPair rd (σ0 8) 1 (resAt F a0 Pos (n + 1)) →
    ∃ sv : ℕ → E, ∀ σ : Val, (∀ i < 11, σ (.n i) = σ0 i) → (∀ i, 11 ≤ i → i < e → σ (.n i) = sv i) →
      AllOk (coreProgram.Rel rd) rd σ blk

/-- **One iteration of the slow sum's rest's loop, honestly**, at `x = g^j`. -/
theorem res2_iter {blk : List Stmt} {e : ℕ} {F : E × E → E → E × E} {a0 : E × E}
    {rd : Reader} {RS T a b c N : E} {Pos : ℕ → E} {nb r j : ℕ} (hj : j < r) (he : 11 ≤ e)
    (hpos : ∀ k < r, LoadHolds rd T k (Pos (resBatch * nb + k)))
    (hrs : ∀ t ≤ r, ResPair rd RS t (resAt F a0 Pos (resBatch * nb + t)))
    (hblk : Res2Blk rd blk e F a0 Pos [gen ^ j, N, RS, T, a, b, c] (resBatch * nb + j)) :
    ∃ σ : Val, (osParams 7).map σ = [gen ^ j, N, RS, T, a, b, c] ∧
      AllOk (coreProgram.Rel rd) rd σ (res2A 7 blk ++ osLoopTailA e) ∧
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
  have hp9 : LoadHolds rd (σ0 (.n 9)) 0 (Pos (resBatch * nb + j)) := by
    rw [h9, loadHolds_mul_gen_pow, Nat.add_zero]; exact hpos j hj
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
  obtain ⟨sv, hsv⟩ := hblk (fun i ↦ σ0 (.n i)) k0 h10 hr0 hr1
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
  have hpm : (osParams 7).map σ = [gen ^ j, N, RS, T, a, b, c] := params_map_of rfl hv
  refine ⟨σ, hpm, ?_, ?_, ?_⟩
  · rw [res2A, allOk_append, allOk_append]
    exact ⟨⟨okA, okB⟩, okT⟩
  · rw [tr2, hv 0 (by omega), hv 1 (by omega)]; rfl
  · rw [List.map_cons, tr4, hv 0 (by omega), params_tail hpm]; rfl

/-- **The slow sum's rest's loop holds at its honest arguments**: entered at `1` with the bound `g^r`, on memory
holding the rest's positions at `tail` and the states at the buffer's pairs, its block complete at every
iteration. -/
theorem res2_complete {name : FnId} {blk : List Stmt} {e : ℕ}
    (hfn : FnIs name (osParams 7) (resLoop2Body 7 blk e name))
    (hflat : (res2A 7 blk ++ osLoopTailA e).all Stmt.flat = true) (he : 11 ≤ e) {F : E × E → E → E × E}
    {a0 : E × E} {rd : Reader} {RS T a b c : E} {Pos : ℕ → E} {nb r : ℕ} (hr0 : 0 < r)
    (hpos : ∀ k < r, LoadHolds rd T k (Pos (resBatch * nb + k)))
    (hrs : ∀ t ≤ r, ResPair rd RS t (resAt F a0 Pos (resBatch * nb + t)))
    (hblk : ∀ j < r, Res2Blk rd blk e F a0 Pos [gen ^ j, gen ^ r, RS, T, a, b, c] (resBatch * nb + j)) :
    1 + gen ^ r ≠ 0 → coreProgram.Rel rd name [1, gen ^ r, RS, T, a, b, c] [] := by
  obtain ⟨fn, hf, hps, hb⟩ := hfn
  rw [resLoop2Body_split] at hb
  exact (loop_complete (rd := rd) hf hflat hb (N := gen ^ r) (rest := [RS, T, a, b, c]) hr0 rfl fun j hj ↦ by
    obtain ⟨σ, e1, e2, e3, e4⟩ := res2_iter hj he hpos hrs (hblk j hj)
    exact ⟨σ, by rw [hps]; exact e1, e2, e3, e4⟩).2

/-! ## `level_residual`'s loops -/

/-- `level_residual`'s state step at the basis row `D`, the folds `fo` of the positions and `μ`. -/
abbrev lrF (cols : ℕ) (D : ℕ → E) (fo : E → E) (mu : E) : E × E → E → E × E :=
  fun a p ↦ resStep (lrP cols D) mu a (p, fo p)

/-- **`level_residual`'s batches' loop holds at its honest arguments**: entered at `1` with the bound
`g^(q/resBatch)`. -/
theorem lrLoop1_complete {name : FnId} {q cols : ℕ} (hfn : FnIs name (osParams 6) (lrLoop1Body cols name))
    (hc1 : 1 ≤ cols) (hn0 : 0 < q / resBatch) {rd : Reader} {P CH BD mu : E} {D Pos : ℕ → E} {fo : E → E}
    (hpos : ∀ k < q, LoadHolds rd P k (Pos k))
    (hfold : ∀ k < q, LoadHolds rd P (qFold + k) (fo (Pos k)))
    (hD : ∀ t < cols, LoadHolds rd BD t (D t))
    (hrc : ∀ i ≤ q / resBatch, ResPair rd CH i (resAt (lrF cols D fo mu) (0, 0) Pos (resBatch * i))) :
    1 + gen ^ (q / resBatch) ≠ 0 → coreProgram.Rel rd name [1, gen ^ (q / resBatch), P, CH, BD, mu] [] := by
  obtain ⟨t1, -, -, t4⟩ := osResSteps_ssa (6 + batchLen) 4 0 (cols * (cols + 1) / 2) cols 5 (by omega)
    (List.range resBatch) (6 + batchLen + 3) (6 + batchLen + 4) (6 + batchLen + 5) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  set st := osResSteps (6 + batchLen) 4 0 (cols * (cols + 1) / 2) cols 5 (List.range resBatch)
    (6 + batchLen + 3) (6 + batchLen + 4) (6 + batchLen + 5) with hstd
  have hflat : (res1A 6 st ++ osLoopTailA st.2.2.2).all Stmt.flat = true := by
    simp [hstd, res1A, osBatchPow, osPowSteps_flat, Stmt.flat, osLoopTailA, osResSteps_flat]
  refine res1_completeG (R := foRead rd fo) (st := st) (args := [BD, mu]) hfn hflat t1.le rfl
    hn0 (fun k hk ↦ ⟨hpos k hk, hfold k hk⟩) hrc fun j _ σ0 h0 hp hs ↦ ?_
  refine ⟨evalV (rdMem rd) (fun _ ↦ 0) (6 + batchLen + 5) σ0 st.1, fun σ hb ha ↦ ?_⟩
  have hσ : ∀ i < st.2.2.2, σ (.n i) = evalV (rdMem rd) (fun _ ↦ 0) (6 + batchLen + 5) σ0 st.1 i :=
    fun i hi ↦ by
      by_cases h : i < 6 + batchLen + 5
      · exact (hb i h).trans (t1.toSsa.keep σ0 i h).symm
      · exact ha i (by omega) hi
  have e4 : σ (.n 4) = BD := (hb 4 (by omega)).trans (h0 4 (by omega))
  have e5 : σ (.n 5) = mu := (hb 5 (by omega)).trans (h0 5 (by omega))
  have ey : σ (.n (6 + batchLen)) = σ0 (6 + batchLen) := hb _ (by omega)
  have hok := ssa_allOk (C := coreProgram.Rel rd) t1.toSsa σ0 σ hσ (t1.sidesOk fun p o hpo ↦ by
    rcases t4 p o hpo with ⟨rfl, ho | ⟨j', hj', rfl⟩⟩ | ⟨rfl, s', hs', rfl⟩
    · rw [List.mem_range] at ho; rw [ey]; exact (rdMem_of (hp o ho).1).2
    · rw [List.mem_range] at hj'; rw [ey]; exact (rdMem_of (hp j' hj').2).2
    · rw [e4, Nat.zero_add]; exact (rdMem_of (hD s' hs')).2)
  refine ⟨hok, ?_⟩
  obtain ⟨qs, hF, hres⟩ := osResSteps_val (σ := σ) hc1 (D := D) (by rw [e4]; simpa using hD) _ _ _ _ hok
  have eqs : qs = (List.range resBatch).map fun i ↦
      (Pos (resBatch * j + i), fo (Pos (resBatch * j + i))) :=
    (foldRead rd).eq_map hF fun i hi ↦ by rw [ey]; exact hp i hi
  rw [show resBatch * (j + 1) = resBatch * j + resBatch by ring, resAt_add, ← hs, hres, eqs, e5,
    hb _ (by omega), hb _ (by omega), resFold, List.foldl_map, List.foldl_map]
  rfl

/-- **One iteration of `level_residual`'s rest's loop, honestly**, at `x = g^j`: `rest·x^2`, its state's first
cell and the position loaded, the query's inline `residual_query`, the state advanced, the tail. -/
theorem lr2_iter {cols : ℕ} (hc1 : 1 ≤ cols) {rd : Reader} {RS T BD mu N : E} {D Pos : ℕ → E} {fo : E → E}
    {nb r j : ℕ} (hj : j < r) (hpos : ∀ k < r, LoadHolds rd T k (Pos (resBatch * nb + k)))
    (hfold : ∀ k < r, LoadHolds rd T (qFold + k) (fo (Pos (resBatch * nb + k))))
    (hD : ∀ t < cols, LoadHolds rd BD t (D t))
    (hrs : ∀ t ≤ r, ResPair rd RS t (resAt (lrF cols D fo mu) (0, 0) Pos (resBatch * nb + t))) :
    ∃ σ : Val, (osParams 6).map σ = [gen ^ j, N, RS, T, BD, mu] ∧
      AllOk (coreProgram.Rel rd) rd σ (lr2A cols ++ osLoopTailA (lr2E cols)) ∧
      σ (.n (lr2E cols + 2)) = gen ^ j * gen + N ∧
      (.n (lr2E cols + 4) :: (List.range (6 - 1)).map fun i ↦ V.n (i + 1)).map σ =
        gen ^ j * gen :: [N, RS, T, BD, mu] := by
  obtain ⟨q1, q2, q4⟩ := osResQuery_ssa 10 4 0 (cols * (cols + 1) / 2) cols 11 (by omega) (by omega) (by omega)
  set qq := osResQuery 10 4 0 (cols * (cols + 1) / 2) cols 11 with hqq
  set e := qq.2.2 with he
  have hE : lr2E cols = e + 6 := rfl
  set M3 : List Stmt := [osMul 6 2 0, osMul 7 6 0, osMul 8 3 0] with hM3
  set L2 : List Stmt := [osLd 9 7 0, osLd 10 8 0] with hL2
  set R1 : List Stmt := [osAdd e 9 qq.2.1, osMul (e + 1) e 5] with hR1
  set W1 : List Stmt := [osLd (e + 1) 7 2] with hW1
  set R2 : List Stmt := [osLd (e + 2) 7 1, osLd (e + 3) 8 qFold, osAdd (e + 4) (e + 2) (e + 3),
    osMul (e + 5) (e + 4) 5] with hR2
  set W2 : List Stmt := [osLd (e + 5) 7 3] with hW2
  set Tl := osLoopTailA (e + 6) with hTl
  have hsplit : lr2A cols ++ osLoopTailA (lr2E cols) = ((((((M3 ++ L2) ++ qq.1) ++ R1) ++ W1) ++ R2) ++ W2) ++ Tl := by
    simp only [lr2A, hE, hqq, he, hM3, hL2, hR1, hW1, hR2, hW2, hTl, List.append_assoc, List.cons_append,
      List.nil_append]
  have hq1 := q1.le
  have sM3 : SsaP 6 M3 9 :=
    .mul le_rfl (by omega) (by omega) (.mul (by omega) (by omega) (by omega) (.mul (by omega)
      (by omega) (by omega) .nil))
  have sL2 : SsaP 9 L2 11 := .load le_rfl (by omega) (.load (by omega) (by omega) .nil)
  have sR1 : SsaP e R1 (e + 2) := .add le_rfl (by omega) q2 (.mul (by omega) (by omega) (by omega) .nil)
  have sW1 : Ssa (e + 2) W1 (e + 2) := .cons (.store (by omega) (by omega)) .nil
  have sR2 : SsaP (e + 2) R2 (e + 6) :=
    .load le_rfl (by omega) (.load (by omega) (by omega) (.add (by omega) (by omega) (by omega)
      (.mul (by omega) (by omega) (by omega) .nil)))
  have sW2 : Ssa (e + 6) W2 (e + 6) := .cons (.store (by omega) (by omega)) .nil
  have sTl : SsaP (e + 6) Tl (e + 11) :=
    .const le_rfl (.mul (by omega) (by omega) (by omega) (.add (by omega) (by omega) (by omega)
      (.const (by omega) (.mul (by omega) (by omega) (by omega) .nil))))
  have s2 := sM3.toSsa.append sL2.toSsa
  have s3 := s2.append q1.toSsa
  have s4 := s3.append sR1.toSsa
  have s5 := s4.append sW1
  have s6 := s5.append sR2.toSsa
  have s7 := s6.append sW2
  set Z : ℕ → E := fun _ ↦ 0 with hZ
  set M := rdMem rd with hM
  set v0 : ℕ → E := fun i ↦ [gen ^ j, N, RS, T, BD, mu].getD i 0 with hv0
  set σ : Val := fun v ↦ evalV M Z 6 v0 (((((((M3 ++ L2) ++ qq.1) ++ R1) ++ W1) ++ R2) ++ W2) ++ Tl) v.idx
    with hσd
  -- each block's values, from the prefix before it
  have h7 : ∀ i < e + 6, σ (.n i) = evalV M Z 6 v0 ((((((M3 ++ L2) ++ qq.1) ++ R1) ++ W1) ++ R2) ++ W2) i :=
    fun i hi ↦ s7.evalV_lt sTl.toSsa v0 hi
  have h6 : ∀ i < e + 6, σ (.n i) = evalV M Z 6 v0 (((((M3 ++ L2) ++ qq.1) ++ R1) ++ W1) ++ R2) i :=
    fun i hi ↦ (h7 i hi).trans (s6.evalV_lt sW2 v0 hi)
  have h5 : ∀ i < e + 2, σ (.n i) = evalV M Z 6 v0 ((((M3 ++ L2) ++ qq.1) ++ R1) ++ W1) i :=
    fun i hi ↦ (h6 i (by omega)).trans (s5.evalV_lt sR2.toSsa v0 hi)
  have h4 : ∀ i < e + 2, σ (.n i) = evalV M Z 6 v0 (((M3 ++ L2) ++ qq.1) ++ R1) i :=
    fun i hi ↦ (h5 i hi).trans (s4.evalV_lt sW1 v0 hi)
  have h3 : ∀ i < e, σ (.n i) = evalV M Z 6 v0 ((M3 ++ L2) ++ qq.1) i :=
    fun i hi ↦ (h4 i (by omega)).trans (s3.evalV_lt sR1.toSsa v0 hi)
  have h2 : ∀ i < 11, σ (.n i) = evalV M Z 6 v0 (M3 ++ L2) i :=
    fun i hi ↦ (h3 i (by omega)).trans (s2.evalV_lt q1.toSsa v0 hi)
  have h1 : ∀ i < 9, σ (.n i) = evalV M Z 6 v0 M3 i :=
    fun i hi ↦ (h2 i (by omega)).trans (sM3.toSsa.evalV_lt sL2.toSsa v0 hi)
  have hv : ∀ i < 6, σ (.n i) = v0 i := fun i hi ↦ (h1 i (by omega)).trans (sM3.toSsa.keep v0 i hi)
  -- the frame
  have okM3 : AllOk (coreProgram.Rel rd) rd σ M3 :=
    ssa_allOk sM3.toSsa v0 σ h1 (sM3.sidesOk fun p o hpo ↦ by simp [hM3, loadsOf] at hpo)
  have okM3' := okM3
  simp only [hM3, allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_mul, osMul] at okM3'
  obtain ⟨m6, m7, m8⟩ := okM3'
  have hR : σ (.n 7) = RS * gen ^ (2 * j) := by
    rw [m7, m6, hv 2 (by omega), hv 0 (by omega)]; simp only [hv0, List.getD_cons_zero, List.getD_cons_succ]; ring
  have hT : σ (.n 8) = T * gen ^ j := by
    rw [m8, hv 3 (by omega), hv 0 (by omega)]; simp only [hv0, List.getD_cons_zero, List.getD_cons_succ]
  have e4 : σ (.n 4) = BD := hv 4 (by omega)
  have e5 : σ (.n 5) = mu := hv 5 (by omega)
  have hr0 : ResPair rd (σ (.n 7)) 0 (resAt (lrF cols D fo mu) (0, 0) Pos (resBatch * nb + j)) := by
    rw [hR, resPair_mul, Nat.add_zero]; exact hrs j hj.le
  have hr1 : ResPair rd (σ (.n 7)) 1 (resAt (lrF cols D fo mu) (0, 0) Pos (resBatch * nb + j + 1)) := by
    rw [hR, resPair_mul]; exact hrs (j + 1) hj
  have hp8 : LoadHolds rd (σ (.n 8)) 0 (Pos (resBatch * nb + j)) := by
    rw [hT, loadHolds_mul_gen_pow, Nat.add_zero]; exact hpos j hj
  have hf8 : LoadHolds rd (σ (.n 8)) qFold (fo (Pos (resBatch * nb + j))) := by
    rw [hT, loadHolds_mul_gen_pow, Nat.add_comm]; exact hfold j hj
  have okL2 : AllOk (coreProgram.Rel rd) rd σ L2 := by
    refine ssa_allOk sL2.toSsa (evalV M Z 6 v0 M3) σ (fun i hi ↦ by rw [h2 i hi, sM3.toSsa.evalV_append])
      (sL2.sidesOk fun p o hpo ↦ ?_)
    simp only [hL2, loadsOf, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hpo
    rcases hpo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (rdMem_of hr0.1).2
    · exact (rdMem_of hp8).2
  have okL2' := okL2
  simp only [hL2, allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_load, osLd] at okL2'
  have v9 : σ (.n 9) = (resAt (lrF cols D fo mu) (0, 0) Pos (resBatch * nb + j)).1 :=
    loadHolds_unique okL2'.1 hr0.1
  have v10 : σ (.n 10) = Pos (resBatch * nb + j) := loadHolds_unique okL2'.2 hp8
  -- the query's product
  have okQ : AllOk (coreProgram.Rel rd) rd σ qq.1 := by
    refine ssa_allOk q1.toSsa (evalV M Z 6 v0 (M3 ++ L2)) σ (fun i hi ↦ by rw [h3 i hi, s2.evalV_append])
      (q1.sidesOk fun p o hpo ↦ ?_)
    obtain ⟨rfl, s', hs', rfl⟩ := q4 p o hpo
    rw [e4, Nat.zero_add]; exact (rdMem_of (hD s' hs')).2
  have vq := osResQuery_val (C := coreProgram.Rel rd) (σ := σ) hc1 (D := D)
    (by rw [e4]; simpa using hD) okQ
  -- the state's first cell
  have okR1 : AllOk (coreProgram.Rel rd) rd σ R1 :=
    ssa_allOk sR1.toSsa (evalV M Z 6 v0 ((M3 ++ L2) ++ qq.1)) σ
      (fun i hi ↦ by rw [h4 i hi, s3.evalV_append]) (sR1.sidesOk fun p o hpo ↦ by simp [hR1, loadsOf] at hpo)
  have okR1' := okR1
  simp only [hR1, allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_add, holds_mul, osAdd, osMul] at okR1'
  obtain ⟨a0, m1⟩ := okR1'
  have okW1 : AllOk (coreProgram.Rel rd) rd σ W1 := by
    simp only [hW1, allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_load, osLd]
    have h : σ (.n (e + 1)) = (resAt (lrF cols D fo mu) (0, 0) Pos (resBatch * nb + j + 1)).1 := by
      rw [resAt_succ, m1, a0, v9, e5, vq, v10]; rfl
    rw [h]; exact hr1.1
  -- the state's second cell
  have okR2 : AllOk (coreProgram.Rel rd) rd σ R2 := by
    refine ssa_allOk sR2.toSsa (evalV M Z 6 v0 ((((M3 ++ L2) ++ qq.1) ++ R1) ++ W1)) σ
      (fun i hi ↦ by rw [h6 i hi, s5.evalV_append]) (sR2.sidesOk fun p o hpo ↦ ?_)
    simp only [hR2, loadsOf, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hpo
    rcases hpo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (rdMem_of hr0.2).2
    · exact (rdMem_of hf8).2
  have okR2' := okR2
  simp only [hR2, allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_load, holds_add, holds_mul, osLd, osAdd,
    osMul] at okR2'
  obtain ⟨l2, l3, a4, m5⟩ := okR2'
  have okW2 : AllOk (coreProgram.Rel rd) rd σ W2 := by
    simp only [hW2, allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_load, osLd]
    have h : σ (.n (e + 5)) = (resAt (lrF cols D fo mu) (0, 0) Pos (resBatch * nb + j + 1)).2 := by
      rw [resAt_succ, m5, a4, loadHolds_unique l2 hr0.2, loadHolds_unique l3 hf8, e5]; rfl
    rw [h]; exact hr1.2
  -- the tail
  have okT : AllOk (coreProgram.Rel rd) rd σ Tl :=
    ssa_allOk sTl.toSsa (evalV M Z 6 v0 ((((((M3 ++ L2) ++ qq.1) ++ R1) ++ W1) ++ R2) ++ W2)) σ
      (fun i _ ↦ congrFun (s7.evalV_append v0 Tl) i)
      (sTl.sidesOk fun p o hpo ↦ by simp [hTl, osLoopTailA, loadsOf] at hpo)
  obtain ⟨tr2, tr4⟩ := osLoopTailA_val okT
  have hpm : (osParams 6).map σ = [gen ^ j, N, RS, T, BD, mu] := params_map_of rfl hv
  refine ⟨σ, hpm, ?_, ?_, ?_⟩
  · rw [hsplit]
    simp only [allOk_append]
    exact ⟨⟨⟨⟨⟨⟨⟨okM3, okL2⟩, okQ⟩, okR1⟩, okW1⟩, okR2⟩, okW2⟩, okT⟩
  · rw [hE, tr2, hv 0 (by omega), hv 1 (by omega)]; rfl
  · rw [hE, List.map_cons, tr4, hv 0 (by omega), params_tail hpm]; rfl

/-- **`level_residual`'s rest's loop holds at its honest arguments**: entered at `1` with the bound `g^r`. -/
theorem lrLoop2_complete {name : FnId} {cols : ℕ} (hfn : FnIs name (osParams 6) (lrLoop2Body cols name))
    (hc1 : 1 ≤ cols) {nb r : ℕ} (hr0 : 0 < r) {rd : Reader} {RS T BD mu : E} {D Pos : ℕ → E} {fo : E → E}
    (hpos : ∀ k < r, LoadHolds rd T k (Pos (resBatch * nb + k)))
    (hfold : ∀ k < r, LoadHolds rd T (qFold + k) (fo (Pos (resBatch * nb + k))))
    (hD : ∀ t < cols, LoadHolds rd BD t (D t))
    (hrs : ∀ t ≤ r, ResPair rd RS t (resAt (lrF cols D fo mu) (0, 0) Pos (resBatch * nb + t))) :
    1 + gen ^ r ≠ 0 → coreProgram.Rel rd name [1, gen ^ r, RS, T, BD, mu] [] := by
  obtain ⟨fn, hf, hps, hb⟩ := hfn
  rw [lrLoop2Body_split] at hb
  have hflat : (lr2A cols ++ osLoopTailA (lr2E cols)).all Stmt.flat = true := by
    simp [lr2A, osLoopTailA, Stmt.flat, osResQuery_flat]
  exact (loop_complete (rd := rd) hf hflat hb (N := gen ^ r) (rest := [RS, T, BD, mu]) hr0 rfl fun j hj ↦ by
    obtain ⟨σ, e1, e2, e3, e4⟩ := lr2_iter hc1 (N := gen ^ r) hj hpos hfold hD hrs
    exact ⟨σ, by rw [hps]; exact e1, e2, e3, e4⟩).2

end
end LeanVM.Guest.B1.Whir
