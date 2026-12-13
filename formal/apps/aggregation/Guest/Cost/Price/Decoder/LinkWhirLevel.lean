module

public import Guest.Cost.Price.Decoder.LinkWhirOpen
import Zkvm.Cost.Price.Extractor.LinkKit

/-!
# The decoder's readers within their bounds: a level

A level's openings off its `level_queries` dispatch (`levelR`, `Guest/DecodeR/Whir.lean`)
compiled, under `ReadOK`, for a dispatch whose shape fits (`CallFit`, every dispatch of the table:
`osCalls_fit`): `open_stacked`'s words of the call, the `level_queries` and `opening_queries`
frames, the opened positions (`openedR_le`, within `openedM`: the first position's, `oqOddR_le`
within `oddM`, and the loop's iterations', at most the level's queries leave), then an opening a
sampled query (`levelOpen_le`). **`levelR_le`**: within `levelM`.
-/

namespace LeanVM.Ram.Price.Dec

open Cost.Ram

open LeanVM.Ram Cost.Ram LeanVM.Ram.Price Cost.Ram.Price Cost.Ram.Auto LeanVM.Ram.Decoder LeanVM.Ram.Price.Ext
  Cost.Ram.Price.Ext
open _root_.LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR Common.Parameters
open Cost.Machine
open Cost.Machine (Op limbs)

@[expose] public section

/-- **What the bounds need of a dispatch**: its shape's index, queries, base, depths and row. -/
structure CallFit (c : Guest.Fast.OsCall) : Prop where
  sh : c.sh < 2 ^ 20
  queries : c.queries ≤ 256
  baseLe : c.base ≤ 1
  depth : c.depth ≤ 40
  pd : (Guest.Functions.Whir.oqShapeAt c.sh).oq.pd + c.cd ≤ c.depth
  pd6 : 6 ≤ (Guest.Functions.Whir.oqShapeAt c.sh).oq.pd
  folds : (Guest.Functions.Whir.oqShapeAt c.sh).oq.folds ≤ 6
  base : (Guest.Functions.Whir.oqShapeAt c.sh).oq.base < 2 ^ 64

/-- The first position's bound: its five words, its row's call's frame, a row of at most `64`
cells after at most `127` zeros, the position. -/
def oddM (cW : ℕ) (s : Guest.Functions.Oq) : ℕ :=
  queryM cW (2 * s.pd) s.pd + 2400 * s.pd + 71 * cW + 400000

/-- **A level's opened positions' bound**: the first position's function's frame and position, the
loop's `M` iterations. -/
def openedM (cW : ℕ) (s : Guest.Functions.Oq) (M : ℕ) : ℕ :=
  oddM cW s + 20 * cW + 100000 + M * (iterM cW s + 45000)

/-- The iterations a level's queries leave its loop, at most. -/
def itersMax (c : Guest.Fast.OsCall) : ℕ := c.queries / (1 + c.base)

/-- **A level's bound**: the call's words and two frames, the opened positions, an opening a
sampled query after a scan of the opened positions. -/
def levelM (cW : ℕ) (c : Guest.Fast.OsCall) : ℕ :=
  30 * cW + 500000 + openedM cW (Guest.Functions.Whir.oqShapeAt c.sh).oq (itersMax c) +
    c.queries * (openM cW c.cd (Guest.Functions.Whir.oqShapeAt c.sh).oq.pd +
      (1 + 2 * itersMax c) * 300 + cW + 25000)

variable {κ : ℕ} {d : Dict} {L : MemoryImage κ} {dl₀ : K → Option ℕ} {pdl₀ : K → ℕ} {cW cL : ℕ}

/-! ## The parts, as the level reads them -/

theorem frR_le9 (h : ReadOK d L dl₀ pdl₀ cW cL) (j : ℕ) {args rets : List E}
    (hw : args.length + rets.length = 9) : frRC.price d j args rets ≤ 37968 := by
  have := frR_le h j (args := args) (rets := rets) (by omega)
  rw [hw] at this
  omega

theorem frR_le8 (h : ReadOK d L dl₀ pdl₀ cW cL) (j : ℕ) {args : List E}
    (hw : args.length = 8) : frRC.price d j args [] ≤ 37968 := by
  have := frR_le h j (args := args) (rets := []) (by simp; omega)
  simp only [hw, List.length_nil] at this
  omega

theorem frR_le9' (h : ReadOK d L dl₀ pdl₀ cW cL) (j : ℕ) (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ : E) :
    frRC.price d j [x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈, x₉] [] ≤ 37968 :=
  frR_le9 h j rfl

theorem oqShapeZero_le : Auto.LeanVM.Guest.Functions.Whir.oqShapeZero.c0.price ≤ 200 := by
  rw [Auto.LeanVM.Guest.Functions.Whir.oqShapeZero.c0.price_eq]
  link_norm
  omega

/-- **The first position of level 0**, off its function's frame: within `oddM`. -/
theorem oqOddR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : TabsSmall T)
    (s : Guest.Functions.Oq) {sh : ℕ} (hsh : sh < 2 ^ 20) (hD : s.pd ≤ 40) (ff : Option K) :
    Auto.LeanVM.Guest.DecodeR.oqOddR.c0.price T d L s sh ff ≤ oddM cW s := by
  have hq : ∀ q row k, Auto.LeanVM.Guest.DecodeR.queryR.c0.price d L s.pd ff q row
      (siteRun T.oqFnSibs k (2 * s.pd)) ≤ queryM cW (2 * s.pd) s.pd := fun q row k ↦ by
    have := queryR_le h s.pd hD ff q row (siteRun_lt hT.oqFnSibs k (2 * s.pd))
    rwa [length_siteRun] at this
  have hsr : ∀ k n, k + n < 2 ^ 63 →
      Auto.LeanVM.Guest.DecodeR.siteRun.c0.price T.l0Row k n ≤ n * 1200 + 1000 :=
    fun k n hk ↦ siteRun_le hT.l0Row hk
  have hrow : ∀ fr z k n, z < 2 ^ 64 → n ≤ 64 →
      Auto.LeanVM.Guest.DecodeR.l0RowR.c0.price d L fr z (siteRun T.l0Row k n) ≤
        64 * (cW + 2100) + z * 900 + 2000 := fun fr z k n hz hn ↦ by
    have h1 := l0RowR_le h fr hz (siteRun_lt hT.l0Row k n)
    rw [length_siteRun] at h1
    exact h1.trans (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.mul_le_mul_right (cW + 2100) hn) _) _)
  have hfr : ∀ j (x₁ x₂ x₃ x₄ : E), frRC.price d j [x₁, x₂] [x₃, x₄] ≤ 19200 :=
    fun j _ _ _ _ ↦ (fr_le h j _ _ (w := 4) rfl (by omega)).trans (by omega)
  have hlg : ∀ x, Auto.LeanVM.Guest.DecodeR.logGTR.c0.price d x 128 ≤ 420 :=
    fun x ↦ logGTR_le h x (by omega)
  have hgd : ∀ (l : List ℕ) i, i < 128 → List.getD.c0.price l i 1 ≤ 300 * i + 420 :=
    fun l i hi ↦ Sharp.getD_le l (by omega) 1
  have e0 := level0RowFns_le
  have e1 := siteRun_le hT.oqFnOdd (k := sh * 5) (n := 5) (by omega)
  have e2 := fwList_siteRun_le h ff hT.oqFnOdd (sh * 5) 5
  have e3 := siteRun_le hT.oqFnSibs (k := sh * Guest.Sites.oqSibMax) (n := 2 * s.pd)
    (by unfold Guest.Sites.oqSibMax; omega)
  have hz := Guest.DecodeR.logGTR_lt d
    ((fwList d L ff (siteRun T.oqFnOdd (sh * 5) 5)).toArray.getD 0 0) (b := 128) (by omega)
  rw [Auto.LeanVM.Guest.DecodeR.oqOddR.c0.price_eq]
  generalize Guest.DecodeR.logGTR d
    ((fwList d L ff (siteRun T.oqFnOdd (sh * 5) 5)).toArray.getD 0 0) 128 = z at *
  simp only [Guest.Sites.oqSibMax] at *
  bound_with [hq, hsr, hrow, hfr, hlg, hgd]
  bound_ops
  unfold oddM
  simp only [length_fwList, length_siteRun] at *
  link_norm
  link_omega

theorem oqItersR_args_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : TabsSmall T)
    (c : Guest.Fast.OsCall) (s : Guest.Functions.Oq)
    (hs : s.base < 2 ^ 64) (hf : s.folds ≤ 6) (hsh : c.sh < 2 ^ 20) (hD : s.pd ≤ 40)
    (fo : Option K) (a : Array ℕ) (k : ℕ) {n : ℕ} (hn : n < 2 ^ 64) (x : E) :
    Auto.LeanVM.Guest.DecodeR.oqItersR.c0.price T d L c s (fwList d L fo (siteRun a k 9))
      n x ≤ n * (iterM cW s + 45000) + 100 :=
  oqItersR_le h hT c s hs hf hsh hD (by rw [length_fwList, length_siteRun]) n x hn

theorem appendOdd_le {α : Type} (p : Prop) [Decidable p] (x : α) (ys : List α) :
    List.append.c0.price (if p then [x] else []) ys ≤ 700 := by
  by_cases hp : p
  · have := append_le ys [x]
    simp only [hp, ↓reduceIte, List.length_cons, List.length_nil, loop] at this ⊢
    link_norm
    omega
  · have := append_le ys []
    simp only [hp, ↓reduceIte, List.length_nil, loop] at this ⊢
    link_norm
    omega

/-! ## The level's opened positions -/

theorem loopQueryR_facts (T : CellTabs) (d : Dict) (L : MemoryImage κ) (s : Guest.Functions.Oq)
    (sh q : ℕ) (fl : Option K) (row : List K) :
    (loopQueryR T d L s sh q fl row).1 < 2 ^ 64 ∧
      (loopQueryR T d L s sh q fl row).2.2.length = s.pd :=
  ⟨queryR_fst_lt .., queryR_path ..⟩

theorem oqOddR_facts (T : CellTabs) (d : Dict) (L : MemoryImage κ) (s : Guest.Functions.Oq)
    (sh : ℕ) (ff : Option K) :
    (oqOddR T d L s sh ff).1 < 2 ^ 64 ∧ (oqOddR T d L s sh ff).2.2.length = s.pd :=
  ⟨queryR_fst_lt .., queryR_path ..⟩

/-- The loop's positions: at most two an iteration, each below `2^64` and its path of `pd`
digests. -/
theorem oqItersR_facts (T : CellTabs) (d : Dict) (L : MemoryImage κ)
    (c : Guest.Fast.OsCall) (s : Guest.Functions.Oq) (la : List E) :
    ∀ (n : ℕ) (x : E), (oqItersR T d L c s la n x).length ≤ 2 * n ∧
      ∀ w ∈ oqItersR T d L c s la n x, w.1 < 2 ^ 64 ∧ w.2.2.length = s.pd
  | 0, _ => by simp [oqItersR]
  | n + 1, x => by
    obtain ⟨ih1, ih2⟩ := oqItersR_facts T d L c s la n (x * Common.Parameters.gen)
    refine ⟨?_, fun w hw ↦ ?_⟩
    · rw [oqItersR]
      split <;> simp only [List.length_append, length_oqIter1R, length_oqIterDR] <;> omega
    · rw [oqItersR] at hw
      rcases List.mem_append.1 hw with hw | hw
      · split at hw
        · simp only [oqIter1R, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl <;> exact loopQueryR_facts ..
        · simp only [oqIterDR, List.mem_cons, List.not_mem_nil, or_false] at hw
          rw [hw]
          exact loopQueryR_facts ..
      · exact ih2 w hw

/-- A level's opened positions: at most `1 + 2N`, each below `2^64` and its path of `pd`
digests. -/
theorem openedR_facts (T : CellTabs) (d : Dict) (L : MemoryImage κ) (c : Guest.Fast.OsCall)
    (fq : Option K) (odd N : ℕ) :
    (openedR T d L c fq odd N).length ≤ 1 + 2 * N ∧
      ∀ w ∈ openedR T d L c fq odd N,
        w.1 < 2 ^ 64 ∧ w.2.2.length ≤ (Guest.Functions.Whir.oqShapeAt c.sh).oq.pd := by
  unfold openedR
  dsimp only
  obtain ⟨hlen, hws⟩ := oqItersR_facts T d L c (Guest.Functions.Whir.oqShapeAt c.sh).oq
    (fwList d L fq (siteRun T.oqFnArgs (c.sh * 9) 9)) N 1
  refine ⟨?_, fun w hw ↦ ?_⟩
  · rw [List.length_append]
    split <;> simp only [List.length_cons, List.length_nil] <;> omega
  · rcases List.mem_append.1 hw with hw | hw
    · split at hw
      · rw [List.mem_singleton.1 hw]
        exact ⟨(oqOddR_facts ..).1, (oqOddR_facts ..).2.le⟩
      · simp at hw
    · exact ⟨(hws w hw).1, (hws w hw).2.le⟩

/-- **A level's opened positions**, at most `M` iterations: within `openedM`. -/
theorem openedR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : TabsSmall T)
    (c : Guest.Fast.OsCall) (hc : CallFit c) (fq : Option K) {odd : ℕ} (hodd : odd ≤ 1)
    {N M : ℕ} (hN : N ≤ M) (hM : M < 2 ^ 32) :
    Auto.LeanVM.Guest.DecodeR.openedR.c0.price T d L c fq odd N ≤
      openedM cW (Guest.Functions.Whir.oqShapeAt c.sh).oq M := by
  have hD : (Guest.Functions.Whir.oqShapeAt c.sh).oq.pd ≤ 40 := by
    have := hc.pd; have := hc.depth; omega
  have hsh := hc.sh
  have l8 : (fwList d L fq (siteRun T.oqFnFirst (c.sh * 8) 8)).length = 8 := by
    rw [length_fwList, length_siteRun]
  have hsz := oqShapeZero_le
  have hb := hc.base
  have hf := hc.folds
  have hmul := Nat.mul_le_mul_right
    (iterM cW (Guest.Functions.Whir.oqShapeAt c.sh).oq + 45000) hN
  rw [Auto.LeanVM.Guest.DecodeR.openedR.c0.price_eq]
  gen_apps LeanVM.Guest.DecodeR.frR
  unfold openedM
  with_reducible generalize Guest.Functions.Whir.oqShapeAt c.sh = S at *
  with_reducible generalize S.oq = s at *
  bound_with [siteRun_le hT.oqFnArgs, siteRun_le hT.oqFnFirst,
    fwList_siteRun_le h (ha := hT.oqFnArgs), fwList_siteRun_le h (ha := hT.oqFnFirst),
    frR_le8 h, oqOddR_le h hT s hsh hD, oqItersR_args_le h hT c s hb hf hsh hD, appendOdd_le]
  bound_ops
  by_cases ho : odd = 1 <;> simp only [ho, ↓reduceIte] at * <;> link_norm <;> link_omega

/-- **The level's openings**: an opening a sampled query, after a scan of at most `1 + 2M`
opened positions. -/
theorem levelOpen_le (h : ReadOK d L dl₀ pdl₀ cW cL) (cap : E) (c : Guest.Fast.OsCall)
    (hc : CallFit c) (T : CellTabs) (fq : Option K) (odd : ℕ) {N M : ℕ} (hN : N ≤ M) (qs : E) :
    Auto.LeanVM.Guest.DecodeR.openingsR.c0.price d L cap c.cd c.depth
        (openedR T d L c fq odd N) qs c.queries 0 ≤
      c.queries * (openM cW c.cd (Guest.Functions.Whir.oqShapeAt c.sh).oq.pd + (1 + 2 * M) * 300 + cW +
        25000) + 100 := by
  obtain ⟨hlen, hws⟩ := openedR_facts T d L c fq odd N
  have := openingsR_le h cap (cd := c.cd) (depth := c.depth)
    (P := (Guest.Functions.Whir.oqShapeAt c.sh).oq.pd) hc.depth
    (by have := hc.pd; have := hc.pd6; omega) (openedR T d L c fq odd N) hws qs c.queries 0
    (by have := hc.queries; omega)
  refine this.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) _)
  have := Nat.mul_le_mul_right 300 (show (openedR T d L c fq odd N).length ≤ 1 + 2 * M by omega)
  omega

/-! ## A level -/

/-- **A level's openings off its dispatch `c`, key `q < 2^40`**: within `levelM`. -/
theorem levelR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : TabsSmall T)
    (fr : Option K) {q : ℕ} (hq : q < 2 ^ 40)
    {c : Guest.Fast.OsCall} (hc : CallFit c) :
    levelRC.price T d L fr q c ≤ levelM cW c := by
  have hsh := hc.sh
  have hQ := hc.queries
  have hB := hc.baseLe
  have l1 : (fwList d L fr (siteRun T.osCallWords (q * 9) 6)).length = 6 := by
    rw [length_fwList, length_siteRun]
  have l2 : (fwList d L fr (siteRun T.osCallWords (q * 9 + 6) 3)).length = 3 := by
    rw [length_fwList, length_siteRun]
  have hlq : (fwList d L fr (siteRun T.osCallWords (q * 9) 6)).toArray.toList.length +
      (fwList d L fr (siteRun T.osCallWords (q * 9 + 6) 3)).length = 9 := by
    rw [List.toList_toArray, l1, l2]
  have hM : itersMax c < 2 ^ 32 := (Nat.div_le_self _ _).trans_lt (by omega)
  have hN : ∀ a odd : ℕ, min a ((c.queries - odd) / (1 + c.base)) ≤ itersMax c := fun a odd ↦
    (Nat.min_le_right _ _).trans (Nat.div_le_div_right (Nat.sub_le _ _))
  have hodd : ∀ a : ℕ, min a c.base ≤ 1 := fun a ↦ (Nat.min_le_right _ _).trans hB
  have hlg : ∀ x, Auto.LeanVM.Guest.DecodeR.logGTR.c0.price d x 128 ≤ 420 :=
    fun x ↦ logGTR_le h x (by omega)
  have hlt : ∀ x, Guest.DecodeR.logGTR d x 128 < 128 :=
    fun x ↦ Guest.DecodeR.logGTR_lt d x (by omega)
  rw [levelRC.price_eq]
  gen_apps LeanVM.Guest.DecodeR.frR
  unfold levelM
  simp only [List.size_toArray, length_fwList, length_siteRun]
  bound_with [siteRun_le hT.osCallWords, siteRun_le hT.lqWords,
    fwList_siteRun_le h (ha := hT.osCallWords), fwList_siteRun_le h (ha := hT.lqWords),
    frR_le9 h, frR_le9' h, hlg,
    fun fq a b ↦ openedR_le h hT c hc fq (hodd a) (hN b (min a c.base)) hM,
    fun cap fq a b qs ↦ levelOpen_le h cap c hc T fq (min a c.base) (hN b (min a c.base)) qs]
  generalize hX : (c.queries - min (Guest.DecodeR.logGTR d _ 128) c.base) / (1 + c.base) = X at *
  have hXle : X ≤ 256 := by
    rw [← hX]
    exact (Nat.div_le_self _ _).trans ((Nat.sub_le _ _).trans hQ)
  bound_ops
  split_ifs <;> link_norm <;> link_omega

/-! ## The levels -/

/-- **The levels' bound**: each dispatch's. -/
def levelsM (cW : ℕ) (cs : List Guest.Fast.OsCall) : ℕ :=
  (cs.map fun c ↦ levelM cW c + 600).sum + 100

/-- **The levels' openings, dispatches `ci, ci + 1, …` of entry `j`**: within `levelsM`. -/
theorem levelsR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : TabsSmall T)
    (fr : Option K) (j : ℕ) :
    ∀ (ci : ℕ) (cs : List Guest.Fast.OsCall), (∀ c ∈ cs, CallFit c) →
      j * 6 + ci + cs.length < 2 ^ 40 →
      Auto.LeanVM.Guest.DecodeR.levelsR.c0.price T d L fr j ci cs ≤ levelsM cW cs
  | ci, [], _, _ => by
    rw [Auto.LeanVM.Guest.DecodeR.levelsR.c0.price_eq]
    simp only [levelsM, List.map_nil, List.sum_nil]
    link_norm
    link_omega
  | ci, c :: cs, hc, hj => by
    have ih := levelsR_le h hT fr j (ci + 1) cs (fun x hx ↦ hc x (List.mem_cons_of_mem _ hx))
      (by simp at hj; omega)
    have e1 := levelR_le h hT fr (q := j * 6 + ci) (by simp at hj; omega)
      (hc c List.mem_cons_self)
    rw [Auto.LeanVM.Guest.DecodeR.levelsR.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, Ram.Decoder.osMaxCalls_eq]
    simp only [List.length_cons] at hj
    bound_ops
    simp only [levelsM, List.map_cons, List.sum_cons] at ih ⊢
    link_norm
    link_omega

end

end LeanVM.Ram.Price.Dec
