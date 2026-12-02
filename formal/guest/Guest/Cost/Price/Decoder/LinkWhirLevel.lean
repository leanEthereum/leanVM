module

public import Guest.Cost.Price.Decoder.LinkWhirOpen

/-!
# The decoder's readers within their bounds: a level

A level's openings off its `level_queries` dispatch (`levelR`, `Guest/DecodeR/Whir.lean`)
compiled, under `ReadOK`, for a dispatch whose shape fits (`CallFit`, every dispatch of the table:
`osCalls_fit`): `open_stacked`'s words of the call, the `level_queries` and `opening_queries`
frames, the odd query, the loop's `N` iterations, the openings. **`levelR_le`**: within `levelM`,
`N` iterations of at most two queries (`loopQM`) and three openings (`openM`).
-/

namespace LeanVM.Ram.Price.Dec

open Cost.Ram

open LeanVM.Ram LeanVM.Ram.Price Cost.Ram.Auto LeanVM.Ram.Decoder LeanVM.Ram.Price.Ext
  Cost.Ram.Price.Ext
open _root_.LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR Common.Parameters
open Cost.Machine
open Cost.Machine (Op limbs)

@[expose] public section

/-- **What the bounds need of a dispatch**: its shape's index, iterations, depths and row. -/
structure CallFit (c : Guest.Fast.OsCall) : Prop where
  sh : c.sh < 2 ^ 20
  iters : c.N < 128
  odd : c.odd < 2
  depth : c.depth ≤ 40
  pd : (Guest.Functions.Whir.oqShapeAt c.sh).oq.pd + c.cd ≤ c.depth
  folds : (Guest.Functions.Whir.oqShapeAt c.sh).oq.folds ≤ 6
  base : (Guest.Functions.Whir.oqShapeAt c.sh).oq.base < 2 ^ 64

/-- **A level's bound**: the call's `23` words and two frames, the odd query, the loop's
iterations, the openings. -/
def levelM (cW : ℕ) (c : Guest.Fast.OsCall) : ℕ :=
  23 * cW + 420000 + loopQM cW (Guest.Functions.Whir.oqShapeAt c.sh).oq c.cd +
    c.N * (2 * loopQM cW (Guest.Functions.Whir.oqShapeAt c.sh).oq c.cd + 40000) +
    (1 + 2 * c.N) * openM cW c.cd (Guest.Functions.Whir.oqShapeAt c.sh).oq.pd

variable {κ : ℕ} {d : Dict} {L : MemoryImage κ} {dl₀ : K → Option ℕ} {pdl₀ : K → ℕ} {cW cL : ℕ}

/-! ## The parts, as the level reads them -/

theorem fwList_siteRun_le (h : ReadOK d L dl₀ pdl₀ cW cL) (fo : Option K) {a : Array ℕ}
    (ha : Small a) (k n : ℕ) :
    Auto.LeanVM.Guest.DecodeR.fwList.c0.price d L fo (siteRun a k n) ≤ n * (cW + 1400) + 60 := by
  have := fwList_le h fo (siteRun a k n) (siteRun_lt ha k n)
  rwa [length_siteRun] at this

theorem frR_le10 (h : ReadOK d L dl₀ pdl₀ cW cL) (j : ℕ) {args rets : List E}
    (hw : args.length + rets.length = 10) : frRC.price d j args rets ≤ 34800 := by
  have := frR_le h j (args := args) (rets := rets) (by omega)
  rw [hw] at this
  omega

theorem frR_le9 (h : ReadOK d L dl₀ pdl₀ cW cL) (j : ℕ) (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ y : E) :
    frRC.price d j [x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈, x₉] [y] ≤ 34800 :=
  frR_le10 h j rfl

theorem powSq_le128 (a : K) {n : ℕ} (hn : n < 128) :
    Cost.Ram.Auto.Cost.Ram.Lang.Rewrite.powSq.c0.price a n ≤ 5100 :=
  (powSq_le a (k := 7) (by omega) (by omega)).trans (by omega)

theorem oqShapeZero_le : Auto.LeanVM.Guest.Functions.Whir.oqShapeZero.c0.price ≤ 200 := by
  rw [Auto.LeanVM.Guest.Functions.Whir.oqShapeZero.c0.price_eq]
  link_norm
  omega

theorem oqQueryR_sites_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : TabsSmall T)
    (s : Guest.Functions.Oq) (hs : s.base < 2 ^ 64)
    (cd : ℕ) (hD : s.pd + cd ≤ 40) (fo : Option K) (k k1 n1 k2 n2 : ℕ) :
    Auto.LeanVM.Guest.DecodeR.oqQueryR.c0.price d L s cd fo (siteAt T.oqFnHeads k)
      (siteRun T.oqFnRows k1 n1) (siteRun T.oqFnSibs k2 n2) ≤
        oqQueryM cW n2 n1 s.pd (s.pd + cd) (Guest.Functions.qwN (s.pd + cd) cd) := by
  have := oqQueryR_le h s hs cd hD fo (siteAt_lt14 hT.oqFnHeads k)
    (siteRun_lt hT.oqFnRows k1 n1) (siteRun_lt hT.oqFnSibs k2 n2)
  rwa [length_siteRun, length_siteRun] at this

theorem oqItersR_args_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : TabsSmall T)
    (c : Guest.Fast.OsCall) (s : Guest.Functions.Oq)
    (hs : s.base < 2 ^ 64) (hf : s.folds ≤ 6) (hsh : c.sh < 2 ^ 20) (hD : s.pd + c.cd ≤ 40)
    (fo : Option K) (a : Array ℕ) (k : ℕ) {n : ℕ} (hn : n < 2 ^ 64) (x : E) :
    Auto.LeanVM.Guest.DecodeR.oqItersR.c0.price T d L c s (fwList d L fo (siteRun a k 9))
      n x ≤ n * (2 * loopQM cW s c.cd + 40000) + 100 :=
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

/-! ## The level's queries -/

theorem loopQueryR_eq (T : CellTabs) (d : Dict) (L : MemoryImage κ)
    (s : Guest.Functions.Oq) (sh cd q : ℕ) (fl : Option K) :
    loopQueryR T d L s sh cd q fl = oqQueryR d L s cd fl
      (siteAt T.oqLoopHeads (sh * 2 + q))
      (siteRun T.oqLoopRows ((sh * 2 + q) * Guest.Sites.oqRowMax) s.I)
      (siteRun T.oqLoopSibs ((sh * 2 + q) * Guest.Sites.oqSibMax) (2 * s.pd)) := rfl

/-- The loop's queries: at most two an iteration, each's position below `2^(pd + cd)` and its
path of `pd` digests. -/
theorem oqItersR_facts (T : CellTabs) (d : Dict) (L : MemoryImage κ)
    (c : Guest.Fast.OsCall) (s : Guest.Functions.Oq) (la : List E) :
    ∀ (n : ℕ) (x : E), (oqItersR T d L c s la n x).length ≤ 2 * n ∧
      ∀ w ∈ oqItersR T d L c s la n x, w.1 < 2 ^ (s.pd + c.cd) ∧ w.2.2.length = s.pd
  | 0, _ => by simp [oqItersR]
  | n + 1, x => by
    obtain ⟨ih1, ih2⟩ := oqItersR_facts T d L c s la n (x * Common.Parameters.gen)
    have hq : ∀ q, (loopQueryR T d L s c.sh c.cd q (frR d c.loop (x :: la) [])).1 <
        2 ^ (s.pd + c.cd) ∧
        (loopQueryR T d L s c.sh c.cd q (frR d c.loop (x :: la) [])).2.2.length = s.pd :=
      fun q ↦ by
        rw [loopQueryR_eq]
        exact ⟨oqQueryR_fst_lt .., oqQueryR_path ..⟩
    refine ⟨?_, fun w hw ↦ ?_⟩
    · rw [oqItersR]
      split <;> simp only [List.length_append, List.length_cons, List.length_nil] <;> omega
    · rw [oqItersR] at hw
      rcases List.mem_append.1 hw with hw | hw
      · split at hw
        · rcases List.mem_pair.1 hw with rfl | rfl <;> exact hq _
        · rw [List.mem_singleton.1 hw]
          exact hq _
      · exact ih2 w hw

/-- **The level's openings**: the odd query and the loop's, at most `1 + 2N`. -/
theorem levelOpen_le (h : ReadOK d L dl₀ pdl₀ cW cL) (cap : E) (c : Guest.Fast.OsCall)
    (s : Guest.Functions.Oq) (hdep : c.depth ≤ 40) (hpd : s.pd + c.cd ≤ c.depth) (T : CellTabs)
    (fq : Option K) (hc : ℕ) (rowC sibC : List ℕ) (la : List E) :
    Auto.LeanVM.Guest.DecodeR.openingsR.c0.price d L cap c.cd c.depth
      ((if c.odd = 1 then [oqQueryR d L s c.cd fq hc rowC sibC] else []) ++
        oqItersR T d L c s la c.N 1) ≤ (1 + 2 * c.N) * openM cW c.cd s.pd + 100 := by
  obtain ⟨hlen, hws⟩ := oqItersR_facts T d L c s la c.N 1
  have hp : 2 ^ (s.pd + c.cd) ≤ 2 ^ c.depth := Nat.pow_le_pow_right (by omega) hpd
  have := openingsR_le h cap (cd := c.cd) (depth := c.depth) (P := s.pd) hdep (by omega)
    ((if c.odd = 1 then [oqQueryR d L s c.cd fq hc rowC sibC] else []) ++
      oqItersR T d L c s la c.N 1) fun w hw ↦ by
    rcases List.mem_append.1 hw with hw | hw
    · split at hw
      · rw [List.mem_singleton.1 hw]
        exact ⟨(oqQueryR_fst_lt ..).trans_le hp, (oqQueryR_path ..).le⟩
      · simp at hw
    · exact ⟨(hws w hw).1.trans_le hp, (hws w hw).2.le⟩
  have hl : ((if c.odd = 1 then [oqQueryR d L s c.cd fq hc rowC sibC] else []) ++
      oqItersR T d L c s la c.N 1).length ≤ 1 + 2 * c.N := by
    rw [List.length_append]
    split <;> simp only [List.length_cons, List.length_nil] <;> omega
  exact this.trans (by have := Nat.mul_le_mul_right (openM cW c.cd s.pd) hl; omega)

/-! ## A level -/

/-- **A level's openings off its dispatch `c`, key `q < 2^40`**: within `levelM`. -/
theorem levelR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : TabsSmall T)
    (fr : Option K) {q : ℕ} (hq : q < 2 ^ 40)
    {c : Guest.Fast.OsCall} (hc : CallFit c) :
    levelRC.price T d L fr q c ≤ levelM cW c := by
  have hD : (Guest.Functions.Whir.oqShapeAt c.sh).oq.pd + c.cd ≤ 40 := by
    have := hc.pd; have := hc.depth; omega
  have hI : (Guest.Functions.Whir.oqShapeAt c.sh).oq.I ≤ 64 := by
    unfold Guest.Functions.Oq.I
    exact (Nat.pow_le_pow_right (by omega) hc.folds).trans (by norm_num)
  have hsh := hc.sh
  have hN := hc.iters
  have hodd := hc.odd
  have l1 : (fwList d L fr (siteRun T.osCallWords (q * 10) 6)).length = 6 := by
    rw [length_fwList, length_siteRun]
  have l2 : (fwList d L fr (siteRun T.osCallWords (q * 10 + 6) 4)).length = 4 := by
    rw [length_fwList, length_siteRun]
  have l3 : ∀ fo, (fwList d L fo (siteRun T.lqWords (q * 4) 4)).length = 4 := fun fo ↦ by
    rw [length_fwList, length_siteRun]
  have hlq : (fwList d L fr (siteRun T.osCallWords (q * 10) 6)).toArray.toList.length +
      (fwList d L fr (siteRun T.osCallWords (q * 10 + 6) 4)).length = 10 := by
    rw [List.toList_toArray, l1, l2]
  have hf5 := op_shl_one_le_word (k := (Guest.Functions.Whir.oqShapeAt c.sh).oq.folds)
    (by have := hc.folds; omega)
  have hsz := oqShapeZero_le
  have hb := hc.base
  have hf := hc.folds
  have hpd := hc.pd
  have hdep := hc.depth
  rw [levelRC.price_eq]
  gen_apps LeanVM.Guest.DecodeR.frR
  unfold levelM Guest.Sites.oqRowMax Guest.Sites.oqSibMax
  with_reducible generalize Guest.Functions.Whir.oqShapeAt c.sh = S at *
  with_reducible generalize S.oq = s at *
  simp only [List.size_toArray, length_fwList, length_siteRun]
  have hLQ : loopQM cW s c.cd = oqQueryM cW (2 * s.pd) s.I s.pd (s.pd + c.cd)
      (Guest.Functions.qwN (s.pd + c.cd) c.cd) + 1200 * (s.I + 2 * s.pd) + 5000 := rfl
  bound_with [siteRun_le hT.osCallWords, siteRun_le hT.lqWords, siteRun_le hT.oqFnArgs,
    siteRun_le hT.oqFnRows, siteRun_le hT.oqFnSibs, siteAt_le hT.oqFnHeads,
    fwList_siteRun_le h (ha := hT.osCallWords), fwList_siteRun_le h (ha := hT.lqWords),
    fwList_siteRun_le h (ha := hT.oqFnArgs), frR_le10 h, frR_le9 h, powSq_le128,
    oqQueryR_sites_le h hT s hb c.cd hD, oqItersR_args_le h hT c s hb hf hsh hD,
    levelOpen_le h _ c s hdep hpd, appendOdd_le]
  bound_ops
  by_cases ho : c.odd = 1 <;> simp only [ho, ↓reduceIte] at * <;> link_norm <;> link_omega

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
