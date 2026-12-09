module

public import Statement.Prover.Bus
import LeanVM.Prover.Mle
public import LeanVM.Protocol.EndToEnd.Complete.Bus
public import Statement.Prover.Whir
public import LeanVM.Prover.Corr
public import LeanVM.Protocol.EndToEnd.Complete.Ring
import LeanVM.Protocol.RingVerifier
public import Statement.Prover.Gkr
import LeanVM.Prover.Sumcheck
public import LeanVM.Protocol.EndToEnd.Complete.Gkr
import LeanVM.ToMathlib.Array
import LeanVM.ToMathlib.Finset
public import Statement.Prover.Table
public import Statement.Prover.Mle
public import LeanVM.Protocol.EndToEnd.Complete.Table
import LeanVM.ToMathlib.List
public import LeanVM.Protocol.Verifier.Claims
import LeanVM.Prover.WhirTables
import LeanVM.Protocol.EndToEnd.Front.RingFidelity
import LeanVM.Protocol.EndToEnd.Front.LayoutStack
import LeanVM.Protocol.EndToEnd.Front.LayoutArith
import LeanVM.Facts.Verifier
public import LeanVM.Prover.Keccak.Reduction
public import LeanVM.Prover.Keccak.Shift
public import LeanVM.Protocol.EndToEnd.Complete.KeccakPhase
public import Statement.Prover.Prove
public import LeanVM.Prover.Witness
import LeanVM.Prover.Ntt

/-!
# The executable prover is the specification's honest prover

`LeanVM.Prover.honestScript`, the statement's executable prover, makes the moves of the
specification's honest prover at the execution's witness (`corr_honestScript`), phase by phase.
In order:

* the leaves: the instance's columns as arrays (`ColsOk`) and the specification's leaves;
* ring switching (`corr_ringFast`);
* the GKR step's rounds and the batched GKR;
* the bus phase (`corr_busFast`);
* the table sumcheck: its building blocks, its round table by table (`claimOf_snoc_split`) and the
  phase (`corr_tableFast`);
* the weight table of the stack claims (`toList_basisTableA`) and the opening
  (`corr_openingFast`);
* the Keccak phase (`corr_keccakPhase`);
* the whole prover (`corr_honestScript`).
-/

namespace LeanVM.Prover

@[expose] public section

/-!
## The leaves

The instance's columns are given as arrays `cols`, indexed by the verifier's global column number:
`cols.getD (refCol c) #[]` is column `c`'s table (`ColsOk`).

* `toList_stackA`: a side's leaves are `stackLeaves` of its blocks' lists;
* `getD_powsA`: the running powers;
* `rowOf_eq`: a table's row read off the arrays is `rowAt`;
* `toList_tableTabA`, `toList_memTabA`, `toList_bcTabA`: the blocks;
* `toList_pushLeaves`, `toList_pullLeaves`, `toList_countLeaves`: **the three sides' leaves are
  the specification's**, at the verifier's layout.
-/

section

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.Whir.Complete LeanVM.Protocol.EndToEnd.Complete
open LeanVM.Protocol (Column)

/-- **The columns as arrays**: entry `refCol c` of `cols` is column `c`'s table. -/
def ColsOk (prog : LeanIsaProgram) (s : Sizes) (q : Column (leanIsaμ prog s)) (cols : Array
    (Array K)) :
    Prop :=
  ∀ c : Col, cols.getD (refCol c) #[] = ((inst prog s).column q c).values.toArray

/-! ### Arrays and lists -/

/-- An array of a function of the indices is that function over the range. -/
theorem toList_ofFn_eq_map {α : Type} {n : ℕ} (f : Fin n → α) (g : ℕ → α)
    (h : ∀ i : Fin n, f i = g i) : (Array.ofFn f).toList = (List.range n).map g := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [Array.toList_ofFn, List.getElem_ofFn, List.getElem_map, List.getElem_range]
  exact h ⟨i, by simpa using h1⟩

/-- A vector's array read in range. -/
theorem getD_toArray_vec {α : Type} {n : ℕ} (v : Vector α n) (i : ℕ) (h : i < n) (d : α) :
    v.toArray.getD i d = v.get ⟨i, h⟩ := by
  simp [Array.getD_eq_getD_getElem?, h, Vector.get]

/-- A list lifted to `E`, read anywhere. -/
theorem getD_map_ofK (l : List K) (i : ℕ) : (l.map ofK).getD i 0 = ofK (l.getD i 0) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> simp

/-! ### Stacking -/

theorem toList_foldl_append {β : Type} (tab : β → Array E) : ∀ (l : List β) (acc : Array E),
    (l.foldl (fun acc b ↦ acc ++ tab b) acc).toList = acc.toList ++ l.flatMap fun b ↦ (tab b).toList
  | [], acc => by simp
  | b :: l, acc => by
    rw [List.foldl_cons, toList_foldl_append tab l, Array.toList_append, List.flatMap_cons,
      List.append_assoc]

/-- **A side's leaves** are `stackLeaves` of its blocks' lists. -/
theorem toList_stackA (sizes : List ℕ) (tab : ℕ → Array E) (D : ℕ) :
    (stackA sizes tab D).toList = stackLeaves sizes (fun b ↦ (tab b).toList) D := by
  have hb := toList_foldl_append tab (blockOrder sizes) #[]
  simp only [List.nil_append] at hb
  rw [stackA, Array.toList_append, hb, Array.toList_replicate, ← Array.length_toList, hb]
  rfl

theorem flatMap_congr' {f g : ℕ → List E} : ∀ {l : List ℕ}, (∀ b ∈ l, f b = g b) →
    l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h a (by simp),
      flatMap_congr' fun b hb ↦ h b (by simp [hb])]

/-- Leaves of blocks equal on the blocks are equal. -/
theorem stackLeaves_congr {sizes : List ℕ} {tabs tabs' : ℕ → List E} (D : ℕ)
    (h : ∀ b < sizes.length, tabs b = tabs' b) :
    stackLeaves sizes tabs D = stackLeaves sizes tabs' D := by
  have hf : (stackOrder sizes).flatMap tabs = (stackOrder sizes).flatMap tabs' :=
    flatMap_congr' fun b hb ↦ h b (mem_stackOrder.mp hb)
  rw [stackLeaves, stackLeaves, hf]

/-! ### Powers -/

theorem powsA_spec (a : E) (c : ℕ) : ∀ n : ℕ,
    (Nat.fold n (fun _ _ (acc : Array E × E) ↦ (acc.1.push acc.2, acc.2 * a))
      (Array.emptyWithCapacity c, 1)).1.toList = (List.range n).map (a ^ ·) ∧
    (Nat.fold n (fun _ _ (acc : Array E × E) ↦ (acc.1.push acc.2, acc.2 * a))
      (Array.emptyWithCapacity c, 1)).2 = a ^ n
  | 0 => ⟨by simp, by simp⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := powsA_spec a c n
    simp only [Nat.fold_succ, Array.toList_push, h1, h2, List.range_succ, List.map_append,
      List.map_singleton, pow_succ]
    exact ⟨trivial, trivial⟩

/-- The running powers. -/
theorem getD_powsA (a : E) {n y : ℕ} (hy : y < n) : (powsA a n).getD y 0 = a ^ y := by
  rw [powsA, getD_toList, (powsA_spec a n n).1, List.getD_eq_getElem _ _ (by simpa using hy)]
  simp

/-- The running powers of `g`. -/
theorem getD_powsA_gen {n y : ℕ} (hy : y < n) : (powsA gen n).getD y 0 = Protocol.Verifier.gpow y :=
  getD_powsA gen hy

/-! ### The columns -/

section Cols

variable {prog : LeanIsaProgram} {s : Sizes} {q : Column (leanIsaμ prog s)} {cols : Array (Array K)}

/-- A cell of a column read off the arrays. -/
theorem cell_eq (hcols : ColsOk prog s q cols) (c : Col) {y : ℕ} (hy : y < 2 ^ kappa prog s c) :
    ofK ((cols.getD (refCol c) #[]).getD y 0) = (colList prog s q c).getD y 0 := by
  rw [hcols]
  exact (congrArg ofK (getD_toArray_vec ((inst prog s).column q c).values y hy 0)).trans
    (getD_colList prog s q c y hy).symm

/-- A column's extension, off the arrays. -/
theorem mleK_col (hcols : ColsOk prog s q cols) (c : Col) (z : List E) :
    mleK (cols.getD (refCol c) #[]) z = multilinearEval (colList prog s q c) z := by
  rw [mleK_eq, hcols, colList]
  rfl

/-- **A table's row read off the arrays** is the instance's row. -/
theorem rowOf_eq (hcols : ColsOk prog s q cols) (t : Fin 6) {x : ℕ} (hx : x < 2 ^ s.τ t) :
    busRowOf cols (globalColumnBases.getD t 0) (tables.getD t default).width x =
      rowAt prog s q t x := by
  have h := rowAt_eq prog s q t ⟨x, hx⟩
  simp only at h
  rw [h]
  funext i
  rw [rowVal, busRowOf]
  by_cases hi : i < width (opIdx t)
  · have hi' : i < (tables.getD t default).width := by rwa [← width_opIdx]
    simp only [hi, hi', ↓reduceDIte, ↓reduceIte]
    rw [← refCol_opIdx t ⟨i, hi⟩, hcols]
    exact congrArg ofK
      (getD_toArray_vec ((inst prog s).column q ⟨opIdx t, ⟨i, hi⟩⟩).values x hx 0)
  · have hi' : ¬ i < (tables.getD t default).width := by rwa [← width_opIdx]
    simp only [hi, hi', ↓reduceDIte, ↓reduceIte]

/-- **A table block's leaves.** -/
theorem toList_tableTabA (hcols : ColsOk prog s q cols) (β : E) (w : List E) (t : Fin 6)
    (cs : List Form) :
    (tableTabA cols β w ⟨s.τ t, s.rows t, cs, t⟩).toList =
      tableTab prog s q β w ⟨s.τ t, s.rows t, cs, t⟩ := by
  rw [tableTabA, tableTab]
  refine toList_ofFn_eq_map _ _ fun x ↦ ?_
  dsimp only
  split_ifs
  · rw [blockVal, List.map_map, rowOf_eq hcols t x.isLt]
    rfl
  · rfl

/-- A block of a side owned by a table. -/
theorem toList_tableTabA_owned (hcols : ColsOk prog s q cols) (β : E) (w : List E)
    {blk : BusBlock} (hb : ∃ t : Fin 6, blk = ⟨s.τ t, s.rows t, blk.coordinates, t⟩) :
    (tableTabA cols β w blk).toList = tableTab prog s q β w blk := by
  obtain ⟨t, ht⟩ := hb
  rw [ht]
  exact toList_tableTabA hcols β w t _

/-- The memory block's leaves, `cnt` its counts. -/
theorem toList_memTabA (hcols : ColsOk prog s q cols) {N : ℕ} (hN : 2 ^ s.logMem ≤ N) (β : E)
    (w : List E) (cnt : ℕ → E) (cntL : List E)
    (hcnt : ∀ y < 2 ^ s.logMem, cnt y = cntL.getD y 0) :
    (memTabA cols s.logMem (powsA gen N) β w cnt).toList = memTab prog s q β w cntL := by
  rw [memTabA, memTab]
  refine toList_ofFn_eq_map _ _ fun y ↦ ?_
  have hy := y.isLt
  have hk : y.1 < 2 ^ kappa prog s (memCol 0) := hy
  rw [getD_powsA_gen (by omega), hcnt y hy, ← cell_eq hcols (memCol 0) hk,
    ← cell_eq hcols (memCol 1) hk, refCol_memCol, refCol_memCol]
  rfl

/-- The bytecode block's leaves, `cnt` its counts. -/
theorem toList_bcTabA {N : ℕ} (hN : 2 ^ prog.logSize ≤ N) (β : E) (w : List E) (cnt : ℕ → E)
    (cntL : List E) (hcnt : ∀ y < 2 ^ prog.logSize, cnt y = cntL.getD y 0) :
    (bcTabA (bytecodeWords prog).toArray prog.logSize (powsA gen N) β w cnt).toList =
      bcTab prog β w cntL := by
  rw [bcTabA, bcTab]
  refine toList_ofFn_eq_map _ _ fun y ↦ ?_
  have hy := y.isLt
  rw [getD_powsA_gen (by omega), hcnt y hy]
  simp only [getD_toList, getD_map_ofK]

end Cols

end

/-!
## Ring switching

`corr_ringFast`: `ringFast point slices` makes the moves of the specification's
`hRing point slices` (a grind and sixteen challenges, nothing sent), and the specification's
result is the target with the weight `ringWeight point · (ringCoefficients f g)` of the
executable's result.
-/

section

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Complete

/-- Receiving `n` challenges gives `n` challenges. -/
theorem corr_sampleN : ∀ n : ℕ,
    Corr (fun a b ↦ a = b ∧ a.length = n) (Script.sampleN n) (Script.sampleN n)
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => by
    simp only [Script.sampleN, Script.sampleE, Script.bind_eq, Script.pure_eq]
    intro c
    simp only [Script.bind]
    refine Corr.bind (fun a b h ↦ ?_) _ _ (corr_sampleN n)
    obtain ⟨rfl, hl⟩ := h
    exact ⟨rfl, by simp [hl]⟩

attribute [local irreducible] Corr in
/-- **The executable ring switching makes the specification's moves**, and the specification's
result is the target with the weight of the executable's point and challenges. -/
theorem corr_ringFast (point slices : List E) :
    Corr (fun a b ↦ b = (a.target, fun rPrime ↦ ringWeight a.point rPrime
        (Protocol.Ring.ringCoefficients a.f a.g)) ∧ a.point = point ∧ a.f.length = 8 ∧
        a.g.length = 8)
      (ringFast point slices) (hRing point slices) := by
  simp only [ringFast, hRing, Script.bind_eq, Script.pure_eq, show ringMapWidth = 8 from rfl]
  refine Corr.bind_same _ fun _ ↦ ?_
  refine Corr.bind (fun a b h ↦ ?_) _ _ (corr_sampleN _)
  obtain ⟨rfl, hl⟩ := h
  refine Corr.ret_ret ⟨?_, rfl, by simp [hl], by simp [hl]⟩
  rw [Protocol.Ring.verifier_ringTarget]

end

/-!
## The GKR step's rounds

* `Script.AllRet`, `Corr.bind_allRet`, `allRet_sampleN`: a property of every result of a script,
  and the composition of `Corr` along a script whose results have it (the fresh coordinates of a
  step have `step` entries);
* `corr_sumcheckBy_lt`: the stateful sumcheck makes the specification's moves when the round's
  coefficients evaluate as the claim while coordinates remain (the invariant need not hold after
  the last round's claim), and it draws one challenge per round;
* `foldLines`: a product of lines as coefficients;
* `multilinearEval_affine`: an extension is affine in any one coordinate;
* `TabInv`: a folded layer, entry `j + 2^h·b` the layer's extension at the child bits `j`, the
  challenges, the remaining bits `b`; `tabInv_init`, `tabInv_fold`, `toList_eq_child`;
* `gkrRound_eval`: **a round's coefficients evaluate as the specification's `stepClaim`**.
-/

section

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.Whir.Complete LeanVM.Protocol.EndToEnd.Complete Finset

/-! ### Results of a script -/

/-- Every result of the script satisfies `P`. -/
def Script.AllRet {α : Type} (P : α → Prop) : Script α → Prop
  | .ret a => P a
  | .send _ k => Script.AllRet P k
  | .sample k => ∀ c, Script.AllRet P (k c)
  | .grind _ k => Script.AllRet P k
  | .commit _ k => Script.AllRet P k
  | .query k => ∀ rows, Script.AllRet P (k rows)

theorem Script.AllRet.bind {α β : Type} {P : α → Prop} {Q : β → Prop} {f : α → Script β}
    (hk : ∀ a, P a → Script.AllRet Q (f a)) :
    ∀ H : Script α, Script.AllRet P H → Script.AllRet Q (H.bind f)
  | .ret a, h => hk a h
  | .send _ k, h => Script.AllRet.bind hk k h
  | .sample k, h => fun c ↦ Script.AllRet.bind hk (k c) (h c)
  | .grind _ k, h => Script.AllRet.bind hk k h
  | .commit _ k, h => Script.AllRet.bind hk k h
  | .query k, h => fun rows ↦ Script.AllRet.bind hk (k rows) (h rows)

/-- `n` challenges are `n`. -/
theorem allRet_sampleN : ∀ n : ℕ, Script.AllRet (fun y : List E ↦ y.length = n) (Script.sampleN n)
  | 0 => rfl
  | n + 1 => by
    show ∀ c, Script.AllRet _ ((Script.sampleN n).bind fun xs ↦ Script.ret (c :: xs))
    intro c
    exact Script.AllRet.bind (Q := fun y : List E ↦ y.length = n + 1)
      (f := fun xs ↦ Script.ret (c :: xs))
      (fun xs (hxs : xs.length = n) ↦ show (c :: xs).length = n + 1 by simp [hxs]) _
      (allRet_sampleN n)

/-- The same script, then continuations related at every result it can return. -/
theorem Corr.bind_allRet {α γ δ : Type} {P : α → Prop} {S : γ → δ → Prop} {f : α → Script γ}
    {g : α → Script δ} (hk : ∀ a, P a → Corr S (f a) (g a)) :
    ∀ H : Script α, Script.AllRet P H → Corr S (H.bind f) (H.bind g)
  | .ret a, h => hk a h
  | .send _ k, h => ⟨rfl, Corr.bind_allRet hk k h⟩
  | .sample k, h => fun c ↦ Corr.bind_allRet hk (k c) (h c)
  | .grind _ k, h => ⟨rfl, Corr.bind_allRet hk k h⟩
  | .commit _ k, h => ⟨rfl, Corr.bind_allRet hk k h⟩
  | .query k, h => fun rows ↦ Corr.bind_allRet hk (k rows) (h rows)

/-! ### The stateful sumcheck, while coordinates remain -/

/-- **The stateful sumcheck makes the specification's moves** for `N` rounds in all: given an
invariant under which, while rounds remain, the state's `count` coefficients evaluate as the
round's claim, and which each fold keeps; it draws one challenge per round. -/
theorem corr_sumcheckBy_lt {σ : Type} (count : ℕ) (hc : 1 ≤ count) (hc' : count ≤ 2 ^ 128)
    (claimOf : List E → E) (round : σ → List E) (fold : σ → E → σ) (Inv : List E → σ → Prop)
    (N : ℕ)
    (hround : ∀ pre st, Inv pre st → pre.length < N →
      (round st).length = count ∧ ∀ x, polyEval (round st) x = claimOf (pre ++ [x]))
    (hfold : ∀ pre st c, Inv pre st → pre.length < N → Inv (pre ++ [c]) (fold st c)) :
    ∀ (modes : List (Option E)) (pre : List E) (st : σ), Inv pre st →
      pre.length + modes.length = N →
      Corr (fun a b ↦ a.1 = b.1 ∧ a.1.length = modes.length ∧ Inv (pre ++ a.1) a.2)
        (sumcheckBy round fold modes st) (hSumcheck count claimOf modes pre)
  | [], pre, st, h, _ => by
    simp only [sumcheckBy, hSumcheck, Corr, List.append_nil]
    exact ⟨by simp, by simp, h⟩
  | mode :: modes, pre, st, h, hN => by
    have hlt : pre.length < N := by simp only [List.length_cons] at hN; omega
    obtain ⟨hlen, hev⟩ := hround pre st h hlt
    have hco : coeffsOf (count - 1) (fun x ↦ claimOf (pre ++ [x])) = round st :=
      coeffsOf_eq (by omega) (by omega) hev
    simp only [sumcheckBy, hSumcheck, hco, ← wire_eq, Script.bind_assoc', roundGrind_eq hlen]
    refine Corr.bind_same _ fun _ ↦ Corr.bind_same _ fun _ ↦ Corr.bind_same _ fun c ↦ ?_
    refine Corr.bind (fun a b hab ↦ ?_) _ _
      (corr_sumcheckBy_lt count hc hc' claimOf round fold Inv N hround hfold modes (pre ++ [c])
        (fold st c) (hfold pre st c h hlt)
        (by simp only [List.length_append, List.length_cons, List.length_nil] at hN ⊢
            omega))
    obtain ⟨h1, h2, h3⟩ := hab
    simp only [Corr, List.append_assoc, List.singleton_append] at h3 ⊢
    exact ⟨by rw [h1], by simp [h2], h3⟩

/-! ### Coefficient lists -/

/-- **A product of lines**, expanded into coefficients. -/
theorem foldLines (lo hi : ℕ → E) (x : E) : ∀ n : ℕ,
    (Nat.fold n (fun j _ P ↦ mulLine (lo j) (lo j + hi j) P) [1]).length = n + 1 ∧
    polyEval (Nat.fold n (fun j _ P ↦ mulLine (lo j) (lo j + hi j) P) [1]) x =
      ∏ j ∈ range n, ((1 + x) * lo j + x * hi j)
  | 0 => by simp [polyEval_cons', polyEval_nil']
  | n + 1 => by
    obtain ⟨h1, h2⟩ := foldLines lo hi x n
    simp only [Nat.fold_succ]
    refine ⟨by rw [length_mulLine, h1], ?_⟩
    rw [polyEval_mulLine, h2, prod_range_succ]
    ring

theorem length_lineProd (h : ℕ) (t : Array E) (b : ℕ) : (lineProd h t b).length = 2 ^ h + 1 :=
  (foldLines (fun j ↦ t.getD (j + 2 ^ (h + 1) * b) 0)
    (fun j ↦ t.getD (j + 2 ^ (h + 1) * b + 2 ^ h) 0) 0 (2 ^ h)).1

theorem polyEval_lineProd (h : ℕ) (t : Array E) (b : ℕ) (x : E) :
    polyEval (lineProd h t b) x = ∏ j ∈ range (2 ^ h),
      ((1 + x) * t.getD (j + 2 ^ (h + 1) * b) 0 + x * t.getD (j + 2 ^ (h + 1) * b + 2 ^ h) 0) :=
  (foldLines (fun j ↦ t.getD (j + 2 ^ (h + 1) * b) 0)
    (fun j ↦ t.getD (j + 2 ^ (h + 1) * b + 2 ^ h) 0) x (2 ^ h)).2

/-- The three trees' line products of a row, batched by the combiner. -/
theorem polyEval_rowPoly (h : ℕ) (st : GkrFold) (c : E) (b : ℕ) (x : E) :
    (addCoeffs (lineProd h st.t₀ b) (scaleCoeffs c
      (addCoeffs (lineProd h st.t₁ b) (scaleCoeffs c (lineProd h st.t₂ b))))).length = 2 ^ h + 1 ∧
    polyEval (addCoeffs (lineProd h st.t₀ b)
      (scaleCoeffs c (addCoeffs (lineProd h st.t₁ b) (scaleCoeffs c (lineProd h st.t₂ b))))) x =
      polyEval (lineProd h st.t₀ b) x + c * polyEval (lineProd h st.t₁ b) x +
        c * c * polyEval (lineProd h st.t₂ b) x := by
  refine ⟨by simp only [length_addCoeffs, length_scaleCoeffs, length_lineProd, max_self], ?_⟩
  rw [polyEval_addCoeffs, polyEval_scaleCoeffs, polyEval_addCoeffs, polyEval_scaleCoeffs]
  ring

theorem length_gkrRound (h : ℕ) (c : E) (st : GkrFold) : (gkrRound h c st).length = 2 ^ h + 1 :=
  (polyEval_sumCoeffs _ _ _ (fun b _ ↦ by
    rw [length_scaleCoeffs]; exact (polyEval_rowPoly h st c b 0).1) 0).1

/-- A round's polynomial: the equality weights times the rows' batched line products. -/
theorem polyEval_gkrRound (h : ℕ) (c : E) (st : GkrFold) (x : E) :
    polyEval (gkrRound h c st) x =
      ∑ b ∈ range (eqTable st.rest.tail).size, (eqTable st.rest.tail).getD b 0 *
        (polyEval (lineProd h st.t₀ b) x + c * polyEval (lineProd h st.t₁ b) x +
          c * c * polyEval (lineProd h st.t₂ b) x) := by
  rw [gkrRound, (polyEval_sumCoeffs _ _ _ (fun b _ ↦ by
    rw [length_scaleCoeffs]; exact (polyEval_rowPoly h st c b 0).1) x).2]
  exact sum_congr rfl fun b _ ↦ by rw [polyEval_scaleCoeffs, (polyEval_rowPoly h st c b x).2]

/-! ### Extensions in one coordinate -/

/-- The equality weight is affine in any one coordinate of its second point. -/
theorem eqEval_affine (X : E) : ∀ (a u v : List E),
    eqEval a (u ++ X :: v) = (1 + X) * eqEval a (u ++ 0 :: v) + X * eqEval a (u ++ 1 :: v)
  | [], [], v => by
    simp only [eqEval, List.zipWith_nil_left, List.foldl_nil]
    linear_combination (-X) * two_eq_zero_E
  | a₀ :: a, [], v => by
    simp only [List.nil_append, eqEval_cons]
    linear_combination (-(X * (a₀ + 1) * eqEval a v)) * two_eq_zero_E
  | [], _ :: _, v => by
    simp only [eqEval, List.zipWith_nil_left, List.foldl_nil]
    linear_combination (-X) * two_eq_zero_E
  | a₀ :: a, u₀ :: u, v => by
    simp only [List.cons_append, eqEval_cons, eqEval_affine X a u v]
    ring

/-- **An extension is affine in any one coordinate.** -/
theorem multilinearEval_affine {C : List E} (u v : List E)
    (hC : C.length = 2 ^ (u.length + 1 + v.length)) (X : E) :
    multilinearEval C (u ++ X :: v) =
      (1 + X) * multilinearEval C (u ++ 0 :: v) + X * multilinearEval C (u ++ 1 :: v) := by
  have hl : ∀ Y : E, (u ++ Y :: v).length = u.length + 1 + v.length := fun Y ↦ by
    simp only [List.length_append, List.length_cons]; ring
  rw [multilinearEval_eq_sum _ C _ hC (hl X), multilinearEval_eq_sum _ C _ hC (hl 0),
    multilinearEval_eq_sum _ C _ hC (hl 1), mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [eqEval_affine]
  ring

/-! ### The folded layers -/

/-- **A folded layer**: `2^(h + r)` entries, entry `j + 2^h·b` the layer's extension at the child
bits `j`, the challenges `pre`, the remaining bits `b`. -/
def TabInv (C : List E) (T : Array E) (h : ℕ) (pre : List E) (r : ℕ) : Prop :=
  T.size = 2 ^ (h + r) ∧ ∀ j < 2 ^ h, ∀ b < 2 ^ r,
    T.getD (j + 2 ^ h * b) 0 = multilinearEval C (boolPoint h j ++ pre ++ boolPoint r b)

/-- The layer itself, before any challenge. -/
theorem tabInv_init {C : List E} {T : Array E} (hT : T.toList = C) {h m : ℕ}
    (hC : C.length = 2 ^ (h + m)) : TabInv C T h [] m := by
  refine ⟨by rw [← Array.length_toList, hT, hC], fun j hj b hb ↦ ?_⟩
  rw [getD_toList, hT, List.append_nil, ← boolPoint_add h m j b hj,
    multilinearEval_boolPoint hC (by rw [pow_add]; exact add_mul_lt hj hb)]

/-- Entries `j + 2^h·2b` and `j + 2^h·(2b+1)`: the next coordinate at `0` and `1`. -/
theorem tabInv_pair {C : List E} {T : Array E} {h r : ℕ} {pre : List E}
    (hI : TabInv C T h pre (r + 1)) {j b : ℕ} (hj : j < 2 ^ h) (hb : b < 2 ^ r) :
    T.getD (j + 2 ^ (h + 1) * b) 0 = multilinearEval C ((boolPoint h j ++ pre) ++ 0 ::
      boolPoint r b) ∧
    T.getD (j + 2 ^ (h + 1) * b + 2 ^ h) 0 = multilinearEval C ((boolPoint h j ++ pre) ++ 1 ::
      boolPoint r b) := by
  have e0 := hI.2 j hj (2 * b) (by rw [pow_succ]; omega)
  have e1 := hI.2 j hj (2 * b + 1) (by rw [pow_succ]; omega)
  rw [boolPoint_two_mul] at e0
  rw [boolPoint_two_mul_add_one] at e1
  refine ⟨?_, ?_⟩
  · rw [show j + 2 ^ (h + 1) * b = j + 2 ^ h * (2 * b) by ring, e0]
  · rw [show j + 2 ^ (h + 1) * b + 2 ^ h = j + 2 ^ h * (2 * b + 1) by ring, e1]

/-- **A fold binds the next coordinate.** -/
theorem tabInv_fold {C : List E} {T : Array E} {h r : ℕ} {pre : List E}
    (hC : C.length = 2 ^ (h + pre.length + 1 + r)) (hI : TabInv C T h pre (r + 1)) (c : E) :
    TabInv C (foldStride h c T) h (pre ++ [c]) r := by
  have hs := hI.1
  refine ⟨?_, fun j hj b hb ↦ ?_⟩
  · simp only [foldStride, Array.size_ofFn, hs]
    rw [show h + (r + 1) = h + r + 1 by ring, pow_succ, Nat.mul_div_cancel _ (by norm_num)]
  · have hlt : j + 2 ^ h * b < T.size / 2 := by
      rw [hs, show h + (r + 1) = h + r + 1 by ring, pow_succ, Nat.mul_div_cancel _ (by norm_num),
        pow_add]
      exact add_mul_lt hj hb
    have hmod : (j + 2 ^ h * b) % 2 ^ h = j := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
    have hdiv : (j + 2 ^ h * b) / 2 ^ h = b := by
      rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hj, zero_add]
    rw [foldStride, Array.getD_ofFn _ hlt]
    simp only [hmod, hdiv]
    obtain ⟨e0, e1⟩ := tabInv_pair hI hj hb
    rw [e0, e1, show boolPoint h j ++ (pre ++ [c]) ++ boolPoint r b =
      (boolPoint h j ++ pre) ++ c :: boolPoint r b by simp,
      multilinearEval_affine (boolPoint h j ++ pre) (boolPoint r b)
        (by rw [hC]; simp only [List.length_append, length_boolPoint]) c]

/-- **The fully folded layer is the children**: `C̃(j, x)` for every `j`. -/
theorem toList_eq_child {C : List E} {T : Array E} {h : ℕ} {x : List E}
    (hI : TabInv C T h x 0) : T.toList = child C h x := by
  have hs := hI.1
  apply List.ext_getElem (by simp [child, hs])
  intro j h1 h2
  have hj : j < 2 ^ h := by simpa [child] using h2
  have e := hI.2 j hj 0 (by norm_num)
  rw [mul_zero, add_zero, getD_toList, List.getD_eq_getElem _ _ h1] at e
  rw [e]
  simp [child]

/-! ### The round -/

/-- A product over a range, as a list. -/
theorem list_prod_map_range (f : ℕ → E) : ∀ n : ℕ,
    ((List.range n).map f).prod = ∏ j ∈ range n, f j
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.prod_append, list_prod_map_range f n,
      prod_range_succ]
    simp

/-- A row's children product at the next challenge `x`: the product of its lines. -/
theorem prod_child_line {C : List E} {T : Array E} {h r : ℕ} {pre : List E}
    (hC : C.length = 2 ^ (h + pre.length + 1 + r)) (hI : TabInv C T h pre (r + 1)) {b : ℕ}
    (hb : b < 2 ^ r) (x : E) :
    (child C h (pre ++ [x] ++ boolPoint r b)).prod = ∏ j ∈ range (2 ^ h),
      ((1 + x) * T.getD (j + 2 ^ (h + 1) * b) 0 + x * T.getD (j + 2 ^ (h + 1) * b + 2 ^ h) 0) := by
  rw [child, list_prod_map_range]
  refine prod_congr rfl fun j hj ↦ ?_
  obtain ⟨e0, e1⟩ := tabInv_pair hI (mem_range.mp hj) hb
  rw [e0, e1, show boolPoint h j ++ (pre ++ [x] ++ boolPoint r b) =
      (boolPoint h j ++ pre) ++ x :: boolPoint r b by simp,
    multilinearEval_affine (boolPoint h j ++ pre) (boolPoint r b)
      (by rw [hC]; simp only [List.length_append, length_boolPoint]) x]

/-- **A round's coefficients evaluate as the specification's claim** `stepClaim`, at every
point, while a coordinate of `p` remains. -/
theorem gkrRound_eval {C₀ C₁ C₂ : List E} {h : ℕ} {p : List E} {c : E} {pre : List E}
    {st : GkrFold} (hrest : st.rest = p.drop pre.length)
    (hC₀ : C₀.length = 2 ^ (h + pre.length + 1 + (p.length - (pre.length + 1))))
    (hC₁ : C₁.length = 2 ^ (h + pre.length + 1 + (p.length - (pre.length + 1))))
    (hC₂ : C₂.length = 2 ^ (h + pre.length + 1 + (p.length - (pre.length + 1))))
    (hI₀ : TabInv C₀ st.t₀ h pre (p.length - (pre.length + 1) + 1))
    (hI₁ : TabInv C₁ st.t₁ h pre (p.length - (pre.length + 1) + 1))
    (hI₂ : TabInv C₂ st.t₂ h pre (p.length - (pre.length + 1) + 1)) (x : E) :
    polyEval (gkrRound h c st) x = stepClaim C₀ C₁ C₂ h p c (pre ++ [x]) := by
  have htail : st.rest.tail = p.drop (pre.length + 1) := by
    rw [hrest, List.tail_drop]
  have hsz : (eqTable st.rest.tail).size = 2 ^ (p.length - (pre.length + 1)) := by
    rw [size_eqTable, htail, List.length_drop]
  rw [polyEval_gkrRound, hsz, stepClaim]
  simp only [List.length_append, List.length_singleton]
  refine sum_congr rfl fun b hb ↦ ?_
  have hb' := mem_range.mp hb
  rw [getD_eqTable _ _ (by rw [htail, List.length_drop]; exact hb'), htail, List.length_drop,
    eqEval_comm, stepF, polyEval_three, prod_child_line hC₀ hI₀ hb' x,
    prod_child_line hC₁ hI₁ hb' x, prod_child_line hC₂ hI₂ hb' x, polyEval_lineProd,
    polyEval_lineProd, polyEval_lineProd]
  ring

end

/-!
## The batched GKR

* `getD_treeLayers`: the stored layers are the specification's `up k L`;
* `corr_gkrStep`: one step (`gkrStepA`) makes the moves of `hStep`, to the same state, whose values
  are the layers' extensions at its point;
* `corr_gkrLayers`: the walk;
* `corr_gkrA`: **the GKR makes the moves of `hGkr`**, to the same result, the point of `D`
  coordinates and the values the three leaf lists' extensions there.
-/

section

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.Whir.Complete LeanVM.Protocol.EndToEnd.Complete Finset

/-! ### The layers -/

theorem toList_mulPairsA (t : Array E) : (mulPairsA t).toList = mulPairs t.toList := by
  apply List.ext_getElem (by simp [mulPairsA, length_mulPairs])
  intro i h1 h2
  have hi : i < t.size / 2 := by simpa [mulPairsA] using h1
  have h := getD_mulPairs t.toList i (by simp; omega)
  rw [List.getD_eq_getElem _ _ h2] at h
  rw [h]
  simp [mulPairsA, List.getD_eq_getElem?_getD, show 2 * i < t.size by omega,
    show 2 * i + 1 < t.size by omega]

/-- **The stored layers are the tree's.** -/
theorem getD_treeLayers : ∀ (n : ℕ) (t : Array E) (k : ℕ), k ≤ n →
    ((treeLayers n t).getD k #[]).toList = up k t.toList
  | 0, t, k, hk => by
    obtain rfl : k = 0 := by omega
    rfl
  | n + 1, t, 0, _ => rfl
  | n + 1, t, k + 1, hk => by
    rw [treeLayers, List.getD_cons_succ, getD_treeLayers n (mulPairsA t) k (by omega),
      toList_mulPairsA, up_add k 1, up_succ 0]
    rfl

/-- The root of a tree is the leaves' product. -/
theorem root_eq_prod {A : List (Array E)} {L : List E} {D : ℕ} (hL : L.length = 2 ^ D)
    (hA : ∀ k ≤ D, (A.getD k #[]).toList = up k L) : (A.getD D #[]).getD 0 0 = L.prod := by
  have hl := length_up D 0 L (by rw [hL, zero_add])
  have hp := prod_up D 0 L (by rw [hL, zero_add])
  rw [getD_toList, hA D le_rfl]
  rcases hu : up D L with _ | ⟨a, _ | ⟨b, t⟩⟩
  · rw [hu] at hl; simp at hl
  · rw [hu] at hp; simpa using hp
  · rw [hu] at hl; simp at hl

/-! ### One step -/

/-- The invariant of a step's sumcheck after the challenges `pre`: the remaining coordinates, and
the three folded layers. -/
def StepInv (C₀ C₁ C₂ : List E) (h : ℕ) (p pre : List E) (st : GkrFold) : Prop :=
  pre.length ≤ p.length ∧ st.rest = p.drop pre.length ∧
    TabInv C₀ st.t₀ h pre (p.length - pre.length) ∧ TabInv C₁ st.t₁ h pre (p.length - pre.length) ∧
    TabInv C₂ st.t₂ h pre (p.length - pre.length)

/-- **One step makes the moves of `hStep`**, to the same state: its point has the layer's
coordinates, its values the layers' extensions there. -/
theorem corr_gkrStep {L₀ L₁ L₂ : List E} {D k h : ℕ} (h₀ : L₀.length = 2 ^ D)
    (h₁ : L₁.length = 2 ^ D) (h₂ : L₂.length = 2 ^ D) {T₀ T₁ T₂ : Array E}
    (hT₀ : T₀.toList = up k L₀) (hT₁ : T₁.toList = up k L₁) (hT₂ : T₂.toList = up k L₂)
    (s : GkrState) (hs : s.point.length + k + h = D) (hh : h ≤ 2) (last : Bool) :
    Corr (fun a b ↦ a = b ∧ b.point.length + k = D ∧
        b.values = [multilinearEval (up k L₀) b.point, multilinearEval (up k L₁) b.point,
          multilinearEval (up k L₂) b.point])
      (gkrStepA T₀ T₁ T₂ h last s) (hStep L₀ L₁ L₂ k h last s) := by
  have hC : ∀ L : List E, L.length = 2 ^ D → (up k L).length = 2 ^ (h + s.point.length) :=
    fun L hL ↦ length_up k (h + s.point.length) L (by rw [hL]; congr 1; omega)
  have hC' : ∀ L : List E, L.length = 2 ^ D → ∀ pre : List E, pre.length < s.point.length →
      (up k L).length = 2 ^ (h + pre.length + 1 + (s.point.length - (pre.length + 1))) :=
    fun L hL pre hpre ↦ by rw [hC L hL]; congr 1; omega
  have hcount : 2 ^ h + 1 ≤ 2 ^ 128 := by
    have : 2 ^ h ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) hh
    have : 2 ^ 2 + 1 ≤ 2 ^ 128 := by norm_num
    omega
  unfold gkrStepA hStep
  refine Corr.bind_same _ fun _ ↦ Corr.bind_same _ fun c ↦ ?_
  have hround : ∀ pre st, StepInv (up k L₀) (up k L₁) (up k L₂) h s.point pre st →
      pre.length < s.point.length → (gkrRound h c st).length = 2 ^ h + 1 ∧
        ∀ x, polyEval (gkrRound h c st) x =
          stepClaim (up k L₀) (up k L₁) (up k L₂) h s.point c (pre ++ [x]) := by
    rintro pre st ⟨-, hrest, hI₀, hI₁, hI₂⟩ hlt
    have hr : s.point.length - pre.length = s.point.length - (pre.length + 1) + 1 := by omega
    rw [hr] at hI₀ hI₁ hI₂
    exact ⟨length_gkrRound h c st, fun x ↦ gkrRound_eval hrest (hC' L₀ h₀ pre hlt)
      (hC' L₁ h₁ pre hlt) (hC' L₂ h₂ pre hlt) hI₀ hI₁ hI₂ x⟩
  have hfold : ∀ pre st c', StepInv (up k L₀) (up k L₁) (up k L₂) h s.point pre st →
      pre.length < s.point.length →
      StepInv (up k L₀) (up k L₁) (up k L₂) h s.point (pre ++ [c']) (gkrFold h st c') := by
    rintro pre st c' ⟨-, hrest, hI₀, hI₁, hI₂⟩ hlt
    have hr : s.point.length - pre.length = s.point.length - (pre.length + 1) + 1 := by omega
    rw [hr] at hI₀ hI₁ hI₂
    have hr' : s.point.length - (pre ++ [c']).length = s.point.length - (pre.length + 1) := by
      simp
    refine ⟨by simp; omega, by simp [gkrFold, hrest, List.tail_drop], ?_, ?_, ?_⟩ <;>
      rw [hr'] <;> simp only [gkrFold]
    · exact tabInv_fold (hC' L₀ h₀ pre hlt) hI₀ c'
    · exact tabInv_fold (hC' L₁ h₁ pre hlt) hI₁ c'
    · exact tabInv_fold (hC' L₂ h₂ pre hlt) hI₂ c'
  have hinit : StepInv (up k L₀) (up k L₁) (up k L₂) h s.point [] ⟨T₀, T₁, T₂, s.point⟩ :=
    ⟨Nat.zero_le _, rfl, tabInv_init hT₀ (hC L₀ h₀), tabInv_init hT₁ (hC L₁ h₁),
      tabInv_init hT₂ (hC L₂ h₂)⟩
  refine Corr.bind (fun a b hab ↦ ?_) _ _
    (corr_sumcheckBy_lt (2 ^ h + 1) (by have := Nat.one_le_two_pow (n := h); omega) hcount _
      (gkrRound h c) (gkrFold h) _
      s.point.length hround hfold (s.point.map some) [] ⟨T₀, T₁, T₂, s.point⟩ hinit (by simp))
  obtain ⟨hab, hlen, -, -, hI₀, hI₁, hI₂⟩ := hab
  simp only [List.nil_append, List.length_map] at hlen hI₀ hI₁ hI₂
  rw [hlen, Nat.sub_self] at hI₀ hI₁ hI₂
  rw [toList_eq_child hI₀, toList_eq_child hI₁, toList_eq_child hI₂, hab]
  refine Corr.bind_same _ fun _ ↦ Corr.bind_same _ fun _ ↦ Corr.bind_same _ fun _ ↦
    Corr.bind_same _ fun _ ↦ Corr.bind_allRet (fun y hy ↦ ?_) _ (allRet_sampleN h)
  have hx : b.1.length = s.point.length := by rw [← hab, hlen]
  refine ⟨rfl, by simp only [List.length_append, hy, hx]; omega, ?_⟩
  simp only
  rw [multilinearEval_child (hC L₀ h₀) hx hy, multilinearEval_child (hC L₁ h₁) hx hy,
    multilinearEval_child (hC L₂ h₂) hx hy]

/-! ### The walk -/

/-- The walk's invariant `n` levels above the leaves: the point has the layer's coordinates, and
below the roots the values are the layers' extensions there. -/
def LayerInv (L₀ L₁ L₂ : List E) (D n : ℕ) (s : GkrState) : Prop :=
  s.point.length + n = D ∧ (n < D → s.values = [multilinearEval (up n L₀) s.point,
    multilinearEval (up n L₁) s.point, multilinearEval (up n L₂) s.point])

/-- **The walk makes the moves of `hLayers`.** -/
theorem corr_gkrLayers {L₀ L₁ L₂ : List E} {D : ℕ} (h₀ : L₀.length = 2 ^ D)
    (h₁ : L₁.length = 2 ^ D) (h₂ : L₂.length = 2 ^ D) {A₀ A₁ A₂ : List (Array E)}
    (hA₀ : ∀ k ≤ D, (A₀.getD k #[]).toList = up k L₀)
    (hA₁ : ∀ k ≤ D, (A₁.getD k #[]).toList = up k L₁)
    (hA₂ : ∀ k ≤ D, (A₂.getD k #[]).toList = up k L₂) :
    ∀ (n : ℕ) (s : GkrState), LayerInv L₀ L₁ L₂ D n s →
      Corr (fun a b ↦ a = b ∧ LayerInv L₀ L₁ L₂ D 0 b)
        (gkrLayersA A₀ A₁ A₂ n s) (hLayers L₀ L₁ L₂ n s)
  | 0, s, hQ => ⟨rfl, hQ⟩
  | 1, s, hQ => by
    have hD := hQ.1
    simp only [gkrLayersA, hLayers]
    refine Corr.bind (fun a b hab ↦ ?_) _ _
      (corr_gkrStep h₀ h₁ h₂ (hA₀ 0 (by omega)) (hA₁ 0 (by omega)) (hA₂ 0 (by omega)) s
        (by omega) (by norm_num) true)
    obtain ⟨rfl, hpl, hv⟩ := hab
    exact corr_gkrLayers h₀ h₁ h₂ hA₀ hA₁ hA₂ 0 a ⟨hpl, fun _ ↦ hv⟩
  | n + 2, s, hQ => by
    have hD := hQ.1
    simp only [gkrLayersA, hLayers]
    split_ifs
    · refine Corr.bind (fun a b hab ↦ ?_) _ _
        (corr_gkrStep h₀ h₁ h₂ (hA₀ (n + 1) (by omega)) (hA₁ (n + 1) (by omega))
          (hA₂ (n + 1) (by omega)) s (by omega) (by norm_num) false)
      obtain ⟨rfl, hpl, hv⟩ := hab
      exact corr_gkrLayers h₀ h₁ h₂ hA₀ hA₁ hA₂ (n + 1) a ⟨hpl, fun _ ↦ hv⟩
    · refine Corr.bind (fun a b hab ↦ ?_) _ _
        (corr_gkrStep h₀ h₁ h₂ (hA₀ n (by omega)) (hA₁ n (by omega)) (hA₂ n (by omega)) s
          (by omega) (by norm_num) (n = 0))
      obtain ⟨rfl, hpl, hv⟩ := hab
      exact corr_gkrLayers h₀ h₁ h₂ hA₀ hA₁ hA₂ n a ⟨hpl, fun _ ↦ hv⟩

/-! ### The GKR -/

/-- **The batched GKR makes the moves of `hGkr`**, to the same result: the third root, a point of
`D` coordinates, and the three leaf lists' extensions there. -/
theorem corr_gkrA {L₀ L₁ L₂ : List E} {D : ℕ} (hD : 0 < D) (h₀ : L₀.length = 2 ^ D)
    (h₁ : L₁.length = 2 ^ D) (h₂ : L₂.length = 2 ^ D) {A₀ A₁ A₂ : List (Array E)}
    (hA₀ : ∀ k ≤ D, (A₀.getD k #[]).toList = up k L₀)
    (hA₁ : ∀ k ≤ D, (A₁.getD k #[]).toList = up k L₁)
    (hA₂ : ∀ k ≤ D, (A₂.getD k #[]).toList = up k L₂) :
    Corr (fun a b ↦ a = b ∧ b.2.1.length = D ∧
        b.2.2 = [multilinearEval L₀ b.2.1, multilinearEval L₁ b.2.1, multilinearEval L₂ b.2.1])
      (gkrA D A₀ A₁ A₂) (hGkr D L₀ L₁ L₂) := by
  unfold gkrA hGkr
  simp only [root_eq_prod h₀ hA₀, root_eq_prod h₂ hA₂]
  refine Corr.bind_same _ fun _ ↦ Corr.bind_same _ fun _ ↦ Corr.bind (fun a b hab ↦ ?_) _ _
    (corr_gkrLayers h₀ h₁ h₂ hA₀ hA₁ hA₂ D _ ⟨by simp, fun h ↦ absurd h (lt_irrefl D)⟩)
  obtain ⟨rfl, hpl, hv⟩ := hab
  exact ⟨rfl, by simpa using hpl, hv hD⟩

end

/-!
## The bus phase

* `toList_pushLeaves`, `toList_pullLeaves`, `toList_countLeaves`: at the verifier's layout, the
  leaves filled into arrays from the columns (`ColsOk`) are the specification's honest leaves;
* `corr_busFast`: **the bus phase makes the moves of `hBus`**: the challenges, the GKR over the
  stored layers (`corr_gkrA`), and the framework values from the arrays (`mleK_col`).
-/

section

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.Whir.Complete LeanVM.Protocol.EndToEnd.Complete
open LeanVM.Protocol (Column)

section Sides

variable {prog : LeanIsaProgram} {s : Sizes} {q : Column (leanIsaμ prog s)} {cols : Array (Array K)}

theorem layout_logMemory (prog : LeanIsaProgram) (s : Sizes) :
    (verifierLayout prog s).logMemory = s.logMem := rfl

theorem layout_logBytecode (prog : LeanIsaProgram) (s : Sizes) :
    (verifierLayout prog s).logBytecode = prog.logSize := rfl

theorem layout_bytecode (prog : LeanIsaProgram) (s : Sizes) :
    (verifierLayout prog s).bytecode = bytecodeWords prog := rfl

theorem getD_onesList_one (n y : ℕ) (hy : y < 2 ^ n) : (onesList n).getD y 0 = 1 := by
  rw [getD_onesList n y hy, ofK_one]

theorem getD_side_mem {l : List BusBlock} {b : ℕ} (hb : b < l.length) : l.getD b default ∈ l := by
  rw [List.getD_eq_getElem _ _ hb]
  exact List.getElem_mem hb

/-- The powers of `g` the framework blocks read. -/
abbrev powsOf (prog : LeanIsaProgram) (s : Sizes) : Array E :=
  powsA gen (2 ^ max (verifierLayout prog s).logMemory (verifierLayout prog s).logBytecode)

/-- **The push side's leaves** are the specification's. -/
theorem toList_pushLeaves (hcols : ColsOk prog s q cols) (alphas : List E) (β : E) :
    (stackA (sideLogs [0, (verifierLayout prog s).logMemory, (verifierLayout prog s).logBytecode]
        (verifierLayout prog s).push)
      (pushTabA cols (verifierLayout prog s) (powsOf prog s) β alphas)
      (busDepth prog s)).toList = pushLeaves prog s q alphas β := by
  rw [toList_stackA, pushLeaves]
  have hsz : sideLogs [0, (verifierLayout prog s).logMemory, (verifierLayout prog s).logBytecode]
      (verifierLayout prog s).push = sideSizes (fwLogs prog s) (pushBlocks s) := by
    rw [layout_push]; rfl
  rw [hsz]
  refine stackLeaves_congr _ fun b hb ↦ ?_
  match b, hb with
  | 0, _ => rfl
  | 1, _ =>
    show (memTabA cols (verifierLayout prog s).logMemory
      (powsA gen (2 ^ max (verifierLayout prog s).logMemory (verifierLayout prog s).logBytecode))
      β alphas
      fun _ ↦ 1).toList = memTab prog s q β alphas (onesList s.logMem)
    rw [layout_logMemory, layout_logBytecode]
    exact toList_memTabA hcols (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)) β _ _ _
      fun y hy ↦ (getD_onesList_one _ y hy).symm
  | 2, _ =>
    show (bcTabA (verifierLayout prog s).bytecode.toArray (verifierLayout prog s).logBytecode
      (powsA gen (2 ^ max (verifierLayout prog s).logMemory (verifierLayout prog s).logBytecode))
      β alphas
      fun _ ↦ 1).toList = bcTab prog β alphas (onesList prog.logSize)
    rw [layout_logMemory, layout_logBytecode, layout_bytecode]
    exact toList_bcTabA (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)) β _ _ _
      fun y hy ↦ (getD_onesList_one _ y hy).symm
  | b + 3, hb =>
    have hb' : b < (pushBlocks s).length := by simp [sideSizes, fwLogs] at hb; omega
    show (tableTabA cols β _ ((verifierLayout prog s).push.getD b default)).toList = _
    rw [layout_push]
    exact toList_tableTabA_owned hcols _ _ (pushBlocks_owned s _ (getD_side_mem hb'))

/-- **The pull side's leaves** are the specification's. -/
theorem toList_pullLeaves (hcols : ColsOk prog s q cols) (alphas : List E) (β : E) :
    (stackA (sideLogs [0, (verifierLayout prog s).logMemory, (verifierLayout prog s).logBytecode]
        (verifierLayout prog s).pull)
      (pullTabA cols (verifierLayout prog s) (powsOf prog s) β alphas)
      (busDepth prog s)).toList = pullLeaves prog s q alphas β := by
  rw [toList_stackA, pullLeaves]
  have hsz : sideLogs [0, (verifierLayout prog s).logMemory, (verifierLayout prog s).logBytecode]
      (verifierLayout prog s).pull = sideSizes (fwLogs prog s) (pullBlocks s) := by
    rw [layout_pull]; rfl
  rw [hsz]
  refine stackLeaves_congr _ fun b hb ↦ ?_
  match b, hb with
  | 0, _ =>
    show (stateTabA β alphas
      (Protocol.Verifier.gpow (2 ^ (verifierLayout prog s).logBytecode - 1))).toList =
      stateTab β alphas (Protocol.Verifier.gpow (2 ^ prog.logSize - 1))
    rw [layout_logBytecode]
    rfl
  | 1, _ =>
    show (memTabA cols (verifierLayout prog s).logMemory
      (powsA gen (2 ^ max (verifierLayout prog s).logMemory (verifierLayout prog s).logBytecode))
      β alphas
      fun y ↦ ofK ((cols.getD memoryFinalCounters #[]).getD y 0)).toList =
      memTab prog s q β alphas (colList prog s q (memCol 2))
    rw [layout_logMemory, layout_logBytecode]
    exact toList_memTabA hcols (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)) β _ _ _
      fun y hy ↦ by
      have h := cell_eq hcols (memCol 2) (y := y) hy
      rw [refCol_memCol] at h
      exact h
  | 2, _ =>
    show (bcTabA (verifierLayout prog s).bytecode.toArray (verifierLayout prog s).logBytecode
      (powsA gen (2 ^ max (verifierLayout prog s).logMemory (verifierLayout prog s).logBytecode))
      β alphas
      fun y ↦ ofK ((cols.getD bytecodeFinalCounters #[]).getD y 0)).toList =
      bcTab prog β alphas (colList prog s q bfcntCol)
    rw [layout_logMemory, layout_logBytecode, layout_bytecode]
    exact toList_bcTabA (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)) β _ _ _
      fun y hy ↦ by
      have h := cell_eq hcols bfcntCol (y := y) hy
      rw [refCol_bfcntCol] at h
      exact h
  | b + 3, hb =>
    have hb' : b < (pullBlocks s).length := by simp [sideSizes, fwLogs] at hb; omega
    show (tableTabA cols β _ ((verifierLayout prog s).pull.getD b default)).toList = _
    rw [layout_pull]
    exact toList_tableTabA_owned hcols _ _ (pullBlocks_owned s _ (getD_side_mem hb'))

/-- **The count side's leaves** are the specification's. -/
theorem toList_countLeaves (hcols : ColsOk prog s q cols) :
    (stackA (sideLogs [] (verifierLayout prog s).count) (countTabA cols (verifierLayout prog s))
      (busDepth prog s)).toList = countLeaves prog s q := by
  rw [toList_stackA, countLeaves]
  have hsz : sideLogs [] (verifierLayout prog s).count = sideSizes [] (countBlocks s) := by
    rw [layout_count]; rfl
  rw [hsz]
  refine stackLeaves_congr _ fun b hb ↦ ?_
  have hb' : b < (countBlocks s).length := by simpa [sideSizes] using hb
  show (tableTabA cols 0 [1] ((verifierLayout prog s).count.getD b default)).toList = _
  rw [layout_count]
  exact toList_tableTabA_owned hcols _ _ (countBlocks_owned s _ (getD_side_mem hb'))

end Sides

/-! ### The bytecode's share -/

section Share

variable (prog : LeanIsaProgram)

/-- The stacked bytecode's slots, computed, are the specification's `slotList`. -/
theorem toList_bytecodeSlotsA (z : List E) (hz : z.length = prog.logSize) :
    (bytecodeSlotsA (bytecodeWords prog).toArray prog.logSize z).toList = slotList prog z := by
  apply List.ext_getElem
    (by rw [Array.length_toList, bytecodeSlotsA, Array.size_ofFn, length_slotList]; rfl)
  intro x h1 h2
  have hx : x < 16 := by simpa [length_slotList] using h2
  rw [← List.getD_eq_getElem _ (0 : E) h2, getD_slotList prog z hx]
  simp only [bytecodeSlotsA, Array.getElem_toList, Array.getElem_ofFn, mleK_eq]
  have hb : (bytecodeWords prog).length = 2 ^ prog.logSize * 16 := by
    rw [length_bytecodeWords, pow_add]; rfl
  have hlen : ((bytecodeWords prog).toArray.extract (x * 2 ^ prog.logSize)
      ((x + 1) * 2 ^ prog.logSize)).toList.length = 2 ^ prog.logSize := by
    have : (x + 1) * 2 ^ prog.logSize ≤ 2 ^ prog.logSize * 16 := by
      rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
    have h3 : x * 2 ^ prog.logSize + 2 ^ prog.logSize ≤ 2 ^ prog.logSize * 16 := by
      linarith
    simp only [Array.toList_extract, List.extract_eq_take_drop, List.length_take, List.length_drop,
      hb, add_mul, one_mul, Nat.add_sub_cancel_left]
    omega
  rw [multilinearEval_eq_sum prog.logSize _ z (by rw [List.length_map, hlen]) hz, bcSlot]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have hy' := Finset.mem_range.mp hy
  congr 1
  have hlt : x * 2 ^ prog.logSize + y < (bytecodeWords prog).length := by
    rw [hb]; nlinarith
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD, List.getElem?_map,
    Array.toList_extract, List.extract_eq_take_drop, List.getElem?_take,
    ite_eq_left (show y < (x + 1) * 2 ^ prog.logSize - x * 2 ^ prog.logSize by
      rw [add_mul, one_mul, Nat.add_sub_cancel_left]; exact hy'),
    List.getElem?_drop, List.toList_toArray,
    show y + 2 ^ prog.logSize * x = x * 2 ^ prog.logSize + y by ring]

/-- The state of the share's sumcheck after the challenges `pre`: both tables folded at them. -/
def ShareInv (w z pre : List E) (st : Array E × Array E) : Prop :=
  st.1.toList = foldAll w pre ∧ st.2.toList = foldAll (slotList prog z) pre

theorem polyEval_three (c0 c1 c2 x : E) : polyEval [c0, c1, c2] x = c0 + x * c1 + x * x * c2 := by
  simp only [polyEval, List.foldr]; ring

theorem sumE_map_range (n : ℕ) (F : ℕ → E) : sumE ((List.range n).map F) = ∑ i ∈ Finset.range n, F i := by
  rw [sumE_eq, Finset.sum_range_eq_sum_map_range]

/-- **The share's round polynomial** evaluates as the next claim. -/
theorem share_prodRound_eval (w z pre : List E) (hw : w.length = 16) (st : Array E × Array E)
    (h : ShareInv prog w z pre st) (hpre : pre.length < 4) :
    (prodRound st).length = 3 ∧
      ∀ x, polyEval (prodRound st) x = shareClaim prog w z (pre ++ [x]) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨length_prodRound _, fun x ↦ ?_⟩
  have hs1 : st.1.size = 2 ^ (4 - pre.length) := by
    rw [← Array.length_toList, h1]
    exact length_foldAll pre w _ (by rw [hw, show pre.length + (4 - pre.length) = 4 by omega]; rfl)
  have hm : st.1.size / 2 = 2 ^ (4 - (pre.length + 1)) := by
    rw [hs1, show 4 - pre.length = 4 - (pre.length + 1) + 1 by omega, pow_succ]; omega
  rw [shareClaim_snoc prog w z pre x hw hpre, polyEval_prodRound, hm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [getD_toList st.1, getD_toList st.2, h1, h2]
  ring

theorem shareInv_fold (w z pre : List E) (st : Array E × Array E) (c : E)
    (h : ShareInv prog w z pre st) : ShareInv prog w z (pre ++ [c]) (prodFold st c) := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨by rw [prodFold, toList_foldPairsA, h1, foldAll_concat],
    by rw [prodFold, toList_foldPairsA, h2, foldAll_concat]⟩

/-- **The bytecode's share makes the specification's moves.** -/
theorem corr_bytecodeShareA (w z : List E) (hw : w.length = 16) (hz : z.length = prog.logSize) :
    Corr (fun _ _ ↦ True)
      (bytecodeShareA w (bytecodeSlotsA (bytecodeWords prog).toArray prog.logSize z))
      (hShare prog w z) := by
  have hsl := toList_bytecodeSlotsA prog z hz
  have hdot : dot w (bytecodeSlotsA (bytecodeWords prog).toArray prog.logSize z).toList =
      bcShare prog w z := by
    rw [hsl, LeanVM.Protocol.KeccakGkr.dot_eq _ _ (by rw [hw, length_slotList]), hw, bcShare]
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [getD_slotList prog z (Finset.mem_range.mp hk)]
  unfold bytecodeShareA hShare
  rw [hdot]
  refine Corr.bind_same _ fun _ ↦ ?_
  have hinit : ShareInv prog w z [] (w.toArray, bytecodeSlotsA (bytecodeWords prog).toArray
      prog.logSize z) := ⟨by simp, by rw [hsl]; rfl⟩
  refine Corr.bind (fun a b hab ↦ ?_) _ _
    (corr_sumcheckBy_lt 3 (by norm_num) (by norm_num) (shareClaim prog w z) prodRound prodFold
      (ShareInv prog w z) 4 (fun pre st h hlt ↦ share_prodRound_eval prog w z pre hw st h hlt)
      (fun pre st c h _ ↦ shareInv_fold prog w z pre st c h) (List.replicate busBits none) []
      _ hinit (by simp [busBits]))
  obtain ⟨h1, -, h3⟩ := hab
  have hfin : (a.2.2.getD 0 0) = multilinearEval (slotList prog z) b.1 := by
    rw [List.nil_append] at h3
    rw [multilinearEval_eq_foldAll, List.headD_eq_getD, ← h1, ← h3.2, getD_toList]
  rw [hfin]
  exact ⟨rfl, trivial⟩

end Share

/-! ### The phase -/

attribute [local irreducible] Corr Script.grindBits in
/-- **The bus phase makes the moves of `hBus`**, from the instance's columns as arrays. -/
theorem corr_busFast {prog : LeanIsaProgram} {s : Sizes} {q : Column (leanIsaμ prog s)}
    {cols : Array (Array K)} (hcols : ColsOk prog s q cols) :
    Corr (fun _ _ ↦ True) (busFast (verifierLayout prog s) cols) (hBus prog s q) := by
  unfold busFast hBus
  dsimp only
  rw [busLayout_depth_verifier]
  refine Corr.bind_same _ fun _ ↦ ?_
  refine Corr.bind (fun w w' hw ↦ ?_) _ _ (corr_sampleN _)
  obtain ⟨rfl, hlen⟩ := hw
  have hw16 : w.length = 16 := hlen
  refine Corr.bind_same _ fun beta ↦ ?_
  have hD : 0 < busDepth prog s := lt_of_lt_of_le s.logMem_pos (logMem_le_busDepth prog s)
  refine Corr.bind (fun g g' hg ↦ ?_) _ _
    (corr_gkrA hD (length_pushLeaves prog s q w beta) (length_pullLeaves prog s q w beta)
      (length_countLeaves prog s q)
      (fun k hk ↦ by rw [getD_treeLayers _ _ k hk, toList_pushLeaves hcols])
      (fun k hk ↦ by rw [getD_treeLayers _ _ k hk, toList_pullLeaves hcols])
      (fun k hk ↦ by rw [getD_treeLayers _ _ k hk, toList_countLeaves hcols]))
  obtain ⟨rfl, hpl, -⟩ := hg
  have hm : ∀ (i : Fin 3) (z : List E),
      mleK (cols.getD (i : ℕ) #[]) z = multilinearEval (colList prog s q (memCol i)) z :=
    fun i z ↦ by rw [← refCol_memCol]; exact mleK_col hcols _ z
  have h0 : ∀ z, mleK (cols.getD memory0 #[]) z =
      multilinearEval (colList prog s q (memCol 0)) z := hm 0
  have h1 : ∀ z, mleK (cols.getD memory1 #[]) z =
      multilinearEval (colList prog s q (memCol 1)) z := hm 1
  have h2 : ∀ z, mleK (cols.getD memoryFinalCounters #[]) z =
      multilinearEval (colList prog s q (memCol 2)) z := hm 2
  have hb : ∀ z, mleK (cols.getD bytecodeFinalCounters #[]) z =
      multilinearEval (colList prog s q bfcntCol) z := fun z ↦ by
    rw [← refCol_bfcntCol]; exact mleK_col hcols _ z
  unfold memVals mfVal bfVal
  rw [h0, h1, h2, hb, layout_logMemory, layout_logBytecode]
  refine Corr.bind_same _ fun _ ↦ Corr.bind_same _ fun _ ↦ Corr.bind_same _ fun _ ↦ ?_
  have hz : (g.2.1.take prog.logSize).length = prog.logSize :=
    length_take_of_le (hpl ▸ logSize_le_busDepth prog s)
  rw [← Script.bind_ret (bytecodeShareA _ _)]
  exact Corr.bind (fun _ _ _ ↦ Corr.ret_ret trivial) _ _
    (corr_bytecodeShareA prog w _ hw16 hz)

end

/-!
## The table sumcheck's building blocks

* `multilinearEval_foldHigh`: fixing a table's highest coordinate at `c` (`foldHigh`) and
  extending at `p` is extending the table at `p ++ [c]`; `multilinearEval_line`: on a cube point
  of the lower coordinates and `X` on the highest, the extension is the line between the halves.
* `polyEval_formPoly`: a polynomial with each column a line in `X` is the polynomial `formPoly`
  computes; `length_formPoly`: of at most three coefficients when its monomials have at most two
  columns.
* `evaluate_rowTerms`: a table's batched polynomial is the verifier's constraints and forms
  (`consPart`, `formPart`).
-/

section

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Whir.Complete Finset
open LeanVM.Protocol.EndToEnd (boolPoint)
open LeanVM.Protocol.EndToEnd.Complete (consPart formPart FormsDeg2
  multilinearEval_boolPoint_getD)

/-! ### Arrays -/

theorem toList_getD (a : Array E) (i : ℕ) : a.toList.getD i 0 = a.getD i 0 := by
  simp

/-- An array of a function of the indices, read in range. -/
theorem ofFn_getD {α : Type} {n : ℕ} (f : Fin n → α) (i : ℕ) (h : i < n) (d : α) :
    (Array.ofFn f).getD i d = f ⟨i, h⟩ := by
  simp [Array.getD_eq_getD_getElem?, h]

private theorem toList_eqTable_go (p : List E) : ∀ out : Array E,
    (p.foldl (fun out r ↦ out.map (· * (1 + r)) ++ out.map (· * r)) out).toList =
      p.foldl (fun out r ↦ out.map (· * (1 + r)) ++ out.map (· * r)) out.toList := by
  induction p with
  | nil => intro out; rfl
  | cons r p ih =>
    intro out
    rw [List.foldl_cons, List.foldl_cons, ih]
    simp

/-- Entry `j` of the array equality table is `eq(j, p)`. -/
theorem eqTable_getD (p : List E) (j : ℕ) (hj : j < 2 ^ p.length) :
    (eqTable p).getD j 0 = eqEval (boolPoint p.length j) p := by
  rw [← toList_getD, eqTable, toList_eqTable_go]
  exact getD_eqKernel p j hj

theorem size_foldHigh (c : E) (a : Array E) : (foldHigh c a).size = a.size / 2 := by
  simp [foldHigh]

theorem getD_foldHigh (c : E) (a : Array E) (i : ℕ) (hi : i < a.size / 2) :
    (foldHigh c a).getD i 0 = a.getD i 0 * (1 + c) + a.getD (i + a.size / 2) 0 * c :=
  ofFn_getD _ i hi _

/-- **The high fold.** Fixing the highest coordinate at `c`, then extending at `p`, is extending at
`p ++ [c]`. -/
theorem multilinearEval_foldHigh (c : E) (a : Array E) (m : ℕ) (ha : a.size = 2 ^ (m + 1))
    (p : List E) (hp : p.length = m) :
    multilinearEval (foldHigh c a).toList p = multilinearEval a.toList (p ++ [c]) := by
  have hs : a.size / 2 = 2 ^ m := by rw [ha, pow_succ]; omega
  rw [multilinearEval_eq_sum m _ p (by simp [size_foldHigh, hs]) hp,
    multilinearEval_eq_sum (m + 1) _ (p ++ [c]) (by simp [ha]) (by simp [hp]),
    show 2 ^ (m + 1) = 2 ^ m * 2 by ring, Finset.sum_range_mul' _ 2]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y hy ↦ ?_
  have hy' := mem_range.mp hy
  have hl : (boolPoint m y).length = p.length := by rw [length_boolPoint, hp]
  have hb0 : boolPoint 1 0 = [0] := rfl
  have hb1 : boolPoint 1 1 = [1] := rfl
  have h0 : eqEval (boolPoint 1 0) [c] = 1 + c := by
    rw [hb0, eqEval_cons, eqEval_nil_left, mul_one, add_zero]
  have h1 : eqEval (boolPoint 1 1) [c] = c := by
    rw [hb1, eqEval_cons, eqEval_nil_left, mul_one, CharTwo.add_self_eq_zero (1 : E), zero_add]
  simp only [toList_getD]
  rw [getD_foldHigh c a y (by omega), hs, boolPoint_add m 1 y 0 hy', boolPoint_add m 1 y 1 hy',
    eqEval_append _ _ _ _ hl, eqEval_append _ _ _ _ hl, h0, h1]
  simp only [mul_zero, add_zero, mul_one]
  ring

/-- **The line between the halves.** On a cube point of the lower coordinates and `X` on the
highest, the extension of a table is `a[x]·(1 + X) + a[x + 2^m]·X`. -/
theorem multilinearEval_line (a : Array E) (m : ℕ) (ha : a.size = 2 ^ (m + 1)) (x : ℕ)
    (hx : x < 2 ^ m) (X : E) :
    multilinearEval a.toList (boolPoint m x ++ [X]) =
      a.getD x 0 * (1 + X) + a.getD (x + 2 ^ m) 0 * X := by
  have hs : a.size / 2 = 2 ^ m := by rw [ha, pow_succ]; omega
  rw [← multilinearEval_foldHigh X a m ha _ (length_boolPoint m x),
    multilinearEval_boolPoint_getD m _ x (by simp [size_foldHigh, hs]) hx, toList_getD,
    getD_foldHigh X a x (by omega), hs]

/-! ### Polynomials in the round's variable -/

/-- A monomial with each column a line is the product of the lines. -/
theorem polyEval_termPoly (line : ℕ → E × E) (X : E) : ∀ (m : List ℕ) (a : List E) (c : E),
    polyEval a X = c →
      polyEval (m.foldl (fun a i ↦ mulLine (line i).1 (line i).2 a) a) X =
        m.foldl (fun acc i ↦ acc * ((line i).1 + X * (line i).2)) c
  | [], _, _, h => h
  | i :: m, a, c, h => by
    rw [List.foldl_cons, List.foldl_cons]
    exact polyEval_termPoly line X m _ _ (by rw [polyEval_mulLine, h]; ring)

theorem length_termPoly (line : ℕ → E × E) : ∀ (m : List ℕ) (a : List E),
    (m.foldl (fun a i ↦ mulLine (line i).1 (line i).2 a) a).length = a.length + m.length
  | [], _ => rfl
  | i :: m, a => by
    rw [List.foldl_cons, length_termPoly line m, length_mulLine, List.length_cons]; ring

private theorem polyEval_formPoly_foldl (line : ℕ → E × E) (X : E) :
    ∀ (terms : List (List ℕ × E)) (a : List E),
      polyEval (terms.foldl (fun acc term ↦ addCoeffs acc (termPoly line term)) a) X =
        polyEval a X + (terms.map fun term ↦
          term.1.foldl (fun acc i ↦ acc * ((line i).1 + X * (line i).2)) term.2).sum
  | [], a => by simp
  | term :: terms, a => by
    rw [List.foldl_cons, polyEval_formPoly_foldl line X terms, polyEval_addCoeffs, termPoly,
      polyEval_termPoly line X term.1 [term.2] term.2 (by simp [polyEval_cons', polyEval_nil']),
      List.map_cons, List.sum_cons]
    ring

/-- **A row's polynomial at `X`**, every column a line in `X`. -/
theorem polyEval_formPoly (terms : List (List ℕ × E)) (line : ℕ → E × E) (X : E) :
    polyEval (formPoly terms line) X =
      (Form.mk terms).evaluate fun i ↦ (line i).1 + X * (line i).2 := by
  rw [formPoly, polyEval_formPoly_foldl, polyEval_nil', zero_add, Form.evaluate, sumE_eq]

private theorem length_formPoly_foldl (line : ℕ → E × E) :
    ∀ (terms : List (List ℕ × E)) (a : List E), a.length ≤ 3 →
      (∀ term ∈ terms, term.1.length ≤ 2) →
      (terms.foldl (fun acc term ↦ addCoeffs acc (termPoly line term)) a).length ≤ 3
  | [], _, ha, _ => ha
  | term :: terms, a, ha, h => by
    rw [List.foldl_cons]
    refine length_formPoly_foldl line terms _ ?_ fun t ht ↦ h t (by simp [ht])
    rw [length_addCoeffs, termPoly, length_termPoly]
    have := h term (by simp)
    simp only [List.length_singleton]
    omega

/-- A polynomial whose monomials have at most two columns has at most three coefficients. -/
theorem length_formPoly (terms : List (List ℕ × E)) (line : ℕ → E × E)
    (h : ∀ term ∈ terms, term.1.length ≤ 2) : (formPoly terms line).length ≤ 3 :=
  length_formPoly_foldl line terms [] (by simp) h

/-! ### Loops as sums -/

theorem fold_add_eq_sum (f : ℕ → E) : ∀ n : ℕ,
    Nat.fold n (fun x _ acc ↦ acc + f x) 0 = ∑ x ∈ range n, f x
  | 0 => by simp
  | n + 1 => by rw [Nat.fold_succ, fold_add_eq_sum f n, sum_range_succ]

/-- An active table's rows: the equality-weighted sum of the rows' polynomials. -/
theorem polyEval_activePoly (terms : List (List ℕ × E)) (F : Array (Array E)) (eqm : Array E)
    (half : ℕ) (X : E) :
    polyEval (activePoly terms F eqm half) X =
      ∑ x ∈ range half, eqm.getD x 0 * polyEval (formPoly terms (rowLine F half x)) X := by
  rw [activePoly, polyEval_sumCoeffs_eq]
  exact sum_congr rfl fun x _ ↦ polyEval_scaleCoeffs _ _ _

/-- A waiting table's contribution: `ω·X·σ`. -/
theorem polyEval_tablePoly_wait (e : List E) (m : ℕ) (eqm : Array E) (h : ℕ) (w σ : E)
    (terms : List (List ℕ × E)) (F : Array (Array E)) (hh : h ≤ m) (X : E) :
    polyEval (tablePoly e m eqm h w σ terms F) X = w * (X * σ) := by
  simp only [tablePoly, hh, ↓reduceIte, polyEval_cons', polyEval_nil']; ring

/-- An active table's contribution: `ω·(1 + e_m + X)·Σ_x eq[x]·P(row x at X)`. -/
theorem polyEval_tablePoly_active (e : List E) (m : ℕ) (eqm : Array E) (h : ℕ) (w σ : E)
    (terms : List (List ℕ × E)) (F : Array (Array E)) (hh : m < h) (X : E) :
    polyEval (tablePoly e m eqm h w σ terms F) X =
      w * ((1 + e.getD m 0 + X) * polyEval (activePoly terms F eqm (2 ^ m)) X) := by
  simp only [tablePoly, not_le.mpr hh, ↓reduceIte, polyEval_mulLine]; ring

/-- The round's message evaluates as the sum of the six tables' contributions. -/
theorem polyEval_tableRound (e : List E) (logs : List ℕ) (terms : Array (List (List ℕ × E)))
    (sigma : Array E) (st : TableState) (X : E) :
    polyEval (tableRound e logs terms sigma st) X = ∑ t ∈ range 6,
      polyEval (tablePoly e (st.free - 1) (eqTable (e.take (st.free - 1))) (logs.getD t 0)
        (st.weights.getD t 0) (sigma.getD t 0) (terms.getD t []) (st.cols.getD t #[])) X := by
  rw [tableRound, polyEval_sumCoeffs_eq]

/-- The round's message has four coefficients when every table's monomials have at most two
columns. -/
theorem length_tableRound (e : List E) (logs : List ℕ) (terms : Array (List (List ℕ × E)))
    (sigma : Array E) (st : TableState)
    (hd : ∀ t < 6, ∀ term ∈ terms.getD t [], term.1.length ≤ 2) :
    (tableRound e logs terms sigma st).length = 4 := by
  refine length_sumCoeffs _ _ _ fun t ht ↦ ?_
  unfold tablePoly
  split
  · simp
  · rw [length_mulLine]
    have : (activePoly (terms.getD t []) (st.cols.getD t #[])
        (eqTable (e.take (st.free - 1))) (2 ^ (st.free - 1))).length = 3 :=
      length_sumCoeffs _ _ _ fun x _ ↦ by
        rw [length_scaleCoeffs]; exact length_formPoly _ _ (hd t ht)
    omega

/-! ### A table's polynomial -/

private theorem foldl_mul_col (col : ℕ → E) (m : List ℕ) (a : E) :
    m.foldl (fun acc i ↦ acc * col i) a = a * (m.map col).prod := by
  rw [← List.foldl_mul_eq_mul_prod, List.foldl_map]

theorem evaluate_append (A B : List (List ℕ × E)) (col : ℕ → E) :
    (Form.mk (A ++ B)).evaluate col = (Form.mk A).evaluate col + (Form.mk B).evaluate col := by
  simp [Form.evaluate, sumE_eq]

private theorem sum_scaled (w : E) (col : ℕ → E) : ∀ l : List (List ℕ × E),
    ((l.map fun term ↦ (term.1, w * term.2)).map fun t ↦
        t.1.foldl (fun acc i ↦ acc * col i) t.2).sum =
      w * (l.map fun t ↦ t.1.foldl (fun acc i ↦ acc * col i) t.2).sum
  | [] => by simp
  | t :: l => by
    simp only [List.map_cons, List.sum_cons]
    rw [sum_scaled w col l, foldl_mul_col, foldl_mul_col]
    ring

/-- The batched forms are the verifier's `dot` of the form powers and the forms' values. -/
theorem evaluate_formTerms : ∀ (fp : List E) (forms : List Form) (col : ℕ → E),
    (Form.mk (formTerms fp forms)).evaluate col = dot fp (forms.map (·.evaluate col))
  | [], forms, col => by simp [formTerms, Form.evaluate, sumE_eq]
  | _ :: _, [], col => by simp [formTerms, Form.evaluate, sumE_eq]
  | w :: fp, f :: forms, col => by
    have hft : formTerms (w :: fp) (f :: forms) =
        f.terms.map (fun term ↦ (term.1, w * term.2)) ++ formTerms fp forms := by
      simp [formTerms]
    rw [hft, evaluate_append, evaluate_formTerms fp forms col, List.map_cons, dot_cons]
    congr 1
    simp only [Form.evaluate, sumE_eq]
    exact sum_scaled w col f.terms

/-- `JUMP`'s batched constraints. -/
theorem evaluate_jumpTerms (cp : List E) (hcp : 2 ≤ cp.length) (ev : List E) :
    (Form.mk (jumpTerms cp)).evaluate (ev.getD · 0) = dot (cp.take 2) (jumpConstraints ev) := by
  obtain ⟨a, b, rest, rfl⟩ : ∃ a b rest, cp = a :: b :: rest := by
    match cp, hcp with
    | a :: b :: rest, _ => exact ⟨a, b, rest, rfl⟩
  simp [jumpTerms, jumpConstraints, Form.evaluate, sumE_eq, dot_cons]
  ring

/-- `KECCAK`'s batched constraints. -/
theorem evaluate_keccakTerms (cp : List E) (hcp : 9 ≤ cp.length) (ev : List E) :
    (Form.mk (keccakTerms cp)).evaluate (ev.getD · 0) = dot (cp.take 9) (keccakConstraints ev) := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, rest, rfl⟩ :
      ∃ c0 c1 c2 c3 c4 c5 c6 c7 c8 rest,
        cp = c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: c8 :: rest := by
    match cp, hcp with
    | c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: c8 :: rest, _ =>
      exact ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, rest, rfl⟩
  have hi : keccakIn = 16 := by decide +kernel
  have hp : keccakPrev = 76 := by decide +kernel
  have hw : keccakInw = 106 := by decide +kernel
  have he : keccakFlagContEven = 5 := by decide +kernel
  have ho : keccakFlagContOdd = 6 := by decide +kernel
  have hn : keccakFlagNodeL = 10 := by decide +kernel
  have hl : iwLo16In7 = 31 := by decide +kernel
  simp only [keccakTerms, keccakConstraints, hi, hp, hw, he, ho, hn, hl]
  simp [Form.evaluate, sumE_eq, List.range_succ, dot_cons]
  ring

/-- **A table's polynomial** is the verifier's constraints and forms. -/
theorem evaluate_rowTerms (cp fp : List E) (hcp : 11 ≤ cp.length) (bus : BusResult) (t : Fin 6)
    (ev : List E) :
    (Form.mk (rowTerms cp fp bus.forms t)).evaluate (ev.getD · 0) =
      consPart cp t ev + formPart fp bus t ev := by
  rw [rowTerms, evaluate_append, evaluate_formTerms, consPart, formPart]
  by_cases ht : t = 4
  · subst ht
    rw [ite_eq_left (show ((4 : Fin 6) : ℕ) = 4 from rfl), ite_eq_left (rfl : (4 : Fin 6) = 4),
      evaluate_jumpTerms cp (by omega)]
  · have ht' : (t : ℕ) ≠ 4 := fun h ↦ ht (Fin.ext h)
    rw [ite_eq_right ht', ite_eq_right ht]
    by_cases h5 : t = 5
    · subst h5
      rw [ite_eq_left (show ((5 : Fin 6) : ℕ) = 5 from rfl), ite_eq_left (rfl : (5 : Fin 6) = 5),
        evaluate_keccakTerms _ (by rw [List.length_drop]; omega)]
    · have h5' : (t : ℕ) ≠ 5 := fun h ↦ h5 (Fin.ext h)
      rw [ite_eq_right h5', ite_eq_right h5]
      simp [Form.evaluate, sumE_eq]

/-- Every monomial of a table's polynomial has at most two columns. -/
theorem rowTerms_deg (cp fp : List E) (forms : List (List Form)) (t : ℕ) (hd : FormsDeg2 forms) :
    ∀ term ∈ rowTerms cp fp forms t, term.1.length ≤ 2 := by
  intro term h
  simp only [rowTerms, List.mem_append] at h
  rcases h with h | h
  · split at h
    · simp only [jumpTerms, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl <;> simp
    · split at h
      · simp only [keccakTerms, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
          List.not_mem_nil, or_false] at h
        rcases h with ⟨k, -, rfl | rfl | rfl⟩ | rfl | rfl <;> simp
      · simp at h
  · simp only [formTerms, List.mem_flatMap, List.mem_map] at h
    obtain ⟨⟨w, f⟩, hwf, ⟨m, c⟩, hmc, rfl⟩ := h
    have hf : f ∈ forms.getD t [] := (List.of_mem_zip hwf).2
    obtain ⟨side, hside, hfs⟩ := List.getElem_of_mem hf
    refine hd t side (m, c) ?_
    rw [List.getD_eq_getElem _ _ hside, hfs]
    exact hmc

end

/-!
## The table sumcheck's round, table by table

The specification's running claim after the challenges `pre` and `X`
(`LeanVM.Protocol.EndToEnd.Complete.claimOf`) sums the honest summand over the `m` coordinates
below the one `X` binds. `claimOf_snoc_split` splits it table by table, with `ω_t` the product of
the table weight's factors at `pre` (`preWeight`):

* a table no taller than `m` (waiting) contributes `ω_t · X · σ_t`, `σ_t` the equality-weighted
  sum of its rows (`waitSum`): its weight's factors above its height are the coordinates
  themselves, whose product only the all-ones corner survives (`sum_cube_weight`);
* a taller table (active) contributes `ω_t · (1 + e_m + X) · Σ_x eq(e_{<m}, x) · Q_t(x, X)`.
-/

section

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Complete Finset
open LeanVM.Protocol.EndToEnd (boolPoint)
open LeanVM.Protocol.EndToEnd.Complete

variable (prog : LeanIsaProgram) (s : Sizes) (q : LeanVM.Protocol.Column (leanIsaμ prog s))

/-- Table `t`'s constraints and forms at the evaluations `ev`. -/
def rowPart (cp fp : List E) (bus : BusResult) (t : Fin 6) (ev : List E) : E :=
  consPart cp t ev + formPart fp bus t ev

/-- The product of table `t`'s weight's factors at the challenges `pre`, the last binding the
lowest bound coordinate. -/
def preWeight (bus : BusResult) (t : Fin 6) (pre : List E) : E :=
  ∏ i ∈ range pre.length,
    weightFactor bus.point (s.τ t) (nRounds s - pre.length + i) (pre.reverse.getD i 0)

/-- Table `t`'s rows summed against the equality weights of the bus point's first `τ_t`
coordinates. -/
def waitSum (cp fp : List E) (bus : BusResult) (t : Fin 6) : E :=
  ∑ y : Fin (2 ^ s.τ t), eqEval (bus.point.take (s.τ t)) (boolPoint (s.τ t) y) *
    rowPart cp fp bus t (rowEvals prog s q t y)

/-- The weight of table `t` at `boolPoint m x ++ X :: pre.reverse`, split at the coordinate `m`
`X` binds. -/
theorem weight_split (bus : BusResult) (t : Fin 6) (pre : List E) (hk : pre.length < nRounds s)
    (x : ℕ) (X : E) :
    (tableWeights (tableLogs s) bus.point
        (boolPoint (nRounds s - pre.length - 1) x ++ X :: pre.reverse)).getD t 0 =
      (∏ v ∈ range (nRounds s - pre.length - 1), weightFactor bus.point (s.τ t) v
          ((boolPoint (nRounds s - pre.length - 1) x).getD v 0)) *
        weightFactor bus.point (s.τ t) (nRounds s - pre.length - 1) X * preWeight s bus t pre := by
  rw [getD_tableWeights _ _ _ _ (by simp [tableLogs]), getD_tableLogs, preWeight]
  have hnk : nRounds s - pre.length = nRounds s - pre.length - 1 + 1 := by omega
  generalize hm : nRounds s - pre.length - 1 = m at hnk ⊢
  have hb : (boolPoint m x).length = m := LeanVM.Protocol.Whir.Complete.length_boolPoint m x
  have hlen : (boolPoint m x ++ X :: pre.reverse).length = m + (pre.length + 1) := by
    simp only [List.length_append, hb, List.length_cons, List.length_reverse]
  rw [hlen, prod_range_add, prod_range_succ']
  simp only [add_zero]
  have e1 : ∏ v ∈ range m, weightFactor bus.point (s.τ t) v
      ((boolPoint m x ++ X :: pre.reverse).getD v 0) =
      ∏ v ∈ range m, weightFactor bus.point (s.τ t) v ((boolPoint m x).getD v 0) :=
    prod_congr rfl fun v hv ↦ by
      rw [List.getD_append _ _ _ _ (by rw [hb]; exact mem_range.mp hv)]
  have e2 : (boolPoint m x ++ X :: pre.reverse).getD m 0 = X := by
    rw [List.getD_append_right _ _ _ _ (by omega), hb, Nat.sub_self]
    simp
  have e3 : ∏ i ∈ range pre.length, weightFactor bus.point (s.τ t) (m + (i + 1))
      ((boolPoint m x ++ X :: pre.reverse).getD (m + (i + 1)) 0) =
      ∏ i ∈ range pre.length, weightFactor bus.point (s.τ t) (nRounds s - pre.length + i)
        (pre.reverse.getD i 0) :=
    prod_congr rfl fun i _ ↦ by
      rw [List.getD_append_right _ _ _ _ (by omega), hb,
        show m + (i + 1) - m = i + 1 by omega, List.getD_cons_succ,
        show m + (i + 1) = nRounds s - pre.length + i by omega]
  rw [e1, e2, e3]
  ring

/-- **The running claim, split table by table.** -/
theorem claimOf_snoc_split {bus : BusResult} (hb : BusGood prog s q bus) (cp fp : List E)
    (pre : List E) (hk : pre.length < nRounds s) (X : E) :
    claimOf prog s q cp fp bus (pre ++ [X]) = ∑ t : Fin 6, preWeight s bus t pre *
      (if s.τ t ≤ nRounds s - pre.length - 1 then X * waitSum prog s q cp fp bus t
      else (1 + bus.point.getD (nRounds s - pre.length - 1) 0 + X) *
        ∑ x ∈ range (2 ^ (nRounds s - pre.length - 1)),
          eqEval (bus.point.take (nRounds s - pre.length - 1))
              (boolPoint (nRounds s - pre.length - 1) x) *
            rowPart cp fp bus t (evalsAt prog s q t
              (boolPoint (nRounds s - pre.length - 1) x ++ X :: pre.reverse))) := by
  rw [claimOf_snoc]
  simp only [summand_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [weight_split s bus t pre hk]
  generalize nRounds s - pre.length - 1 = m
  by_cases hτ : s.τ t ≤ m
  · rw [ite_eq_left hτ]
    have hwf : weightFactor bus.point (s.τ t) m X = X := by
      simp [weightFactor, not_lt.mpr hτ]
    have hev : ∀ x, evalsAt prog s q t (boolPoint m x ++ X :: pre.reverse) =
        evalsAt prog s q t (boolPoint m x) := fun x ↦ by
      unfold evalsAt
      rw [List.take_append_of_le_length (by rw [LeanVM.Protocol.Whir.Complete.length_boolPoint]; exact hτ)]
    simp only [hwf, hev]
    have hsum : ∑ x ∈ range (2 ^ m), (∏ v ∈ range m, weightFactor bus.point (s.τ t) v
        ((boolPoint m x).getD v 0)) * rowPart cp fp bus t (evalsAt prog s q t (boolPoint m x)) =
        waitSum prog s q cp fp bus t := by
      rw [sum_cube_weight bus.point hτ (hb.point_length t)
        (fun r ↦ rowPart cp fp bus t (evalsAt prog s q t r))
        (fun r ↦ by simp only [evalsAt, List.take_take, min_self]), waitSum]
      simp only [evalsAt_boolPoint]
    rw [← hsum, mul_sum, mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    simp only [rowPart]
    ring
  · rw [ite_eq_right hτ]
    have hmτ : m < s.τ t := not_le.mp hτ
    have hlen : (bus.point.take m).length = m := by
      have := hb.point_length t
      simp only [List.length_take]
      omega
    have hwf : weightFactor bus.point (s.τ t) m X = 1 + bus.point.getD m 0 + X := by
      simp [weightFactor, hmτ]
    have heq : ∀ x, ∏ v ∈ range m, weightFactor bus.point (s.τ t) v ((boolPoint m x).getD v 0) =
        eqEval (bus.point.take m) (boolPoint m x) := fun x ↦ by
      rw [eqEval_eq_prod_range _ _ m hlen (LeanVM.Protocol.Whir.Complete.length_boolPoint m x)]
      refine prod_congr rfl fun v hv ↦ ?_
      have hv' := mem_range.mp hv
      simp only [weightFactor, show v < s.τ t by omega, ↓reduceIte, getD_take_of_lt _ hv']
    simp only [hwf, heq]
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    simp only [rowPart]
    ring

end

/-!
## The table phase, executable, against its specification

* `TInv pre st`: after the challenges `pre`, the state's weights are the products of the tables'
  weight factors at `pre` (`preWeight`), and each table's folded columns are the extensions of its
  columns with the coordinates above the free ones bound to `pre` (`foldHigh`).
* `tableRound_eq`: the round's message evaluates as the specification's running claim
  (`claimOf_snoc_split`, the active tables' rows as lines between the halves,
  `multilinearEval_line`).
* `corr_tableFast`: **the executable table phase makes the specification's moves**.
-/

section

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Complete Finset
open LeanVM.Protocol.EndToEnd (boolPoint)
open LeanVM.Protocol.EndToEnd.Complete (coeffsOf hSumcheck)
open LeanVM.Protocol.EndToEnd.Complete

/-! ### A bounded stateful sumcheck -/

/-- **The stateful sumcheck makes the specification's moves**, for at most `N` rounds: as
`corr_sumcheckBy_lt` (above), the invariant's round and fold facts needed only before the `N`-th
challenge; the challenges are as many as the rounds. -/
theorem corr_sumcheckBy_le {σ : Type} (count : ℕ) (hc : 1 ≤ count) (hc' : count ≤ 2 ^ 128)
    (claimOf : List E → E) (round : σ → List E) (fold : σ → E → σ) (Inv : List E → σ → Prop)
    (N : ℕ)
    (hround : ∀ pre st, Inv pre st → pre.length < N →
      (round st).length = count ∧ ∀ x, polyEval (round st) x = claimOf (pre ++ [x]))
    (hfold : ∀ pre st c, Inv pre st → pre.length < N → Inv (pre ++ [c]) (fold st c)) :
    ∀ (modes : List (Option E)) (pre : List E) (st : σ), Inv pre st →
      pre.length + modes.length ≤ N →
      Corr (fun a b ↦ a.1 = b.1 ∧ a.1.length = modes.length ∧ Inv (pre ++ a.1) a.2 ∧
          b.2 = claimOf (pre ++ b.1))
        (sumcheckBy round fold modes st) (hSumcheck count claimOf modes pre)
  | [], pre, st, h, _ => by
    show Corr _ (.ret ([], st)) (.ret ([], claimOf pre))
    exact ⟨rfl, rfl, by simpa using h, by simp⟩
  | mode :: modes, pre, st, h, hN => by
    have hlt : pre.length < N := by simp only [List.length_cons] at hN; omega
    obtain ⟨hlen, hev⟩ := hround pre st h hlt
    have hco : coeffsOf (count - 1) (fun x ↦ claimOf (pre ++ [x])) = round st :=
      coeffsOf_eq (by omega) (by omega) hev
    simp only [sumcheckBy, hSumcheck, hco, ← wire_eq, Script.bind_assoc', roundGrind_eq hlen]
    refine Corr.bind_same _ fun _ ↦ Corr.bind_same _ fun _ ↦ Corr.bind_same _ fun c ↦ ?_
    refine Corr.bind (fun a b hab ↦ ?_) _ _
      (corr_sumcheckBy_le count hc hc' claimOf round fold Inv N hround hfold modes (pre ++ [c])
        (fold st c) (hfold pre st c h hlt)
        (by simp only [List.length_append, List.length_cons, List.length_nil] at hN ⊢
            omega))
    obtain ⟨h1, h2, h3, h4⟩ := hab
    simp only [Corr, List.append_assoc, List.singleton_append] at h3 h4 ⊢
    exact ⟨by rw [h1], by simp [h2], h3, h4⟩

/-! ### The state's invariant -/

variable (prog : LeanIsaProgram) (s : Sizes) (q : LeanVM.Protocol.Column (leanIsaμ prog s))

/-- **The state's invariant** after the challenges `pre`. -/
def TInv (bus : BusResult) (pre : List E) (st : TableState) : Prop :=
  pre.length ≤ nRounds s ∧ st.free = nRounds s - pre.length ∧
  ∀ t : Fin 6, st.weights.getD t 0 = preWeight s bus t pre ∧
    (st.cols.getD t #[]).size = width (opIdx t) ∧
    ∀ i : Fin (width (opIdx t)),
      ((st.cols.getD t #[]).getD i #[]).size = 2 ^ min (s.τ t) st.free ∧
      ∀ p : List E, p.length = min (s.τ t) st.free →
        multilinearEval ((st.cols.getD t #[]).getD i #[]).toList p =
          multilinearEval (tableColList prog s q t i)
            (p ++ (pre.drop (nRounds s - s.τ t)).reverse)

/-- The point's coordinates a table of log-height `τ` reads, `X` binding coordinate `m`. -/
theorem take_point (pre : List E) (m τ n x : ℕ) (X : E) (hm : m < τ) (hτ : τ ≤ n)
    (hk : pre.length = n - m - 1) (hn : m < n) :
    (boolPoint m x ++ X :: pre.reverse).take τ =
      boolPoint m x ++ [X] ++ (pre.drop (n - τ)).reverse := by
  have hb := LeanVM.Protocol.Whir.Complete.length_boolPoint m x
  rw [List.take_append, List.take_of_length_le (by omega), hb,
    show τ - m = (τ - m - 1) + 1 by omega, List.take_succ_cons, List.take_reverse,
    show pre.length - (τ - m - 1) = n - τ by omega, List.append_assoc, List.singleton_append]

/-- An array read in range. -/
theorem getElem_eq_getD {α : Type} (a : Array α) (i : ℕ) (h : i < a.size) (d : α) :
    a[i] = a.getD i d := by
  simp [Array.getD_eq_getD_getElem?, h]

/-- An array's entries past its size are the default. -/
theorem getD_of_size_le {α : Type} (a : Array α) (i : ℕ) (d : α) (h : a.size ≤ i) :
    a.getD i d = d := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none h]
  rfl

/-- An honest evaluation of table `t` past its width is `0`. -/
theorem getD_evalsAt_of_le (t : Fin 6) (r : List E) (i : ℕ) (hi : width (opIdx t) ≤ i) :
    (evalsAt prog s q t r).getD i 0 = 0 :=
  List.getD_eq_default _ _ (by simp [evalsAt, hi])

/-- An honest evaluation of table `t` within its width. -/
theorem getD_evalsAt (t : Fin 6) (r : List E) (i : ℕ) (hi : i < width (opIdx t)) :
    (evalsAt prog s q t r).getD i 0 = multilinearEval (tableColList prog s q t ⟨i, hi⟩)
      (r.take (s.τ t)) := by
  rw [List.getD_eq_getElem _ _ (by simp [evalsAt, hi])]
  simp [evalsAt]

/-! ### The round -/

variable {prog s q}

/-- **The round's message** evaluates as the specification's running claim. -/
theorem tableRound_eq {bus : BusResult} (hb : BusGood prog s q bus) (cp fp : List E)
    (hcp : 11 ≤ cp.length) (logs : List ℕ) (hlogs : logs = tableLogs s)
    (terms : Array (List (List ℕ × E)))
    (hterms : ∀ t : Fin 6, terms.getD t [] = rowTerms cp fp bus.forms t) (sigma : Array E)
    (hsigma : ∀ t : Fin 6, s.τ t < nRounds s → sigma.getD t 0 = waitSum prog s q cp fp bus t)
    (pre : List E) (st : TableState) (hI : TInv prog s q bus pre st)
    (hk : pre.length < nRounds s) (X : E) :
    polyEval (tableRound bus.point logs terms sigma st) X =
      claimOf prog s q cp fp bus (pre ++ [X]) := by
  rw [polyEval_tableRound, claimOf_snoc_split prog s q hb cp fp pre hk X, Finset.sum_range]
  refine sum_congr rfl fun t _ ↦ ?_
  obtain ⟨_, hfree, hI⟩ := hI
  obtain ⟨hw, hsize, hcol⟩ := hI t
  have hm : st.free - 1 = nRounds s - pre.length - 1 := by omega
  have hl : logs.getD t 0 = s.τ t := by rw [hlogs, getD_tableLogs]
  rw [hm, hl, hw, hterms t]
  by_cases hτ : s.τ t ≤ nRounds s - pre.length - 1
  · rw [ite_eq_left hτ, polyEval_tablePoly_wait _ _ _ _ _ _ _ _ hτ, hsigma t (by omega)]
  · rw [ite_eq_right hτ, polyEval_tablePoly_active _ _ _ _ _ _ _ _ (by omega),
      polyEval_activePoly]
    refine congrArg (_ * ·) (congrArg (_ * ·) (sum_congr rfl fun x hx ↦ ?_))
    have hx' := mem_range.mp hx
    generalize hmd : nRounds s - pre.length - 1 = m at hτ hx' ⊢
    have hmτ : m < s.τ t := by omega
    have hτn := τ_le_nRounds s t
    have hlen : (bus.point.take m).length = m := by
      have := hb.point_length t
      simp only [List.length_take]
      omega
    rw [eqTable_getD (bus.point.take m) x (by rw [hlen]; exact hx'), hlen, eqEval_comm,
      polyEval_formPoly, rowPart,
      ← evaluate_rowTerms cp fp hcp bus t]
    refine congrArg (_ * ·) (congrArg (Form.evaluate _) (funext fun i ↦ ?_))
    by_cases hi : i < width (opIdx t)
    · rw [getD_evalsAt prog s q t _ i hi,
        take_point pre m (s.τ t) (nRounds s) x X hmτ hτn (by omega) (by omega),
        ← (hcol ⟨i, hi⟩).2 (boolPoint m x ++ [X])
          (by simp only [List.length_append, LeanVM.Protocol.Whir.Complete.length_boolPoint,
            List.length_singleton]; omega)]
      have hsz : ((st.cols.getD t #[]).getD i #[]).size = 2 ^ (m + 1) := by
        rw [(hcol ⟨i, hi⟩).1]; congr 1; omega
      rw [multilinearEval_line _ m hsz x hx' X]
      simp only [rowLine]
      ring
    · rw [getD_evalsAt_of_le prog s q t _ i (by omega)]
      simp only [rowLine, getD_of_size_le (st.cols.getD t #[]) i #[] (by omega)]
      simp

/-! ### The fold -/

theorem getD_map_lt {α β : Type} (f : α → β) (a : Array α) (i : ℕ) (d : α) (d' : β)
    (h : i < a.size) : (a.map f).getD i d' = f (a.getD i d) := by
  simp [Array.getD_eq_getD_getElem?, h]

/-- **The fold keeps the invariant.** -/
theorem tableFold_inv (bus : BusResult) (logs : List ℕ) (hlogs : logs = tableLogs s)
    (pre : List E) (st : TableState) (hI : TInv prog s q bus pre st)
    (hk : pre.length < nRounds s) (c : E) :
    TInv prog s q bus (pre ++ [c]) (tableFold bus.point logs st c) := by
  obtain ⟨_, hfree, hI⟩ := hI
  refine ⟨by simp only [List.length_append, List.length_singleton]; omega,
    by simp only [tableFold, List.length_append, List.length_singleton]; omega, fun t ↦ ?_⟩
  obtain ⟨hw, hsize, hcol⟩ := hI t
  have hl : logs.getD t 0 = s.τ t := by rw [hlogs, getD_tableLogs]
  have hcols : (tableFold bus.point logs st c).cols.getD t #[] =
      if st.free - 1 < s.τ t then (st.cols.getD t #[]).map (foldHigh c)
      else st.cols.getD t #[] := by
    simp only [tableFold]
    rw [ofFn_getD _ t t.isLt _]
    simp only [hl]
  have hws : (tableFold bus.point logs st c).weights.getD t 0 =
      st.weights.getD t 0 * tableFactor bus.point (s.τ t) (st.free - 1) c := by
    simp only [tableFold]
    rw [ofFn_getD _ t t.isLt _]
    simp only [hl]
  have hfree' : (tableFold bus.point logs st c).free = st.free - 1 := rfl
  have hτn := τ_le_nRounds s t
  refine ⟨?_, ?_, fun i ↦ ?_⟩
  · rw [hws, hw, preWeight, preWeight, List.length_append, List.length_singleton,
      prod_range_succ', List.reverse_append, List.reverse_singleton, List.singleton_append]
    have e1 : ∏ i ∈ range pre.length, weightFactor bus.point (s.τ t)
        (nRounds s - (pre.length + 1) + (i + 1)) ((c :: pre.reverse).getD (i + 1) 0) =
        ∏ i ∈ range pre.length, weightFactor bus.point (s.τ t) (nRounds s - pre.length + i)
          (pre.reverse.getD i 0) :=
      prod_congr rfl fun i _ ↦ by
        rw [List.getD_cons_succ, show nRounds s - (pre.length + 1) + (i + 1) =
          nRounds s - pre.length + i by omega]
    rw [e1, List.getD_cons_zero, show nRounds s - (pre.length + 1) + 0 = st.free - 1 by omega]
    rfl
  · rw [hcols]
    split
    · rw [Array.size_map, hsize]
    · exact hsize
  · have hci := hcol i
    rw [hfree', hcols]
    by_cases hact : st.free - 1 < s.τ t
    · rw [ite_eq_left hact, getD_map_lt (foldHigh c) (st.cols.getD t #[]) i #[] #[]
        (by rw [hsize]; exact i.isLt)]
      have hmin : min (s.τ t) st.free = st.free - 1 + 1 := by omega
      have hmin' : min (s.τ t) (st.free - 1) = st.free - 1 := by omega
      have hsz : ((st.cols.getD t #[]).getD i #[]).size = 2 ^ (st.free - 1 + 1) := by
        rw [hci.1, hmin]
      refine ⟨by rw [size_foldHigh, hsz, hmin', pow_succ]; omega, fun p hp ↦ ?_⟩
      rw [hmin'] at hp
      rw [multilinearEval_foldHigh c _ (st.free - 1) hsz p hp,
        hci.2 (p ++ [c]) (by simp only [List.length_append, List.length_singleton, hp]; omega),
        List.drop_append_of_le_length (l₁ := pre) (l₂ := [c]) (i := nRounds s - s.τ t)
          (by omega), List.reverse_append, List.reverse_singleton,
        List.append_assoc, List.singleton_append]
    · rw [ite_eq_right hact]
      have hmin : min (s.τ t) (st.free - 1) = min (s.τ t) st.free := by omega
      refine ⟨by rw [hmin]; exact hci.1, fun p hp ↦ ?_⟩
      rw [hmin] at hp
      rw [hci.2 p hp,
        List.drop_eq_nil_of_le (as := pre ++ [c]) (i := nRounds s - s.τ t)
          (by simp only [List.length_append, List.length_singleton]; omega),
        List.drop_eq_nil_of_le (as := pre) (i := nRounds s - s.τ t) (by omega)]

/-! ### The start and the end -/

/-- A table's column, lifted, read off the instance's columns. -/
theorem getD_tableInit (cols : Array (Array K))
    (hcols : ∀ c : Col, cols.getD (refCol c) #[] = ((inst prog s).column q c).values.toArray)
    (t : Fin 6) (i : Fin (width (opIdx t))) :
    ((tableInit cols).getD t #[]).getD i #[] =
      (((inst prog s).column q ⟨opIdx t, i⟩).values.toArray).map ofK := by
  have hwi : (i : ℕ) < (tables.getD t default).width := by rw [← width_opIdx]; exact i.isLt
  simp only [tableInit]
  rw [ofFn_getD _ t t.isLt _, ofFn_getD _ i hwi _]
  simp only
  rw [← refCol_opIdx t i, hcols]
  rfl

/-- A table's size, read off the instance's columns. -/
theorem size_tableInit (cols : Array (Array K)) (t : Fin 6) :
    ((tableInit cols).getD t #[]).size = width (opIdx t) := by
  simp only [tableInit]
  rw [ofFn_getD _ t t.isLt _, Array.size_ofFn, width_opIdx]

/-- **The start**: the tables' columns, lifted, weights one. -/
theorem tableInit_inv (cols : Array (Array K))
    (hcols : ∀ c : Col, cols.getD (refCol c) #[] = ((inst prog s).column q c).values.toArray)
    (bus : BusResult) :
    TInv prog s q bus [] ⟨tableInit cols, Array.replicate 6 1, nRounds s⟩ := by
  refine ⟨by simp, by simp, fun t ↦ ⟨?_, size_tableInit cols t, fun i ↦ ?_⟩⟩
  · simp [preWeight, Array.getD, t.isLt]
  · have hlist : (((inst prog s).column q ⟨opIdx t, i⟩).values.toArray.map ofK).toList =
        tableColList prog s q t i := by
      simp [tableColList, Vector.toList]
    have hmin : min (s.τ t) (nRounds s) = s.τ t := min_eq_left (τ_le_nRounds s t)
    dsimp only
    rw [getD_tableInit cols hcols t i, hmin]
    refine ⟨?_, fun p _ ↦ ?_⟩
    · rw [← Array.length_toList, hlist, length_tableColList]
    · rw [hlist]
      simp

/-- **The end**: once every coordinate is bound, each table's evaluations are the honest ones at
the point. -/
theorem finalEvals_eq (bus : BusResult) (pre : List E) (st : TableState)
    (hI : TInv prog s q bus pre st) (hlen : pre.length = nRounds s) (t : Fin 6) :
    finalEvals (st.cols.getD t #[]) = evalsAt prog s q t pre.reverse := by
  obtain ⟨_, hfree, hI⟩ := hI
  obtain ⟨_, hsize, hcol⟩ := hI t
  have hf : st.free = 0 := by omega
  apply List.ext_getElem
    (by rw [finalEvals, List.length_map, Array.length_toList, hsize]; simp [evalsAt])
  intro i h1 h2
  have hi : i < width (opIdx t) := by simpa [evalsAt] using h2
  have hc := (hcol ⟨i, hi⟩).2 [] (by simp [hf])
  simp only [finalEvals, List.getElem_map, Array.getElem_toList]
  rw [(List.getD_eq_getElem (evalsAt prog s q t pre.reverse) 0 h2).symm,
    getD_evalsAt prog s q t _ i hi, List.take_reverse,
    hlen, ← List.nil_append ((pre.drop (nRounds s - s.τ t)).reverse), ← hc]
  rw [getElem_eq_getD _ i _ #[]]
  simp only [multilinearEval, List.foldl_nil, List.headD_eq_getD, toList_getD]

/-! ### The phase -/

/-- The constraint powers have the eleven `JUMP` and `KECCAK` need. -/
theorem le_length_cpOf (xi : E) : 11 ≤ (cpOf xi).length := by
  simp only [cpOf, List.length_take, powers, length_powersFrom]
  have : (tables.map Table.nConstraints).sum = 11 := by decide +kernel
  omega

/-- The tables' batched polynomials. -/
theorem tableTermsOf_getD (xi : E) (bus : BusResult) (t : Fin 6) :
    (tableTermsOf xi bus).getD t [] = rowTerms (cpOf xi) (fpOf xi) bus.forms t := by
  rw [tableTermsOf, ofFn_getD _ t t.isLt _]
  rfl

/-- The waiting tables' sums. -/
theorem tableSigmas_getD (cols : Array (Array K))
    (hcols : ∀ c : Col, cols.getD (refCol c) #[] = ((inst prog s).column q c).values.toArray)
    {bus : BusResult} (hb : BusGood prog s q bus) (xi : E) (t : Fin 6) (ht : s.τ t < nRounds s) :
    (tableSigmas bus.point (tableLogs s) (tableTermsOf xi bus) (tableInit cols)).getD t 0 =
      waitSum prog s q (cpOf xi) (fpOf xi) bus t := by
  rw [tableSigmas, ofFn_getD _ t t.isLt _]
  simp only [getD_tableLogs, show (tableLogs s).foldl max 0 = nRounds s from rfl]
  rw [tableSigma, ite_eq_left ht]
  dsimp only
  rw [fold_add_eq_sum, waitSum, Finset.sum_range, tableTermsOf_getD xi bus t]
  have hlen : (bus.point.take (s.τ t)).length = s.τ t := by
    have := hb.point_length t
    simp only [List.length_take]
    omega
  refine sum_congr rfl fun y _ ↦ ?_
  rw [eqTable_getD (bus.point.take (s.τ t)) y (by rw [hlen]; exact y.isLt), hlen, eqEval_comm,
    rowPart, ← evaluate_rowTerms (cpOf xi) (fpOf xi) (le_length_cpOf xi) bus t]
  refine congrArg (_ * ·) (congrArg (Form.evaluate _) (funext fun i ↦ ?_))
  by_cases hi : i < width (opIdx t)
  · have hrow : (rowEvals prog s q t y).getD i 0 = ofK (rowCell prog s q t y ⟨i, hi⟩) := by
      unfold rowEvals
      rw [List.getD_eq_getElem _ _ (by simp [hi])]
      simp
    rw [getD_tableInit cols hcols t ⟨i, hi⟩,
      getD_map_lt ofK _ (↑y) 0 0 (by rw [Vector.size_toArray]; exact y.isLt), hrow, rowCell,
      ← getElem_eq_getD _ _ (by rw [Vector.size_toArray]; exact y.isLt)]
    rfl
  · rw [getD_of_size_le _ i #[] (by rw [size_tableInit]; omega)]
    have hrow : (rowEvals prog s q t y).getD i 0 = 0 := by
      unfold rowEvals
      exact List.getD_eq_default _ _ (by simp; omega)
    rw [hrow]
    simp

/-- The entries of a list the verifier reads, from column `k` on. -/
theorem map_filter_zipIdx_sent (op : ℕ) : ∀ (ev : List E) (k : ℕ),
    ((ev.zipIdx k).filter fun (_, l) ↦ sent op l).map (·.1) =
      sentVals op (List.range' k ev.length) ev
  | [], _ => rfl
  | x :: ev, k => by
    rw [List.zipIdx_cons, List.length_cons, List.range'_succ, List.filter_cons]
    by_cases h : sent op k
    · simp only [h, ↓reduceIte, List.map_cons, sentVals, map_filter_zipIdx_sent op ev (k + 1)]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, sentVals, map_filter_zipIdx_sent op ev (k + 1)]

/-- Table `t`'s evaluations the prover sends are those its row sends. -/
theorem sent_evalsAt (bus : BusResult) (r : List E) (t : ℕ) (ht : t < 6) :
    ((evalsAt prog s q ⟨t, ht⟩ r).zipIdx.filter fun (_, l) ↦ sent t l).map (·.1) =
      sentOf (tableRow prog s q bus r ⟨t, ht⟩) := by
  have hw : (evalsAt prog s q ⟨t, ht⟩ r).length = (tables.getD t default).width := by
    simp only [evalsAt, List.length_map, List.length_finRange]
    exact width_opIdx ⟨t, ht⟩
  have ho : (tables.getD t default).opcode = t := opcode_tables_getD ⟨t, ht⟩
  rw [sentOf, tableRow]
  dsimp only
  rw [ho, ← hw, List.range_eq_range', ← map_filter_zipIdx_sent]

/-- The evaluations sent at the end are the specification's. -/
theorem tableEvals_eq (bus : BusResult) (pre : List E) (st : TableState)
    (hI : TInv prog s q bus pre st) (hlen : pre.length = nRounds s) :
    tableEvals st = (pairsAt prog s q bus pre.reverse).flatMap sentOf := by
  have hfin : ∀ t (ht : t < 6), ((finalEvals (st.cols.getD t #[])).zipIdx.filter
      fun (_, l) ↦ sent t l).map (·.1) = sentOf (tableRow prog s q bus pre.reverse ⟨t, ht⟩) :=
    fun t ht ↦ by
      rw [finalEvals_eq bus pre st hI hlen ⟨t, ht⟩]
      exact sent_evalsAt bus _ t ht
  have hr : List.range 6 = [0, 1, 2, 3, 4, 5] := rfl
  rw [tableEvals, hr]
  simp only [List.flatMap_cons, List.flatMap_nil]
  rw [hfin 0 (by norm_num), hfin 1 (by norm_num), hfin 2 (by norm_num), hfin 3 (by norm_num),
    hfin 4 (by norm_num), hfin 5 (by norm_num)]
  rfl

/-- **The executable table phase makes the specification's moves**: from the instance's columns
(`cols`, by global column), the announced log-heights and a true bus result. -/
theorem corr_tableFast (cols : Array (Array K))
    (hcols : ∀ c : Col, cols.getD (refCol c) #[] = ((inst prog s).column q c).values.toArray)
    (logs : List ℕ) (hlogs : logs = tableLogs s) (bus : BusResult)
    (hb : BusGood prog s q bus) :
    Corr (fun _ _ ↦ True) (tableFast cols logs bus) (hTable prog s q bus) := by
  subst hlogs
  show Corr _ ((Script.grindBits (grindingBits (xiCount - 1))).bind fun _ ↦ Script.sampleE.bind fun xi ↦
      (sumcheckBy (tableRound bus.point (tableLogs s) (tableTermsOf xi bus)
          (tableSigmas bus.point (tableLogs s) (tableTermsOf xi bus) (tableInit cols)))
        (tableFold bus.point (tableLogs s)) (List.replicate (nRounds s) none)
        ⟨tableInit cols, Array.replicate 6 1, nRounds s⟩).bind fun r ↦
      Script.sendList (tableEvals r.2))
    ((Script.grindBits (grindingBits (xiCount - 1))).bind fun _ ↦ Script.sampleE.bind fun xi ↦
      (hSumcheck 4 (claimOf prog s q (cpOf xi) (fpOf xi) bus) (List.replicate (nRounds s) none)
        []).bind fun r ↦
      (Script.sendList ((pairsAt prog s q bus r.1.reverse).flatMap sentOf)).bind fun _ ↦
        .ret (bus.claims ++
          (termsPure (cpOf xi) (fpOf xi) r.1.reverse (pairsAt prog s q bus r.1.reverse) 0 0 []).2))
  have key : ∀ xi : E, Corr (fun _ _ ↦ True)
      ((sumcheckBy (tableRound bus.point (tableLogs s) (tableTermsOf xi bus)
          (tableSigmas bus.point (tableLogs s) (tableTermsOf xi bus) (tableInit cols)))
        (tableFold bus.point (tableLogs s)) (List.replicate (nRounds s) none)
        ⟨tableInit cols, Array.replicate 6 1, nRounds s⟩).bind fun r ↦
      Script.sendList (tableEvals r.2))
      ((hSumcheck 4 (claimOf prog s q (cpOf xi) (fpOf xi) bus) (List.replicate (nRounds s) none)
        []).bind fun r ↦
      (Script.sendList ((pairsAt prog s q bus r.1.reverse).flatMap sentOf)).bind fun _ ↦
        .ret (bus.claims ++
          (termsPure (cpOf xi) (fpOf xi) r.1.reverse (pairsAt prog s q bus r.1.reverse) 0 0
            []).2)) := by
    intro xi
    have h1 : (1 : ℕ) ≤ 4 := by norm_num
    have h2 : (4 : ℕ) ≤ 2 ^ 128 := by norm_num
    have hround : ∀ pre st, TInv prog s q bus pre st → pre.length < nRounds s →
        (tableRound bus.point (tableLogs s) (tableTermsOf xi bus)
          (tableSigmas bus.point (tableLogs s) (tableTermsOf xi bus) (tableInit cols)) st).length =
            4 ∧ ∀ x, polyEval (tableRound bus.point (tableLogs s) (tableTermsOf xi bus)
              (tableSigmas bus.point (tableLogs s) (tableTermsOf xi bus) (tableInit cols)) st) x =
                claimOf prog s q (cpOf xi) (fpOf xi) bus (pre ++ [x]) :=
      fun pre st hI hk ↦ ⟨length_tableRound _ _ _ _ _ (fun t ht term hterm ↦
        rowTerms_deg (cpOf xi) (fpOf xi) bus.forms t hb.forms_deg term
          (by rwa [tableTermsOf_getD xi bus ⟨t, ht⟩] at hterm)), fun x ↦ tableRound_eq hb (cpOf xi)
        (fpOf xi) (le_length_cpOf xi) (tableLogs s) rfl _ (tableTermsOf_getD xi bus) _
        (tableSigmas_getD cols hcols hb xi) pre st hI hk x⟩
    have hfold : ∀ pre st c, TInv prog s q bus pre st → pre.length < nRounds s →
        TInv prog s q bus (pre ++ [c]) (tableFold bus.point (tableLogs s) st c) :=
      fun pre st c hI hk ↦ tableFold_inv bus (tableLogs s) rfl pre st hI hk c
    have hinit := tableInit_inv cols hcols bus
    have hlen0 : ([] : List E).length + (List.replicate (nRounds s) (none : Option E)).length ≤
        nRounds s := by simp
    have hs := @corr_sumcheckBy_le TableState 4 h1 h2
      (claimOf prog s q (cpOf xi) (fpOf xi) bus)
      (tableRound bus.point (tableLogs s) (tableTermsOf xi bus)
        (tableSigmas bus.point (tableLogs s) (tableTermsOf xi bus) (tableInit cols)))
      (tableFold bus.point (tableLogs s)) (TInv prog s q bus) (nRounds s)
      hround hfold (List.replicate (nRounds s) none) []
      ⟨tableInit cols, Array.replicate 6 1, nRounds s⟩ hinit hlen0
    have hk : ∀ (a : List E × TableState) (b : List E × E),
        (a.1 = b.1 ∧ a.1.length = (List.replicate (nRounds s) (none : Option E)).length ∧
          TInv prog s q bus ([] ++ a.1) a.2 ∧
          b.2 = claimOf prog s q (cpOf xi) (fpOf xi) bus ([] ++ b.1)) →
        Corr (fun _ _ ↦ True)
          (Script.sendList (tableEvals a.2))
          ((Script.sendList ((pairsAt prog s q bus b.1.reverse).flatMap sentOf)).bind fun _ ↦
            .ret (bus.claims ++ (termsPure (cpOf xi) (fpOf xi) b.1.reverse
              (pairsAt prog s q bus b.1.reverse) 0 0 []).2)) := by
      intro a b hab
      obtain ⟨h1, h2, h3, -⟩ := hab
      rw [← h1]
      simp only [List.length_replicate] at h2
      simp only [List.nil_append] at h3
      have e : Script.sendList (tableEvals a.2) =
          (Script.sendList (tableEvals a.2)).bind Script.ret := (Script.bind_ret _).symm
      rw [e, tableEvals_eq bus a.1 a.2 h3 h2]
      exact Corr.bind_same _ fun _ ↦ trivial
    -- `nRounds s` made opaque: unifying the scripts must not evaluate the rounds' count
    generalize nRounds s = n at hs hk ⊢
    exact Corr.bind hk _ _ hs
  generalize nRounds s = n at key ⊢
  exact Corr.bind_same _ fun _ ↦ Corr.bind_same Script.sampleE key

end

/-!
## The weight table of the stack claims

`toList_basisTableA`: the executable `basisTableA μ scales claims` is the specification's
`basisTable μ scales (claims.map ClaimDesc.denote)`. On the cube, a column claim's weight
`eq(stackPoint, ·)` is the equality kernel of its point on its block of the stack and zero
elsewhere (`onStack_boolPoint`); the ring claim's weight `eqAbove · ringWeight` is
`Φ(eq(point, ·))` on the block of `q_keccak` and zero elsewhere (`ringSwitchClaim_boolPoint`,
from `ringWeight_eq_sum`, `eqAt_frob` and `ringPhi_eq_sum`); the out-of-domain claim's is the
equality kernel of its point on the whole stack. The scatter adds them in place
(`addSlice_spec`); a claim of another shape adds its weight's formula everywhere (`addFull`).
-/

namespace Enc

open LeanVM.Parameters LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Complete LeanVM.Protocol
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr Finset

/-! ### Scatter -/

theorem ite_T {α : Type} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by simp [h]

theorem ite_F {α : Type} {c : Prop} [Decidable c] (h : ¬c) (a b : α) :
    (if c then a else b) = b := by simp [h]

theorem getD_modify_E (a : Array E) (i j : ℕ) (f : E → E) (hj : j < a.size) :
    (a.modify i f).getD j 0 = if i = j then f (a.getD j 0) else a.getD j 0 := by
  have hj' : j < (a.modify i f).size := by simpa using hj
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj', Array.getElem?_eq_getElem hj,
    Option.getD_some, Array.getElem_modify]

theorem addSlice_spec (off : ℕ) (vals : Array E) (s : E) : ∀ (n : ℕ) (acc : Array E),
    (addSlice off vals s n acc).size = acc.size ∧
    ∀ y < acc.size, (addSlice off vals s n acc).getD y 0 =
      acc.getD y 0 + if off ≤ y ∧ y < off + n then s * vals.getD (y - off) 0 else 0
  | 0, acc => ⟨rfl, fun y _ ↦ by simp [addSlice]⟩
  | n + 1, acc => by
    obtain ⟨h1, h2⟩ := addSlice_spec off vals s n (acc.modify (off + n) (· + s * vals.getD n 0))
    refine ⟨by rw [addSlice, h1, Array.size_modify], fun y hy ↦ ?_⟩
    rw [addSlice, h2 y (by simpa using hy), getD_modify_E _ _ _ _ hy]
    by_cases hyn : off + n = y
    · subst hyn
      simp only [↓reduceIte, Nat.add_sub_cancel_left]
      rw [ite_F (by omega), ite_T (by omega)]
      ring
    · simp only [hyn, ↓reduceIte]
      congr 1
      by_cases hc : off ≤ y ∧ y < off + n
      · rw [ite_T hc, ite_T (by omega)]
      · rw [ite_F hc, ite_F (by omega)]

theorem cubePoint_eq (m y : ℕ) : cubePoint m y = boolPoint m y := rfl

theorem addFull_spec (μ : ℕ) (w : List E → E) (s : E) (acc : Array E) :
    (addFull μ w s acc).size = acc.size ∧
      ∀ y < acc.size, (addFull μ w s acc).getD y 0 = acc.getD y 0 + s * w (boolPoint μ y) :=
  ⟨by simp [addFull], fun y hy ↦ by rw [addFull, Array.getD_ofFn _ hy, cubePoint_eq]⟩

/-! ### The weights on the cube -/

theorem div_eq_iff_block {y v B : ℕ} :
    y / 2 ^ v = B ↔ B * 2 ^ v ≤ y ∧ y < B * 2 ^ v + 2 ^ v := by
  have hpos := Nat.two_pow_pos v
  constructor
  · rintro rfl
    refine ⟨Nat.div_mul_le_self y _, ?_⟩
    have := Nat.lt_div_mul_add hpos (a := y)
    linarith
  · rintro ⟨h1, h2⟩
    exact Nat.div_eq_of_lt_le h1 (by rw [Nat.add_one_mul]; exact h2)

theorem boolPoint_split {μ v : ℕ} (hv : v ≤ μ) (y : ℕ) :
    boolPoint μ y = boolPoint v (y % 2 ^ v) ++ boolPoint (μ - v) (y / 2 ^ v) := by
  have h := boolPoint_add v (μ - v) (y % 2 ^ v) (y / 2 ^ v) (Nat.mod_lt _ (Nat.two_pow_pos v))
  rwa [Nat.mod_add_div, Nat.add_sub_cancel' hv] at h

/-- The selector part: equality of the high bits of `y` with the block of `index`. -/
theorem eqEval_selector {μ v y : ℕ} (hv : v ≤ μ) (hy : y < 2 ^ μ) (index : ℕ) :
    eqEval (boolPoint (μ - v) (index / 2 ^ v)) (boolPoint (μ - v) (y / 2 ^ v)) =
      if y / 2 ^ v = index / 2 ^ v % 2 ^ (μ - v) then 1 else 0 := by
  have hpow : 2 ^ μ = 2 ^ (μ - v) * 2 ^ v := by rw [← pow_add, Nat.sub_add_cancel hv]
  have hyv : y / 2 ^ v < 2 ^ (μ - v) := Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hpow]; exact hy)
  rw [← Front.boolPoint_mod (μ - v) (index / 2 ^ v),
    Complete.eqEval_boolPoint_boolPoint _ _ _ (Nat.mod_lt _ (Nat.two_pow_pos _)) hyv]
  by_cases h : y / 2 ^ v = index / 2 ^ v % 2 ^ (μ - v)
  · simp [h]
  · simp [h, Ne.symm h]

/-- Entry `j` of the equality kernel is `eq(point, j)`. -/
theorem eqKernel_getD_eqAt (point : List E) {j : ℕ} (hj : j < 2 ^ point.length) :
    (eqKernel point).getD j 0 = eqAt point j := by
  rw [getD_eqKernel point j hj, eqEval_comm, Front.eqEval_boolPoint_eqAt]

/-- The block condition and the offset in the block. -/
theorem block_ite {μ v y : ℕ} (index : ℕ) (a : ℕ → E) :
    (if y / 2 ^ v = index / 2 ^ v % 2 ^ (μ - v) then a (y % 2 ^ v) else 0) =
      if blockOff μ v index ≤ y ∧ y < blockOff μ v index + 2 ^ v then
        a (y - blockOff μ v index) else 0 := by
  rw [blockOff]
  by_cases h : y / 2 ^ v = index / 2 ^ v % 2 ^ (μ - v)
  · rw [ite_T h, ite_T (div_eq_iff_block.mp h)]
    congr 1
    rw [← h, Nat.mod_def, mul_comm]
  · rw [ite_F h, ite_F (fun h' ↦ h (div_eq_iff_block.mpr h'))]

/-- **A column claim's weight on the cube**: the equality kernel of its point on its block. -/
theorem onStack_boolPoint {layout : Layout} {c : ColumnClaim} {μ y : ℕ}
    (hlen : c.point.length = (layout.placement c.column).variableCount)
    (hv : (layout.placement c.column).variableCount ≤ μ) (hμ : layout.stackLog = μ) (hy : y <
        2 ^ μ) :
    (c.stackClaim layout).1 (boolPoint μ y) =
      if blockOff μ (layout.placement c.column).variableCount (layout.placement
          c.column).index ≤ y ∧
          y < blockOff μ (layout.placement c.column).variableCount (layout.placement
              c.column).index +
            2 ^ (layout.placement c.column).variableCount then
        (eqKernel c.point).getD
          (y - blockOff μ (layout.placement c.column).variableCount (layout.placement
              c.column).index) 0
      else 0 := by
  set pl := layout.placement c.column with hpl
  rw [← block_ite pl.index (fun j ↦ (eqKernel c.point).getD j 0)]
  simp only [ColumnClaim.stackClaim, Placement.stackPoint_eq_drop, ← hpl, hμ,
    Front.selectorPoint_eq_boolPoint, Front.drop_boolPoint]
  rw [boolPoint_split hv y, eqEval_append _ _ _ _ (by rw [hlen, length_boolPoint]),
    eqEval_selector hv hy, eqKernel_getD_eqAt _ (by rw [hlen]; exact Nat.mod_lt _ (by positivity)),
    ← Front.eqEval_boolPoint_eqAt, hlen]
  split <;> simp

/-- `v ↦ v·v` repeated `n` times is `v^(2^n)`. -/
theorem repeat_sq (n : ℕ) (w : E) : Nat.repeat (fun v ↦ v * v) n w = w ^ 2 ^ n := by
  induction n with
  | zero => simp [Nat.repeat]
  | succ n ih => rw [Nat.repeat, ih, ← sq, ← pow_mul, pow_succ]

theorem foldl_phi (f : List E) (a w : E) :
    (f.foldl (fun (acc : E × E) fP ↦
      (acc.1 + fP * acc.2, Nat.repeat (fun v ↦ v * v) ringMapWidth acc.2)) (a, w)).1 =
      a + ∑ p ∈ range f.length, f.getD p 0 * w ^ 2 ^ (8 * p) := by
  induction f generalizing a w with
  | nil => simp
  | cons c f ih =>
    rw [List.foldl_cons, ih, List.length_cons, sum_range_succ', repeat_sq]
    simp only [ringMapWidth, List.getD_cons_succ, List.getD_cons_zero, mul_zero, pow_zero,
      pow_one]
    have h : ∀ p : ℕ, (w ^ 2 ^ 8) ^ 2 ^ (8 * p) = w ^ 2 ^ (8 * (p + 1)) := fun p ↦ by
      rw [← pow_mul, ← pow_add]; ring_nf
    simp only [h]
    ring

/-- **The prover's map is `Φ`**: `ringPhi f g v = Σ_k c_k v^(2^k)` with the verifier's
coefficients. -/
theorem ringPhi_eq_sum {f g : List E} (hf : f.length = 8) (hg : g.length = 8) (v : E) :
    ringPhi f g v = ∑ k ∈ range (ringCoefficients f g).length,
      (ringCoefficients f g).getD k 0 * v ^ 2 ^ k := by
  set F : Fin 8 → E := fun p ↦ f.getD p 0
  set G : Fin 8 → E := fun b ↦ g.getD b 0
  have hF : f = List.ofFn F := List.ext_getElem (by simp [hf]) fun i h1 _ ↦ by
    rw [List.getElem_ofFn]; exact (List.getD_eq_getElem _ _ h1).symm
  have hG : g = List.ofFn G := List.ext_getElem (by simp [hg]) fun i h1 _ ↦ by
    rw [List.getElem_ofFn]; exact (List.getD_eq_getElem _ _ h1).symm
  have hPhi : ringPhi f g v = Ring.frobPhi 8 F G v := by
    rw [ringPhi, foldl_phi, zero_add, Ring.frobPhi, hf, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [show (ringPsi v g : E) = Ring.ringPsi v g from rfl, hG, Ring.ringPsi_ofFn]
  rw [hPhi, Ring.frobPhi_eq_idxSum, Ring.idxSum_eq_sum_range, ← hF, ← hG,
    ← Ring.verifier_ringCoefficients]

/-- The ring's weight on a cube point of its own coordinates is `Φ(eq(point, ·))`. -/
theorem ringWeight_boolPoint {point f g : List E} {v : ℕ} (hlen : point.length = v)
    (hf : f.length = 8) (hg : g.length = 8) {j : ℕ} (hj : j < 2 ^ v) :
    ringWeight point (boolPoint v j) (ringCoefficients f g) =
      ringPhi f g ((eqKernel point).getD j 0) := by
  rw [Front.ringWeight_eq_sum, ringPhi_eq_sum hf hg, eqKernel_getD_eqAt _ (by rw [hlen]; exact hj)]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [Front.eqAt_frob, ← Front.eqEval_boolPoint_eqAt, List.length_map, hlen]

/-- **The ring claim's weight on the cube**: `Φ(eq(point, ·))` on the block of `q_keccak`. -/
theorem ringSwitchClaim_boolPoint {layout : Layout} {target : E} {point f g : List E} {μ y : ℕ}
    (hlen : point.length = (layout.placement qkeccak).variableCount)
    (hv : (layout.placement qkeccak).variableCount ≤ μ) (hf : f.length = 8) (hg : g.length = 8)
    (hy : y < 2 ^ μ) :
    (ringSwitchClaim layout target fun rPrime ↦ ringWeight point rPrime (ringCoefficients f g)).1
        (boolPoint μ y) =
      if blockOff μ (layout.placement qkeccak).variableCount (layout.placement qkeccak).index ≤ y ∧
          y < blockOff μ (layout.placement qkeccak).variableCount (layout.placement qkeccak).index +
            2 ^ (layout.placement qkeccak).variableCount then
        ringPhi f g ((eqKernel point).getD
          (y - blockOff μ (layout.placement qkeccak).variableCount (layout.placement
              qkeccak).index) 0)
      else 0 := by
  set pl := layout.placement qkeccak with hpl
  rw [← block_ite pl.index (fun j ↦ ringPhi f g ((eqKernel point).getD j 0))]
  simp only [ringSwitchClaim, Placement.eqAbove, ← hpl, length_boolPoint,
    Front.selectorPoint_eq_boolPoint, Nat.shiftRight_eq_div_pow, Front.drop_boolPoint]
  rw [eqEval_selector hv hy, Front.take_boolPoint μ _ y hv, ← Front.boolPoint_mod,
    ringWeight_boolPoint hlen hf hg (Nat.mod_lt _ (by positivity))]
  split <;> simp

/-! ### The scatter -/

theorem addClaim_spec {μ : ℕ} (s : E) (d : ClaimDesc) (acc : Array E) (hs : acc.size = 2 ^ μ) :
    (addClaim μ acc s d).size = 2 ^ μ ∧
      ∀ y < 2 ^ μ, (addClaim μ acc s d).getD y 0 = acc.getD y 0 + s * d.denote.1 (boolPoint μ y) := by
  cases d with
  | column layout c =>
    simp only [addClaim]
    split
    · rename_i h
      obtain ⟨hlen, hv, hμ⟩ := h
      obtain ⟨h1, h2⟩ := addSlice_spec (blockOff μ (layout.placement c.column).variableCount
        (layout.placement c.column).index) (eqTable c.point) s (eqTable c.point).size acc
      refine ⟨by rw [h1, hs], fun y hy ↦ ?_⟩
      rw [h2 y (by rw [hs]; exact hy), ClaimDesc.denote,
        show (fun x ↦ eqEval ((layout.placement c.column).stackPoint c.point layout.stackLog) x,
          c.value).1 (boolPoint μ y) = (c.stackClaim layout).1 (boolPoint μ y) from rfl,
        onStack_boolPoint hlen hv hμ hy,
        size_eqTable, hlen, mul_ite, mul_zero, getD_eqTable_eqKernel]
    · obtain ⟨h1, h2⟩ := addFull_spec μ (ClaimDesc.column layout c).denote.1 s acc
      exact ⟨by rw [h1, hs], fun y hy ↦ h2 y (by rw [hs]; exact hy)⟩
  | ring layout target point f g =>
    simp only [addClaim]
    split
    · rename_i h
      obtain ⟨hlen, hv, hf, hg⟩ := h
      obtain ⟨h1, h2⟩ := addSlice_spec (blockOff μ (layout.placement qkeccak).variableCount
        (layout.placement qkeccak).index) ((eqTable point).map (ringPhi f g)) s
        ((eqTable point).map (ringPhi f g)).size acc
      refine ⟨by rw [h1, hs], fun y hy ↦ ?_⟩
      rw [h2 y (by rw [hs]; exact hy), ClaimDesc.denote,
        ringSwitchClaim_boolPoint hlen hv hf hg hy, Array.size_map, size_eqTable, hlen,
        mul_ite, mul_zero]
      split_ifs with hb
      · rw [getD_map_of_lt _ _ _ 0 _ (by rw [size_eqTable, hlen]; omega), getD_eqTable_eqKernel]
      · rfl
    · obtain ⟨h1, h2⟩ := addFull_spec μ (ClaimDesc.ring layout target point f g).denote.1 s acc
      exact ⟨by rw [h1, hs], fun y hy ↦ h2 y (by rw [hs]; exact hy)⟩
  | ood z value =>
    simp only [addClaim]
    split
    · rename_i hz
      obtain ⟨h1, h2⟩ := addSlice_spec 0 (eqTable z) s (eqTable z).size acc
      refine ⟨by rw [h1, hs], fun y hy ↦ ?_⟩
      have hy' : y < (eqTable z).size := by rw [size_eqTable, hz]; exact hy
      rw [h2 y (by rw [hs]; exact hy), ite_T ⟨Nat.zero_le _, by omega⟩, Nat.sub_zero,
        getD_eqTable_eqKernel, Complete.getD_eqKernel _ _ (by rw [hz]; exact hy), hz]
      simp only [ClaimDesc.denote]
      rw [eqEval_comm]
    · obtain ⟨h1, h2⟩ := addFull_spec μ (ClaimDesc.ood z value).denote.1 s acc
      exact ⟨by rw [h1, hs], fun y hy ↦ h2 y (by rw [hs]; exact hy)⟩

theorem basisNat_aux (μ : ℕ) : ∀ (L : List (E × ClaimDesc)) (acc : Array E), acc.size = 2 ^ μ →
    (L.foldl (fun acc sd ↦ addClaim μ acc sd.1 sd.2) acc).size = 2 ^ μ ∧
      ∀ y < 2 ^ μ, (L.foldl (fun acc sd ↦ addClaim μ acc sd.1 sd.2) acc).getD y 0 =
        acc.getD y 0 + (L.map fun sd ↦ sd.1 * sd.2.denote.1 (boolPoint μ y)).sum
  | [], acc, hs => ⟨hs, fun y _ ↦ by simp⟩
  | sd :: L, acc, hs => by
    obtain ⟨h1, h2⟩ := addClaim_spec sd.1 sd.2 acc hs
    obtain ⟨h3, h4⟩ := basisNat_aux μ L _ h1
    refine ⟨h3, fun y hy ↦ ?_⟩
    rw [List.foldl_cons, h4 y hy, h2 y hy, List.map_cons, List.sum_cons, add_assoc]

theorem dot_map_eq_sum : ∀ (scales : List E) (claims : List ClaimDesc) (f : ClaimDesc → E),
    dot scales (claims.map f) = ((List.zip scales claims).map fun sd ↦ sd.1 * f sd.2).sum
  | [], _, _ => by simp [dot]
  | _ :: _, [], _ => by simp [dot]
  | a :: scales, c :: claims, f => by
    rw [List.map_cons, dot_cons, dot_map_eq_sum scales claims f]
    simp

/-- The batched weight on the cube, by scatter. -/
theorem basisNat_getD (μ : ℕ) (scales : List E) (claims : List ClaimDesc) {y : ℕ}
    (hy : y < 2 ^ μ) :
    (basisNat μ scales claims).getD y 0 =
      batchedBasis scales (claims.map ClaimDesc.denote) (boolPoint μ y) := by
  obtain ⟨_, h⟩ := basisNat_aux μ (List.zip scales claims) (Array.replicate (2 ^ μ) 0) (by simp)
  rw [basisNat, h y hy, batchedBasis, List.map_map, dot_map_eq_sum]
  simp [hy]

/-- **The weight table of the starting claim**, by scatter, is the specification's. -/
theorem toList_basisTableA (μ : ℕ) (scales : List E) (claims : List ClaimDesc) :
    (basisTableA μ scales claims).toList = basisTable μ scales (claims.map ClaimDesc.denote) := by
  have hsz : (basisTableA μ scales claims).size = 2 ^ μ := by
    unfold basisTableA; split <;> simp
  refine list_ext_getD (by simp [hsz, basisTable]) fun i hi ↦ ?_
  have hi' : i < 2 ^ μ := by simpa [hsz] using hi
  rw [toList_getD_E, basisTable, getD_tableOf _ _ _ hi', basisTableA]
  split
  · rename_i h6
    rw [Array.getD_ofFn _ hi']
    simp only
    obtain ⟨n, rfl⟩ : ∃ n, μ = 6 + n := ⟨μ - 6, by omega⟩
    rw [show (6 + n - 6) = n by omega]
    have hy : i / 2 ^ 6 + 2 ^ n * (i % 2 ^ 6) < 2 ^ (6 + n) := by
      have := rotIndex_lt (k := 6) (n := n) hi'
      rwa [rotIndex, Nat.add_comm n 6] at this
    rw [basisNat_getD _ _ _ hy]
    have hb := boolPoint_rotIndex 6 n i hi'
    rw [Nat.add_comm n 6] at hb
    rw [← hb]
    rfl
  · rw [Array.getD_ofFn _ hi']
    simp only [cubePoint_eq, batchedBasis, List.map_map]
    rfl

end Enc

/-!
## The opening

`corr_openingFast`: the executable opening on claim descriptions,
`openingFast μ R q.values.toArray claims`, is the specification's
`honestOpening μ R q (claims.map ClaimDesc.denote)` (`openingFast_eq`): both run the statement's
levels `levelsA`, from the same stack table (`toList_stackTableA`) and the same weight table
(`toList_basisTableA`), so it makes the same moves.
-/

section

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Complete LeanVM.Protocol.EndToEnd
open LeanVM.Prover.Enc

/-- **The executable opening is the specification's.** -/
theorem openingFast_eq {μ : ℕ} (R : ℕ) (q : Column μ) (claims : List ClaimDesc) :
    openingFast μ R q.values.toArray claims = honestOpening μ R q (claims.map ClaimDesc.denote) := by
  have h1 : stackTableA μ q.values.toArray = (stackTable μ q).toArray := by
    rw [← toList_stackTableA q, Array.toArray_toList]
  have h2 : ∀ scales, basisTableA μ scales claims =
      (basisTable μ scales (claims.map ClaimDesc.denote)).toArray := fun scales ↦ by
    rw [← toList_basisTableA μ scales claims, Array.toArray_toList]
  simp only [openingFast, honestOpening, List.length_map, h1, h2]
  rfl

/-- **The executable opening makes the specification's moves.** -/
theorem corr_openingFast {μ : ℕ} (R : ℕ) (q : Column μ) (claims : List ClaimDesc) :
    Corr (fun _ _ ↦ True) (openingFast μ R q.values.toArray claims)
      (honestOpening μ R q (claims.map ClaimDesc.denote)) := by
  rw [openingFast_eq]
  exact Corr.mono (fun _ _ _ ↦ trivial) _ _ (Corr.refl _)

end

/-!
## The Keccak phase

`corr_keccakPhase`: on a stack satisfying `M3Holds`, given the instance's columns as arrays
indexed by the verifier's column numbers (`cols`, the witness's), and claims whose virtual claims'
point is the `KECCAK` table's evaluations' (`evaluations`), of its `τ` coordinates, the executable
phase `keccakPhaseProve (s.τ 5) cols evaluations` makes the moves of `hKeccakPhase prog s q claims`.
The table's output and input-word columns hold the honest words on the steps (`outWordsOf_cols`,
`inWordsOf_cols`), all the shift sumcheck reads (`hShift_congr`); `q_keccak`'s column of `cols`
agrees with the honest stack's `q_keccak` words (`qkH`) on its `2^(τ + 6)` words
(`colAgree_qk`).

The shift's prover is `Keccak/Shift.lean` (`corr_shift`), the reduction's `Keccak/Reduction.lean`
(`corr_keccak`).
-/

namespace KeccakGkr

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.EndToEnd.Complete

variable (prog : LeanIsaProgram) (s : Sizes) (q : Column (leanIsaμ prog s))

theorem tau_sub_add : s.τ 5 - 4 + 4 = s.τ 5 := by
  have := s.minSteps_le
  simp only [keccakMinStepsLog] at this
  omega

/-- **`q_keccak`'s column of the witness's arrays is the honest stack's `q_keccak`**, on its
words. -/
theorem colAgree_qk (cols : Array (Array K))
    (hcols : ∀ c : Col, cols.getD (refCol c) #[] = ((inst prog s).column q c).values.toArray) :
    ColAgree (s.τ 5 - 4) (fun n ↦ (cols.getD qkeccak #[]).getD n 0) (qkH prog s q) := by
  intro n hn
  have hn' : n < 2 ^ (s.τ 5 + 6) := by
    have e : s.τ 5 - 4 + 10 = s.τ 5 + 6 := by have := tau_sub_add s; omega
    rwa [e] at hn
  have h := keccakCol_getD prog s (fromI prog s q) hn'
  rw [toI_fromI, qkOf_fromI] at h
  rw [← h, ← refCol_keccakCol, hcols keccakCol]
  unfold Vector.getD
  rfl

/-- The honest shift sumcheck reads the output and input words only on the steps. -/
theorem hShift_congr (n : ℕ) (O O' I I' : ℕ → ℕ → K) (tau : List E)
    (hO : ∀ x < 2 ^ n, ∀ w < 35, O x w = O' x w) (hI : ∀ x < 2 ^ n, ∀ v < 39, I x v = I' x v) :
    hShift n O I tau = hShift n O' I' tau := by
  have hon : ∀ e, ∀ x < 2 ^ n, shiftO O I e x = shiftO O' I' e x := by
    intro e x hx
    unfold shiftO
    have h1 : ∑ w ∈ Finset.range keccakOutputWords, e.getD w 0 * ofK (O x w) =
        ∑ w ∈ Finset.range keccakOutputWords, e.getD w 0 * ofK (O' x w) :=
      Finset.sum_congr rfl fun w hw ↦ by rw [hO x hx w (Finset.mem_range.1 hw)]
    have h2 : ∑ v ∈ Finset.range keccakInputWords, e.getD (shiftInputBase + v) 0 * ofK (I x v) =
        ∑ v ∈ Finset.range keccakInputWords, e.getD (shiftInputBase + v) 0 * ofK (I' x v) :=
      Finset.sum_congr rfl fun v hv ↦ by rw [hI x hx v (Finset.mem_range.1 hv)]
    rw [h1, h2]
  have hpn : ∀ e, ∀ x < 2 ^ n, shiftP O e x = shiftP O' e x := by
    intro e x hx
    unfold shiftP
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [hO x hx (keccakPrevWords.getD p 0) (Arithmetization.keccakPrevWords_getD_lt p)]
  have hphi : ∀ e, shiftPhi n O I tau e = shiftPhi n O' I' tau e := by
    intro e
    funext pt
    unfold shiftPhi
    have h1 : ∑ x ∈ Finset.range (2 ^ n), eqAt pt x * shiftO O I e x =
        ∑ x ∈ Finset.range (2 ^ n), eqAt pt x * shiftO O' I' e x :=
      Finset.sum_congr rfl fun x hx ↦ by rw [hon e x (Finset.mem_range.1 hx)]
    have h2 : ∑ x ∈ Finset.range (2 ^ n), eqAt pt x * shiftP O e x =
        ∑ x ∈ Finset.range (2 ^ n), eqAt pt x * shiftP O' e x :=
      Finset.sum_congr rfl fun x hx ↦ by rw [hpn e x (Finset.mem_range.1 hx)]
    rw [h1, h2]
  have hF : ∀ e, shiftF n O I tau e = shiftF n O' I' tau e := by
    intro e
    funext acc
    unfold shiftF
    rw [hphi e]
  have hS : ∀ a pt, inputShare n I a pt = inputShare n I' a pt := by
    intro a pt
    unfold inputShare stepMle
    refine Finset.sum_congr rfl fun v hv ↦ congrArg (_ * ·) (Finset.sum_congr rfl fun x hx ↦ ?_)
    beta_reduce
    rw [hI x (Finset.mem_range.1 hx) v (Finset.mem_range.1 hv)]
  unfold hShift
  simp only [hF, hS]

/-- The `KECCAK` table's first global column. -/
theorem keccakBase : globalColumnBases.getD opKeccak 0 = 66 := by decide +kernel

/-- **The `KECCAK` table's output columns hold the honest output words** on the steps. -/
theorem outWordsOf_cols (cols : Array (Array K))
    (hcols : ∀ c : Col, cols.getD (refCol c) #[] = ((inst prog s).column q c).values.toArray)
    {x w : ℕ} (hx : x < 2 ^ s.τ 5) (hw : w < 35) :
    outWordsOf ((List.range keccakOutputWords).map fun w ↦
        cols.getD (globalColumnBases.getD opKeccak 0 + keccakOut + w) #[]) x w =
      outH prog s q x w := by
  have h35 : keccakOutputWords = 35 := by decide
  unfold outWordsOf
  rw [List.getD_eq_getElem _ _ (by simpa [h35] using hw), List.getElem_map, List.getElem_range]
  have hb : globalColumnBases.getD opKeccak 0 + keccakOut + w =
      refCol (derivedCol ⟨w, by omega⟩) := by
    rw [refCol_derivedCol, Claims.keccakVirtual_cols.1, keccakBase]
  have h := derived_getD prog s (fromI prog s q) ⟨w, by omega⟩ hx
  rw [toI_fromI] at h
  have hc : virtCell prog s (fromI prog s q) w x = outH prog s q x w := by
    simp only [virtCell, hw, ↓reduceIte, outQ, qkOf_fromI]
    rfl
  rw [hb, hcols, ← hc, ← h]
  unfold Vector.getD
  rfl

/-- **The `KECCAK` table's input-word columns hold the honest input words** on the steps. -/
theorem inWordsOf_cols (cols : Array (Array K))
    (hcols : ∀ c : Col, cols.getD (refCol c) #[] = ((inst prog s).column q c).values.toArray)
    {x v : ℕ} (hx : x < 2 ^ s.τ 5) (hv : v < 39) :
    outWordsOf ((List.range keccakInputWords).map fun v ↦
        cols.getD (globalColumnBases.getD opKeccak 0 + keccakInw + v) #[]) x v =
      inH prog s q x v := by
  have h39 : keccakInputWords = 39 := by decide
  unfold outWordsOf
  rw [List.getD_eq_getElem _ _ (by simpa [h39] using hv), List.getElem_map, List.getElem_range]
  have hb : globalColumnBases.getD opKeccak 0 + keccakInw + v =
      refCol (derivedCol ⟨65 + v, by omega⟩) := by
    rw [refCol_derivedCol, Claims.keccakVirtual_cols.2.2, keccakBase]
    dsimp only
    omega
  have h := derived_getD prog s (fromI prog s q) ⟨65 + v, by omega⟩ hx
  rw [toI_fromI] at h
  have hc : virtCell prog s (fromI prog s q) (65 + v) x = inH prog s q x v := by
    simp only [virtCell, show ¬ 65 + v < 35 by omega, show ¬ 65 + v < 64 by omega,
      show ¬ 65 + v = 64 by omega, ↓reduceIte, Nat.add_sub_cancel_left, qkOf_fromI]
    rfl
  rw [hb, hcols, ← hc, ← h]
  unfold Vector.getD
  rfl

/-- A derived column of the arrays has the table's height. -/
theorem size_derived_cols (cols : Array (Array K))
    (hcols : ∀ c : Col, cols.getD (refCol c) #[] = ((inst prog s).column q c).values.toArray)
    (k : ℕ) (hk : k < 104) :
    (cols.getD (globalColumnBases.getD opKeccak 0 + keccakOut + k) #[]).size = 2 ^ s.τ 5 := by
  have hb : globalColumnBases.getD opKeccak 0 + keccakOut + k = refCol (derivedCol ⟨k, hk⟩) := by
    rw [refCol_derivedCol, Claims.keccakVirtual_cols.1, keccakBase]
  rw [hb, hcols, Vector.size_toArray]
  rfl

/-- **The executable Keccak phase makes the moves of `hKeccakPhase`**, on claims whose virtual
claims' point is the `KECCAK` table's evaluations' point. -/
theorem corr_keccakPhase (cols : Array (Array K))
    (hcols : ∀ c : Col, cols.getD (refCol c) #[] = ((inst prog s).column q c).values.toArray)
    (claims : List ColumnClaim) (evaluations : List (List E × List E))
    (hpt : ((EndToEnd.Complete.virtOf claims).headD default).point =
      (evaluations.getD opKeccak ([], [])).1)
    (hlen : (evaluations.getD opKeccak ([], [])).1.length = s.τ 5) :
    Corr (fun _ _ ↦ True) (keccakPhaseProve (s.τ 5) cols evaluations)
      (hKeccakPhase prog s q claims) := by
  unfold keccakPhaseProve hKeccakPhase
  dsimp only
  rw [Script.ret_bind, hpt]
  generalize (evaluations.getD opKeccak ([], [])).1 = tau at hlen ⊢
  have h35 : keccakOutputWords = 35 := by decide
  have h39 : keccakInputWords = 39 := by decide
  have hw41 : keccakInw = keccakOut + 65 := by decide +kernel
  have hout : ((List.range keccakOutputWords).map fun w ↦
      cols.getD (globalColumnBases.getD opKeccak 0 + keccakOut + w) #[]).length =
        keccakOutputWords := by simp
  have hin : ((List.range keccakInputWords).map fun v ↦
      cols.getD (globalColumnBases.getD opKeccak 0 + keccakInw + v) #[]).length =
        keccakInputWords := by simp
  have hsz : ∀ w < keccakOutputWords, (((List.range keccakOutputWords).map fun w ↦
      cols.getD (globalColumnBases.getD opKeccak 0 + keccakOut + w) #[]).getD w #[]).size =
        2 ^ tau.length := fun w hw ↦ by
    rw [List.getD_eq_getElem _ _ (by simpa using hw), List.getElem_map, List.getElem_range, hlen]
    exact size_derived_cols prog s q cols hcols w (by rw [h35] at hw; omega)
  have hszi : ∀ v < keccakInputWords, (((List.range keccakInputWords).map fun v ↦
      cols.getD (globalColumnBases.getD opKeccak 0 + keccakInw + v) #[]).getD v #[]).size =
        2 ^ tau.length := fun v hv ↦ by
    rw [List.getD_eq_getElem _ _ (by simpa using hv), List.getElem_map, List.getElem_range, hlen,
      hw41, show globalColumnBases.getD opKeccak 0 + (keccakOut + 65) + v =
        globalColumnBases.getD opKeccak 0 + keccakOut + (65 + v) by omega]
    exact size_derived_cols prog s q cols hcols _ (by rw [h39] at hv; omega)
  rw [show hShift (s.τ 5) (outH prog s q) (inH prog s q) tau = hShift tau.length
      (outWordsOf ((List.range keccakOutputWords).map fun w ↦
        cols.getD (globalColumnBases.getD opKeccak 0 + keccakOut + w) #[]))
      (outWordsOf ((List.range keccakInputWords).map fun v ↦
        cols.getD (globalColumnBases.getD opKeccak 0 + keccakInw + v) #[])) tau by
    rw [hlen]
    exact hShift_congr _ _ _ _ _ _
      (fun x hx w hw ↦ (outWordsOf_cols prog s q cols hcols hx hw).symm)
      (fun x hx v hv ↦ (inWordsOf_cols prog s q cols hcols hx hv).symm)]
  refine Corr.bind (fun r r' h ↦ ?_) _ _ (corr_shift tau _ _ hout hin hsz hszi)
  obtain ⟨rfl, hr, hw⟩ := h
  rw [← Script.bind_ret (keccakProve _ _ _ _ _)]
  exact Corr.bind (fun _ _ _ ↦ trivial) _ _ (corr_keccak (colAgree_qk prog s q cols hcols)
    (by rw [hr, hlen, tau_sub_add]) _ _ hw)

end KeccakGkr

/-!
## The honest prover is the specification at the execution's witness

* `corr_honestScript`: at a valid execution, its `KECCAK` table exactly its run's, within the cap
  and a valid rate, the honest script
  (`LeanVM.Prover.honestScript`) of the execution's witness (`witness?`) makes the moves of the
  specification's honest script `honestProver prog s ρ q (leanVmPhases prog s q)` at the
  witness `skelWitness prog input t.image t.runSkels`, its sizes and its stack: the announcement,
  the stack's commitment (`stackWordFast_eq`), its out-of-domain sample (`corr_oodFast`: the
  stack's extension off its array, `mleK_stack`), the bus (`corr_busFast`), the table sumcheck
  (`corr_tableFast`, which needs the bus's result true: `BusGood`), the public input, the Keccak
  phase (`corr_keccakPhase`, which needs the virtual claims' point of the table's height), ring
  switching (`corr_ringFast`) and the opening (`corr_openingFast`). Each of the first four runs
  beside the verifier's phase (`Script.alongside`), whose result the specification's phase
  returns too, by its simulation (`corr_alongside`: the `Phases.Honest` facts, the bus's and the
  table's through the claim-list form, `follows_of_bind_ret`).
-/

section

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete
open LeanVM.Protocol.Whir.Complete
open Air.Flat (EnsembleWitness)
open OracleComp

/-! ### Scripts: associativity, results -/

namespace Script

variable {α β γ : Type}

theorem AllRet.mono {P Q : α → Prop} (hPQ : ∀ a, P a → Q a) :
    ∀ H : Script α, Script.AllRet P H → Script.AllRet Q H
  | .ret a, h => hPQ a h
  | .send _ k, h => AllRet.mono hPQ k h
  | .sample k, h => fun c ↦ AllRet.mono hPQ (k c) (h c)
  | .grind _ k, h => AllRet.mono hPQ k h
  | .commit _ k, h => AllRet.mono hPQ k h
  | .query k, h => fun rows ↦ AllRet.mono hPQ (k rows) (h rows)

end Script

/-- A script with no opening. -/
def Script.NoQuery {α : Type} : Script α → Prop
  | .ret _ => True
  | .send _ k => Script.NoQuery k
  | .sample k => ∀ c, Script.NoQuery (k c)
  | .grind _ k => Script.NoQuery k
  | .commit _ k => Script.NoQuery k
  | .query _ => False

theorem Script.NoQuery.bind {α β : Type} {f : α → Script β} (hk : ∀ a, Script.NoQuery (f a)) :
    ∀ H : Script α, Script.NoQuery H → Script.NoQuery (H.bind f)
  | .ret a, _ => hk a
  | .send _ k, h => Script.NoQuery.bind hk k h
  | .sample k, h => fun c ↦ Script.NoQuery.bind hk (k c) (h c)
  | .grind _ k, h => Script.NoQuery.bind hk k h
  | .commit _ k, h => Script.NoQuery.bind hk k h
  | .query _, h => h.elim

theorem noQuery_sendList : ∀ xs : List E, Script.NoQuery (Script.sendList xs)
  | [] => trivial
  | _ :: xs => noQuery_sendList xs

theorem noQuery_sampleE_bind {β : Type} {f : E → Script β} (h : ∀ c, Script.NoQuery (f c)) :
    Script.NoQuery (Script.sampleE.bind f) := h

theorem noQuery_sampleN : ∀ n : ℕ, Script.NoQuery (Script.sampleN n)
  | 0 => trivial
  | n + 1 => by
    show Script.NoQuery (Script.sampleE.bind fun x ↦
      (Script.sampleN n).bind fun xs ↦ Script.ret (x :: xs))
    exact noQuery_sampleE_bind fun _ ↦ Script.NoQuery.bind (fun _ ↦ trivial) _ (noQuery_sampleN n)

section NoQueryScripts

theorem nq_bind {α β : Type} {H : Script α} {f : α → Script β} (h : Script.NoQuery H)
    (hk : ∀ a, Script.NoQuery (f a)) : Script.NoQuery (H.bind f) :=
  Script.NoQuery.bind hk H h

theorem nq_ret {α : Type} (a : α) : Script.NoQuery (Script.ret a) := trivial

theorem nq_sendE (x : E) : Script.NoQuery (Script.sendE x) := trivial

theorem nq_sampleE : Script.NoQuery Script.sampleE := fun _ ↦ trivial

theorem nq_grindBits (b : ℕ) : Script.NoQuery (Script.grindBits b) := by
  unfold Script.grindBits
  split <;> trivial

theorem nq_grindSample (b : ℕ) : Script.NoQuery (Script.grindSample b) := by
  unfold Script.grindSample Script.sampleE
  split <;> exact fun _ ↦ trivial

/-- One step of a script of sends, grinds and challenges: a primitive, or split a `bind`. -/
macro "nqstep" : tactic => `(tactic| first
  | exact nq_ret _ | exact noQuery_sendList _ | exact nq_sendE _ | exact nq_grindBits _
  | exact nq_grindSample _ | exact nq_sampleE | exact noQuery_sampleN _
  | refine nq_bind ?_ fun _ ↦ ?_)

/- The scripts are kept folded: a failed match must not evaluate a grind's bits or a sumcheck's
rounds. -/
attribute [local irreducible] Script.bind Script.grindBits Script.grindSample Script.sendList
  Script.sampleN Script.sendE Script.sampleE

theorem noQuery_hSumcheck (count : ℕ) (claimOf : List E → E) :
    ∀ (modes : List (Option E)) (pre : List E), Script.NoQuery (hSumcheck count claimOf modes pre)
  | [], _ => trivial
  | _ :: modes, pre => by
    simp only [hSumcheck]
    exact nq_bind (nq_bind (noQuery_sendList _) fun _ ↦ nq_grindBits _) fun _ ↦
      nq_bind nq_sampleE fun c ↦ nq_bind (noQuery_hSumcheck count claimOf modes (pre ++ [c]))
        fun _ ↦ nq_ret _

attribute [local irreducible] hSumcheck

theorem noQuery_hStep (L₀ L₁ L₂ : List E) (k step : ℕ) (last : Bool) (s : GkrState) :
    Script.NoQuery (hStep L₀ L₁ L₂ k step last s) := by
  unfold hStep
  repeat' (first | exact noQuery_hSumcheck _ _ _ _ | nqstep)

attribute [local irreducible] hStep

theorem noQuery_hLayers (L₀ L₁ L₂ : List E) :
    ∀ (n : ℕ) (s : GkrState), Script.NoQuery (hLayers L₀ L₁ L₂ n s)
  | 0, _ => trivial
  | 1, s => by
    simp only [hLayers]
    exact nq_bind (noQuery_hStep _ _ _ _ _ _ _) fun _ ↦ noQuery_hLayers L₀ L₁ L₂ 0 _
  | n + 2, s => by
    simp only [hLayers]
    split
    · exact nq_bind (noQuery_hStep _ _ _ _ _ _ _) fun _ ↦ noQuery_hLayers L₀ L₁ L₂ (n + 1) _
    · exact nq_bind (noQuery_hStep _ _ _ _ _ _ _) fun _ ↦ noQuery_hLayers L₀ L₁ L₂ n _

theorem noQuery_hGkr (D : ℕ) (L₀ L₁ L₂ : List E) : Script.NoQuery (hGkr D L₀ L₁ L₂) := by
  unfold hGkr
  exact nq_bind (nq_sendE _) fun _ ↦ nq_bind (nq_sendE _) fun _ ↦
    nq_bind (noQuery_hLayers _ _ _ _ _) fun _ ↦ nq_ret _

attribute [local irreducible] hGkr EndToEnd.Complete.hLayers

theorem noQuery_hShare (prog : LeanIsaProgram) (w z : List E) :
    Script.NoQuery (hShare prog w z) := by
  unfold hShare
  repeat' (first | exact noQuery_hSumcheck _ _ _ _ | nqstep)

attribute [local irreducible] hShare

theorem noQuery_hBus (prog : LeanIsaProgram) (s : Sizes) (q : Column (leanIsaμ prog s)) :
    Script.NoQuery (hBus prog s q) := by
  unfold hBus
  repeat' (first | exact noQuery_hGkr _ _ _ _ | exact noQuery_hShare _ _ _ | nqstep)

theorem noQuery_hTable (prog : LeanIsaProgram) (s : Sizes) (q : Column (leanIsaμ prog s))
    (bus : BusResult) : Script.NoQuery (hTable prog s q bus) := by
  unfold hTable
  repeat' (first | exact noQuery_hSumcheck _ _ _ _ | nqstep)

theorem noQuery_hPub (prog : LeanIsaProgram) (s : Sizes) (q : Column (leanIsaμ prog s)) :
    Script.NoQuery (hPub prog s q) := by
  unfold hPub
  repeat' nqstep

/-! ### The Keccak phase's honest script opens nothing -/

section KeccakNoQuery

open LeanVM.Protocol.KeccakGkr

theorem noQuery_hPack (F : List E → E) :
    ∀ (rs acc : List E), Script.NoQuery (hPack F rs acc)
  | [], _ => trivial
  | _ :: rs, acc => by
    simp only [hPack]
    exact nq_bind (nq_bind (noQuery_sendList _) fun _ ↦ nq_grindBits _) fun _ ↦
      nq_bind nq_sampleE fun c ↦ nq_bind (noQuery_hPack F rs (acc ++ [c])) fun _ ↦ nq_ret _

attribute [local irreducible] hPack

theorem noQuery_hLayer (T : States) (P : ℕ) (claim : KeccakClaim) :
    Script.NoQuery (hLayer T P claim) := by
  unfold hLayer
  repeat' (first | exact noQuery_hSumcheck _ _ _ _ | exact noQuery_hPack _ _ _ | nqstep)

attribute [local irreducible] hLayer

theorem noQuery_keccakLayers (P : ℕ) (col : ℕ → K) :
    ∀ (ds : List ℕ) (claim : KeccakClaim), Script.NoQuery (hLayers P col ds claim)
  | [], _ => trivial
  | _ :: ds, _ => nq_bind (noQuery_hLayer _ _ _) fun c ↦ noQuery_keccakLayers P col ds c

attribute [local irreducible] KeccakGkr.hLayers

theorem noQuery_hKeccak (P : ℕ) (col : ℕ → K) (inst : List E) (output inputs : List E × E) :
    Script.NoQuery (hKeccak P col inst output inputs) := by
  unfold hKeccak
  repeat' (first | exact noQuery_keccakLayers _ _ _ _ | exact noQuery_hSumcheck _ _ _ _ | nqstep)

attribute [local irreducible] hKeccak

theorem noQuery_hShift (n : ℕ) (O I : ℕ → ℕ → K) (tau : List E) :
    Script.NoQuery (hShift n O I tau) := by
  unfold hShift
  repeat' (first | exact noQuery_hSumcheck _ _ _ _ | nqstep)

attribute [local irreducible] hShift

theorem noQuery_hKeccakPhase (prog : LeanIsaProgram) (s : Sizes) (q : Column (leanIsaμ prog s))
    (claims : List ColumnClaim) : Script.NoQuery (hKeccakPhase prog s q claims) := by
  unfold hKeccakPhase
  repeat' (first | exact noQuery_hKeccak _ _ _ _ _ | exact noQuery_hShift _ _ _ _ | nqstep)

end KeccakNoQuery

end NoQueryScripts

/-! ### A phase's script beside the verifier's phase -/

/-- **A script beside the program another script follows** makes that script's moves where it
does, and ends in the program's result, related to the other's result as the simulation relates
them. -/
theorem corr_alongside {α β γ : Type} [Inhabited β] {R : Commits → α → β → Prop} :
    ∀ (S : Script γ) (H : Script α) (P : VerifierProgram β) (cs : Commits), Script.NoQuery H →
      Corr (fun _ _ ↦ True) S H → Follows R H P cs →
      Corr (fun b a ↦ ∃ cs', R cs' a b) (Script.alongside P S) H := by
  intro S
  induction S with
  | ret c =>
    intro H P cs _ hc hf
    cases H <;> cases P <;> simp only [Corr, Follows, Script.alongside] at hc hf ⊢
    exact ⟨cs, hf⟩
  | send x k ih =>
    intro H P cs hn hc hf
    cases H <;> cases P <;> simp only [Corr, Follows, Script.alongside] at hc hf ⊢
    obtain ⟨rfl, hc⟩ := hc
    exact ⟨rfl, ih _ _ _ hn hc hf⟩
  | sample k ih =>
    intro H P cs hn hc hf
    cases H <;> cases P <;> simp only [Corr, Follows, Script.alongside] at hc hf ⊢
    exact fun c ↦ ih c _ _ _ (hn c) (hc c) (hf c)
  | grind o k ih =>
    intro H P cs hn hc hf
    cases H <;> cases P <;> simp only [Corr, Follows, Script.alongside] at hc hf ⊢
    obtain ⟨rfl, hc⟩ := hc
    exact ⟨rfl, ih _ _ _ hn hc hf⟩
  | commit w k ih =>
    intro H P cs hn hc hf
    cases H <;> cases P <;> simp only [Corr, Follows, Script.alongside] at hc hf ⊢
    exact ⟨hc.1, ih _ _ _ hn hc.2 hf.2⟩
  | query k _ =>
    intro H P cs hn hc hf
    cases H <;> simp only [Corr] at hc
    exact hn.elim

/-- A simulation of a program whose result is then mapped is a simulation of the program, the
relation read at the mapped result. -/
theorem follows_of_bind_ret {α β γ : Type} {R : Commits → α → γ → Prop} {f : β → γ} :
    ∀ (H : Script α) (P : VerifierProgram β) (cs : Commits),
      Follows R H (P.bind fun b ↦ .ret (f b)) cs → Follows (fun cs a b ↦ R cs a (f b)) H P cs := by
  intro H
  induction H with
  | ret a => intro P cs h; cases P <;> simp only [Follows, VerifierProgram.bind] at h ⊢; exact h
  | send x k ih =>
    intro P cs h; cases P <;> simp only [Follows, VerifierProgram.bind] at h ⊢; exact ih _ _ h
  | sample k ih =>
    intro P cs h; cases P <;> simp only [Follows, VerifierProgram.bind] at h ⊢
    exact fun c ↦ ih c _ _ (h c)
  | grind o k ih =>
    intro P cs h; cases P <;> simp only [Follows, VerifierProgram.bind] at h ⊢; exact ih _ _ h
  | commit W k ih =>
    intro P cs h; cases P <;> simp only [Follows, VerifierProgram.bind] at h ⊢
    exact ⟨h.1, ih _ _ h.2⟩
  | query k ih =>
    intro P cs h; cases P <;> simp only [Follows, VerifierProgram.bind] at h ⊢
    obtain ⟨rows, h1, hr, h2⟩ := h
    exact ⟨rows, h1, hr, ih _ _ _ h2⟩

/-- A simulation's results satisfy what every result of the program does. -/
theorem follows_and_allRet {α β : Type} {R : Commits → α → β → Prop} {Q : β → Prop} :
    ∀ (H : Script α) (P : VerifierProgram β) (cs : Commits), Follows R H P cs →
      Claims.AllRet P Q → Follows (fun cs a b ↦ R cs a b ∧ Q b) H P cs := by
  intro H
  induction H with
  | ret a =>
    intro P cs h hq; cases P <;> simp only [Follows] at h ⊢
    cases hq with | ret hb => exact ⟨h, hb⟩
  | send x k ih =>
    intro P cs h hq; cases P <;> simp only [Follows] at h ⊢
    cases hq with | read hk => exact ih _ _ h (hk x)
  | sample k ih =>
    intro P cs h hq; cases P <;> simp only [Follows] at h ⊢
    cases hq with | sample hk => exact fun c ↦ ih c _ _ (h c) (hk c)
  | grind o k ih =>
    intro P cs h hq; cases P <;> simp only [Follows] at h ⊢
    cases hq with | grind hk => exact ih _ _ h hk
  | commit W k ih =>
    intro P cs h hq; cases P <;> simp only [Follows] at h ⊢
    cases hq with | commit hk => exact ⟨h.1, ih _ _ h.2 hk⟩
  | query k ih =>
    intro P cs h hq; cases P <;> simp only [Follows] at h ⊢
    obtain ⟨rows, h1, hr, h2⟩ := h
    cases hq with | query hk => exact ⟨rows, h1, hr, ih _ _ _ h2 (hk rows)⟩

/-- The public-input phase's executable script receives the challenge `hPub` receives. -/
theorem corr_sampleE_hPub (prog : LeanIsaProgram) (s : Sizes) (q : Column (leanIsaμ prog s)) :
    Corr (fun _ _ ↦ True) Script.sampleE (hPub prog s q) := fun _ ↦ trivial

/-- The verifier's layout satisfies what the claim-list form of the verifier uses. -/
theorem layoutOk_verifierLayout {prog : LeanIsaProgram} {s : Sizes} (h : LayoutOk s) :
    Claims.LayoutOk (verifierLayout prog s) := by
  have e := buildLayout_eq prog s
  simp only [h, ↓reduceIte] at e
  exact Claims.buildLayout_ok e

/-! ### The commitment's out-of-domain sample -/

/-- The stack's extension off its array is the out-of-domain claim's value. -/
theorem mleK_stack {μ : ℕ} (q : Column μ) (z : List E) (hz : z.length = μ) :
    mleK q.values.toArray z = oodValue q z := by
  rw [mleK_eq, Whir.Complete.multilinearEval_eq_sum μ _ z (by simp) hz, Finset.sum_range, oodValue]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hs : (x : ℕ) < q.values.toArray.size := by simp
  rw [mul_comm, Whir.Complete.eqEval_comm, List.getD_eq_getElem _ _ (by simp), List.getElem_map,
    Array.getElem_toList]
  simp only [Vector.getD, Array.getD, hs, ↓reduceDIte]
  rfl

/-- **The executable out-of-domain sample makes the specification's moves**, and the
specification's claim is the executable's point and value. -/
theorem corr_oodFast {μ : ℕ} (q : Column μ) :
    Corr (fun a b ↦ b = (fun x ↦ eqEval a.1 x, a.2)) (oodFast μ q.values.toArray) (hOod q) := by
  unfold oodFast hOod
  refine Corr.bind_same _ fun _ ↦ ?_
  refine Corr.bind (fun a b h ↦ ?_) _ _ (corr_sampleN μ)
  obtain ⟨rfl, hl⟩ := h
  dsimp only
  rw [mleK_stack q a hl]
  exact Corr.bind_same _ fun _ ↦ Corr.ret_ret rfl

/-! ### The honest script makes the specification's moves -/

section Honest

variable {prog : LeanIsaProgram} {input : PublicInput} {t : Execution prog}

theorem getD_tableLogs_keccak (s : Sizes) : (tableLogs s).getD opKeccak 0 = s.τ 5 := by
  simp [tableLogs, opKeccak]

attribute [local irreducible] Corr Script.bind Script.NoQuery Script.alongside hBus hTable hPub
  hKeccakPhase hRing honestOpening busFast tableFast KeccakGkr.keccakPhaseProve ringFast
  openingFast hOod oodFast in
/-- **The honest script makes the specification's moves** at the execution's witness, its
sizes and its stack. -/
theorem corr_honestScript (hv : ValidExecution prog input t) (hex : t.KeccakRowsExact)
    (hcap : t.committedSize ≤ 2 ^ 30)
    {ρ : ℕ} (hρ : validRate ρ) {W : Witness} (hW : WitnessSpec prog input t W) :
    Corr (fun _ _ ↦ True) (honestScript W ρ (publicInputDigest input))
      (LeanVM.Protocol.EndToEnd.Complete.honestProver prog (traceSizes prog input t) ρ
        (stackOf prog (traceSizes prog input t) (traceWitness prog input t))
        (leanVmPhases prog (traceSizes prog input t)
          (stackOf prog (traceSizes prog input t) (traceWitness prog input t)))) := by
  obtain ⟨⟨-, hw, hs, hadm, -⟩, -⟩ := childFor_trace hv hex hcap hρ
  obtain ⟨-, hWL, hWcols, hWstack, hWann⟩ := hW
  unfold honestScript
  rw [hWL]
  generalize traceSizes prog input t = s at hWcols hWstack hWann hw hs hadm ⊢
  generalize traceWitness prog input t = w at hWcols hWstack hw hs ⊢
  have hq := m3Honest_stackOf hw hs
  generalize stackOf prog s w = q at hWcols hWstack hq ⊢
  have hP := leanVmPhases_honest hadm hq
  have hμ : leanIsaμ prog s ≤ 64 := by have := hadm.2.2.2; unfold maxMu at this; omega
  have hcols : ColsOk prog s q W.cols := hWcols
  have hl : Claims.LayoutOk (verifierLayout prog s) :=
    layoutOk_verifierLayout ⟨hadm.1, hadm.2.1, hadm.2.2.1⟩
  unfold LeanVM.Protocol.EndToEnd.Complete.honestProver honestRun
  simp only [Script.bind_eq, Script.bind_assoc', hWann, stackLog_verifierLayout, hWstack,
    Enc.stackWordFast_eq hμ]
  refine Corr.bind_same _ fun _ ↦ Corr.bind_same _ fun _ ↦ ?_
  -- the commitment's out-of-domain sample
  refine Corr.bind (fun ood ood' hood ↦ ?_) _ _ (corr_oodFast q)
  subst hood
  -- the bus, beside `verifyBusBalance`
  refine Corr.bind (fun _ bus hb ↦ ?_) _ _ (corr_alongside _ _ _ [] (noQuery_hBus prog s q)
    (corr_busFast hcols) (follows_and_allRet _ _ _
      (follows_retOK _ _ _ (hP.bus []) (retOK_busColumns _)) (Claims.allRet_verifyBusBalance _)))
  obtain ⟨_, ⟨⟨-, rfl, hbg⟩, hbcol⟩, hbok⟩ := hb
  -- the table sumcheck, beside `tablePhase`
  have htab := hP.table bus hbg []
  rw [Claims.tablePhaseClaims_eq] at htab
  refine Corr.bind (fun rows cl hc ↦ ?_) _ _ (corr_alongside _ _ _ [] (noQuery_hTable prog s q bus)
    (corr_tableFast W.cols hcols _ (verifierLayout_tableLogHeights s) bus hbg)
    (follows_and_allRet _ _ _ (follows_of_bind_ret _ _ _ htab) (Claims.allRet_tablePhase hl hbok)))
  obtain ⟨_, ⟨-, rfl, htrue, tc, htc, -, z, hz⟩, hrows⟩ := hc
  obtain rfl := List.append_cancel_left htc
  -- the public input, beside `publicInputPhase`
  refine Corr.bind (fun _ pub hp ↦ ?_) _ _ (corr_alongside _ _ _ [] (noQuery_hPub prog s q)
    (corr_sampleE_hPub prog s q) (follows_and_allRet _ _ _ (follows_retOK _ _ _
      (follows_publicInputPhase hq.1 []) (retOK_publicColumns _ _))
      (Claims.allRet_publicInputPhase _ _)))
  obtain ⟨_, ⟨⟨-, rfl, hpub, -⟩, hpcol⟩, hpmem⟩ := hp
  -- the Keccak phase, beside `keccakPhase`
  have hvirt : virtOf (bus.claims ++ tableColumnClaims rows ++ pub) =
      Claims.laneClaims (rows.getD opKeccak ([], [])) := Claims.lanes_eq hbok.2 hpmem hrows
  have hhon : virtOf (bus.claims ++ tableColumnClaims rows ++ pub) = honestVirt prog s q z :=
    virtOf_honest prog s q (fun c hc ↦ (hbcol c hc).trans (by norm_num))
      (fun c hc ↦ (hpcol c hc).trans (by norm_num)) z hz
  have hpt : ((virtOf (bus.claims ++ tableColumnClaims rows ++ pub)).headD default).point =
      (rows.getD opKeccak ([], [])).1 := by rw [hvirt]; rfl
  have hlen : (rows.getD opKeccak ([], [])).1.length = s.τ 5 := by
    rw [← hpt, hhon, honestVirt_point]
    simp
  have hk := hP.keccak _ (trueClaims_append htrue hpub) z hhon []
  rw [Claims.keccakPhaseClaims_eq hbok.2 hpmem hrows] at hk
  rw [verifierLayout_tableLogHeights, getD_tableLogs_keccak]
  refine Corr.bind (fun kr kr' hk' ↦ ?_) _ _ (corr_alongside _ _ _ []
    (noQuery_hKeccakPhase prog s q _)
    (KeccakGkr.corr_keccakPhase prog s q W.cols hcols _ rows hpt hlen)
    (follows_of_bind_ret _ _ _ hk))
  obtain ⟨_, -, rfl, -⟩ := hk'
  -- ring switching, then the opening
  refine Corr.bind (fun r rs hr ↦ ?_) _ _ (corr_ringFast kr.1 kr.2)
  obtain ⟨rfl, -, -, -⟩ := hr
  have hcl : ∀ L : List ColumnClaim, (RingOut.claim r (verifierLayout prog s) ::
      L.map (ClaimDesc.column (verifierLayout prog s)) ++ [ClaimDesc.ood ood.1 ood.2]).map
        ClaimDesc.denote =
      openingClaims prog s (r.target, fun rPrime ↦ ringWeight r.point rPrime
        (Protocol.Ring.ringCoefficients r.f r.g)) L (fun x ↦ eqEval ood.1 x, ood.2) := by
    intro L
    simp only [openingClaims, RingOut.claim, ClaimDesc.denote, List.map_cons, List.map_append,
      List.map_map, Function.comp_def, Protocol.Ring.verifier_ringCoefficients, List.map_nil,
      List.cons_append]
    rfl
  rw [← hcl, ← Script.bind_ret (openingFast _ _ _ _)]
  exact Corr.bind (fun _ _ _ ↦ by unfold Corr; trivial) _ _ (corr_openingFast ρ q _)

end Honest

end

end

end LeanVM.Prover
