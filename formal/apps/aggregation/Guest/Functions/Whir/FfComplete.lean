/-
  Guest.Functions.Whir.FfComplete

  `final_folds`' loop at its honest arguments: its block in order, an iteration holding.
-/

module

public import Guest.Functions.Whir.FfSound
import Guest.Functions.Whir.CFinR
import Guest.Functions.Whir.CResLoop
import Guest.StmtsAppend
import Guest.Value.FieldBits
public import Guest.Functions.Whir.CFinEval
public import Guest.CoreData
import Guest.Memory.Uniform

/-!
# `final_folds`, honestly

On a memory holding the final lane's coefficients `hsv` at `hs` and, for every query `s < n`, its
position `Pos s` at `queries[s]` and the lane's value there (`ffVal`) in its fold cell:

* `ffDefs_ssa`: the loop's block is a pure block in order;
* `ffLoop_iter`: an iteration of the loop holds, its values evaluated in order (`evalV`).
-/

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.Functions
open LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)
open Common.Parameters

@[expose] public section

variable {rd : Reader}

/-! ## The loop's values in order -/

/-- The chain's block is in order, defines its values and loads nothing. -/
theorem ffChain_ssa (vo : ℕ) : ∀ (f t ch : ℕ) (ws : List ℕ) (k : ℕ), ch < k → (∀ x ∈ ws, x < k) →
    SsaP k (ffChain vo f t ch ws k).1 (ffChain vo f t ch ws k).2.2 ∧
      (∀ x ∈ (ffChain vo f t ch ws k).2.1, x < (ffChain vo f t ch ws k).2.2) ∧
      loadsOf (ffChain vo f t ch ws k).1 = []
  | 0, _, _, _, _, _, hws => ⟨.nil, hws, rfl⟩
  | f + 1, t, ch, ws, k, hch, hws => by
    obtain ⟨h1, h2, h3⟩ := ffChain_ssa vo f (t + 1) (k + 2) (ws ++ [k + 2]) (k + 3) (by omega)
      (fun x hx ↦ by
        rcases List.mem_append.mp hx with h | h
        · have := hws x h; omega
        · rw [List.mem_singleton] at h; omega)
    simp only [ffChain]
    exact ⟨.const le_rfl (.add (by omega) (by omega) (by omega) (.mul (by omega) (by omega)
      (by omega) h1)), h2, h3⟩

/-- The loop's definitions past the query's pointer: its position, the chain, its fold and
`novel_eval`. -/
def ffDefs (mu nhs hbits : ℕ) : List Stmt :=
  osLd 5 4 0 :: ((ffC mu).1 ++ (osLd (ffC mu).2.2 4 qFold :: (ffNe mu nhs hbits).1))

/-- They are in order, and load the query's position and fold and the coefficients. -/
theorem ffDefs_ssa (mu nhs hbits : ℕ) (hnhs : 0 < nhs) :
    SsaP 5 (ffDefs mu nhs hbits) (ffNe mu nhs hbits).2.2 ∧
      ∀ p o, (p, o) ∈ loadsOf (ffDefs mu nhs hbits) →
        (p = 4 ∧ (o = 0 ∨ o = qFold)) ∨ (p = 3 ∧ ∃ c, c < nhs ∧ o = 0 + c) := by
  obtain ⟨c1, c2, c3⟩ : SsaP 6 (ffC mu).1 (ffC mu).2.2 ∧ (∀ x ∈ (ffC mu).2.1, x < (ffC mu).2.2) ∧
      loadsOf (ffC mu).1 = [] := ffChain_ssa _ mu 0 5 [5] 6 (by omega) (by simp)
  have hc := c1.le
  obtain ⟨n1, -, n3⟩ := osNovelEval_ssa 3 0 nhs hbits (ffC mu).2.1 ((ffC mu).2.2 + 1) hnhs (by omega)
    (fun x hx ↦ by have := c2 x hx; omega)
  refine ⟨.load le_rfl (by omega) (c1.append (.load le_rfl (by omega) n1)), fun p o hpo ↦ ?_⟩
  simp only [ffDefs, loadsOf, loadsOf_append, c3, List.nil_append, List.mem_cons, Prod.mk.injEq]
    at hpo
  rcases hpo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hpo
  · exact Or.inl ⟨rfl, Or.inl rfl⟩
  · exact Or.inl ⟨rfl, Or.inr rfl⟩
  · exact Or.inr (n3 p o hpo)

/-! ## The loop -/

/-- **One iteration of the loop, honestly**, at `x = g^j`. -/
theorem ffLoop_iter {mu nhs hbits : ℕ} (hnhs : 1 ≤ nhs) (hb : hbits ≤ mu + 1) {hsv : List E}
    (hlen : hsv.length = nhs) {Q HS N : E} {Pos : ℕ → E} {n j : ℕ} (hj : j < n)
    (hpos : ∀ s < n, LoadHolds rd Q s (Pos s))
    (hfold : ∀ s < n, LoadHolds rd Q (qFold + s) (ffVal mu nhs hbits hsv (Pos s)))
    (hH : ∀ c < nhs, LoadHolds rd HS c (hsv.getD c 0)) :
    ∃ σ : Val, (osParams 4).map σ = [gen ^ j, N, Q, HS] ∧
      AllOk (coreProgram.Rel rd) rd σ (ffLoopA mu nhs hbits ++ osLoopTailA (ffNe mu nhs hbits).2.2) ∧
      σ (.n ((ffNe mu nhs hbits).2.2 + 2)) = gen ^ j * gen + N ∧
      (.n ((ffNe mu nhs hbits).2.2 + 4) :: (List.range (4 - 1)).map fun i ↦ V.n (i + 1)).map σ =
        gen ^ j * gen :: [N, Q, HS] := by
  obtain ⟨hD, hL⟩ := ffDefs_ssa mu nhs hbits hnhs
  have hDle := hD.le
  have hA1 : SsaP 4 [osMul 4 2 0] 5 := .mul le_rfl (by omega) (by omega) .nil
  have hT : SsaP (ffNe mu nhs hbits).2.2 (osLoopTailA (ffNe mu nhs hbits).2.2)
      ((ffNe mu nhs hbits).2.2 + 5) :=
    .const le_rfl (.mul (by omega) (by omega) (by omega) (.add (by omega) (by omega) (by omega)
      (.const (by omega) (.mul (by omega) (by omega) (by omega) .nil))))
  have hB := hD.append hT
  have hAll := hA1.append hB
  set v0 : ℕ → E := fun i ↦ [gen ^ j, N, Q, HS].getD i 0 with hv0
  set M := rdMem rd with hM
  set σ : Val := fun v ↦ evalV M (fun _ ↦ 0) 4 v0
    ([osMul 4 2 0] ++ (ffDefs mu nhs hbits ++ osLoopTailA (ffNe mu nhs hbits).2.2)) v.idx with hσ
  have hk : ∀ i < 4, σ (.n i) = v0 i := fun i hi ↦ hAll.toSsa.keep v0 i hi
  have ok1 : AllOk (coreProgram.Rel rd) rd σ [osMul 4 2 0] :=
    ssa_allOk (M := M) (Pt := fun _ ↦ 0) hA1.toSsa v0 σ
      (fun i hi ↦ hA1.toSsa.evalV_lt hB.toSsa v0 hi)
      (hA1.sidesOk fun p o hpo ↦ by simp [loadsOf] at hpo)
  simp only [allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_mul, osMul] at ok1
  have h4 : σ (.n 4) = Q * gen ^ j := by rw [ok1, hk 2 (by omega), hk 0 (by omega)]; rfl
  have h3 : σ (.n 3) = HS := hk 3 (by omega)
  have lp : LoadHolds rd (σ (.n 4)) 0 (Pos j) := by
    rw [h4, loadHolds_mul_gen_pow, Nat.add_zero]; exact hpos j hj
  have lfd : LoadHolds rd (σ (.n 4)) qFold (ffVal mu nhs hbits hsv (Pos j)) := by
    rw [h4, loadHolds_mul_gen_pow, Nat.add_comm]; exact hfold j hj
  have hH' : ∀ c < nhs, LoadHolds rd (σ (.n 3)) (0 + c) (hsv.getD c 0) := by
    rw [h3]; intro c hc; rw [Nat.zero_add]; exact hH c hc
  have ok := ssa_allOk hAll.toSsa v0 σ (fun i _ ↦ rfl) (hAll.sidesOk (C := coreProgram.Rel rd)
    (rd := rd) fun p o hpo ↦ by
      have hpo' : (p, o) ∈ loadsOf (ffDefs mu nhs hbits) := by
        simpa [loadsOf_append, loadsOf, osLoopTailA] using hpo
      rcases hL p o hpo' with ⟨rfl, rfl | rfl⟩ | ⟨rfl, c, hc, rfl⟩
      · exact (rdMem_of lp).2
      · exact (rdMem_of lfd).2
      · exact (rdMem_of (hH' c hc)).2)
  rw [allOk_append, allOk_append] at ok
  obtain ⟨-, okD, okT⟩ := ok
  obtain ⟨tr2, tr4⟩ := osLoopTailA_val okT
  simp only [ffDefs, allOk_cons, allOk_append, stmtOk_atom, holds_load, osLd] at okD
  obtain ⟨l5, hc, lf, hne⟩ := okD
  have e5 : σ (.n 5) = Pos j := loadHolds_unique l5 lp
  have ee : σ (.n (ffC mu).2.2) = ffVal mu nhs hbits hsv (Pos j) := loadHolds_unique lf lfd
  have er := ffNe_val hnhs hb hlen hH' hc hne
  have heq : σ (.n (ffC mu).2.2) + σ (.n (ffNe mu nhs hbits).2.1) = 0 := by
    rw [ee, er, e5]; exact e_add_eq_zero_iff.mpr rfl
  refine ⟨σ, ?_, ?_, ?_, ?_⟩
  · simp only [osParams, List.range_succ, List.range_zero, List.map_cons, List.map_nil,
      List.nil_append, List.cons_append]
    rw [hk 0 (by omega), hk 1 (by omega), hk 2 (by omega), hk 3 (by omega)]
    rfl
  · simp only [ffLoopA, allOk_append, allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_mul,
      holds_load, osMul, osLd]
    exact ⟨⟨⟨ok1, l5⟩, hc, lf, hne, heq⟩, okT⟩
  · rw [tr2, hk 0 (by omega), hk 1 (by omega)]; rfl
  · simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.nil_append,
      List.cons_append, Nat.zero_add, tr4]
    rw [hk 0 (by omega), hk 1 (by omega), hk 2 (by omega), hk 3 (by omega)]
    rfl

/-! ## `final_folds` -/

end
end LeanVM.Guest.Functions.Whir
