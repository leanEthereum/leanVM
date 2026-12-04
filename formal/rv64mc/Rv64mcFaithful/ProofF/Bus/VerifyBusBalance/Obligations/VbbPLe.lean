/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.Obligations.VbbPLe

  **`verify_bus_balance`'s peak at its allowance** (track E's `VbbPLe`, owed by B): `vbbP l bc ≤ 14,000,000` for a
  bytecode `Bytecode::new` made from fewer than `2^24` words and a layout `build_layout` made for it. It feeds E's
  `walkP_le`, a `BoolVerdict` and `CompleteVerdict` fact; no `Ok` or safety module imports it.

  `vbbAllow`, `VbbPLe` and `BuiltFor` are E's (`Walk/Budget.lean`, `Walk/Stages.lean`).

  **The bound.** Every allocation is charged `allocP x ≤ x + 24` or `alignSize x ≤ x + 24`.

  * The GKR: the push depth is `log2_ceil` of a word, at most `64` (`depth_le`); a layer after `p` coordinates costs
    at most `56 p + 1120` (`layerP_le`), and the layers keep `p + layer` fixed (`gkrP_le`).
  * The bytecode: `Bytecode::new` keeps the word count, below `2^24`, so a point that passes the size check has at
    most `23` coordinates; `evaluate`'s two kernels have at most `14` and `9` (`evaluateP_le`).
  * The sides' block loops dominate. A block's form is built by one `add_scaled` per coordinate (`buildFold_le`), and
    `add_scaled`'s peak is L's `addScaledP_le_of`: `160 (F + O) + 160 + O (8 D + 16)` for `F` and `O` terms and
    monomials at most `D` long. Each push or pull block has at most `16` coordinates of at most `16` terms in all,
    monomials at most `2` long, so its form has at most `17` terms; each count block one coordinate of one term. A
    side's slot `forms[owner][side]` holds at most `17` terms per earlier block of the same owner (`blocksP_le`'s
    invariant), so the side's `add_scaled`s cost at most the blocks' count times a constant plus `160 · 17` times the
    pairs of same-owner blocks (`pairsAux`). The Model carries each slot's capacity through `blockStep`'s `capTo`,
    as the Rust's `Vec` does, so its growth telescopes; the quadratic term is slack of this proof, which charges
    every `add_scaled` by `addScaledP_le_of` from any capacity. The blocks' owners and coordinates come from the
    tables alone (`busBlocks_proj`); their shapes, counts and pairs are small checks on `tables()` (`shape_pushPull`,
    `shape_count`, `shape_counts`).

  ## Main definitions

  * `pairsAux`, `slot`

  ## Main results

  * `addScaled_length`, `addScaled_mono`, `buildFold_le`, `blocksP_le`, `slot_fold_ne`
  * `depth_le`, `layerP_le`, `gkrP_le`, `evaluateP_le`, `busLayoutP_le`, `sideP_le`, `vbbP_le`
  * `vbbPLe : VbbPLe`
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.Defs
import Rv64mcFaithful.ProofF.Bus.Obligations.Built
import Rv64mcFaithful.ProofF.Layout.AddScaledBudget
import Rv64mcFaithful.ProofF.Layout.AddScaled.Model
import Rv64mcFaithful.ProofF.Walk.Budget

namespace Rv64mc.ProofF.Bus.VerifyBusBalance.Obligations

open Rv64mc.Heap.Llff LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts
  Rv64mc.ProofF.Bus.VerifyBusBalance Rv64mc.ProofF.Bus.Obligations
open Rv64mc.ProofF.Bytecode.Evaluate (evaluateP lowLog)
open Rv64mc.ProofF.Bus.BusLayout (busLayoutP)
open Rv64mc.ProofF.Bus.FromElemForms (fromElemFormsP)
open Rv64mc.ProofF.Walk (BuiltFor VbbPLe vbbAllow)

/-! ## `add_scaled`'s result -/

/-- **`add_scaled` adds at most `other`'s terms.** -/
theorem addScaled_length (f g : Form) (w : E) :
    (Model.addScaledRust f g w).terms.length ≤ f.terms.length + g.terms.length := by
  rw [← Layout.AddScaled.pre_all]
  exact Layout.AddScaled.pre_length_le le_rfl

private theorem mem_insertIdx' {α : Type} {a b : α} {i : Nat} {l : List α} (h : a ∈ l.insertIdx i b) :
    a = b ∨ a ∈ l := by
  by_cases hi : i ≤ l.length
  · exact (List.mem_insertIdx hi).mp h
  · rw [List.insertIdx_of_length_lt (by omega)] at h
    exact Or.inr h

private theorem addTerm_mem {ts : List (List Nat × E)} {m : List Nat} {c : E} {t : List Nat × E}
    (h : t ∈ Model.addTermRust ts m c) : t ∈ ts ∨ t.1 = m := by
  simp only [Model.addTermRust] at h
  split at h
  · split at h
    · rcases List.mem_or_eq_of_mem_set h with h | rfl
      · exact Or.inl h
      · exact Or.inr ‹_›
    · rcases mem_insertIdx' h with rfl | h
      · exact Or.inr rfl
      · exact Or.inl h
  · rcases mem_insertIdx' h with rfl | h
    · exact Or.inr rfl
    · exact Or.inl h

/-- **`add_scaled`'s monomials are `self`'s or `other`'s.** -/
theorem addScaled_mono (P : List Nat → Prop) {f g : Form} (w : E) (hf : ∀ t ∈ f.terms, P t.1)
    (hg : ∀ t ∈ g.terms, P t.1) : ∀ t ∈ (Model.addScaledRust f g w).terms, P t.1 := by
  unfold Model.addScaledRust
  suffices ∀ (gs ts : List (List Nat × E)), (∀ t ∈ ts, P t.1) → (∀ t ∈ gs, P t.1) →
      ∀ t ∈ gs.foldl (fun terms t => Model.addTermRust terms t.1 (w * t.2)) ts, P t.1 from
    this g.terms f.terms hf hg
  intro gs
  induction gs with
  | nil => intro ts hts _; exact hts
  | cons x gs ih =>
    intro ts hts hgs
    rw [List.foldl_cons]
    refine ih _ (fun t ht => ?_) fun t ht => hgs t (by simp [ht])
    rcases addTerm_mem ht with h | h
    · exact hts t h
    · rw [h]; exact hgs x (by simp)

/-! ## A block's form -/

/-- **A block's form**, from an accumulator of `F` terms and coordinates of `Σ` terms with `F + Σ ≤ M`, all
monomials at most `2` long: one `add_scaled` per coordinate, each at most `160 M + 160 + 32 O` for its `O` terms. -/
theorem buildFold_le (M : Nat) : ∀ (cs : List Form) (acc : Nat × Form × Nat),
    (∀ t ∈ acc.2.1.terms, t.1.length ≤ 2) → (∀ c ∈ cs, ∀ t ∈ c.terms, t.1.length ≤ 2) →
    acc.2.1.terms.length + (cs.map (·.terms.length)).sum ≤ M →
    let r := cs.foldl (fun acc c => (acc.1 + addScaledP acc.2.1 c acc.2.2, Model.addScaledRust acc.2.1 c 0,
      capTo acc.2.2 (Model.addScaledRust acc.2.1 c 0).terms.length)) acc
    r.1 ≤ acc.1 + cs.length * (160 * M + 160) + 32 * (cs.map (·.terms.length)).sum ∧
      r.2.1.terms.length ≤ acc.2.1.terms.length + (cs.map (·.terms.length)).sum ∧
      ∀ t ∈ r.2.1.terms, t.1.length ≤ 2
  | [], acc, ha, _, _ => by simp only [List.foldl_nil]; exact ⟨by omega, by simp, ha⟩
  | c :: cs, acc, ha, hc, hM => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, List.length_cons] at hM ⊢
    have hc0 : ∀ t ∈ c.terms, t.1.length ≤ 2 := hc c (by simp)
    have hlen := addScaled_length acc.2.1 c 0
    have hP := Layout.AddScaledBudget.addScaledP_le_of (f := acc.2.1) (cap := acc.2.2) le_rfl le_rfl hc0
    obtain ⟨h1, h2, h3⟩ := buildFold_le M cs (acc.1 + addScaledP acc.2.1 c acc.2.2,
      Model.addScaledRust acc.2.1 c 0, capTo acc.2.2 (Model.addScaledRust acc.2.1 c 0).terms.length)
      (addScaled_mono (·.length ≤ 2) 0 ha hc0) (fun c' hc' => hc c' (by simp [hc']))
      (show (Model.addScaledRust acc.2.1 c 0).terms.length + _ ≤ M by omega)
    dsimp only at h1 h2
    refine ⟨?_, by omega, h3⟩
    rw [Nat.succ_mul]
    have : c.terms.length * (8 * 2 + 16) = 32 * c.terms.length := by omega
    omega

/-- **A block's form and its cost** for at most `C` coordinates of at most `S` terms in all, monomials at most `2`
long: at most `40 + C (160 (S + 1) + 160) + 32 S`, `S + 1` terms. -/
theorem blockBuild_le {b : BusBlock} {C S : Nat} (hC : b.coordinates.length ≤ C)
    (hS : (b.coordinates.map (·.terms.length)).sum ≤ S) (hm : ∀ c ∈ b.coordinates, ∀ t ∈ c.terms, t.1.length ≤ 2) :
    (blockBuildP b).1 ≤ 40 + C * (160 * (S + 1) + 160) + 32 * S ∧ (blockBuildP b).2.1.terms.length ≤ S + 1 ∧
      ∀ t ∈ (blockBuildP b).2.1.terms, t.1.length ≤ 2 := by
  have h0 : ∀ t ∈ (Model.constantRust 0).terms, t.1.length ≤ 2 := by simp [Model.constantRust]
  have hl : (Model.constantRust 0).terms.length = 1 := rfl
  obtain ⟨h1, h2, h3⟩ := buildFold_le (S + 1) b.coordinates (alignSize GenF.Layouts.VecUsizeE.byteSize,
    Model.constantRust 0, 1) h0 hm (by dsimp only; omega)
  have ha : alignSize GenF.Layouts.VecUsizeE.byteSize = 40 := by decide
  have hmul := Nat.mul_le_mul_right (160 * (S + 1) + 160) hC
  dsimp only at h1 h2
  unfold blockBuildP
  exact ⟨by omega, by omega, h3⟩

/-! ## A side's slots -/

/-- The form `forms[o][s]` of a side's forms and capacities. -/
def slot (fc : List (List Form) × List (List Nat)) (o s : Nat) : Form := (fc.1.getD o []).getD s {}

private theorem slot_modify_ne {L : List (List Form)} {o' s' o s : Nat} {g : Form → Form} (h : ¬ (o' = o ∧ s' = s)) :
    ((L.modify o' fun row => row.modify s' g).getD o []).getD s {} = (L.getD o []).getD s {} := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_modify]
  by_cases ho : o' = o
  · subst ho
    have hs : s' ≠ s := fun hs => h ⟨rfl, hs⟩
    cases L[o']? with
    | none => simp
    | some row => simp [hs]
  · simp [ho]

private theorem slot_modify_le {L : List (List Form)} {o s : Nat} {f' : Form} :
    (((L.modify o fun row => row.modify s fun _ => f').getD o []).getD s {}).terms.length ≤ f'.terms.length := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_modify, ↓reduceIte]
  rcases hL : L[o]? with _ | row
  · simp
  · rcases hr : row[s]? with _ | x <;> simp [hr]

/-- **A step of another side leaves a side's slot.** -/
theorem slot_step_ne {side s : Nat} (h : side ≠ s) (fc : List (List Form) × List (List Nat)) (b : BusBlock) (o : Nat) :
    slot (blockStep side fc b) o s = slot fc o s := by
  unfold slot blockStep
  exact slot_modify_ne fun h' => h h'.2

/-- **Another side's loop leaves a side's slots.** -/
theorem slot_fold_ne {side s : Nat} (h : side ≠ s) (o : Nat) :
    ∀ (bs : List BusBlock) (fc : List (List Form) × List (List Nat)),
      slot (bs.foldl (blockStep side) fc) o s = slot fc o s
  | [], _ => rfl
  | b :: bs, fc => by rw [List.foldl_cons, slot_fold_ne h o bs, slot_step_ne h]

/-- The ordered pairs of equal owners, each owner counted against those before it. -/
def pairsAux : List Nat → List Nat → Nat
  | _, [] => 0
  | pre, o :: os => pre.count o + pairsAux (o :: pre) os

/-- **A side's block loop**: each block's form at most `B`, its terms at most `O`, its monomials at most `2` long;
each slot of `fc` at most `O` terms per earlier block `pre` of its owner. Each `add_scaled` is charged as from any
capacity (`addScaledP_le_of`), so the pairs term is slack: the Model's `capTo` makes a slot's growth telescope. -/
theorem blocksP_le (side B O : Nat) : ∀ (bs : List BusBlock) (fc : List (List Form) × List (List Nat))
    (pre : List Nat),
    (∀ b ∈ bs, (blockBuildP b).1 ≤ B ∧ (blockBuildP b).2.1.terms.length ≤ O ∧
      ∀ t ∈ (blockBuildP b).2.1.terms, t.1.length ≤ 2) →
    (∀ o, (slot fc o side).terms.length ≤ O * pre.count o) →
    blocksP side fc bs ≤ bs.length * (B + 192 * O + 160) + 160 * (O * pairsAux pre (bs.map (·.owner)))
  | [], _, _, _, _ => by simp [blocksP]
  | b :: bs, fc, pre, hb, hs => by
    obtain ⟨hB, hO, hm⟩ := hb b (by simp)
    have hF := hs b.owner
    have hP := Layout.AddScaledBudget.addScaledP_le_of
      (cap := (fc.2.getD b.owner []).getD side 0) hF hO hm
    have hinv : ∀ o, (slot (blockStep side fc b) o side).terms.length ≤ O * (b.owner :: pre).count o := by
      intro o
      by_cases ho : b.owner = o
      · subst ho
        have := addScaled_length (slot fc b.owner side) (blockBuildP b).2.1 0
        have hle : (slot (blockStep side fc b) b.owner side).terms.length ≤
            (Model.addScaledRust (slot fc b.owner side) (blockBuildP b).2.1 0).terms.length := by
          unfold slot blockStep; exact slot_modify_le
        rw [List.count_cons_self, Nat.mul_succ]
        omega
      · have he : slot (blockStep side fc b) o side = slot fc o side := by
          unfold slot blockStep; exact slot_modify_ne fun h' => ho h'.1
        rw [he, List.count_cons_of_ne ho]
        exact hs o
    have ih := blocksP_le side B O bs (blockStep side fc b) (b.owner :: pre) (fun b' hb' => hb b' (by simp [hb']))
      hinv
    simp only [blocksP, List.length_cons, List.map_cons, pairsAux]
    simp only [slot] at hF hP
    have e1 := Nat.add_one_mul bs.length (B + 192 * O + 160)
    have e2 := Nat.mul_add O (pre.count b.owner) (pairsAux (b.owner :: pre) (bs.map (·.owner)))
    omega

/-! ## The GKR -/

/-- **The push depth is at most `64`**: `log2_ceil` of a word. -/
theorem depth_le (fr : List Nat) (bs : List BusBlock) : (Model.busLayoutRust fr bs).depth ≤ 64 := by
  simp only [Model.busLayoutRust, Model.stackOffsetsRust, Model.log2CeilRust]
  omega

/-- **A GKR layer after `p` coordinates**: at most `56 p + 1120`. -/
theorem layerP_le (L p : Nat) : layerP L p ≤ 56 * p + 1120 := by
  have hsc : ∀ c, c ≤ 5 → sumcheckP c p ≤ 16 * p + 248 := by
    intro c hc
    have := busAllocP_le (16 * p)
    have := collectP_le_four (n := c - 1) (by omega)
    have := busAlignSize_le (2 * 16)
    have := busAllocP_le (16 * c)
    unfold sumcheckP; simp only [GenF.Layouts.E.byteSize]; split <;> omega
  have h1 := busAllocP_le (24 * p)
  have h2 := busAlignSize_le (4 * 24)
  have h3 := busAlignSize_le (3 * 16)
  have h4 := busAlignSize_le (4 * 16)
  have h5 := busAllocP_le (16 * 1)
  have h6 := busAllocP_le (16 * 2)
  have h7 := busAllocP_le (16 * 2 ^ 1)
  have h8 := busAllocP_le (16 * 2 ^ 2)
  have h9 := busAllocP_le (16 * (1 + p))
  have h10 := busAllocP_le (16 * (2 + p))
  have h11 := hsc (2 ^ 1 + 1) (by norm_num)
  have h12 := hsc (2 ^ 2 + 1) (by norm_num)
  have h13 := collectP_le_four (n := 2 ^ 1) (by norm_num)
  have h14 := collectP_le_four (n := 2 ^ 2) (by norm_num)
  unfold layerP
  simp only [GenF.Layouts.E.byteSize, GenF.Layouts.OptionE.byteSize, GenF.Layouts.Vec.byteSize]
  split <;> omega

/-- **The GKR loop from `L` after `p` coordinates**: `L` layers, each after at most `p + L` coordinates. -/
theorem gkrP_le : ∀ (L p : Nat), gkrP L p ≤ L * (56 * (p + L) + 1120) := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    intro p
    rw [gkrP]
    split
    · rename_i hL
      have hl := layerP_le L p
      have hstep : ∀ s, 1 ≤ s → s ≤ L → gkrP (L - s) (p + s) ≤ (L - s) * (56 * (p + L) + 1120) := by
        intro s h1 h2
        have := ih (L - s) (by omega) (p + s)
        rwa [show p + s + (L - s) = p + L by omega] at this
      have hX : ∀ s, 1 ≤ s → s ≤ L →
          (L - s) * (56 * (p + L) + 1120) + (56 * (p + L) + 1120) ≤ L * (56 * (p + L) + 1120) := by
        intro s h1 h2
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ (by omega)
      have hmono : 56 * p + 1120 ≤ 56 * (p + L) + 1120 := by omega
      split
      · have := hstep 1 le_rfl (by omega); have := hX 1 le_rfl (by omega); omega
      · have h2 : 2 ≤ L := by omega
        have := hstep 2 (by omega) h2; have := hX 2 (by omega) h2; omega
    · exact Nat.zero_le _

/-! ## The bytecode -/

private theorem eqKernelP_le (k : Nat) : eqKernelP k ≤ 16 * 2 ^ k + 22576 := by
  have := busAlignSize_le (16 * 2 ^ k)
  have := busAlignSize_le (16 * 1408)
  unfold eqKernelP eqKernelD
  simp only [GenF.Layouts.E.byteSize]
  split <;> omega

/-- **`Bytecode::evaluate`'s peak** for a bytecode `Bytecode::new` made from fewer than `2^24` words: at most
`23` coordinates pass the size check, `14` low and `9` high. -/
theorem evaluateP_le {words : List (BitVec 64)} {bc : Model.BytecodeRust} (hw : words.length < 2 ^ 24)
    (h : Model.newRust words = some bc) (n : Nat) : evaluateP bc n ≤ 315488 := by
  have hlen : bc.len = words.length := by
    unfold Model.newRust at h
    split at h
    · cases h; rfl
    · cases h
  unfold evaluateP
  split
  · rename_i hs
    have hn : n < 24 := (Nat.pow_lt_pow_iff_right (a := 2) (by norm_num)).mp (by rw [← hs.2, hlen]; exact hw)
    have h1 := eqKernelP_le (lowLog n)
    have h2 := eqKernelP_le (n - lowLog n)
    have h3 : 2 ^ lowLog n ≤ 2 ^ 14 := Nat.pow_le_pow_right (by norm_num) (min_le_right _ _)
    have h4 : 2 ^ (n - lowLog n) ≤ 2 ^ 9 :=
      Nat.pow_le_pow_right (by norm_num) (by unfold lowLog Model.blockLog; omega)
    omega
  · exact Nat.zero_le _

/-! ## The sides and the buffers -/

/-- **The bus layout** of `n` sizes. -/
theorem busLayoutP_le (n k : Nat) : busLayoutP n k ≤ 48 * n + 96 := by
  have := busAllocP_le (8 * n)
  have := busAlignSize_le (8 * n)
  have := busAllocP_le (16 * n)
  have := busAllocP_le (16 * (n - k))
  unfold busLayoutP stackOffsetsP usizeBytes
  simp only [GenF.Layouts.RawVecInner.ptr, GenF.Layouts.K.byteSize, GenF.Layouts.Placement.byteSize]
  split <;> omega

/-- **A side**: both selector vectors, `shifted`, `totals` and its block loop. -/
theorem sideP_le (side nf d : Nat) (fc : List (List Form) × List (List Nat)) (bs : List BusBlock) :
    sideP side nf d fc bs ≤
      2 * (16 * nf + 24) + (16 * bs.length + 24) + 2 * (16 * d + 24) + blocksP side fc bs + 88 := by
  have := busAllocP_le (16 * nf)
  have := busAllocP_le (16 * bs.length)
  have := busAlignSize_le (16 * d)
  have := busAlignSize_le (4 * 16)
  unfold sideP eqAboveP
  simp only [GenF.Layouts.E.byteSize]
  split_ifs <;> omega

/-! ## The tables' shapes -/

private theorem shape_pushPull : ∀ p ∈ pushShape ++ pullShape, p.2.length ≤ 16 ∧
    (p.2.map (·.terms.length)).sum ≤ 16 ∧ ∀ c ∈ p.2, ∀ t ∈ c.terms, t.1.length ≤ 2 := by
  decide +kernel

private theorem shape_count : ∀ p ∈ countShape, p.2.length ≤ 1 ∧
    (p.2.map (·.terms.length)).sum ≤ 1 ∧ ∀ c ∈ p.2, ∀ t ∈ c.terms, t.1.length ≤ 2 := by
  decide +kernel

private theorem shape_counts : pushShape.length = 51 ∧ pullShape.length = 51 ∧ countShape.length = 45 ∧
    pairsAux [] (pushShape.map Prod.fst) ≤ 421 ∧ pairsAux [] (pullShape.map Prod.fst) ≤ 421 ∧
    pairsAux [] (countShape.map Prod.fst) ≤ 376 := by
  decide +kernel

/-- The blocks of a list whose owners and coordinates have a shape: each block's form at the shape's bound. -/
private theorem blocks_of_shape {bs : List BusBlock} {sh : List (Nat × List Form)} {C S : Nat}
    (hp : bs.map ownerCoords = sh)
    (hsh : ∀ p ∈ sh, p.2.length ≤ C ∧ (p.2.map (·.terms.length)).sum ≤ S ∧ ∀ c ∈ p.2, ∀ t ∈ c.terms, t.1.length ≤ 2) :
    ∀ b ∈ bs, (blockBuildP b).1 ≤ 40 + C * (160 * (S + 1) + 160) + 32 * S ∧
      (blockBuildP b).2.1.terms.length ≤ S + 1 ∧ ∀ t ∈ (blockBuildP b).2.1.terms, t.1.length ≤ 2 := by
  intro b hb
  obtain ⟨h1, h2, h3⟩ := hsh (ownerCoords b) (hp ▸ List.mem_map_of_mem hb)
  exact blockBuild_le h1 h2 h3

private theorem owners_eq {bs : List BusBlock} {sh : List (Nat × List Form)} (hp : bs.map ownerCoords = sh) :
    bs.map (·.owner) = sh.map Prod.fst := by
  rw [← hp, List.map_map]; rfl

private theorem slot_empty (n o s : Nat) :
    (slot (List.replicate n (List.replicate 3 ({} : Form)), List.replicate n (List.replicate 3 0)) o s).terms.length
      = 0 := by
  simp only [slot, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  by_cases ho : o < n <;> by_cases hs : s < 3 <;> simp [ho, hs]
  interval_cases s <;> rfl

/-! ## The peak -/

/-- **`verify_bus_balance`'s peak** for a bytecode `Bytecode::new` made from fewer than `2^24` words and a built
layout: at most `8,300,000`, the push and pull sides' block loops dominating. -/
theorem vbbP_le {words : List (BitVec 64)} {bc : Model.BytecodeRust} {n : Nat} {l : Model.LayoutRust}
    (hw : words.length < 2 ^ 24) (hbc : Model.newRust words = some bc) (hl : BuiltFor n l) :
    vbbP l bc ≤ 8300000 := by
  obtain ⟨rows, lg, h6, hlm, hlb, hlg, -, htab, hH, hblk⟩ := builtFor_eq hl
  have hHl : (heightsOf rows).length = 6 := by
    rw [heightsOf, List.length_map, List.length_zip, h6]; rfl
  obtain ⟨hpush, hpull, hcount⟩ := busBlocks_proj hHl h6
  rw [← hblk] at hpush hpull hcount
  obtain ⟨hn1, hn2, hn3, hq1, hq2, hq3⟩ := shape_counts
  have hl1 : l.push.length = 51 := by rw [← hn1, ← hpush, List.length_map]
  have hl2 : l.pull.length = 51 := by rw [← hn2, ← hpull, List.length_map]
  have hl3 : l.count.length = 45 := by rw [← hn3, ← hcount, List.length_map]
  have ht6 : l.tables.length = 6 := by rw [htab]; rfl
  unfold vbbP
  simp only [GenF.Layouts.E.byteSize, GenF.Layouts.ColumnClaim.byteSize, GenF.Layouts.Form.byteSize]
  -- the sides' block loops
  set d := (Model.busLayoutRust [0, l.logMemory, l.logBytecode] l.push).depth with hd
  set fc0 : List (List Form) × List (List Nat) :=
    (List.replicate l.tables.length (List.replicate 3 ({} : Form)), List.replicate l.tables.length
      (List.replicate 3 0)) with hfc0
  set fc1 := l.push.foldl (blockStep 0) fc0 with hfc1
  set fc2 := l.pull.foldl (blockStep 1) fc1 with hfc2
  have hb1 := blocksP_le 0 46632 17 l.push fc0 []
    (blocks_of_shape hpush fun p hp => shape_pushPull p (List.mem_append_left _ hp))
    fun o => by rw [hfc0, slot_empty]; exact Nat.zero_le _
  have hb2 := blocksP_le 1 46632 17 l.pull fc1 []
    (blocks_of_shape hpull fun p hp => shape_pushPull p (List.mem_append_right _ hp))
    fun o => by rw [hfc1, slot_fold_ne (by norm_num), hfc0, slot_empty]; exact Nat.zero_le _
  have hb3 := blocksP_le 2 552 2 l.count fc2 [] (blocks_of_shape hcount shape_count)
    fun o => by
      rw [hfc2, slot_fold_ne (by norm_num), hfc1, slot_fold_ne (by norm_num), hfc0, slot_empty]
      exact Nat.zero_le _
  rw [owners_eq hpush] at hb1
  rw [owners_eq hpull] at hb2
  rw [owners_eq hcount] at hb3
  have hs1 := sideP_le 0 3 d fc0 l.push
  have hs2 := sideP_le 1 3 d fc1 l.pull
  have hs3 := sideP_le 2 0 d fc2 l.count
  -- the rest
  have hdl : d ≤ 64 := depth_le _ _
  have hg := gkrP_le d 0
  have hg' : d * (56 * (0 + d) + 1120) ≤ 64 * (56 * (0 + 64) + 1120) :=
    Nat.mul_le_mul hdl (by omega)
  have he := evaluateP_le hw hbc (l.logBytecode + 4)
  have hlb' : l.logBytecode ≤ 30 := by omega
  have b1 := busLayoutP_le (3 + l.push.length) 3
  have b2 := busLayoutP_le (3 + l.pull.length) 3
  have b3 := busLayoutP_le l.count.length 0
  have a1 := busAlignSize_le (16 * 16)
  have a2 := busAlignSize_le (3 * 16)
  have a3 := collectP_le_four (n := 2) (by norm_num)
  have a4 := busAllocP_le (16 * l.logMemory)
  have a5 := busAlignSize_le (2 * 48)
  have a6 := busAlignSize_le (4 * 48)
  have a7 := busAllocP_le (16 * l.logBytecode)
  have a8 : sumcheckP 3 4 ≤ 400 := by
    have := busAllocP_le (16 * 4)
    have := collectP_le_four (n := 3 - 1) (by norm_num)
    have := busAlignSize_le (2 * 16)
    have := busAllocP_le (16 * 3)
    unfold sumcheckP; simp only [GenF.Layouts.E.byteSize]; split <;> omega
  have a9 := busAllocP_le (16 * (l.logBytecode + 4))
  have a10 := eqKernelP_le 4
  have a11 := busAlignSize_le (3 * 24)
  have a12 : fromElemFormsP l.tables.length 3 ≤ 700 := by
    have := busAlignSize_le (24 * 6)
    have := busAlignSize_le (24 * 3)
    rw [ht6]; unfold fromElemFormsP; simp only [GenF.Layouts.Vec.byteSize, GenF.Layouts.Form.byteSize]
    split_ifs <;> omega
  rw [hl1, hl2, hl3] at *
  omega

/-- **`verify_bus_balance`'s peak fits `14,000,000`** (E's `VbbPLe`): `vbbP_le`. -/
theorem vbbPLe : VbbPLe := by
  intro words bc l hw hbc hl
  have := vbbP_le hw hbc hl
  unfold vbbAllow; omega

example : Rv64mc.ProofF.Walk.VbbPLe := vbbPLe

end Rv64mc.ProofF.Bus.VerifyBusBalance.Obligations

/--
info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Obligations.vbbPLe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.Obligations.vbbPLe
