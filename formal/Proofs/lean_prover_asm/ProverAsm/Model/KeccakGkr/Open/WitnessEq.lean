module

public import ProverAsm.Model.KeccakGkr.Open.Witness
public import ProverAsm.Model.KeccakGkr.Open.Lemmas
public import ProverAsm.Model.KeccakGkr.Open.Open
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The witness from the commitment holds the statement's states

`fromCommitted_layer`: word `k` of block `g` of round `r` of `Witness::from_committed` is the
statement's: bit `i` of word `8j + w` is bit `j` of `stateAt (inStateOf col (P + 4) 0 x) r`, the
state round `r` applies χ to of the committed input of instance `x = 512g + 64w + i`, the blocks
past the inputs being the zero input's (`hpad`, which the commitment of a padded batch satisfies).

The writes go through `foldl_getD_local`: a loop whose steps each rewrite their own set of entries,
the sets disjoint, leaves each entry as the one step that owns it wrote it.
-/

namespace ProverAsm.Model.KeccakGkr

open LeanVM.Parameters LeanVM.Prover LeanVM.Prover.KeccakGkr LeanVM.Protocol.Verifier LeanVM
open LeanVM.Semantics

@[expose] public section

/-! ## Loops of local writes -/

section Local

variable {α β : Type} (F : Array α → β → Array α) (S : β → ℕ → Bool) (v : β → ℕ → α) (d : α)

/-- The step `F · c` keeps the size and rewrites the entries in `S c` to `v c`. -/
def LocalStep (c : β) : Prop :=
  ∀ a, (F a c).size = a.size ∧ ∀ X < a.size, (F a c).getD X d = if S c X then v c X else a.getD X d

variable {F S v d}

theorem size_foldl_local :
    ∀ (l : List β), (∀ c ∈ l, LocalStep F S v d c) → ∀ (a : Array α), (l.foldl F a).size = a.size
  | [], _, _ => rfl
  | c :: l, hF, a => by
    rw [List.foldl_cons, size_foldl_local l (fun c' h ↦ hF c' (by simp [h])),
      (hF c (by simp) a).1]

/-- An entry no step owns is unchanged. -/
theorem foldl_getD_miss :
    ∀ (l : List β), (∀ c ∈ l, LocalStep F S v d c) → ∀ (a : Array α) {X : ℕ}, X < a.size →
      (∀ c ∈ l, S c X = false) → (l.foldl F a).getD X d = a.getD X d
  | [], _, _, _, _, _ => rfl
  | c :: l, hF, a, X, hX, h => by
    have hc := hF c (by simp) a
    rw [List.foldl_cons, foldl_getD_miss l (fun c' h' ↦ hF c' (by simp [h'])) (F a c)
      (by rw [hc.1]; exact hX) fun c' hc' ↦ h c' (by simp [hc']), hc.2 X hX, h c (by simp)]
    rfl

/-- An entry the step `c` owns, no other step owning it, is `v c`. -/
theorem foldl_getD_hit :
    ∀ (l : List β), (∀ c ∈ l, LocalStep F S v d c) → ∀ (a : Array α) {X : ℕ} {c : β},
      X < a.size → c ∈ l → S c X = true → (∀ c' ∈ l, S c' X = true → c' = c) → l.Nodup →
      (l.foldl F a).getD X d = v c X
  | [], _, _, _, _, _, hc, _, _, _ => by simp at hc
  | c₀ :: l, hF, a, X, c, hX, hc, hS, huniq, hnd => by
    have hF' : ∀ c' ∈ l, LocalStep F S v d c' := fun c' h' ↦ hF c' (by simp [h'])
    have h0 := hF c₀ (by simp) a
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hc with rfl | hc'
    · have hnot : c ∉ l := (List.nodup_cons.mp hnd).1
      rw [foldl_getD_miss l hF' _ (by rw [h0.1]; exact hX) fun c' hc' ↦ ?_, h0.2 X hX, hS]
      · rfl
      · by_contra h
        exact hnot (huniq c' (by simp [hc']) (by simpa using h) ▸ hc')
    · exact foldl_getD_hit l hF' _ (by rw [h0.1]; exact hX) hc' hS
        (fun c' h1 h2 ↦ huniq c' (by simp [h1]) h2) (List.nodup_cons.mp hnd).2

end Local

theorem localStep_set {α : Type} (idx : ℕ → ℕ) (val : ℕ → α) (d : α) (i : ℕ) :
    LocalStep (fun ws i ↦ ws.setIfInBounds (idx i) (val i)) (fun i X ↦ X == idx i)
      (fun i _ ↦ val i) d i := by
  intro a
  refine ⟨Array.size_setIfInBounds .., fun X hX ↦ ?_⟩
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h : idx i = X
  · subst h; simp [hX]
  · simp [h, Ne.symm h]

/-- Writing `val k` at `base + k` for `k < m` rewrites the run `[base, base + m)`. -/
theorem localStep_run {α : Type} (base : ℕ → ℕ) (m : ℕ) (val : ℕ → ℕ → α) (d : α) (r : ℕ) :
    LocalStep (fun ws r ↦ (List.range m).foldl (fun ws k ↦ ws.setIfInBounds (base r + k) (val r k)) ws)
      (fun r X ↦ decide (base r ≤ X ∧ X < base r + m)) (fun r X ↦ val r (X - base r)) d r := by
  intro a
  have hF : ∀ k ∈ List.range m, LocalStep (fun ws k ↦ ws.setIfInBounds (base r + k) (val r k))
      (fun k X ↦ X == base r + k) (fun k _ ↦ val r k) d k :=
    fun k _ ↦ localStep_set (base r + ·) (val r) d k
  refine ⟨size_foldl_local _ hF a, fun X hX ↦ ?_⟩
  by_cases h : base r ≤ X ∧ X < base r + m
  · rw [foldl_getD_hit _ hF a (c := X - base r) hX (List.mem_range.mpr (by omega))
      (by simp; omega) (fun c' _ h' ↦ by simp at h'; omega) List.nodup_range]
    simp [h]
  · rw [foldl_getD_miss _ hF a hX fun k hk ↦ by
      have := List.mem_range.mp hk; simp; omega]
    simp [h]

/-! ## Extents -/

/-- `block` writing its rounds into the slot of block `g` of an extent of `B` blocks from `first`
rewrites the words of that block in every round below `25`. -/
theorem localStep_writeBlock (first B : ℕ) (R : ℕ → ℕ → Array UInt64) (g : ℕ) (hg : first ≤ g)
    (hgB : g - first < B) :
    LocalStep (fun ws g ↦ (Extent.writeBlock ⟨first, B, ws⟩ g (R g)).words)
      (fun g X ↦ decide (X / 12800 % B = g - first ∧ X / 12800 / B < 25))
      (fun g X ↦ (R g (X / 12800 / B)).getD (X % 12800) 0) 0 g := by
  intro a
  have hF : ∀ r ∈ List.range 25, LocalStep
      (fun ws r ↦ (List.range 12800).foldl (fun ws k ↦
        ws.setIfInBounds ((r * B + g - first) * 12800 + k) ((R g r).getD k 0)) ws)
      (fun r X ↦ decide ((r * B + g - first) * 12800 ≤ X ∧ X < (r * B + g - first) * 12800 + 12800))
      (fun r X ↦ (R g r).getD (X - (r * B + g - first) * 12800) 0) 0 r :=
    fun r _ ↦ localStep_run (fun r ↦ (r * B + g - first) * 12800) 12800 (fun r k ↦ (R g r).getD k 0) 0 r
  dsimp only [Extent.writeBlock]
  refine ⟨size_foldl_local _ hF a, fun X hX ↦ ?_⟩
  have hB : 0 < B := by omega
  by_cases h : X / 12800 % B = g - first ∧ X / 12800 / B < 25
  · have hq : X / 12800 = X / 12800 / B * B + (g - first) := by
      rw [← h.1, Nat.div_add_mod' (X / 12800) B]
    rw [foldl_getD_hit _ hF a (c := X / 12800 / B) hX (List.mem_range.mpr h.2) ?_ ?_ List.nodup_range]
    · simp only [h]
      congr 1
      omega
    · simp only [decide_eq_true_eq]; omega
    · intro r' _ h'
      simp only [decide_eq_true_eq] at h'
      have : X / 12800 = r' * B + (g - first) := by omega
      rw [this, add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hgB, zero_add]
  · rw [foldl_getD_miss _ hF a hX fun r hr ↦ ?_]
    · simp [h]
    · have hr := List.mem_range.mp hr
      simp only [decide_eq_false_iff_not, not_and, not_lt]
      intro h1
      by_contra h2
      have : X / 12800 = r * B + (g - first) := by omega
      apply h
      rw [this, add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hgB, zero_add,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hgB]
      exact ⟨rfl, hr⟩

/-! ## The inputs from the commitment -/

theorem getD_modify_gen {γ : Type} (A : Array γ) (i j : ℕ) (f : γ → γ) (d : γ) (hj : j < A.size) :
    (A.modify i f).getD j d = if j = i then f (A.getD j d) else A.getD j d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify, Array.getElem?_eq_getElem hj]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

/-- A loop applying `f i` at entry `i` for `i < m`. -/
theorem foldl_modify_range {γ : Type} (f : ℕ → γ → γ) (d : γ) :
    ∀ (m : ℕ) (A : Array γ), ((List.range m).foldl (fun A i ↦ A.modify i (f i)) A).size = A.size ∧
      ∀ j < A.size, ((List.range m).foldl (fun A i ↦ A.modify i (f i)) A).getD j d =
        if j < m then f j (A.getD j d) else A.getD j d
  | 0, A => by simp
  | m + 1, A => by
    obtain ⟨h1, h2⟩ := foldl_modify_range f d m A
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨by rw [Array.size_modify, h1], fun j hj ↦ ?_⟩
    rw [getD_modify_gen _ _ _ _ _ (by rw [h1]; exact hj), h2 j hj]
    by_cases hjm : j = m
    · subst hjm; simp
    · by_cases hlt : j < m
      · simp [hjm, hlt, show j < m + 1 by omega]
      · simp [hjm, hlt, show ¬ j < m + 1 by omega]

/-- `from_committed`'s inputs of block `g`: instance `i` is the committed input of instance
`512g + i`. -/
theorem gatherInputs_getD (committed : Array K) (h g : ℕ) {i : ℕ} (hi : i < 512) :
    (gatherInputs committed (2 ^ h) g).getD i zeroState =
      inStateOf (fun j ↦ committed.getD j 0) h 0 (512 * g + i) := by
  let word (l i : ℕ) : UInt64 := (committed.getD (l * 2 ^ h + g * 512 + i) 0).lane
  have inv : ∀ L ≤ 25,
      ((List.range L).foldl (fun inputs lane ↦ (List.range 512).foldl (fun inputs i ↦
        inputs.modify i fun s ↦ s.setIfInBounds lane (word lane i)) inputs)
        (Array.replicate 512 zeroState)).size = 512 ∧
      ∀ i < 512, ((List.range L).foldl (fun inputs lane ↦ (List.range 512).foldl (fun inputs i ↦
        inputs.modify i fun s ↦ s.setIfInBounds lane (word lane i)) inputs)
        (Array.replicate 512 zeroState)).getD i zeroState =
        Vector.ofFn fun l : Fin 25 ↦ if l.val < L then word l.val i else 0 := by
    intro L
    induction L with
    | zero =>
      intro _
      refine ⟨by simp, fun i hi ↦ ?_⟩
      simp only [List.range_zero, List.foldl_nil, Array.getD_eq_getD_getElem?,
        Array.getElem?_replicate, hi, ↓reduceIte, Option.getD_some]
      ext l hl
      simp [zeroState]
    | succ L ih =>
      intro hL
      obtain ⟨h1, h2⟩ := ih (by omega)
      rw [List.range_succ (n := L), List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨h3, h4⟩ := foldl_modify_range (fun i (s : KeccakState) ↦ s.setIfInBounds L (word L i))
        zeroState 512 _
      refine ⟨h3.trans h1, fun i hi ↦ ?_⟩
      rw [h4 i (by rw [h1]; exact hi), if_pos' hi, h2 i hi]
      ext l hl
      simp only [Vector.getElem_setIfInBounds, Vector.getElem_ofFn]
      by_cases hlL : L = l
      · subst hlL; simp
      · by_cases hlt : l < L
        · simp [hlL, hlt, show l < L + 1 by omega]
        · simp [hlL, hlt, show ¬ l < L + 1 by omega]
  rw [gatherInputs, (inv 25 le_rfl).2 i hi, inStateOf]
  ext l hl
  simp only [Vector.getElem_ofFn, hl, ↓reduceIte, word]
  congr 2
  ring

/-! ## The witness -/

theorem packBits_congr {f f' : ℕ → Bool} : ∀ n, (∀ i < n, f i = f' i) → packBits f n = packBits f' n
  | 0, _ => rfl
  | n + 1, h => by
    rw [packBits, packBits, packBits_congr n fun i hi ↦ h i (by omega), h n (by omega)]

/-- A sliced block reads its first `512` states. -/
theorem slicedBlock_congr {s s' : ℕ → KeccakState} (h : ∀ i < 512, s i = s' i) :
    slicedBlock s = slicedBlock s' := by
  unfold slicedBlock
  exact congrArg Array.ofFn (funext fun k ↦ by rw [packBits_congr 64 fun i hi ↦ by rw [h _ (by omega)]])

theorem Extent.writeBlock_first (e : Extent) (g : ℕ) (R : ℕ → Array UInt64) :
    (e.writeBlock g R).first = e.first := by unfold Extent.writeBlock; exact rfl

theorem Extent.writeBlock_blocks (e : Extent) (g : ℕ) (R : ℕ → Array UInt64) :
    (e.writeBlock g R).blocks = e.blocks := by unfold Extent.writeBlock; exact rfl

theorem Extent.new_first (f b : ℕ) : (Extent.new f b).first = f := by unfold Extent.new; exact rfl

theorem Extent.new_blocks (f b : ℕ) : (Extent.new f b).blocks = b := by unfold Extent.new; exact rfl

theorem Extent.new_words (f b : ℕ) : (Extent.new f b).words = Array.replicate (b * 25 * 12800) 0 := by
  unfold Extent.new; exact rfl

theorem Extent.eta (e : Extent) : e = ⟨e.first, e.blocks, e.words⟩ := rfl

theorem extent_foldl (R : ℕ → ℕ → Array UInt64) :
    ∀ (l : List ℕ) (e : Extent), l.foldl (fun e g ↦ e.writeBlock g (R g)) e =
      ⟨e.first, e.blocks, l.foldl (fun ws g ↦ (Extent.writeBlock ⟨e.first, e.blocks, ws⟩ g (R g)).words)
        e.words⟩
  | [], ⟨_, _, _⟩ => rfl
  | g :: l, ⟨f, b, ws⟩ => by
    rw [List.foldl_cons, List.foldl_cons, extent_foldl R l, Extent.writeBlock_first,
      Extent.writeBlock_blocks]

/-- **The witness from the commitment**: word `k` of block `g` of the state round `r` applies χ to
(the input for `r = 0`) is the block of the committed inputs `inStateOf col (P + 4) 0`, sliced, the
blocks past the inputs being the zero input's. -/
theorem fromCommitted_layer (P instances : ℕ) (committed : Array K)
    (hpad : ∀ x, instances ≤ x → x < 2 ^ (P + 4) →
      inStateOf (fun j ↦ committed.getD j 0) (P + 4) 0 x = zeroState)
    {r g k : ℕ} (hr : r < 25) (hg : g < (shapeOf P).nBlocks) (hk : k < 12800) :
    (Witness.fromCommitted (shapeOf P) instances committed).layer r g k =
      (slicedBlock fun i ↦ stateAt (inStateOf (fun j ↦ committed.getD j 0) (P + 4) 0 (512 * g + i))
        r).getD k 0 := by
  set written := (instances + 511) / 512 with hwritten
  have hnb : (shapeOf P).nBlocks = 2 ^ (P + 4) / 512 := by rw [Shape.nBlocks, n_shapeOf]
  have hn512 : 2 ^ (P + 4) / 512 * 512 ≤ 2 ^ (P + 4) := Nat.div_mul_le_self _ _
  unfold Witness.fromCommitted Witness.layer
  dsimp only
  rw [← hwritten]
  by_cases hgw : g < written
  · rw [if_neg' (by omega)]
    simp only [Extent.round]
    rw [extent_foldl, Extent.new_first, Extent.new_blocks, Extent.new_words]
    have hF : ∀ g' ∈ List.range written, LocalStep
        (fun ws g ↦ (Extent.writeBlock ⟨0, written, ws⟩ g
          (blockRounds (gatherInputs committed (shapeOf P).n g))).words)
        (fun g X ↦ decide (X / 12800 % written = g - 0 ∧ X / 12800 / written < 25))
        (fun g X ↦ (blockRounds (gatherInputs committed (shapeOf P).n g) (X / 12800 / written)).getD
          (X % 12800) 0) 0 g' :=
      fun g' hg' ↦ localStep_writeBlock 0 written
        (fun g ↦ blockRounds (gatherInputs committed (shapeOf P).n g)) g' (Nat.zero_le _)
        (by have := List.mem_range.mp hg'; omega)
    have hq1 : (r * written + g) % written = g := by
      rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hgw]
    have hq2 : (r * written + g) / written = r := by
      rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hgw, zero_add]
    have hlt : r * written + g + 1 ≤ written * 25 := by nlinarith
    rw [Nat.sub_zero]
    generalize hX : (r * written + g) * 12800 + k = X
    have hq : X / 12800 = r * written + g := by omega
    have hk' : X % 12800 = k := by omega
    rw [foldl_getD_hit _ hF _ (c := g) ?_ (List.mem_range.mpr hgw) ?_ ?_ List.nodup_range]
    · rw [hq, hq2, hk', blockRounds, n_shapeOf]
      refine congrArg (fun a ↦ Array.getD a k 0) (slicedBlock_congr fun i hi ↦ ?_)
      rw [gatherInputs_getD _ _ _ hi]
    · rw [Array.size_replicate]
      have := Nat.mul_le_mul_right 12800 hlt
      rw [add_mul] at this
      omega
    · simp only [decide_eq_true_eq]
      rw [hq, hq1, hq2]
      exact ⟨rfl, hr⟩
    · intro g' _ h'
      simp only [hq, hq1, decide_eq_true_eq] at h'
      omega
  · have hlt : written < (shapeOf P).nBlocks := by omega
    rw [if_pos' (by omega), paddingExtent, if_pos' hlt]
    simp only [Extent.round, Extent.writeBlock_first, Extent.writeBlock_blocks, Extent.new_first,
      Extent.new_blocks]
    rw [Extent.eta (Extent.new written 1), Extent.new_first, Extent.new_blocks, Extent.new_words,
      Nat.mul_one, Nat.add_sub_cancel]
    obtain ⟨-, hF⟩ := localStep_writeBlock written 1 (fun _ ↦ blockRounds #[]) written le_rfl (by omega)
      (Array.replicate (1 * 25 * 12800) 0)
    generalize hX : r * 12800 + k = X
    have hXs : X < (Array.replicate (1 * 25 * 12800) (0 : UInt64)).size := by
      rw [Array.size_replicate]; omega
    have hq : X / 12800 = r := by omega
    have hk' : X % 12800 = k := by omega
    have hF' := hF X hXs
    dsimp only at hF'
    rw [hF']
    simp only [hq, hk', Nat.mod_one, Nat.div_one, Nat.sub_self, hr, and_self, decide_true,
      ↓reduceIte, blockRounds]
    refine congrArg (fun a ↦ Array.getD a k 0) (slicedBlock_congr fun i hi ↦ ?_)
    rw [hpad (512 * g + i) (by omega) (by omega)]
    simp [zeroState]

end

end ProverAsm.Model.KeccakGkr
