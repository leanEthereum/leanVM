module

public import ProverAsm.Model.Gkr.Products.Rounds
public import ProverAsm.Model.Gkr.Products.Build

/-!
# The products' prover is the specification's batched GKR

The binary root layer is the specification's step of one level (`binaryLayer_eq`), a radix-four
layer its step of two (`quaternaryLayer_eq`: the trees on the stored level represent the
specification's tables, and `rounds_eq` runs their sumcheck), so the walk over the layers is
`gkrLayersA` (`layersFrom_eq`), and **`prove_products_with` makes the moves of `gkrA`, to its
point and values (`proveProducts_eq`)**.
-/

@[expose] public section

namespace ProverAsm.Model.Gkr

open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier

/-! ## Scripts -/

theorem script_sample_bind {α β : Type} (k : E → Script α) (f : α → Script β) :
    (Script.sample k).bind f = Script.sample fun c ↦ (k c).bind f := rfl

theorem script_sendList_append {β : Type} (a b : List E) (f : Unit → Script β) :
    (Script.sendList (a ++ b)).bind f = (Script.sendList a).bind fun _ ↦ (Script.sendList b).bind f := by
  induction a with
  | nil => rfl
  | cons x a ih => simp only [List.cons_append, Script.sendList, Script.bind, ih]

theorem script_sampleN_two_bind {β : Type} (f : List E → Script β) :
    (Script.sampleN 2).bind f = Script.sample fun x ↦ Script.sample fun y ↦ f [x, y] := rfl

theorem script_sampleN_one_bind {β : Type} (f : List E → Script β) :
    (Script.sampleN 1).bind f = Script.sample fun x ↦ f [x] := rfl

theorem interp_eq (a b y : E) : interp a b y = a * (1 + y) + b * y := by
  simp only [interp]; ring

theorem multilinearEval_two (a b y : E) : multilinearEval [a, b] [y] = interp a b y := by
  simp [multilinearEval, foldPairs, interp_eq]

theorem multilinearEval_four (a b c d low high : E) :
    multilinearEval [a, b, c, d] [low, high] =
      interp (interp a b low) (interp c d low) high := by
  simp [multilinearEval, foldPairs, interp_eq]

theorem toList_two {T : Array E} (h : T.size = 2) : T.toList = [T.getD 0 0, T.getD 1 0] := by
  apply List.ext_getElem (by simp [h])
  intro i h1 h2
  simp only [Array.length_toList] at h1
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl <;> simp [Array.getD_eq_getD_getElem?, h]

theorem toList_four {T : Array E} (h : T.size = 4) :
    T.toList = [T.getD 0 0, T.getD 1 0, T.getD 2 0, T.getD 3 0] := by
  apply List.ext_getElem (by simp [h])
  intro i h1 h2
  simp only [Array.length_toList] at h1
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> simp [Array.getD_eq_getD_getElem?, h]

/-! ## The layers -/

variable {V : VerticalKernels}

/-- The binary layer's tails of a stored level of two nodes. -/
theorem tails_eq {s T : Array E} (h : LevelRep s T) (hT : T.size = 2) :
    (if s.size = 2 then (s.getD 0 0, s.getD 1 0) else (s.getD 0 0, 1)) = (T.getD 0 0, T.getD 1 0) := by
  obtain ⟨h0, hle, hval⟩ := h
  rw [hval 0 (by omega), hval 1 (by omega), getD_of_lt (show 0 < s.size by omega) 0 1]
  split
  · rw [getD_of_lt (show 1 < s.size by omega) 0 1]
  · rw [getD_ge (by omega)]

/-- **The binary root layer is the specification's step of one level** from the empty point. -/
theorem binaryLayer_eq {layers : Fin 3 → Array (Array E)} {T : Fin 3 → Array E} {layer : Nat}
    (h : ∀ t, LevelRep ((layers t).getD (layer - 1) #[]) (T t)) (hT : ∀ t, (T t).size = 2)
    (s : GkrState) (hs : s.point = []) {β : Type} (F : List E → (Fin 3 → E) → Script β)
    (G : List E → List E → Script β)
    (hFG : ∀ pt vs, pt.length = 1 → F pt vs = G pt [vs 0, vs 1, vs 2]) :
    (binaryLayer layers layer).bind (fun r ↦ F r.1 r.2) =
      (gkrStepA (T 0) (T 1) (T 2) 1 s).bind (fun s' ↦ G s'.point s'.values) := by
  have ht := fun t ↦ tails_eq (h t) (hT t)
  simp only [binaryLayer, gkrStepA, hs, List.map_nil, sumcheckBy, script_bind_assoc,
    script_ret_bind, script_sampleE_bind, script_sample_bind]
  congr 1
  funext _
  simp only [ht, toList_two (hT 0), toList_two (hT 1), toList_two (hT 2)]
  simp (disch := simp) only [← script_sendList_append, List.cons_append, List.nil_append,
    script_sampleN_one_bind, multilinearEval_two, List.append_nil, hFG]

/-- The trees a radix-four layer starts from: the stored level, the identity's runs coarsened. -/
theorem treeOk_new {s T : Array E} (h : LevelRep s T) {rc : Nat} (hT : T.size = 4 * 2 ^ rc)
    {ones : List (Nat × Nat)} (hv : OnesValid T ones) (hs : Sorted ones) :
    TreeOk ({ (LayerState.new s (2 ^ rc) : LayerState V) with ones := ones }) T rc := by
  obtain ⟨h0, hle, hval⟩ := h
  have hsz : (s ++ Array.replicate (4 * ((max s.size 1 + 3) / 4) - s.size) (1 : E)).size =
      4 * ((max s.size 1 + 3) / 4) := by simp; omega
  have hfull : fullT (s ++ Array.replicate (4 * ((max s.size 1 + 3) / 4) - s.size) 1) (2 ^ rc) = T := by
    apply Array.ext
    · rw [size_fullT, hT]
    · intro i h1 h2
      rw [Array.getElem_eq_getD 0, Array.getElem_eq_getD 0, getD_fullT _ _ (by rw [size_fullT] at h1; exact h1),
        hval i h2]
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_append]
      split
      · rfl
      · rename_i hi
        simp only [Array.getElem?_replicate]
        split
        · rw [Array.getElem?_eq_none (show s.size ≤ i by omega)]; rfl
        · rw [Array.getElem?_eq_none (show s.size ≤ i by omega)]
  have hrows : (({ (LayerState.new s (2 ^ rc) : LayerState V) with ones := ones }) : LayerState V).rows =
      s ++ Array.replicate (4 * ((max s.size 1 + 3) / 4) - s.size) 1 := rfl
  refine ⟨⟨?_, ?_, ?_⟩, hs, rfl, ?_⟩
  · rw [hrows, hsz]; omega
  · rw [hrows, hsz]; simp only [LayerState.new]; omega
  · rw [hrows]; simp only [LayerState.new]; rw [hfull]; exact hv
  · rw [hrows]; exact hfull

/-- The tree's first message is its table's. -/
theorem roundMessage_eq (hV : V.Sound) (threads : Nat) {st : LayerState V} {T : Array E} {rc : Nat}
    (ht : TreeOk st T rc) (hg : st.groups = #[]) (point : List E) (hp : point.length = rc)
    (hrc : 0 < rc) :
    st.roundMessage threads (SplitEq.new (point.drop 1)) = msg4 (treeRound T point) := by
  have hrows := rows_of_groups st hg
  have hlen : (point.drop 1).length + 1 = rc := by rw [List.length_drop]; omega
  have hn : st.logicalRows = 2 * 2 ^ (point.drop 1).length := by
    rw [ht.rows, ← hlen, Nat.pow_succ]; omega
  have hrep := ht.rep
  rw [hrows] at hrep
  have htab := ht.table
  rw [hrows] at htab
  obtain ⟨x, xs, rfl⟩ : ∃ x xs, point = x :: xs := by
    cases point with
    | nil => simp at hp; omega
    | cons x xs => exact ⟨x, xs, rfl⟩
  rw [← htab]
  have hd : List.drop 1 (x :: xs) = xs := rfl
  rw [hd] at hn ⊢
  simp only [LayerState.roundMessage]
  split
  · rename_i hv
    have h10 := le_of_verticalRows (ht.rows ▸ hv)
    have hm := hV.message st.values st.ones xs x (hn ▸ hrep) ht.sorted (by simp at hlen; omega)
    rw [← hn] at hm
    exact hm
  · exact roundMessageScalar_eq threads st xs x hrep ht.sorted hn

theorem finRange_map_four {α : Type} (g : Fin 4 → α) : (List.finRange 4).map g = [g 0, g 1, g 2, g 3] :=
  rfl

theorem finRange_flatMap_three {α : Type} (g : Fin 3 → List α) :
    (List.finRange 3).flatMap g = g 0 ++ (g 1 ++ (g 2 ++ [])) := rfl

/-- The last trees' children are the specification's last tables. -/
theorem children_eq {st : LayerState V} {T : Array E} (ht : TreeOk st T 0) (hg : st.groups = #[]) :
    T.toList = [st.children 0, st.children 1, st.children 2, st.children 3] := by
  have htab := ht.table
  rw [rows_of_groups st hg, ht.rows, pow_zero] at htab
  have hsz : T.size = 4 := by rw [← htab, size_fullT]; simp
  rw [toList_four hsz, ← htab]
  simp only [LayerState.children, getD_fullT _ 1 (show (0 : Nat) < 4 * 1 by omega),
    getD_fullT _ 1 (show (1 : Nat) < 4 * 1 by omega), getD_fullT _ 1 (show (2 : Nat) < 4 * 1 by omega),
    getD_fullT _ 1 (show (3 : Nat) < 4 * 1 by omega)]
  rfl

/-- **A radix-four layer is the specification's step of two levels.** -/
theorem quaternaryLayer_eq (hV : V.Sound) (threads mu : Nat) (ids : Fin 3 → List (Nat × Nat))
    (layers : Fin 3 → Array (Array E)) (T : Fin 3 → Array E) (layer : Nat)
    (h : ∀ t, LevelRep ((layers t).getD (layer - 2) #[]) (T t))
    (hT : ∀ t, (T t).size = 4 * 2 ^ (mu - layer)) (hv : ∀ t, OnesValid (T t) (coarsen (ids t) layer))
    (hs : ∀ t, Sorted (ids t)) (s : GkrState) (hp : s.point.length = mu - layer) {β : Type}
    (F : List E → (Fin 3 → E) → Script β) (G : List E → List E → Script β)
    (hFG : ∀ pt vs, pt.length = mu - layer + 2 → F pt vs = G pt [vs 0, vs 1, vs 2]) :
    (quaternaryLayer V threads mu ids layers layer s.point).bind (fun r ↦ F r.1 r.2) =
      (gkrStepA (T 0) (T 1) (T 2) 2 s).bind (fun s' ↦ G s'.point s'.values) := by
  have hok : ∀ t, TreeOk ({ (LayerState.new ((layers t).getD (layer - 2) #[]) (2 ^ (mu - layer)) :
      LayerState V) with ones := coarsen (ids t) layer }) (T t) (mu - layer) :=
    fun t ↦ treeOk_new (h t) (hT t) (hv t) (sorted_coarsen (hs t) layer)
  simp only [quaternaryLayer, gkrStepA, script_bind_assoc, script_sampleE_bind, script_sample_bind]
  congr 1
  funext lambda
  refine rounds_eq hV threads s.point lambda (mu - layer) (mu - layer) _ _ _ _
    ⟨T 0, T 1, T 2, s.point⟩ ?_ le_rfl (by simp) hp (fun t ↦ ?_) (fun _ t ↦ rfl) (fun hrc t ↦ ?_)
  · intro trees st hfin l hl
    have h0 : st.t₀.toList = _ := children_eq (hfin 0).1 (hfin 0).2
    have h1 : st.t₁.toList = _ := children_eq (hfin 1).1 (hfin 1).2
    have h2 : st.t₂.toList = _ := children_eq (hfin 2).1 (hfin 2).2
    simp (disch := simp [hl]) only [finRange_flatMap_three, finRange_map_four, h0, h1, h2,
      List.append_nil, ← script_sendList_append, script_sampleN_two_bind, script_ret_bind,
      List.cons_append, List.nil_append, multilinearEval_four, hFG]
  · fin_cases t <;> exact hok _
  · have hok' := hok t
    dsimp only at hok'
    simp only [hrc, ite_true]
    rw [roundMessage_eq hV threads hok' rfl s.point hp hrc]
    fin_cases t <;> rfl

end ProverAsm.Model.Gkr

end
