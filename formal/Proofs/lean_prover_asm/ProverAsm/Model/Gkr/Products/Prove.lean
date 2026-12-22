module

public import ProverAsm.Model.Gkr.Products.Walk

/-!
# The products' prover is `gkrA`

The walk over the layers is the specification's (`layersFrom_eq`), so `prove_products_with` makes
the moves of `gkrA` on the trees' layers, to the same point and values (`proveProducts_eq`).
-/

@[expose] public section

namespace ProverAsm.Model.Gkr

open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier

variable {V : VerticalKernels}

/-- The levels the products' prover stores, of the trees of the leaves `P t`, `2^mu` each, with
the leaves' runs of the identity `ids t`. -/
structure LayersOk (P : Fin 3 → Array E) (mu : Nat) (ids : Fin 3 → List (Nat × Nat))
    (layers : Fin 3 → Array (Array E)) : Prop where
  size : ∀ t, (P t).size = 2 ^ mu
  rep : ∀ t j, j ≤ mu → (j % 2 = 0 ∨ j = mu) → LevelRep ((layers t).getD j #[]) (treeLevel (P t) j)
  ones : ∀ t, LeafOnes (P t) (ids t)
  sorted : ∀ t, Sorted (ids t)

/-- **The walk over the layers is the specification's.** -/
theorem layersFrom_eq (hV : V.Sound) (threads mu : Nat) (ids : Fin 3 → List (Nat × Nat))
    (layers : Fin 3 → Array (Array E)) (P : Fin 3 → Array E) (h : LayersOk P mu ids layers)
    {β : Type} (F : List E → (Fin 3 → E) → Script β) (G : List E → List E → Script β)
    (hFG : ∀ pt vs, pt.length = mu → F pt vs = G pt [vs 0, vs 1, vs 2]) :
    ∀ (layer : Nat) (point : List E) (values : Fin 3 → E) (s : GkrState), layer ≤ mu →
      (layer = mu ∨ layer % 2 = 0) → s.point = point → point.length = mu - layer →
      s.values = [values 0, values 1, values 2] →
      (layersFrom V threads mu ids layers layer point values).bind (fun p ↦ F p.point p.values) =
        (gkrLayersA (treeLayers mu (P 0)) (treeLayers mu (P 1)) (treeLayers mu (P 2)) layer s).bind
          (fun s ↦ G s.point s.values)
  | 0, point, values, s, _, _, hs, hp, hv => by
    simp only [layersFrom, gkrLayersA, script_ret_bind]
    rw [hs, hv]
    exact hFG point values (by omega)
  | 1, point, values, s, hl, hm, hs, hp, _ => by
    have hmu : mu = 1 := by omega
    subst hmu
    simp only [layersFrom, gkrLayersA, script_bind_assoc, script_ret_bind]
    rw [getD_treeLayers 1 (P 0) 0 (by omega), getD_treeLayers 1 (P 1) 0 (by omega),
      getD_treeLayers 1 (P 2) 0 (by omega)]
    exact binaryLayer_eq (T := fun t ↦ treeLevel (P t) 0) (fun t ↦ h.rep t 0 (by omega) (by omega))
      (fun t ↦ by rw [size_treeLevel_pow (h.size t) (by omega)]; rfl) s
      (by rw [hs]; exact List.eq_nil_of_length_eq_zero (by omega)) _ _
      (fun pt vs hpt ↦ by rw [hFG pt vs hpt])
  | n + 2, point, values, s, hl, hm, hs, hp, _ => by
    simp only [layersFrom, gkrLayersA]
    split
    · rename_i hn
      have hmu : mu = n + 2 := by omega
      simp only [script_bind_assoc]
      rw [getD_treeLayers mu (P 0) (n + 1) (by omega), getD_treeLayers mu (P 1) (n + 1) (by omega),
        getD_treeLayers mu (P 2) (n + 1) (by omega)]
      exact binaryLayer_eq (layers := layers) (layer := n + 2) (T := fun t ↦ treeLevel (P t) (n + 1))
        (fun t ↦ h.rep t (n + 1) (by omega) (by omega))
        (fun t ↦ by rw [size_treeLevel_pow (h.size t) (by omega), show mu - (n + 1) = 1 by omega]; rfl) s
        (by rw [hs]; exact List.eq_nil_of_length_eq_zero (by omega))
        (fun pt vs ↦ (layersFrom V threads mu ids layers (n + 1) pt vs).bind fun p ↦ F p.point p.values)
        (fun pt vl ↦ (gkrLayersA (treeLayers mu (P 0)) (treeLayers mu (P 1)) (treeLayers mu (P 2))
          (n + 1) ⟨vl, pt⟩).bind fun s ↦ G s.point s.values)
        (fun pt vs hpt ↦ layersFrom_eq hV threads mu ids layers P h F G hFG (n + 1) pt vs ⟨_, pt⟩
          (by omega) (by omega) rfl (by omega) rfl)
    · rename_i hn
      simp only [script_bind_assoc]
      rw [getD_treeLayers mu (P 0) n (by omega), getD_treeLayers mu (P 1) n (by omega),
        getD_treeLayers mu (P 2) n (by omega)]
      rw [← hs] at hp ⊢
      exact quaternaryLayer_eq hV threads mu ids layers (fun t ↦ treeLevel (P t) n) (n + 2)
        (fun t ↦ h.rep t n (by omega) (by omega))
        (fun t ↦ by
          rw [size_treeLevel_pow (h.size t) (by omega), show mu - n = (mu - (n + 2)) + 2 by omega,
            Nat.pow_add]
          omega)
        (fun t ↦ onesValid_level (h.ones t) n) h.sorted s hp
        (fun pt vs ↦ (layersFrom V threads mu ids layers n pt vs).bind fun p ↦ F p.point p.values)
        (fun pt vl ↦ (gkrLayersA (treeLayers mu (P 0)) (treeLayers mu (P 1)) (treeLayers mu (P 2))
          n ⟨vl, pt⟩).bind fun s ↦ G s.point s.values)
        (fun pt vs hpt ↦ layersFrom_eq hV threads mu ids layers P h F G hFG n pt vs ⟨_, pt⟩
          (by omega) (by omega) rfl (by omega) rfl)

/-- **`prove_products_with` makes the moves of `gkrA`**, on the layers of the trees of the leaves
`P t`, `2^D` each, to the same point and values, for every thread count: the vertical kernels
meet their contract, the leaves represent the trees' leaf level and the two levels above it with
valid runs of the identity, the first tree has between `2^(D - 1)` and `2^D` stored leaves
(`log2_ceil`), and the first two trees' roots agree (the Rust asserts it before it sends
anything). -/
theorem proveProducts_eq (hV : V.Sound) (threads D : Nat) (leaves : Fin 3 → Leaves)
    (P : Fin 3 → Array E) (hD : log2Ceil (leaves 0).values.size = D)
    (hok : ∀ t, LeavesOk (P t) D (leaves t))
    (hroot : (treeLevel (P 1) D).getD 0 0 = (treeLevel (P 0) D).getD 0 0) :
    (proveProducts V threads leaves).bind
        (fun p ↦ .ret (p.point, [p.values 0, p.values 1, p.values 2])) =
      (gkrA D (treeLayers D (P 0)) (treeLayers D (P 1)) (treeLayers D (P 2))).bind
        (fun g ↦ .ret g.2) := by
  have hrep : ∀ t, ∀ j ≤ D, (j % 2 = 0 ∨ j = D) →
      LevelRep ((buildLayers V (leaves t) D).getD j #[]) (treeLevel (P t) j) :=
    fun t j hj hje ↦ levelRep_buildLayers hV (hok t) hj hje
  have hroots : ∀ t, ((buildLayers V (leaves t) D).getD D #[]).getD 0 0 = (treeLevel (P t) D).getD 0 0 := by
    intro t
    obtain ⟨h0, hle, hval⟩ := hrep t D le_rfl (Or.inr rfl)
    rw [hval 0 (by omega), getD_of_lt h0 0 1]
  simp only [proveProducts, gkrA, hD, Script.sendE, script_bind_assoc, script_ret_bind]
  simp only [Script.bind]
  rw [getD_treeLayers D (P 0) D le_rfl, getD_treeLayers D (P 2) D le_rfl, hroots 0, hroots 2]
  congr 2
  exact layersFrom_eq hV threads D (fun t ↦ (leaves t).ones) (fun t ↦ buildLayers V (leaves t) D) P
    ⟨fun t ↦ (hok t).size, hrep, fun t ↦ (hok t).ones, fun t ↦ (hok t).sorted⟩
    (fun pt vs ↦ .ret (pt, [vs 0, vs 1, vs 2])) (fun pt vs ↦ .ret (pt, vs)) (fun _ _ _ ↦ rfl)
    D [] _ _ le_rfl (Or.inl rfl) rfl (by simp) (by simp only [hroots, hroot])

end ProverAsm.Model.Gkr

end
