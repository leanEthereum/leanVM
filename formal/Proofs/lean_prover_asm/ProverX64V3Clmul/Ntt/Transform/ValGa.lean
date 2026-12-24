module

public import ProverX64V3Clmul.Ntt.Transform.ValPM

/-!
# The gathered passes' loop: the window between passes

Inside the gathered passes' loop the window holds the passes run so far: those of the plan's (`Plan.gathered`)
before a layer `L` (`Call.gpre`, `Call.GPh`). The passes are consecutive from `start` to `deep_start`, so none
runs before `start` (`Call.gpre_start`), all before `deep_start` (`Call.gpre_deep`), and a pass `(L, g)` of the
plan's extends those before `L` to those before `L + g` (`Call.gpre_step`). `gatheredPasses_append`: the model runs
a list of passes one part after the other.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.Ntt LeanVM.Parameters

@[expose] public section

/-! ## The plan's passes -/

/-- A pass from `layer` on starts at `layer` or later. -/
theorem Plan.le_of_mem_gatheredFrom' (p : Plan) :
    ∀ fuel layer, ∀ x ∈ p.gatheredFrom fuel layer, layer ≤ x.1
  | 0, _, x, hx => by simp [Plan.gatheredFrom] at hx
  | fuel + 1, layer, x, hx => by
    simp only [Plan.gatheredFrom] at hx
    split at hx
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact Nat.le_refl _
      · exact Nat.le_trans (Nat.le_add_right _ _) (Plan.le_of_mem_gatheredFrom' p fuel _ x hx)
    · simp at hx

/-- A pass starts before `deep_start`. -/
theorem Plan.lt_of_mem_gatheredFrom' (p : Plan) :
    ∀ fuel layer, ∀ x ∈ p.gatheredFrom fuel layer, x.1 < p.deepStart
  | 0, _, x, hx => by simp [Plan.gatheredFrom] at hx
  | fuel + 1, layer, x, hx => by
    simp only [Plan.gatheredFrom] at hx
    split at hx
    · next h =>
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h
      · exact Plan.lt_of_mem_gatheredFrom' p fuel _ x hx
    · simp at hx

/-- **A pass `(L, g)` extends the passes before `L` to those before `L + g`**, for passes of at least one
layer (`1 ≤ max_g`). -/
theorem Plan.gatheredFrom_filter_step' (p : Plan) (hg : 1 ≤ p.maxG) :
    ∀ fuel layer, ∀ L g, (L, g) ∈ p.gatheredFrom fuel layer →
      (p.gatheredFrom fuel layer).filter (fun x ↦ decide (x.1 < L + g)) =
        (p.gatheredFrom fuel layer).filter (fun x ↦ decide (x.1 < L)) ++ [(L, g)]
  | 0, _, _, _, hx => by simp [Plan.gatheredFrom] at hx
  | fuel + 1, layer, L, g, hx => by
    simp only [Plan.gatheredFrom] at hx ⊢
    split at hx
    · next h =>
      simp only [h, ↓reduceIte]
      have hg0 : 1 ≤ min (p.deepStart - layer) p.maxG := by omega
      have hrest := Plan.le_of_mem_gatheredFrom' p fuel (layer + min (p.deepStart - layer) p.maxG)
      rcases List.mem_cons.1 hx with he | hx
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        rw [List.filter_cons_of_pos (by simp; omega), List.filter_cons_of_neg (by simp),
          List.filter_eq_nil_iff.mpr fun x hx ↦ by have := hrest x hx; simp; omega,
          List.filter_eq_nil_iff.mpr fun x hx ↦ by have := hrest x hx; simp; omega]
        rfl
      · have hL := hrest _ hx
        rw [List.filter_cons_of_pos (by simp; omega), List.filter_cons_of_pos (by simp; omega),
          Plan.gatheredFrom_filter_step' p hg fuel _ L g hx]
        rfl
    · simp at hx

/-- **The model runs a list of passes one part after the other.** -/
theorem gatheredPasses_append (pool : Pool) (t : AdditiveNtt) (p : Plan) (firstRow held : Nat) :
    ∀ (l1 l2 : List (Nat × Nat)) (src : Source) (s : Buf × Buf),
      gatheredPasses pool t p firstRow held (l1 ++ l2) src s =
        gatheredPasses pool t p firstRow held l2 (gatheredPasses pool t p firstRow held l1 src s).1
          (gatheredPasses pool t p firstRow held l1 src s).2
  | [], _, _, _ => rfl
  | _ :: rest, l2, _, _ => gatheredPasses_append pool t p firstRow held rest l2 _ _


section
variable [Kraken.Labels] {c : Call}

omit [Kraken.Labels] in
/-- No pass runs before `start`. -/
theorem Call.gpre_start {L : Nat} (h : L ≤ c.a.start) : c.gpre L = [] :=
  List.filter_eq_nil_iff.mpr fun x hx ↦ by
    have := Plan.le_of_mem_gatheredFrom' c.plan _ _ x hx
    simp only [decide_eq_true_eq]
    exact Nat.not_lt.mpr (Nat.le_trans h this)

omit [Kraken.Labels] in
/-- Every pass runs before `deep_start`. -/
theorem Call.gpre_deep : c.gpre c.plan.deepStart = c.plan.gathered :=
  List.filter_eq_self.mpr fun x hx ↦ by
    simpa using Plan.lt_of_mem_gatheredFrom' c.plan _ _ x hx

omit [Kraken.Labels] in
/-- A pass `(L, g)` of the plan's: the passes before `L + g` are those before `L` and it. -/
theorem Call.gpre_step {L g : Nat} (h : (L, g) ∈ c.plan.gathered) : c.gpre (L + g) = c.gpre L ++ [(L, g)] :=
  Plan.gatheredFrom_filter_step' c.plan (Plan.one_le_fit _ _) _ _ L g h

/-- The pool of `transform`'s threads that runs each count as one chunk. -/
def Call.pool1 (c : Call) : Pool := ⟨c.T, fun n ↦ [(0, n)], fun n ↦ by simp [IsChunking, List.range_eq_range']⟩

/-- **At the loop's start** (before `start`) the window holds the transpose's. -/
theorem Call.GPh.of_ph1 {L : Nat} (hL : L ≤ c.a.start) {d : MachineData} (h : c.PhN 1 d) : c.GPh L d := by
  obtain ⟨⟨f, hm⟩, hg⟩ := h
  refine ⟨⟨c.pool1, f, f, rfl, ?_⟩, hg⟩
  rwa [Call.gst, Call.gpre_start hL]

/-- **At the loop's end** (before `deep_start`) the window holds the gathered passes'. -/
theorem Call.GPh.ph2 {d : MachineData} (h : c.GPh c.plan.deepStart d) : c.PhN 2 d := by
  obtain ⟨⟨pool, f, z, hT, hm⟩, hg⟩ := h
  refine ⟨⟨pool, f, z, hT, ?_⟩, hg⟩
  rwa [Call.gst, Call.gpre_deep] at hm

end

section
variable [Host] {c : Call}

/-- **The phase-memory part meets what the gathered passes' loop needs of it**: the window holds the passes
before the cut's layer, which the loop's edges carry over. -/
theorem pm_loop : PMLoop c c.pm where
  e439 := by
    rintro g g' d d' hg h80 hs hk ⟨h, h17, h8, hP⟩
    refine ⟨h, (hg 17 (by decide)).trans h17, (hg 8 (by decide)).trans h8, ?_⟩
    rw [c.memAt_eq (i := 439) (by decide)] at hP
    unfold Call.memAt
    rw [ite_eq_left (.inl rfl)]
    exact Call.GPh.of_ph1 (by omega) (Call.PhN.walk h h17 h8 hs hk 1 hP)
  e461 := by
    rintro g g' d d' hg h80 hs hk ⟨h, h17, h8, hP⟩
    refine ⟨h, (hg 17 (by decide)).trans h17, (hg 8 (by decide)).trans h8, ?_⟩
    unfold Call.memAt at hP ⊢
    rw [ite_eq_left (.inl rfl)] at hP
    rw [ite_eq_left (.inr rfl), h80]
    exact Call.GPh.walk h h17 h8 hs hk hP
  e457 := by
    rintro g g' d d' hg h80 hs hk ⟨h, h17, h8, hP⟩
    refine ⟨h, (hg 17 (by decide)).trans h17, (hg 8 (by decide)).trans h8, ?_⟩
    unfold Call.memAt at hP ⊢
    rw [ite_eq_right (by decide), ite_eq_left rfl] at hP
    rw [ite_eq_left (.inl rfl), h80]
    exact Call.GPh.walk h h17 h8 hs hk hP
  e816 := by
    rintro g g' d d' hg he hs hk ⟨h, h17, h8, hP⟩
    refine ⟨h, (hg 17 (by decide)).trans h17, (hg 8 (by decide)).trans h8, ?_⟩
    unfold Call.memAt at hP
    rw [ite_eq_right (by decide), ite_eq_left rfl, he] at hP
    rw [c.memAt_eq (i := 816) (by decide)]
    exact (Call.GPh.walk h h17 h8 hs hk hP).ph2

end

end

end ProverX64V3Clmul.Ntt.Transform
