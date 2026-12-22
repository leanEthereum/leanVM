module

public import ProverAsm.Model.Whir.Induce.Rows

/-!
# Pass 2 of the sparse induction

`transposeRows_spec`: a replica's plan takes a tile from step `lw` to step `lw + k`.
`runReplica_spec`: the tile read from `stage` holds step `lw` (zero for a window not occupied),
then step `lw + k`. `pass2_spec`: `kept` at `u < 2^(k+lw)` is the sum over the replicas of step
`lw + k` at `u` of each replica.
-/

@[expose] public section

namespace ProverAsm.Model.Whir.Induce

open LeanVM.Parameters LeanVM.Prover ProverAsm.Model.Ntt Finset

theorem zip_range_eq {α : Type} (l : List α) (d : α) :
    (List.range l.length).zip l = (List.range l.length).map fun j ↦ (j, l.getD j d) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_zip, List.getElem_range, List.getElem_map, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by simpa using h2), Option.getD_some]

/-- **A replica's plan on a tile**: from step `lw` to step `lw + k`. -/
theorem transposeRows_spec (L : List (Nat × E)) (lw k sl rep c : Nat) (hsl : sl ≤ lw) (hc : c < 2 ^ (lw - sl))
    (hs : lw + k ≤ 64) (plan : List (List (Nat × K))) (hlen : plan.length = k)
    (hplan : ∀ j < k, StepOk L lw k rep j (plan.getD j [])) (tile : Array E)
    (h : TileInv L lw k sl rep c lw tile) :
    TileInv L lw k sl rep c (lw + k) (transposeRows tile k plan) := by
  rw [transposeRows, zip_range_eq plan [], hlen, List.foldl_map]
  suffices ∀ J ≤ k, TileInv L lw k sl rep c (lw + J) ((List.range J).foldl (fun tile j ↦
      (plan.getD j []).foldl (fun t bt ↦ transposeButterflyExt bt.2 t (bt.1 * (tile.size >>> (k - 1 - j)))
        ((tile.size >>> (k - 1 - j)) / 2)) tile) tile) from this k le_rfl
  intro J
  induction J with
  | zero => intro _; exact h
  | succ J ih =>
    intro hJ
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hi := ih (by omega)
    generalize (List.range J).foldl _ tile = T at hi ⊢
    have hlen' : T.size >>> (k - 1 - J) = 2 * (2 ^ J * 2 ^ sl) := by
      rw [hi.1, Nat.shiftRight_eq_div_pow, show 2 ^ k = 2 ^ (k - 1 - J) * (2 * 2 ^ J) by
        rw [← pow_succ', ← pow_add]; congr 1; omega, Nat.mul_assoc,
        Nat.mul_div_cancel_left _ (Nat.two_pow_pos _), Nat.mul_assoc]
    rw [hlen', show 2 * (2 ^ J * 2 ^ sl) / 2 = 2 ^ J * 2 ^ sl by omega]
    exact rowStep_spec L lw k sl rep c J hsl hc (by omega) (by omega) _ (hplan J (by omega)) T hi

/-- What pass 2 reads: `stage` holds step `lw` in the strips of the occupied windows, and
`occupied` marks the windows holding a nonzero. -/
structure StageOk (L : List (Nat × E)) (lw k R sl : Nat) (occupied : Array Bool) (stage : Array E) : Prop where
  occSize : occupied.size = 2 ^ (R + k)
  occ : ∀ w < occupied.size, occupied.getD w false = true ↔ ∃ pv ∈ L, pv.1 >>> lw = w
  val : ∀ w < occupied.size, occupied.getD w false = true → ∀ c < 2 ^ (lw - sl), ∀ e < 2 ^ sl,
    stage.getD (stageIdx lw k sl w c e) 0 = partialT L lw (w * 2 ^ lw + c * 2 ^ sl + e)

theorem mul_add_lt_mul {a b A B : Nat} (ha : a < A) (hb : b < B) : a * B + b < A * B := by
  have := Nat.mul_le_mul_right B (show a + 1 ≤ A by omega)
  rw [Nat.succ_mul] at this
  omega

/-- **A replica's tile in pass 2**: read from `stage`, then its plan, it holds step `lw + k`. -/
theorem runReplica_spec (L : List (Nat × E)) (lw k R sl : Nat) (hsl : sl ≤ lw) (hs : lw + k ≤ 64)
    (occupied : Array Bool) (stage : Array E) (hst : StageOk L lw k R sl occupied stage)
    (plans : List (List (List (Nat × K)))) (rep : Nat) (hrep : rep < 2 ^ R)
    (hplan : (plans.getD rep []).length = k ∧ ∀ j < k, StepOk L lw k rep j ((plans.getD rep []).getD j []))
    (c : Nat) (hc : c < 2 ^ (lw - sl)) (tile : Array E) (htile : tile.size = 2 ^ k * 2 ^ sl) :
    TileInv L lw k sl rep c (lw + k)
      (runReplica occupied stage plans k (2 ^ k) (2 ^ k * 2 ^ lw) (2 ^ sl) c tile rep) := by
  rw [runReplica]
  apply transposeRows_spec L lw k sl rep c hsl hc hs _ hplan.1 hplan.2
  have hP := Nat.two_pow_pos sl
  have hw := foldl2_set_getD (2 ^ k) (2 ^ sl) (fun r e ↦ r * 2 ^ sl + e)
    (fun r e ↦ if occupied.getD (rep * 2 ^ k + r) false = true then
      stage.getD (rep * (2 ^ k * 2 ^ lw) + (c * 2 ^ k + r) * 2 ^ sl + e) 0 else 0)
    (fun x ↦ partialT L lw (tilePos lw k sl rep c x)) 0 tile
    (fun r hr e he ↦ by rw [htile]; exact mul_add_lt_mul hr he)
    (fun r hr e he ↦ by
      have hdiv : (r * 2 ^ sl + e) / 2 ^ sl = r := by rw [aligned_div _ _ _ hP, Nat.div_eq_of_lt he, Nat.add_zero]
      have hmod : (r * 2 ^ sl + e) % 2 ^ sl = e := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt he]
      have hpos : tilePos lw k sl rep c (r * 2 ^ sl + e) = (rep * 2 ^ k + r) * 2 ^ lw + c * 2 ^ sl + e := by
        rw [tilePos, hdiv, hmod, Nat.add_assoc]
      have hwlt : rep * 2 ^ k + r < occupied.size := by
        rw [hst.occSize, pow_add]; exact mul_add_lt_mul hrep hr
      show (if occupied.getD (rep * 2 ^ k + r) false = true then
        stage.getD (rep * (2 ^ k * 2 ^ lw) + (c * 2 ^ k + r) * 2 ^ sl + e) 0 else 0) = _
      rw [hpos]
      by_cases ho : occupied.getD (rep * 2 ^ k + r) false = true
      · rw [ite_of_pos ho]
        have hidx : stageIdx lw k sl (rep * 2 ^ k + r) c e = rep * (2 ^ k * 2 ^ lw) + (c * 2 ^ k + r) * 2 ^ sl + e := by
          rw [stageIdx, aligned_div _ _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hr, Nat.add_zero, Nat.add_comm _ r,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
        rw [← hidx, hst.val _ hwlt ho c hc e he]
      · rw [ite_of_neg ho]
        symm
        apply partialT_eq_zero
        intro qw hqw he'
        apply ho
        rw [hst.occ _ hwlt]
        refine ⟨qw, hqw, ?_⟩
        rw [he', ← hpos, tilePos_shift lw k sl rep c _ hsl hc, hdiv])
  refine ⟨by rw [size_foldl2_set, htile], fun x hx ↦ ?_⟩
  exact (hw x).1 ⟨x / 2 ^ sl, (Nat.div_lt_iff_lt_mul hP).mpr hx, x % 2 ^ sl, Nat.mod_lt _ hP,
    Nat.div_add_mod' x _⟩

/-- The replicas' plans, each `k` steps `StepOk`. -/
def PlansOk (L : List (Nat × E)) (lw k R : Nat) (plans : List (List (List (Nat × K)))) : Prop :=
  ∀ rep < 2 ^ R, (plans.getD rep []).length = k ∧ ∀ j < k, StepOk L lw k rep j ((plans.getD rep []).getD j [])

/-- The value `kept` takes at `u`: step `lw + k` at `u` summed over the replicas. -/
def keptVal (L : List (Nat × E)) (lw k R : Nat) (u : Nat) : E :=
  ∑ rep ∈ range (2 ^ R), partialT L (lw + k) (rep * (2 ^ k * 2 ^ lw) + u)

theorem zipWith_add_getD (a b : Array E) (h : a.size = b.size) (x : Nat) :
    (Array.zipWith (· + ·) a b).getD x 0 = a.getD x 0 + b.getD x 0 := by
  by_cases hx : x < a.size
  · simp [Array.getD_eq_getD_getElem?, hx, show x < b.size by omega]
  · simp [Array.getD_eq_getD_getElem?, hx, show ¬ x < b.size by omega]

/-- **Pass 2's task `c`**: `kept` at row `r'`, column `c·2^sl + e` is `keptVal`. -/
theorem pass2Task_spec (L : List (Nat × E)) (lw k R sl : Nat) (hsl : sl ≤ lw) (hs : lw + k ≤ 64)
    (occupied : Array Bool) (stage : Array E) (hst : StageOk L lw k R sl occupied stage)
    (plans : List (List (List (Nat × K)))) (hplans : PlansOk L lw k R plans) (c : Nat) (hc : c < 2 ^ (lw - sl))
    (sc : Array E × Array E) (hsc : sc.1.size = 2 ^ k * 2 ^ sl ∧ sc.2.size = 2 ^ k * 2 ^ sl) (kept : Array E)
    (hkept : kept.size = 2 ^ k * 2 ^ lw) :
    let res := pass2Task occupied stage plans k (2 ^ k) (2 ^ k * 2 ^ lw) (2 ^ sl) (2 ^ lw) (2 ^ R) (sc, kept) c
    (res.1.1.size = 2 ^ k * 2 ^ sl ∧ res.1.2.size = 2 ^ k * 2 ^ sl) ∧ res.2.size = 2 ^ k * 2 ^ lw ∧
      ∀ i, (kept.getD i 0 = keptVal L lw k R i → res.2.getD i 0 = keptVal L lw k R i) ∧
        ∀ r' < 2 ^ k, ∀ e < 2 ^ sl, i = r' * 2 ^ lw + c * 2 ^ sl + e → res.2.getD i 0 = keptVal L lw k R i := by
  intro res
  have hrun := fun rep (hrep : rep < 2 ^ R) (t : Array E) (ht : t.size = 2 ^ k * 2 ^ sl) ↦
    runReplica_spec L lw k R sl hsl hs occupied stage hst plans rep hrep (hplans rep hrep) c hc t ht
  -- The replicas summed.
  have hacc : ∀ n, n + 1 ≤ 2 ^ R →
      let r := (List.range' 1 n).foldl (fun (acc : Array E × Array E) replica ↦
        let tile := runReplica occupied stage plans k (2 ^ k) (2 ^ k * 2 ^ lw) (2 ^ sl) c acc.2 replica
        (Array.zipWith (· + ·) acc.1 tile, tile))
        (runReplica occupied stage plans k (2 ^ k) (2 ^ k * 2 ^ lw) (2 ^ sl) c sc.1 0, sc.2)
      r.1.size = 2 ^ k * 2 ^ sl ∧ r.2.size = 2 ^ k * 2 ^ sl ∧ ∀ x < 2 ^ k * 2 ^ sl,
        r.1.getD x 0 = ∑ rep ∈ range (n + 1), partialT L (lw + k) (tilePos lw k sl rep c x) := by
    intro n
    induction n with
    | zero =>
      intro hn
      have h0 := hrun 0 (by omega) sc.1 hsc.1
      exact ⟨h0.1, hsc.2, fun x hx ↦ by simp [h0.2 x hx]⟩
    | succ n ih =>
      intro hn
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil]
      generalize (List.range' 1 n).foldl _ _ = acc at h1 h2 h3 ⊢
      have ht := hrun (1 + 1 * n) (by omega) acc.2 h2
      refine ⟨by rw [Array.size_zipWith, h1, ht.1, Nat.min_self], ht.1, fun x hx ↦ ?_⟩
      simp only
      rw [zipWith_add_getD _ _ (by rw [h1, ht.1]), h3 x hx, ht.2 x hx, sum_range_succ _ (n + 1),
        show 1 + 1 * n = n + 1 by omega]
  obtain ⟨hs1, hs2, hs3⟩ := hacc (2 ^ R - 1) (by have := Nat.two_pow_pos R; omega)
  rw [show 2 ^ R - 1 + 1 = 2 ^ R by have := Nat.two_pow_pos R; omega] at hs3
  have hP := Nat.two_pow_pos sl
  have hw := foldl2_set_getD (2 ^ k) (2 ^ sl) (fun r' e ↦ r' * 2 ^ lw + c * 2 ^ sl + e)
    (fun r' e ↦ ((List.range' 1 (2 ^ R - 1)).foldl (fun (acc : Array E × Array E) replica ↦
        let tile := runReplica occupied stage plans k (2 ^ k) (2 ^ k * 2 ^ lw) (2 ^ sl) c acc.2 replica
        (Array.zipWith (· + ·) acc.1 tile, tile))
        (runReplica occupied stage plans k (2 ^ k) (2 ^ k * 2 ^ lw) (2 ^ sl) c sc.1 0, sc.2)).1.getD
          (r' * 2 ^ sl + e) 0)
    (keptVal L lw k R) 0 kept
    (fun r' hr e he ↦ by
      rw [hkept, Nat.add_assoc]
      exact mul_add_lt_mul hr (by have := strip_lt lw sl c e hsl hc; rwa [Nat.mod_eq_of_lt he] at this))
    (fun r' hr e he ↦ by
      rw [hs3 _ (mul_add_lt_mul hr he), keptVal]
      refine sum_congr rfl fun rep _ ↦ ?_
      congr 1
      rw [tilePos, aligned_div _ _ _ hP, Nat.div_eq_of_lt he, Nat.add_zero, Nat.add_comm _ e,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt he]
      ring)
  refine ⟨⟨hs1, hs2⟩, by simp only [res, pass2Task]; rw [size_foldl2_set, hkept], fun i ↦ ⟨fun hi ↦ ?_, ?_⟩⟩
  · by_cases hcov : ∃ r' < 2 ^ k, ∃ e < 2 ^ sl, r' * 2 ^ lw + c * 2 ^ sl + e = i
    · exact (hw i).1 hcov
    · rw [← hi]; exact (hw i).2 hcov
  · intro r' hr e he hi
    exact (hw i).1 ⟨r', hr, e, he, hi.symm⟩

end ProverAsm.Model.Whir.Induce

end
