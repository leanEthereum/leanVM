module

public import ProverAsm.Model.Whir.Induce.Pass2

/-!
# The sparse induction and the dispatch are the query table

`pass2_spec`: `kept` is `keptVal` at every position. `transposeForwardNttSparseExtWith_eq`: for
any window and strip sizes and any chunk sizes, the sparse transform of the queries' weights on a
domain of `2^(m+R)` positions is the specification's `queryTableA m queries weights`.
`induceBasisViaNtt_eq` and `induceBasisAuto_eq` follow, the latter with the dense path's
`induceBasis_eq`.
-/

@[expose] public section

namespace ProverAsm.Model.Whir.Induce

open LeanVM.Parameters LeanVM.Prover ProverAsm.Model.Ntt Finset

/-- **Pass 2**: `kept` is `keptVal` at every position of the message domain. -/
theorem pass2_spec (L : List (Nat × E)) (lw k R sl : Nat) (hsl : sl ≤ lw) (hs : lw + k ≤ 64)
    (occupied : Array Bool) (stage : Array E) (hst : StageOk L lw k R sl occupied stage)
    (plans : List (List (List (Nat × K)))) (hplans : PlansOk L lw k R plans) (chunk : Nat) (hc : 0 < chunk) :
    (pass2 occupied stage plans k (2 ^ k) (2 ^ k * 2 ^ lw) (2 ^ sl) (2 ^ lw) (2 ^ R) chunk).size = 2 ^ k * 2 ^ lw ∧
    ∀ u < 2 ^ k * 2 ^ lw,
      (pass2 occupied stage plans k (2 ^ k) (2 ^ k * 2 ^ lw) (2 ^ sl) (2 ^ lw) (2 ^ R) chunk).getD u 0 =
        keptVal L lw k R u := by
  have hwin : 2 ^ lw = 2 ^ (lw - sl) * 2 ^ sl := by rw [← pow_add]; congr 1; omega
  have hcnt : 2 ^ lw / 2 ^ sl = 2 ^ (lw - sl) := by rw [hwin, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  let I : Nat → Array E → Prop := fun t kept ↦ kept.size = 2 ^ k * 2 ^ lw ∧
    ∀ c < t, ∀ r' < 2 ^ k, ∀ e < 2 ^ sl,
      kept.getD (r' * 2 ^ lw + c * 2 ^ sl + e) 0 = keptVal L lw k R (r' * 2 ^ lw + c * 2 ^ sl + e)
  have hfin : I (2 ^ lw / 2 ^ sl) (pass2 occupied stage plans k (2 ^ k) (2 ^ k * 2 ^ lw) (2 ^ sl) (2 ^ lw) (2 ^ R)
      chunk) := by
    apply forEachChunk_inv _ chunk hc _ _ _
      (fun sc : Array E × Array E ↦ sc.1.size = 2 ^ k * 2 ^ sl ∧ sc.2.size = 2 ^ k * 2 ^ sl) I
      (by simp) _ ⟨by simp, fun c hc ↦ absurd hc (Nat.not_lt_zero _)⟩
    intro sc o c hct hsc hI
    rw [hcnt] at hct
    obtain ⟨h1, h2, h3⟩ := pass2Task_spec L lw k R sl hsl hs occupied stage hst plans hplans c hct sc hsc o hI.1
    refine ⟨h1, h2, fun c' hc' r' hr e he ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hc' with hlt | rfl
    · exact (h3 _).1 (hI.2 c' hlt r' hr e he)
    · exact (h3 _).2 r' hr e he rfl
  rw [hcnt] at hfin
  refine ⟨hfin.1, fun u hu ↦ ?_⟩
  have hP := Nat.two_pow_pos sl
  have hr : u / 2 ^ lw < 2 ^ k := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr hu
  have hm : u % 2 ^ lw < 2 ^ lw := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hc' : u % 2 ^ lw / 2 ^ sl < 2 ^ (lw - sl) := (Nat.div_lt_iff_lt_mul hP).mpr (by rw [← hwin]; exact hm)
  have hu' : u = u / 2 ^ lw * 2 ^ lw + u % 2 ^ lw / 2 ^ sl * 2 ^ sl + u % 2 ^ lw % 2 ^ sl := by
    rw [Nat.add_assoc, Nat.div_add_mod' (u % 2 ^ lw), Nat.div_add_mod']
  rw [hu']
  exact hfin.2 _ hc' _ hr _ (Nat.mod_lt _ hP)

theorem min_two_pow (a b : Nat) : min (2 ^ a) (2 ^ b) = 2 ^ min a b := by
  rcases le_total a b with h | h
  · rw [Nat.min_eq_left h, Nat.min_eq_left (Nat.pow_le_pow_right (by decide) h)]
  · rw [Nat.min_eq_right h, Nat.min_eq_right (Nat.pow_le_pow_right (by decide) h)]

theorem zip_swap' {α β : Type} : ∀ (l₁ : List α) (l₂ : List β), (l₁.zip l₂).map Prod.swap = l₂.zip l₁
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: l₁, b :: l₂ => by simp [zip_swap' l₁ l₂]

/-- **The sparse transform is the query table**: for any window and strip sizes and chunk sizes,
on a domain of `2^(m+R)` positions holding the queries, `m + R ≤ 63`. -/
theorem transposeForwardNttSparseExtWith_eq (windowLog stripLog chunk1 chunk2 m R : Nat) (hc1 : 0 < chunk1)
    (hc2 : 0 < chunk2) (hD : m + R ≤ 63) (positions : List Nat) (values : List E)
    (hq : ∀ q ∈ positions, q < 2 ^ (m + R)) :
    transposeForwardNttSparseExtWith windowLog stripLog chunk1 chunk2 (AdditiveNtt.standard (m + R)) positions
      values (m + R) R = queryTableA m positions values := by
  set lw := min windowLog m with hlw
  set k := m - lw with hk
  set sl := min stripLog lw with hsl
  have hm : m + R - R = m := by omega
  have hkeep : 2 ^ m = 2 ^ k * 2 ^ lw := by rw [← pow_add]; congr 1; omega
  have hocc : 2 ^ (m + R - lw) = 2 ^ (R + k) := by congr 1; omega
  set L := (positions.zip values).mergeSort fun a b ↦ decide (a.1 ≤ b.1) with hL
  set occupied := L.foldl (fun occ pv ↦ occ.set! (pv.1 >>> lw) true) (Array.replicate (2 ^ (R + k)) false)
    with hoccd
  have hunf : transposeForwardNttSparseExtWith windowLog stripLog chunk1 chunk2 (AdditiveNtt.standard (m + R))
      positions values (m + R) R =
      pass2 occupied (pass1 (AdditiveNtt.standard (m + R)) L occupied (m + R) lw (2 ^ k) (2 ^ k * 2 ^ lw) (2 ^ sl)
        chunk1) ((List.range (2 ^ R)).map fun rep ↦
          replicaPlan (AdditiveNtt.standard (m + R)) occupied (m + R) lw k (2 ^ k) rep)
        k (2 ^ k) (2 ^ k * 2 ^ lw) (2 ^ sl) (2 ^ lw) (2 ^ R) chunk2 := by
    simp only [transposeForwardNttSparseExtWith, hm, ← hlw, ← hk, hocc, hkeep, min_two_pow, ← hsl]
    rfl
  have hlwm : lw ≤ m := by omega
  have hsorted : L.Pairwise fun a b ↦ a.1 ≤ b.1 := by
    have := List.pairwise_mergeSort (le := fun a b : Nat × E ↦ decide (a.1 ≤ b.1))
      (fun a b c h1 h2 ↦ by simp at *; omega) (fun a b ↦ by simp; omega) (positions.zip values)
    simpa using this
  have hperm : L.Perm (positions.zip values) := List.mergeSort_perm _ _
  have hLlt : ∀ pv ∈ L, pv.1 < 2 ^ (m + R) := fun pv hpv ↦
    hq _ (List.of_mem_zip (hperm.mem_iff.mp hpv)).1
  have hD' : 2 ^ (m + R) = 2 ^ (R + k) * 2 ^ lw := by rw [← pow_add]; congr 1; omega
  have hshift : ∀ pv ∈ L, pv.1 >>> lw < 2 ^ (R + k) := fun pv hpv ↦ by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← hD']
    exact hLlt pv hpv
  have hosz : occupied.size = 2 ^ (R + k) := size_occupied L lw _
  have hospec : ∀ w < occupied.size, occupied.getD w false = true ↔ ∃ pv ∈ L, pv.1 >>> lw = w :=
    fun w _ ↦ occupied_spec L lw _ hshift w
  have g : Geom (m + R) lw k R sl := ⟨hD, by omega, by omega⟩
  have hp1 := pass1_spec L hsorted (m + R) lw k R sl g occupied hosz chunk1 hc1
  have hst : StageOk L lw k R sl occupied
      (pass1 (AdditiveNtt.standard (m + R)) L occupied (m + R) lw (2 ^ k) (2 ^ k * 2 ^ lw) (2 ^ sl) chunk1) :=
    ⟨hosz, hospec, hp1.2⟩
  have hplans : PlansOk L lw k R ((List.range (2 ^ R)).map fun rep ↦
      replicaPlan (AdditiveNtt.standard (m + R)) occupied (m + R) lw k (2 ^ k) rep) := by
    intro rep hrep
    have hget : ((List.range (2 ^ R)).map fun rep ↦
        replicaPlan (AdditiveNtt.standard (m + R)) occupied (m + R) lw k (2 ^ k) rep).getD rep [] =
        replicaPlan (AdditiveNtt.standard (m + R)) occupied (m + R) lw k (2 ^ k) rep := by
      simp [List.getD_eq_getElem?_getD, hrep]
    rw [hget]
    exact replicaPlan_spec L (m + R) lw k R rep ⟨hD, by omega, hrep⟩ occupied hosz hospec
  obtain ⟨hsz, hval⟩ := pass2_spec L lw k R sl (by omega) (by omega) occupied _ hst _ hplans chunk2 hc2
  rw [hunf]
  apply Array.ext
  · rw [hsz, size_queryTableA, hkeep]
  · intro u h1 h2
    have hu : u < 2 ^ m := by rwa [size_queryTableA] at h2
    have := hval u (by rw [← hkeep]; exact hu)
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1, Option.getD_some] at this
    rw [this, keptVal, show lw + k = m by omega, ← hkeep, sum_partialT L m R u hu hLlt,
      Array.getElem_eq_getD 0, queryTableA_getD m positions values u hu, ← zip_swap', List.map_map]
    exact (hperm.map _).sum_eq

/-- **`induce_basis_via_ntt` is the query table**, for any chunk sizes, `m + R ≤ 63`, the queries
below `2^(m+R)`. -/
theorem induceBasisViaNtt_eq (chunk1 chunk2 m R : Nat) (hc1 : 0 < chunk1) (hc2 : 0 < chunk2) (hD : m + R ≤ 63)
    (queries : List Nat) (weights : List E) (hq : ∀ q ∈ queries, q < 2 ^ (m + R)) :
    induceBasisViaNtt chunk1 chunk2 m R queries weights = queryTableA m queries weights :=
  transposeForwardNttSparseExtWith_eq 10 4 chunk1 chunk2 m R hc1 hc2 hD queries weights hq

/-- **`induce_basis_auto` is the query table**, on either path: as many weights as queries, below
`2^(m+R)`, `m + R ≤ 63`, any chunk sizes. -/
theorem induceBasisAuto_eq (chunk1 chunk2 m R : Nat) (hc1 : 0 < chunk1) (hc2 : 0 < chunk2) (hD : m + R ≤ 63)
    (queries : List Nat) (weights : List E) (hlen : weights.length = queries.length)
    (hq : ∀ q ∈ queries, q < 2 ^ (m + R)) :
    induceBasisAuto chunk1 chunk2 m R queries weights = queryTableA m queries weights := by
  rw [induceBasisAuto]
  split
  · exact induceBasisViaNtt_eq chunk1 chunk2 m R hc1 hc2 hD queries weights hq
  · exact induceBasis_eq m (by omega) queries weights hlen

end ProverAsm.Model.Whir.Induce

end
