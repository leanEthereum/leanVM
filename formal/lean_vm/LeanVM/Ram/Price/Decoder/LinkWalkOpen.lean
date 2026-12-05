module

public import LeanVM.Ram.Decoder.CompiledWalk
public import LeanVM.Ram.Price.Decoder.LinkConst
public import LeanVM.Ram.Price.Extractor.LinkAsmBytes

/-!
# The decoder compiled: a phase's pruned bytes

A phase of openings within its bounds, their leaves of at most `128` words and their positions
below `2^64`: the pruned bytes (**`prunedK_price_le`**), the distinct positions, each's row and
first opening found by a scan of the openings, a pass a level over the nodes. No hash is computed.
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Price.Ext LeanVM.Ram.Decoder LeanVM.Ram.Auto
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile

@[expose] public section

/-! ## Bytes -/

theorem wordBytesOnto_price (w : UInt64) (tl : Bytes) : wordBytesOntoC.price w tl = 849 := by
  rw [wordBytesOntoC.price_eq]
  decide +kernel

theorem digestBytesOnto_price_le (d : Digest256) (tl : Bytes) :
    digestBytesOntoC.price d tl ≤ 4000 := by
  rw [digestBytesOntoC.price_eq]
  simp only [wordBytesOnto_price]
  link_norm
  omega

theorem ksBytesOnto_price_le : ∀ (l : List K) (tl : Bytes),
    ksBytesOntoC.price l tl ≤ l.length * 1100 + 54
  | [], tl => by
    rw [ksBytesOntoC.price_eq]
    link_norm
    omega
  | a :: l, tl => by
    have ih := ksBytesOnto_price_le l tl
    rw [ksBytesOntoC.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, wordBytesOnto_price]
    rw [Nat.succ_mul]
    link_norm
    omega

theorem length_wordBytesOnto (w : UInt64) (tl : Bytes) :
    (wordBytesOnto w tl).length = tl.length + 8 := rfl

theorem length_ksBytesOnto : ∀ (l : List K) (tl : Bytes),
    (ksBytesOnto l tl).length = 8 * l.length + tl.length
  | [], tl => by simp [ksBytesOnto]
  | a :: l, tl => by
    rw [ksBytesOnto, length_wordBytesOnto, length_ksBytesOnto l tl, List.length_cons]
    omega

theorem length_digestBytesOnto (d : Digest256) (tl : Bytes) :
    (digestBytesOnto d tl).length = tl.length + 32 := rfl

/-! ## The pruned bytes -/

theorem find_leaf_le (q : ℕ) (hq : q < 2 ^ 64) : ∀ ops : List Opening,
    (∀ o ∈ ops, o.leafIndex < 2 ^ 64) →
      List.find?.c0.price (fun x : Opening ↦ decide (x.leafIndex = q))
        (fun x ↦ Auto.LeanVM.Protocol.Compile.leafOf.c0.lam1.price q x + capture 1) ops ≤
          ops.length * 300 + 60
  | [], _ => by
    rw [List.find?.c0.price_eq]
    link_norm
    omega
  | o :: ops, ho => by
    have ih := find_leaf_le q hq ops fun x hx ↦ ho x (List.mem_cons_of_mem _ hx)
    have := ho o List.mem_cons_self
    rw [List.find?.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
    rw [Auto.LeanVM.Protocol.Compile.leafOf.c0.lam1.price_eq, Nat.succ_mul]
    dl_ops
    cases decide (o.leafIndex = q) <;> (simp only []; link_norm; omega)

/-- **A position's leaf among the openings**: a scan. -/
theorem leafOf_price_le (ops : List Opening) (hops : ∀ o ∈ ops, o.leafIndex < 2 ^ 64) {q : ℕ}
    (hq : q < 2 ^ 64) :
    Auto.LeanVM.Protocol.Compile.leafOf.c0.price ops q ≤ ops.length * 300 + 1400 := by
  have e1 := find_leaf_le q hq ops hops
  have e2 := optionMap_le (fun x : Opening ↦ x.leaf)
    (fun x ↦ Auto.LeanVM.Protocol.Compile.leafOf.c0.lam0.price x + capture 0) (c := 50)
    (ops.find? fun x ↦ decide (x.leafIndex = q)) fun x ↦ by
      rw [Auto.LeanVM.Protocol.Compile.leafOf.c0.lam0.price_eq]; link_norm; omega
  rw [Auto.LeanVM.Protocol.Compile.leafOf.c0.price_eq]
  cases (ops.find? fun x ↦ decide (x.leafIndex = q)).map fun x ↦ x.leaf <;>
    (simp only []; link_norm; omega)

theorem length_leafOf_le (ops : List Opening) (hl : ∀ o ∈ ops, o.leaf.length ≤ 128) (q : ℕ) :
    (leafOf ops q).length ≤ 128 := by
  unfold leafOf
  rcases h : List.find? (fun x : Opening ↦ decide (x.leafIndex = q)) ops with _ | o
  · simp
  · simpa using hl o (List.mem_of_find?_eq_some h)

theorem firstFrom_leaf_le (q : ℕ) (hq : q < 2 ^ 64) : ∀ (ops : List Opening) (n : ℕ),
    n + ops.length < 2 ^ 64 → (∀ o ∈ ops, o.leafIndex < 2 ^ 64) →
      Auto.LeanVM.Protocol.Compile.firstFrom.c0.price (fun o : Opening ↦ decide (o.leafIndex = q))
        (fun o ↦ Auto.LeanVM.Protocol.Compile.leafOf.c0.lam1.price q o + capture 1) ops n ≤
          ops.length * 340 + 60
  | [], n, _, _ => by
    rw [Auto.LeanVM.Protocol.Compile.firstFrom.c0.price_eq]
    link_norm
    omega
  | o :: ops, n, hn, ho => by
    simp only [List.length_cons] at hn
    have ih := firstFrom_leaf_le q hq ops (n + 1) (by omega)
      fun x hx ↦ ho x (List.mem_cons_of_mem _ hx)
    have := ho o List.mem_cons_self
    rw [Auto.LeanVM.Protocol.Compile.firstFrom.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
    rw [Auto.LeanVM.Protocol.Compile.leafOf.c0.lam1.price_eq, Nat.succ_mul]
    dl_ops
    split <;> (link_norm; omega)

theorem firstFrom_lt {P : Opening → Bool} : ∀ {ops : List Opening} {n : ℕ} {x : ℕ × Opening},
    firstFrom P ops n = some x → x.1 < n + ops.length
  | [], _, _, h => by simp [firstFrom] at h
  | o :: ops, n, x, h => by
    rw [firstFrom] at h
    split at h
    · cases h
      simp
    · have := firstFrom_lt h
      simp only [List.length_cons]
      omega

/-- **A position's first opening**: a scan. -/
theorem rep0_price_le (ops : List Opening) (hn : ops.length < 2 ^ 63)
    (hops : ∀ o ∈ ops, o.leafIndex < 2 ^ 64) {q : ℕ} (hq : q < 2 ^ 64) :
    Auto.LeanVM.Protocol.Compile.rep0.c0.price ops q ≤ ops.length * 340 + 500 := by
  have e1 := firstFrom_leaf_le q hq ops 0 (by omega) hops
  rw [Auto.LeanVM.Protocol.Compile.rep0.c0.price_eq]
  cases firstFrom (fun o ↦ decide (o.leafIndex = q)) ops 0 <;> (simp only []; link_norm; omega)

/-- What a level's pass reads of its nodes: positions and places below `2^64`. -/
def RepsOK (reps : List (ℕ × Rep)) : Prop := ∀ r ∈ reps, r.1 < 2 ^ 64 ∧ r.2.1 < 2 ^ 64

/-- **A level's pass**: `5200` a node; its parents no more than its nodes, its bytes at most
`32` a node. -/
theorem levelFL_price_le : ∀ (n : ℕ) (reps : List (ℕ × Rep)), reps.length ≤ n → RepsOK reps →
    levelFLC.price reps ≤ reps.length * 5200 + 100 ∧ (levelFL reps).2.length ≤ reps.length ∧
      (levelFL reps).1.length ≤ 32 * reps.length ∧ RepsOK (levelFL reps).2
  | _, [], _, _ => by
    refine ⟨?_, by simp [levelFL], by simp [levelFL], by simp [levelFL, RepsOK]⟩
    rw [levelFLC.price_eq]
    link_norm
    omega
  | _, [(i, r)], _, hr => by
    have hi := (hr _ List.mem_cons_self)
    have hi1 : i < 2 ^ 64 := hi.1
    have hi2 : r.1 < 2 ^ 64 := hi.2
    have hdb := digestBytesOnto_price_le
    refine ⟨?_, by simp [levelFL], by simp [levelFL, length_digestBytesOnto], ?_⟩
    · rw [levelFLC.price_eq]
      simp only [List.length_cons, List.length_nil]
      dl_ops
      cases r.2 <;> (simp only []; bound_by [hdb]; link_norm; omega)
    · intro x hx
      simp only [levelFL, List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx
      exact ⟨by simp only []; omega, hi2⟩
  | n + 1, (i, r) :: (j, s) :: tl, hn, hr => by
    have hi := hr _ List.mem_cons_self
    have hj := hr _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hi1 : i < 2 ^ 64 := hi.1
    have hi2 : r.1 < 2 ^ 64 := hi.2
    have hj1 : j < 2 ^ 64 := hj.1
    have hj2 : s.1 < 2 ^ 64 := hj.2
    have hdb := digestBytesOnto_price_le
    simp only [List.length_cons] at hn
    by_cases hc : i % 2 = 0 ∧ j = i + 1
    · obtain ⟨ih1, ih2, ih3, ih4⟩ := levelFL_price_le n tl (by omega)
        fun x hx ↦ hr x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
      have hv : levelFL ((i, r) :: (j, s) :: tl) = ((levelFL tl).1,
          (i / 2, if r.1 ≤ s.1 then (r.1, r.2.tail) else (s.1, s.2.tail)) :: (levelFL tl).2) := by
        rw [levelFL, ite_eq_left hc]
      refine ⟨?_, by rw [hv]; simp only [List.length_cons]; omega,
        by rw [hv]; simp only [List.length_cons]; omega, ?_⟩
      · rw [levelFLC.price_eq]
        simp only [List.length_cons, hc, and_self, ↓reduceIte]
        simp only [show tl.length < tl.length + 1 + 1 by omega, ↓reduceIte]
        dl_ops
        split <;> cases r.2 <;> cases s.2 <;> (simp only []; link_norm; omega)
      · rw [hv]
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · refine ⟨by simp only []; omega, ?_⟩
          split
          · exact hi2
          · exact hj2
        · exact ih4 x hx
    · obtain ⟨ih1, ih2, ih3, ih4⟩ := levelFL_price_le n ((j, s) :: tl)
        (by simp only [List.length_cons]; omega) fun x hx ↦ hr x (List.mem_cons_of_mem _ hx)
      have hv : levelFL ((i, r) :: (j, s) :: tl) =
          (digestBytesOnto (r.2.headD default) (levelFL ((j, s) :: tl)).1,
            (i / 2, r.1, r.2.tail) :: (levelFL ((j, s) :: tl)).2) := by
        rw [levelFL, ite_eq_right hc]
      simp only [List.length_cons] at ih1 ih2 ih3
      refine ⟨?_, by rw [hv]; simp only [List.length_cons]; omega,
        by rw [hv, length_digestBytesOnto]; simp only [List.length_cons]; omega, ?_⟩
      · rw [levelFLC.price_eq]
        simp only [List.length_cons, hc, ↓reduceIte, Nat.lt_add_one]
        dl_ops
        split <;> cases r.2 <;>
          (simp only []; bound_by [hdb]; simp only [LeanVM.Ram.Glue.wide] at *; link_norm; omega)
      · rw [hv]
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨by simp only []; omega, hi2⟩
        · exact ih4 x hx

/-- **The siblings of `h` levels**: a pass and an append a level. -/
theorem siblingsFL_price_le : ∀ (h : ℕ) (reps : List (ℕ × Rep)), h < 2 ^ 64 → RepsOK reps →
    siblingsFLC.price h reps ≤ h * (reps.length * 10400 + 500) + 100
  | 0, reps, _, _ => by
    rw [siblingsFLC.price_eq]
    simp only [Nat.rec_zero]
    dl_ops; dl_omega
  | h + 1, reps, hh, hr => by
    obtain ⟨e1, e2, e3, e4⟩ := levelFL_price_le reps.length reps le_rfl hr
    have ih := siblingsFL_price_le h (levelFL reps).2 (by omega) e4
    have e5 := append_c0_le (levelFL reps).1 (siblingsFL h (levelFL reps).2)
    have := Nat.mul_le_mul_left h (Nat.mul_le_mul_right 10400 e2)
    rw [siblingsFLC.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    dl_ops
    link_norm
    simp only [Nat.mul_add, Nat.add_mul] at *
    omega

/-- **The rows at the positions `qs`**: each's leaf found and its words' bytes written. -/
theorem rowsOnto_price_le (ops : List Opening) (hops : ∀ o ∈ ops, o.leafIndex < 2 ^ 64)
    (hl : ∀ o ∈ ops, o.leaf.length ≤ 128) {row : ℕ} (hrow : row < 2 ^ 64) :
    ∀ (qs : List ℕ) (tl : Bytes),
    (∀ q ∈ qs, q < 2 ^ 64) →
      rowsOntoC.price ops row qs tl ≤ qs.length * (ops.length * 300 + 256500) + 54
  | [], tl, _ => by
    rw [rowsOntoC.price_eq]
    link_norm
    omega
  | q :: qs, tl, hq => by
    have ih := rowsOnto_price_le ops hops hl hrow qs tl fun x hx ↦
      hq x (List.mem_cons_of_mem _ hx)
    have e1 := leafOf_price_le ops hops (hq q List.mem_cons_self)
    have e2 := length_leafOf_le ops hl q
    have e3 := length_le (leafOf ops q) (by omega)
    have e4 := drop_le ((leafOf ops q).length - row) (leafOf ops q) (by omega)
    have e5 := ksBytesOnto_price_le ((leafOf ops q).drop ((leafOf ops q).length - row))
      (rowsOnto ops row qs tl)
    have e6 : ((leafOf ops q).drop ((leafOf ops q).length - row)).length ≤ 128 := by
      rw [List.length_drop]; omega
    rw [rowsOntoC.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, loop] at *
    rw [Nat.succ_mul]
    dl_ops
    link_norm
    omega

/-- The distinct positions with their first openings: positions and places below `2^64`. -/
theorem repsOK_rep0 (ops : List Opening) (hn : ops.length < 2 ^ 63)
    (hops : ∀ o ∈ ops, o.leafIndex < 2 ^ 64) :
    RepsOK ((distinctPositions (ops.map (·.leafIndex))).map fun q ↦ (q, rep0 ops q)) := by
  intro r hr
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
  obtain ⟨o, ho, rfl⟩ := List.mem_map.1 (mem_distinctPositions.1 hq)
  refine ⟨hops o ho, ?_⟩
  unfold rep0
  rcases h : firstFrom (fun x ↦ decide (x.leafIndex = o.leafIndex)) ops 0 with _ | ⟨a, x⟩
  · simp
  · have := firstFrom_lt h
    simp only []
    omega

/-- The distinct positions of `n` positions: each against the kept ones, then the sort. -/
theorem distinctPositions_price_le_len (ps : List ℕ) (hl : ps.length ≤ 512)
    (hp : ∀ p ∈ ps, p < 2 ^ 64) :
    distinctPositions.c0.price ps ≤ ps.length * (ps.length * 589 + 68500) + 4500 := by
  have he := eraseDupsLoop_le (fun x1 x2 : ℕ ↦ x1 == x2)
    (fun x1 x2 ↦ distinctPositions.c0.lam1.price x1 x2 + capture 0) (· < 2 ^ 64) (c := 50)
    (fun x y hx hy ↦ by
      have := Ext.op_le_word (o := .equal) hx hy
      rw [distinctPositions.c0.lam1.price_eq]
      price_omega) ps [] ps.length (by simp) hp (by simp)
  have hdl : ps.eraseDups.length ≤ ps.length := by
    have := length_distinctPositions_le ps
    rwa [distinctPositions, List.length_mergeSort] at this
  have hs := mergeSortList_le (fun x1 x2 : ℕ ↦ decide (x1 ≤ x2))
    (fun x1 x2 ↦ distinctPositions.c0.lam0.price x1 x2 + capture 0) (c := 80) 9 ps.eraseDups
    (by omega) (by omega) fun x hx y hy ↦ by
      have := op_lt_le_word (a := y) (b := x) (hp x (List.mem_eraseDups.mp hx))
      rw [distinctPositions.c0.lam0.price_eq]
      price_omega
  have h2 := Nat.mul_le_mul_right (9 * (80 + 7000) + 3000) hdl
  have key : ∀ c, ps.length * (ps.length * c) = c * (ps.length * ps.length) := fun c ↦ by ring
  rw [distinctPositions.c0.price_eq]
  simp only [loop_eq] at *
  simp only [Nat.mul_add, key] at *
  price_omega

/-- **A phase's pruned bytes**, at most `512` openings, their leaves of at most `128` words:
quadratic in the openings for the scans, linear for the rows and for each level's pass. -/
theorem prunedK_price_le (height row : ℕ) (hh : height < 2 ^ 64) (hrow : row < 2 ^ 64)
    (ops : List Opening)
    (hn : ops.length ≤ 512) (hops : ∀ o ∈ ops, o.leafIndex < 2 ^ 64)
    (hl : ∀ o ∈ ops, o.leaf.length ≤ 128) :
    prunedKC.price height row ops ≤
      ops.length * (ops.length * 1300 + 327500 + height * 10400) + height * 500 + 6000 := by
  have hps : ∀ p ∈ ops.map (·.leafIndex), p < 2 ^ 64 := fun p hp ↦ by
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hp
    exact hops o ho
  have hqs : ∀ q ∈ distinctPositions (ops.map (·.leafIndex)), q < 2 ^ 64 := fun q hq ↦
    hps q (mem_distinctPositions.1 hq)
  have hql : (distinctPositions (ops.map (·.leafIndex))).length ≤ ops.length := by
    have := length_distinctPositions_le (ops.map (·.leafIndex))
    simpa using this
  have e1 := map_le (fun x : Opening ↦ x.leafIndex)
    (fun x ↦ prunedKC.lam0.price x + capture 0) (c := 50) ops fun x _ ↦ by
      rw [prunedKC.lam0.price_eq]; link_norm; omega
  have e2 := distinctPositions_price_le_len (ops.map (·.leafIndex)) (by simpa using hn) hps
  have e3 := map_le (fun q ↦ (q, rep0 ops q)) (fun q ↦ prunedKC.lam1.price ops q + capture 1)
    (c := ops.length * 340 + 700) (distinctPositions (ops.map (·.leafIndex))) fun q hq ↦ by
      have := rep0_price_le ops (by omega) hops (hqs q hq)
      rw [prunedKC.lam1.price_eq]
      link_norm
      omega
  have hreps := repsOK_rep0 ops (by omega) hops
  have e4 := siblingsFL_price_le height _ hh hreps
  have e5 := rowsOnto_price_le ops hops hl hrow (distinctPositions (ops.map (·.leafIndex)))
    (siblingsFL height ((distinctPositions (ops.map (·.leafIndex))).map fun q ↦ (q, rep0 ops q)))
    hqs
  rw [prunedKC.price_eq]
  simp only [List.length_map, loop] at *
  generalize (distinctPositions (ops.map (·.leafIndex))).length = m at *
  have hmN : m * ops.length ≤ ops.length * ops.length := Nat.mul_le_mul_right _ hql
  have hhm : height * m ≤ height * ops.length := Nat.mul_le_mul_left _ hql
  link_norm
  ring_nf at *
  omega

/-! ## The pruned bytes' length -/

theorem length_siblingsFL_le : ∀ (h : ℕ) (reps : List (ℕ × Rep)), RepsOK reps →
    (siblingsFL h reps).length ≤ h * (32 * reps.length)
  | 0, _, _ => by simp [siblingsFL]
  | h + 1, reps, hr => by
    obtain ⟨-, e2, e3, e4⟩ := levelFL_price_le reps.length reps le_rfl hr
    have ih := length_siblingsFL_le h (levelFL reps).2 e4
    have := Nat.mul_le_mul_left h (Nat.mul_le_mul_left 32 e2)
    rw [siblingsFL]
    simp only [List.length_append]
    rw [Nat.succ_mul]
    omega

theorem length_rowsOnto_le (ops : List Opening) (hl : ∀ o ∈ ops, o.leaf.length ≤ 128)
    (row : ℕ) : ∀ (qs : List ℕ) (tl : Bytes),
    (rowsOnto ops row qs tl).length ≤ 1024 * qs.length + tl.length
  | [], tl => by simp [rowsOnto]
  | q :: qs, tl => by
    have ih := length_rowsOnto_le ops hl row qs tl
    have := length_leafOf_le ops hl q
    have : ((leafOf ops q).drop ((leafOf ops q).length - row)).length ≤ 128 := by
      rw [List.length_drop]; omega
    rw [rowsOnto, length_ksBytesOnto]
    simp only [List.length_cons]
    omega

/-- **A phase's pruned bytes' length**: a row and `height` siblings a position. -/
theorem length_prunedK_le (height row : ℕ) (ops : List Opening) (hn : ops.length < 2 ^ 63)
    (hops : ∀ o ∈ ops, o.leafIndex < 2 ^ 64) (hl : ∀ o ∈ ops, o.leaf.length ≤ 128) :
    (prunedK height row ops).length ≤ ops.length * (1024 + 32 * height) := by
  have hql : (distinctPositions (ops.map (·.leafIndex))).length ≤ ops.length := by
    have := length_distinctPositions_le (ops.map (·.leafIndex))
    simpa using this
  have hreps := repsOK_rep0 ops hn hops
  have e1 := length_siblingsFL_le height _ hreps
  have e2 := length_rowsOnto_le ops hl row (distinctPositions (ops.map (·.leafIndex)))
    (siblingsFL height ((distinctPositions (ops.map (·.leafIndex))).map fun q ↦ (q, rep0 ops q)))
  rw [List.length_map] at e1
  rw [prunedK]
  generalize (distinctPositions (ops.map (·.leafIndex))).length = m at *
  have h1 := Nat.mul_le_mul_left height (Nat.mul_le_mul_left 32 hql)
  have h2 := Nat.mul_le_mul_left 1024 hql
  have h3 : ops.length * (1024 + 32 * height) = 1024 * ops.length + height * (32 * ops.length) := by
    ring
  omega

end

end LeanVM.Ram.Price.Dec
