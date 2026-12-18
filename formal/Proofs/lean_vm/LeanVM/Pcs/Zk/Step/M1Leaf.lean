module

public import LeanVM.Pcs.Zk.Step.M1Defs
public import LeanVM.Pcs.Zk.Step.M2Rows
import LeanVM.Protocol.Compile.Rom.Encoding

/-!
# A leaf that is not opened is hidden

Given that the honest table's strategy reaches a move after a history that is not bad
(`LeafBad`), or follows it to its end, bytes that the history does not send for the tree of
level `0` are those of a leaf of one of the masks with probability at most `leafProb`
(`leaf_reaches_le`, `leaf_follows_le`): the first hashed block of each such leaf is uniform.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script stackWordFast stackCodes)
open OracleComp OracleSpec
open scoped ENNReal

/-! ## A shifted event is rare, given an event that the shifts keep -/

/-- **A shifted event is rare, given an event that the shifts keep.** If each map of a family
indexed by `T` keeps a law and an event `C`, and at most one of them sends a given value into an
event `bad`, then `bad` has probability at most `1 / |T|` given `C`. -/
theorem prEvent_shift_cond_le {α T : Type} [Fintype T] (law : ProbComp α) (f : T → α → α)
    (hf : ∀ t, f t <$> law =ᵈ law) (C bad : α → Prop) (hC : ∀ t a, C (f t a) ↔ C a)
    (huniq : ∀ a t t', bad (f t a) → bad (f t' a) → t = t') :
    Fintype.card T * Pr{let a ← law}[C a ∧ bad a] ≤ Pr{let a ← law}[C a] := by
  classical
  have hterm : ∀ t, Pr{let a ← law}[C a ∧ bad a] =
      ∑' a, if C a ∧ bad (f t a) then Pr{let y ← law}[y = a] else 0 := fun t ↦ by
    rw [← (hf t).prEvent_eq fun a ↦ C a ∧ bad a, prEvent_map, prEvent_eq_tsum_ite]
    exact tsum_congr fun a ↦ by simp only [hC]
  have hsum : ∀ a, (∑ t : T, if C a ∧ bad (f t a) then Pr{let y ← law}[y = a] else 0) ≤
      if C a then Pr{let y ← law}[y = a] else 0 := fun a ↦ by
    by_cases hCa : C a
    · simp only [hCa, true_and, ↓reduceIte]
      by_cases h : ∃ t₀, bad (f t₀ a)
      · obtain ⟨t₀, ht₀⟩ := h
        rw [Finset.sum_eq_single t₀ (fun t _ hne ↦ by
          have : ¬ bad (f t a) := fun hb ↦ hne (huniq a t t₀ hb ht₀)
          simp [this]) (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp [ht₀]
      · rw [Finset.sum_eq_zero fun t _ ↦ by
          have : ¬ bad (f t a) := fun hb ↦ h ⟨t, hb⟩
          simp [this]]
        exact zero_le
    · simp [hCa]
  calc (Fintype.card T : ℝ≥0∞) * Pr{let a ← law}[C a ∧ bad a]
      = ∑ _t : T, Pr{let a ← law}[C a ∧ bad a] := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ∑ t : T, ∑' a, if C a ∧ bad (f t a) then Pr{let y ← law}[y = a] else 0 :=
        Finset.sum_congr rfl fun t _ ↦ hterm t
    _ = ∑' a, ∑ t : T, if C a ∧ bad (f t a) then Pr{let y ← law}[y = a] else 0 :=
        (Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable).symm
    _ ≤ ∑' a, if C a then Pr{let y ← law}[y = a] else 0 := tsum_le_tsum hsum
    _ = Pr{let a ← law}[C a] := (prEvent_eq_tsum_ite law C).symm

/-! ## The rows of a table and the leaves of the masks -/

/-- The row of level `0` of a table of `2^(n + 2)` words at a position. -/
def rowAt (n logInvRate : Nat) (t : Vector K (2 ^ (n + 2))) (x : Nat) : List K :=
  stackWordFast (n + 2) logInvRate t.toArray x

/-- The leaf of the table of the data and masks at a position: the bytes of its row. -/
def leafOf (n logInvRate : Nat) (data : Vector K (2 ^ n)) (m : Vector K (2 ^ (n + 2)))
    (x : Nat) : Bytes :=
  rowBytes (rowAt n logInvRate (Zk.table data m) x)

theorem rowAt_length (n logInvRate : Nat) (t : Vector K (2 ^ (n + 2))) (x : Nat) :
    (rowAt n logInvRate t x).length = 64 := by
  simp [rowAt, stackWordFast, stackWordFast.stackWordOf]

/-- Rows of two sums with one first table are equal only if the rows of the second tables are. -/
theorem rowAt_add_cancel {n logInvRate : Nat} (a b b' : Vector K (2 ^ (n + 2))) (x : Nat)
    (h : rowAt n logInvRate (addWords a b) x = rowAt n logInvRate (addWords a b') x) :
    rowAt n logInvRate b x = rowAt n logInvRate b' x := by
  simp only [rowAt, stackWordFast, stackWordFast.stackWordOf] at h ⊢
  refine congrArg List.reverse (List.map_congr_left fun u hu ↦ ?_)
  have hu' : u < 64 := by simpa using hu
  have h' := List.map_inj_left.1 (List.reverse_injective h) u hu
  rw [stackCodes_getD_add _ _ a b hu', stackCodes_getD_add _ _ a b' hu'] at h'
  exact add_left_cancel h'

/-- The table of the data and a sum of masks is the table of the data and the first masks plus
the table of no data and the second. -/
theorem table_add_masks {n : Nat} (data : Vector K (2 ^ n)) (m κ : Vector K (2 ^ (n + 2))) :
    Zk.table data (addWords m κ) =
      addWords (Zk.table data m) (Zk.table (Vector.replicate _ 0) κ) := by
  rw [← table_add, addWords_zero]

/-- **Two shifts of the masks that give one leaf** have tables of no data with one row there. -/
theorem rowAt_eq_of_leafOf_eq {n logInvRate : Nat} (data : Vector K (2 ^ n))
    (m κ κ' : Vector K (2 ^ (n + 2))) (x : Nat)
    (h : leafOf n logInvRate data (addWords m κ) x = leafOf n logInvRate data (addWords m κ') x) :
    rowAt n logInvRate (Zk.table (Vector.replicate _ 0) κ) x =
      rowAt n logInvRate (Zk.table (Vector.replicate _ 0) κ') x := by
  have h' := Rom.flatMap_kBytes_inj (by rw [rowAt_length, rowAt_length]) h
  rw [table_add_masks, table_add_masks] at h'
  exact rowAt_add_cancel _ _ _ x h'

/-- A leaf of all the masks is the leaf of one of them at a position. -/
theorem exists_of_mem_allLeaves {n logInvRate : Nat} {data : Vector K (2 ^ n)}
    {ρ : List (Vector K (2 ^ (n + 2)))} {g : Bytes} (h : g ∈ allLeaves n logInvRate data ρ) :
    ∃ i < ρ.length, ∃ x < 2 ^ (n - 4 + logInvRate), ∃ m, ρ[i]? = some m ∧
      leafOf n logInvRate data m x = g := by
  obtain ⟨m, hm, hg⟩ := List.mem_flatMap.mp h
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
  simp only [plantedLeaves, leafContents, List.mem_map, List.mem_range] at hg
  obtain ⟨x, hx, rfl⟩ := hg
  exact ⟨i, hi, x, hx, ρ[i], List.getElem?_eq_getElem hi, rfl⟩

/-! ## Families of shifts that hide a leaf -/

/-- **A family of shifts of the masks `i` that hides the leaf `x` along a history**: at least
`2^1088` shifts, each of which keeps how the honest table's strategy is followed along the
history, and no two of which have tables of no data with one row at `x`. -/
def LeafFamily {n : Nat} (logInvRate : Nat) (data : Vector K (2 ^ n)) (τ : GHistory n)
    (i x : Nat) : Prop :=
  ∃ (T : Type) (_ : Fintype T) (κ : T → Vector K (2 ^ (n + 2))),
    2 ^ 1088 ≤ Fintype.card T ∧
      (∀ t l, Same (gameStrategy (realPick n data) logInvRate l)
        (gameStrategy (realPick n data) logInvRate (l.modify i fun m ↦ addWords m (κ t))) τ) ∧
      ∀ t t', rowAt n logInvRate (Zk.table (Vector.replicate _ 0) (κ t)) x =
        rowAt n logInvRate (Zk.table (Vector.replicate _ 0) (κ t')) x → t = t'

/-- **The leaf `x` of the masks `i` is sent along a history**: where the honest table's strategy
reaches a move after the history, the history and the move send that leaf for the tree of level
`0`, and where it follows the history to its end, the history sends it. -/
def LeafSent {n : Nat} (logInvRate : Nat) (data : Vector K (2 ^ n)) (τ : GHistory n)
    (i x : Nat) : Prop :=
  ∀ l m, l[i]? = some m →
    (∀ q, (gameStrategy (realPick n data) logInvRate l).Reaches τ q →
      SentRowAt τ q (leafOf n logInvRate data m x)) ∧
    ∀ a, (gameStrategy (realPick n data) logInvRate l).Follows τ a →
      SentRow τ (leafOf n logInvRate data m x)

/-- **Shifts by masks of no data, free.** On an admitted layout, a family of at least `2^1088`
masks no two of which have tables of no data with one row at a given leaf. -/
theorem free_family {n logInvRate : Nat} (hvalid : ZkValid n logInvRate) (x : Nat)
    (hx : x < 2 ^ (n - 4 + logInvRate)) :
    ∃ (T : Type) (_ : Fintype T) (κ : T → Vector K (2 ^ (n + 2))),
      2 ^ 1088 ≤ Fintype.card T ∧
        ∀ t t', rowAt n logInvRate (Zk.table (Vector.replicate _ 0) (κ t)) x =
          rowAt n logInvRate (Zk.table (Vector.replicate _ 0) (κ t')) x → t = t' := by
  obtain ⟨e, rfl⟩ : ∃ e, n = e + 5 := ⟨n - 5, by
    have := hvalid.2; simp only [Zk.minVariables] at this; omega⟩
  have he : e + 7 ≤ 64 := by
    have := hvalid.1.2.1; simp only [maxVariables] at this; omega
  have hx' : x < 2 ^ (e + 1 + logInvRate) := by
    rwa [show e + 5 - 4 + logInvRate = e + 1 + logInvRate by omega] at hx
  refine ⟨(Fin 6 → Bool) → K, inferInstance, M2.bump (fun _ ↦ false), ?_, fun c c' h ↦ ?_⟩
  · have h : Fintype.card ((Fin 6 → Bool) → K) = (2 ^ 64) ^ 2 ^ 6 := by
      rw [Fintype.card_fun, K.card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    calc 2 ^ 1088 ≤ 2 ^ (64 * 2 ^ 6) := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ = (2 ^ 64) ^ 2 ^ 6 := pow_mul 2 64 (2 ^ 6)
      _ = Fintype.card ((Fin 6 → Bool) → K) := h.symm
  · funext u
    have hl := M2.laneAt_eq_of_bytes_eq he logInvRate _ _ hx' hx' (congrArg rowBytes h) u
    rw [← zero_addWords (M2.bump (fun _ ↦ false) c),
      ← zero_addWords (M2.bump (fun _ ↦ false) c'), M2.laneAt_table_bump,
      M2.laneAt_table_bump, M2.prodW_first, mul_one, mul_one] at hl
    exact add_left_cancel hl

/-- **Shifts by masks of no data, invisible.** For challenges that are good with a leaf added to
their opened positions, a family of `2^1088` masks whose tables of no data are invisible, no two
with one row at that leaf. -/
theorem block_family {n logInvRate : Nat} (hvalid : ZkValid n logInvRate) (p : Vector E n)
    (z : List E) (coins : Level0Coins) (x : Nat)
    (hgood : good n logInvRate p z { coins with queries := x :: coins.queries })
    (hx : x < 2 ^ (n - 4 + logInvRate))
    (hq : ∀ q ∈ coins.queries, q < 2 ^ (n - 4 + logInvRate) ∧ q ≠ x) :
    ∃ κ : (Fin 17 → K) → Vector K (2 ^ (n + 2)),
      (∀ b, Invisible (n + 2) logInvRate (Zk.point p).toList z coins
        (Zk.table (Vector.replicate _ 0) (κ b))) ∧
      ∀ b b', rowAt n logInvRate (Zk.table (Vector.replicate _ 0) (κ b)) x =
        rowAt n logInvRate (Zk.table (Vector.replicate _ 0) (κ b')) x → b = b' := by
  choose κ hinv hblock using fun b : Fin 17 → K ↦
    algFacts'.moveBlock n logInvRate hvalid p z coins x hgood hx hq (List.ofFn b) (by simp)
  refine ⟨κ, hinv, fun b b' h ↦ List.ofFn_injective ?_⟩
  rw [← hblock b, ← hblock b']
  exact congrArg (List.take 17) h

/-- There are at least `2^1088` first hashed blocks. -/
theorem card_block : 2 ^ 1088 ≤ Fintype.card (Fin 17 → K) := by
  have h : Fintype.card (Fin 17 → K) = (2 ^ 64) ^ 17 := by
    rw [Fintype.card_fun, K.card, Fintype.card_fin]
  calc 2 ^ 1088 ≤ 2 ^ (64 * 17) := pow_le_pow_right₀ (by norm_num) (by norm_num)
    _ = (2 ^ 64) ^ 17 := pow_mul 2 64 17
    _ = Fintype.card (Fin 17 → K) := h.symm

/-! ## The bound from the families -/

/-- **A leaf hidden by a family of shifts is hit rarely**, given an event that the shifts keep. -/
theorem leafFamily_le {n logInvRate : Nat} {data : Vector K (2 ^ n)} {τ : GHistory n}
    {i x : Nat} (hfam : LeafFamily logInvRate data τ i x)
    (C : List (Vector K (2 ^ (n + 2))) → Prop)
    (hC : ∀ l l', Same (gameStrategy (realPick n data) logInvRate l)
      (gameStrategy (realPick n data) logInvRate l') τ → (C l ↔ C l')) (g : Bytes) :
    Pr{let ρ ← masksLaw (n + 2)}[C ρ ∧ ∃ m, ρ[i]? = some m ∧
        leafOf n logInvRate data m x = g] ≤
      (2 ^ 1088 : ℝ≥0∞)⁻¹ * Pr{let ρ ← masksLaw (n + 2)}[C ρ] := by
  obtain ⟨T, _, κ, hcard, hsame, hinj⟩ := hfam
  have h := prEvent_shift_cond_le (masksLaw (n + 2))
    (fun (t : T) ρ ↦ ρ.modify i fun m ↦ addWords m (κ t))
    (fun t ↦ masksLaw_modify_evalDistEq i
      (Function.Involutive.bijective fun m ↦ addWords_cancel_right m (κ t)))
    C (fun ρ ↦ ∃ m, ρ[i]? = some m ∧ leafOf n logInvRate data m x = g)
    (fun t ρ ↦ (hC _ _ (hsame t ρ)).symm) (fun ρ t t' ht ht' ↦ ?_)
  · rw [← ENNReal.mul_le_iff_le_inv (by positivity) (by simp)]
    refine le_trans (mul_le_mul' ?_ le_rfl) h
    exact_mod_cast hcard
  · obtain ⟨m, hm, hg⟩ := ht
    obtain ⟨m', hm', hg'⟩ := ht'
    rw [List.getElem?_modify] at hm hm'
    cases hρ : ρ[i]? with
    | none => rw [hρ] at hm; exact absurd hm (by simp)
    | some m₀ =>
      rw [hρ] at hm hm'
      simp only [↓reduceIte, Option.map_eq_map, Option.map_some, Option.some.injEq] at hm hm'
      subst hm
      subst hm'
      exact hinj t t' (rowAt_eq_of_leafOf_eq data m₀ _ _ x (hg.trans hg'.symm))

/-- **Bytes are a leaf of one of the masks rarely, given an event that the shifts keep**, if each
leaf of each masks is hidden by a family of shifts or is never those bytes under the event. -/
theorem leaf_cond_le {n logInvRate : Nat} (hvalid : ZkValid n logInvRate)
    (data : Vector K (2 ^ n)) (τ : GHistory n) (C : List (Vector K (2 ^ (n + 2))) → Prop)
    (hC : ∀ l l', Same (gameStrategy (realPick n data) logInvRate l)
      (gameStrategy (realPick n data) logInvRate l') τ → (C l ↔ C l')) (g : Bytes)
    (hcases : ∀ i x, x < 2 ^ (n - 4 + logInvRate) → LeafFamily logInvRate data τ i x ∨
      ∀ l m, l[i]? = some m → C l → leafOf n logInvRate data m x ≠ g) :
    Pr{let ρ ← masksLaw (n + 2)}[C ρ ∧ g ∈ allLeaves n logInvRate data ρ] ≤
      leafProb * Pr{let ρ ← masksLaw (n + 2)}[C ρ] := by
  set pairs := List.range zkAttempts ×ˢ List.range (2 ^ (n - 4 + logInvRate))
    with hpairs
  have hpair : ∀ ix ∈ pairs, Pr{let ρ ← masksLaw (n + 2)}[C ρ ∧ ∃ m, ρ[ix.1]? = some m ∧
      leafOf n logInvRate data m ix.2 = g] ≤
        (2 ^ 1088 : ℝ≥0∞)⁻¹ * Pr{let ρ ← masksLaw (n + 2)}[C ρ] := fun ix hix ↦ by
    have hx : ix.2 < 2 ^ (n - 4 + logInvRate) := by
      simpa using (List.mem_product.mp hix).2
    rcases hcases ix.1 ix.2 hx with hfam | hne
    · exact leafFamily_le hfam C hC g
    · exact le_trans (le_of_eq (prEvent_eq_zero_of_forall_not _ _ fun ρ ⟨hCρ, m, hm, hg⟩ ↦
        hne ρ m hm hCρ hg)) zero_le
  refine (prEvent_mono_of_support _ _ (fun ρ ↦ ∃ ix ∈ pairs, C ρ ∧ ∃ m, ρ[ix.1]? = some m ∧
    leafOf n logInvRate data m ix.2 = g) fun ρ hρ ⟨hCρ, hg⟩ ↦ ?_).trans
      ((Common.Interactive.prEvent_exists_mem_list_le _ pairs _ hpair).trans ?_)
  · rw [← mul_assoc]
    refine mul_le_mul' ?_ le_rfl
    have hh : n - 4 + logInvRate ≤ 30 := by
      have h1 := hvalid.1.2.1
      have h2 := hvalid.1.2.2.2
      simp only [maxVariables] at h1
      dsimp only at h2
      omega
    have hlen : pairs.length ≤ 2 ^ 31 := by
      rw [hpairs, List.length_product, List.length_range, List.length_range, zkAttempts]
      calc 2 * 2 ^ (n - 4 + logInvRate) ≤ 2 * 2 ^ 30 :=
            Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) hh)
        _ = 2 ^ 31 := by norm_num
    rw [leafProb, ENNReal.div_eq_inv_mul, mul_comm]
    exact mul_le_mul' le_rfl (by exact_mod_cast hlen)
  · obtain ⟨i, hi, x, hx, m, hm, hgx⟩ := exists_of_mem_allLeaves hg
    rw [length_of_mem_support_masksLaw hρ] at hi
    exact ⟨(i, x), List.mem_product.mpr ⟨List.mem_range.mpr hi, List.mem_range.mpr hx⟩, hCρ, m,
      hm, hgx⟩

/-! ## The rows a script sends -/

theorem SentRow.cons {n : Nat} {τ : GHistory n} {g : Bytes} (y : (q : GMove n) × q.Answer)
    (h : SentRow τ g) : SentRow (y :: τ) g := by
  obtain ⟨before, after, ps, opened, row, rfl, hrow, hg⟩ := h
  exact ⟨y :: before, after, ps, opened, row, rfl, hrow, hg⟩

theorem SentRowAt.cons {n : Nat} {τ : GHistory n} {q : GMove n} {g : Bytes}
    (y : (q : GMove n) × q.Answer) (h : SentRowAt τ q g) : SentRowAt (y :: τ) q g := by
  rcases h with h | ⟨τ₀, ps, opened, row, rfl, hq, hrow, hg⟩
  · exact .inl (h.cons y)
  · exact .inr ⟨y :: τ₀, ps, opened, row, rfl, hq, hrow, hg⟩

/-- **A row that a history of the script's moves sends for the matrix `0`**: a row of a `rows`
move that directly follows a `query` answered by the matrix `0`, among those paired with the
positions of the answer. -/
def SentH (h : History) (row : List K) : Prop :=
  ∃ (h₁ h₂ : History) (ps : List Nat) (opened : List (List K)),
    h = h₁ ++ (⟨.query, (0, ps)⟩ : (q : Move Word) × q.Answer) ::
      (⟨.rows opened, ()⟩ : (q : Move Word) × q.Answer) :: h₂ ∧
    row ∈ (ps.zip opened).map Prod.snd

theorem SentH.cons {h : History} {row : List K} (y : (q : Move Word) × q.Answer)
    (hs : SentH h row) : SentH (y :: h) row := by
  obtain ⟨h₁, h₂, ps, opened, rfl, hrow⟩ := hs
  exact ⟨y :: h₁, h₂, ps, opened, rfl, hrow⟩

/-- A row a history of the script's moves sends is sent by the history of the game. -/
theorem SentH.lift {n : Nat} {h : History} {row : List K} (hs : SentH h row) :
    SentRow (liftHistory (n := n) h) (rowBytes row) := by
  obtain ⟨h₁, h₂, ps, opened, rfl, hrow⟩ := hs
  exact ⟨liftHistory h₁, liftHistory h₂, ps, opened, row, by simp [liftHistory], hrow, rfl⟩

/-- The row of a matrix at a position is among its rows at positions that hold it. -/
theorem mem_zip_rows (W : Word) {ps : List Nat} {x : Nat} (hx : x ∈ ps) :
    W x ∈ ((ps.zip (ps.map W)).map Prod.snd) := by
  rw [List.map_snd_zip (by simp)]
  exact List.mem_map_of_mem hx

/-- **Each position a history opens in the matrix `0` has its row sent**, by the history, or by
the next move if the history ends with the query of that position. -/
def SentOr {α : Type} (W : Word) (c' : Rpm.Free (Move Word) Move.Answer α) (h : History) :
    Prop :=
  ∀ (ps : List Nat) (x : Nat), (⟨.query, (0, ps)⟩ : (q : Move Word) × q.Answer) ∈ h → x ∈ ps →
    SentH h (W x) ∨ ∃ (h₀ : History) (k : Unit → Rpm.Free (Move Word) Move.Answer α),
      h = h₀ ++ [(⟨.query, (0, ps)⟩ : (q : Move Word) × q.Answer)] ∧
        c' = .query (.rows (ps.map W)) k

theorem sentOr_cons {α : Type} {W : Word} {c' : Rpm.Free (Move Word) Move.Answer α}
    {t : History} (y : (q : Move Word) × q.Answer)
    (hy : ∀ ps : List Nat, y ≠ (⟨.query, (0, ps)⟩ : (q : Move Word) × q.Answer))
    (h : SentOr W c' t) : SentOr W c' (y :: t) := fun ps x hmem hx ↦ by
  rcases List.mem_cons.mp hmem with heq | hmem'
  · exact absurd heq.symm (hy ps)
  · rcases h ps x hmem' hx with hs | ⟨h₀, k, rfl, hc⟩
    · exact .inl (hs.cons y)
    · exact .inr ⟨y :: h₀, k, rfl, hc⟩

theorem sentOr_of_query {α : Type} {W : Word} {c' : Rpm.Free (Move Word) Move.Answer α}
    {q : Move Word} (hq : q ≠ .query) {k : q.Answer → Rpm.Free (Move Word) Move.Answer α}
    (ih : ∀ r t, (k r).After t c' → SentOr W c' t) :
    ∀ h, (Rpm.Free.query q k).After h c' → SentOr W c' h
  | [], _ => fun ps x hmem ↦ absurd hmem List.not_mem_nil
  | y :: t, hA => by
    obtain ⟨r, rfl, hr⟩ := Rpm.Free.after_query_cons_iff.mp hA
    exact sentOr_cons _ (fun ps h ↦ hq (Sigma.mk.inj h).1) (ih r t hr)

/-- **A script sends the rows of the first committed matrix at the positions it is asked**: along
a history that a script on committed matrices follows, each position opened in the matrix `0` has
its row sent. -/
theorem moves_sent (W : Word) {α : Type} (S : Script α) :
    ∀ (rest : List Word) (h : History) (c' : Rpm.Free (Move Word) Move.Answer α),
      (S.moves id (W :: rest)).After h c' → SentOr W c' h := by
  induction S with
  | ret a =>
    intro rest h c' hA ps x hmem
    rw [(Rpm.Free.after_pure_iff.mp hA).1] at hmem
    exact absurd hmem List.not_mem_nil
  | send v k ih =>
    exact fun rest h c' hA ↦ sentOr_of_query (q := .send v) (fun hq ↦ nomatch hq)
      (fun r t ↦ ih rest t c') h hA
  | sample k ih =>
    exact fun rest h c' hA ↦ sentOr_of_query (q := .sample) (fun hq ↦ nomatch hq)
      (fun r t ↦ ih r rest t c') h hA
  | grind k ih =>
    exact fun rest h c' hA ↦ sentOr_of_query (q := .grind) (fun hq ↦ nomatch hq)
      (fun r t ↦ ih rest t c') h hA
  | commit word k ih =>
    exact fun rest h c' hA ↦ sentOr_of_query (q := .commit word) (fun hq ↦ nomatch hq)
      (fun r t ↦ ih (rest ++ [word]) t c') h hA
  | query k ih =>
    intro rest h c' hA ps x hmem hx
    rcases h with _ | ⟨y, h'⟩
    · exact absurd hmem List.not_mem_nil
    obtain ⟨opening, rfl, hA'⟩ := Rpm.Free.after_query_cons_iff.mp hA
    have hhead : (⟨.query, (0, ps)⟩ : (q : Move Word) × q.Answer) = ⟨.query, opening⟩ →
        opening.2.map ((W :: rest).getD opening.1 fun _ ↦ []) = ps.map W := fun heq ↦ by
      obtain rfl : (0, ps) = opening := eq_of_heq (Sigma.mk.inj heq).2
      rfl
    rcases h' with _ | ⟨y₂, h''⟩
    · rcases List.mem_cons.mp hmem with heq | hmem'
      · have hc := Rpm.Free.after_nil_iff.mp hA'
        rw [hhead heq] at hc
        exact .inr ⟨[], _, by rw [heq]; rfl, hc⟩
      · exact absurd hmem' List.not_mem_nil
    · obtain ⟨r₂, rfl, hA''⟩ := Rpm.Free.after_query_cons_iff.mp hA'
      rcases List.mem_cons.mp hmem with heq | hmem'
      · refine .inl ⟨[], h'', ps, ps.map W, ?_, mem_zip_rows W hx⟩
        rw [← heq, ← hhead heq]
        rfl
      · rcases List.mem_cons.mp hmem' with heq | hmem''
        · exact nomatch (Sigma.mk.inj heq).1
        · rcases ih _ rest h'' c' hA'' ps x hmem'' hx with hs | ⟨h₀, k', rfl, hc⟩
          · exact .inl ((hs.cons _).cons _)
          · exact .inr ⟨_ :: _ :: h₀, k', rfl, hc⟩

set_option warningAsError false in
/-- **Each leaf of each masks is hidden by a family of shifts or sent**, along a history that is
not bad. -/
theorem leaf_cases {n logInvRate : Nat} (hvalid : ZkValid n logInvRate)
    (data : Vector K (2 ^ n)) (τ : GHistory n) (hτ : ¬LeafBad logInvRate data τ) (i x : Nat)
    (hx : x < 2 ^ (n - 4 + logInvRate)) :
    LeafFamily logInvRate data τ i x ∨ LeafSent logInvRate data τ i x := by
  -- TODO(ZK, WP-M3): by recursion on the history, as `gameStrategy_same`.
  sorry

/-- **A guess meets a hidden leaf rarely, given that the strategy reaches a move.** After a
history that is not bad, bytes that the history and the move do not send for the tree of level
`0` are a leaf of one of the masks with probability at most `leafProb`, given that the strategy
reaches the move. -/
theorem leaf_reaches_le {n logInvRate : Nat} (hvalid : ZkValid n logInvRate)
    (data : Vector K (2 ^ n)) (τ : GHistory n) (hτ : ¬LeafBad logInvRate data τ) (q : GMove n)
    (g : Bytes) (hg : ¬SentRowAt τ q g) :
    Pr{let ρ ← masksLaw (n + 2)}[(gameStrategy (realPick n data) logInvRate ρ).Reaches τ q ∧
        g ∈ allLeaves n logInvRate data ρ] ≤
      leafProb * Pr{let ρ ← masksLaw (n + 2)}[
        (gameStrategy (realPick n data) logInvRate ρ).Reaches τ q] :=
  leaf_cond_le hvalid data τ _ (fun _ _ h ↦ h.2 q) g fun i x hx ↦
    (leaf_cases hvalid data τ hτ i x hx).imp id fun hsent l m hm hC hgx ↦
      hg (hgx ▸ (hsent l m hm).1 q hC)

/-- **A guess meets a hidden leaf rarely, given that the strategy follows a history to its end.**
For a history that is not bad, bytes that the history does not send for the tree of level `0` are
a leaf of one of the masks with probability at most `leafProb`, given that the strategy follows
the history to its end. -/
theorem leaf_follows_le {n logInvRate : Nat} (hvalid : ZkValid n logInvRate)
    (data : Vector K (2 ^ n)) (τ : GHistory n) (hτ : ¬LeafBad logInvRate data τ) (a : Unit)
    (g : Bytes) (hg : ¬SentRow τ g) :
    Pr{let ρ ← masksLaw (n + 2)}[(gameStrategy (realPick n data) logInvRate ρ).Follows τ a ∧
        g ∈ allLeaves n logInvRate data ρ] ≤
      leafProb * Pr{let ρ ← masksLaw (n + 2)}[
        (gameStrategy (realPick n data) logInvRate ρ).Follows τ a] :=
  leaf_cond_le hvalid data τ _ (fun _ _ h ↦ h.1 a) g fun i x hx ↦
    (leaf_cases hvalid data τ hτ i x hx).imp id fun hsent l m hm hC hgx ↦
      hg (hgx ▸ (hsent l m hm).2 a hC)

end LeanPcs.Zk

end
