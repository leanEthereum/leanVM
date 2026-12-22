module

public import ProverAsm.Model.Whir.Recursive.Fold

/-!
# A level's out-of-domain value, its opened rows and its glue, as the Rust computes them

The pieces of `recursive_prover_with_prepared_basis` (`crates/prover/pcs/src/whir.rs`) between a
level's commitment and the next level:

- the out-of-domain value `y = Σ p·eq`, a `parallel::map_reduce` over tasks of `ROUND_CHUNK`
  elements, each summed from zero, the tasks' sums added (`oodValue`);
- the opened rows' lanes, in fold order: at level `0` a row's last `n_lanes` words reversed, as
  `E`, then zeros for the absent lanes (`rowLanes0`); deeper, a row's words three by three
  (`extRow`); each row folded by the level's challenges (`fold_row`, `foldRow`), the values
  weighted and summed (`enforced`);
- `glue`: the running claim and the weight with the level's claims added, claim `τ` (from `1`)
  scaled by `λ^τ` (`powers(λ, N + 1)[1..]`); the weight in chunks of a size the pool recommends
  for its length (`parallel::recommended_chunk_size`, which depends on the thread count: a
  parameter), each chunk's entries `acc[j] += s·v[j]` claim by claim (`add_scaled`, eight at a
  time where the multiplier is wide, the rest one at a time; the same sum).

The running claim is the Rust's own: it checks it in tests, and no message reads it. The rows'
values feed only it.

`oodValue_eq` proves the value the specification's `dotA`, `glueW_eq` the weight its
`glueTablesA`.
-/

@[expose] public section

namespace ProverAsm.Model.Whir.Recursive

open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier

/-- `RoundQuad::from_msg(msg, claim).eval(r)`: the round's quadratic, its linear coefficient
fixed by the claim, at `r`. -/
def roundQuadEval (m : SumcheckMessage) (claim r : E) : E := (m.u2 * r + (claim + m.u2)) * r + m.u0

/-- The out-of-domain value `Σ p[i]·eq[i]`: the tasks of `ROUND_CHUNK` elements summed from zero,
the tasks' sums added in order. -/
def oodValue (p eq : Array E) : E :=
  (List.range ((p.size + roundChunk - 1) / roundChunk)).foldl (fun acc t ↦
    acc + (List.range (min roundChunk (p.size - t * roundChunk))).foldl (fun s i ↦
      s + p.getD (t * roundChunk + i) 0 * eq.getD (t * roundChunk + i) 0) 0) 0

/-- `fold_row`: the lanes of a row folded by the challenges `rs`, round `j` taking lanes `2m` and
`2m + 1` to `interp(v_2m, v_2m+1, r_j)` in place, then halving. -/
def foldRow (vals rs : List E) : E :=
  (rs.foldl (fun v r ↦ (List.range (v.length / 2)).map fun i ↦
    interp (v.getD (2 * i) 0) (v.getD (2 * i + 1) 0) r) vals).headD 0

/-- A level-`0` row's lanes in fold order: its last `n_lanes` words (the committed lanes, lane
`t` stack block `n_lanes - 1 - t`) reversed, as `E`, then a zero per absent lane, up to
`2^initial_k`. -/
def rowLanes0 (nLanes numInterleaved : Nat) (row : List K) : List E :=
  ((row.drop (row.length - nLanes)).reverse.map ofK) ++ List.replicate (numInterleaved - nLanes) 0

/-- The weight after `glue`: entry `j` of its chunk `⌊j / chunk⌋` with each table's entry
scaled and added, in order. -/
def glueW (w : Array E) (chunk : Nat) (tables : List (Array E)) (scalars : List E) : Array E :=
  Array.ofFn (n := w.size) fun j ↦
    let start := j.val / chunk * chunk
    (tables.zip scalars).foldl (fun a ts ↦ a + ts.2 * ts.1.getD (start + (j.val - start)) 0)
      (w.getD j 0)

/-- `glue(w, claim, pending, λ)`: the weight and the claim with the pending claims, weights and
values, added with `λ`, `λ^2`, …. -/
def glue (w : Array E) (claim : E) (pending : List (Array E × E)) (lambda : E) (chunk : Nat) :
    Array E × E :=
  let scalars := (powers lambda (pending.length + 1)).drop 1
  (glueW w chunk (pending.map Prod.fst) scalars,
    (pending.zip scalars).foldl (fun c vs ↦ c + vs.2 * vs.1.2) claim)

/-! ## The value and the weight are the specification's -/

private theorem getD_ofFn' {α : Type} {n : Nat} (g : Fin n → α) (i : Nat) (h : i < n) (d : α) :
    (Array.ofFn g).getD i d = g ⟨i, h⟩ := by
  simp [Array.getD_eq_getD_getElem?, h]

/-- **The out-of-domain value is `dotA`**, for tables of one size. -/
theorem oodValue_eq (p eq : Array E) (h : eq.size = p.size) : oodValue p eq = dotA p eq := by
  unfold oodValue dotA
  rw [sumRange_eq, h, Nat.min_self, foldl_add, zero_add]
  simp only [foldl_add, zero_add]
  have := sum_windows1 (fun i ↦ p.getD i 0 * eq.getD i 0) roundChunk (by decide) p.size 0
  simp only [zero_add] at this
  exact this

theorem size_powersFrom (acc base : E) : ∀ n, (powersFrom acc base n).length = n
  | 0 => rfl
  | n + 1 => by simp [powersFrom, size_powersFrom _ base n]

/-- A step of the specification's glue. -/
def glueStep (lam : E) (acc : Array E × E) (T : Array E) : Array E × E :=
  let s := acc.2 * lam
  (Array.zipWith (fun a b ↦ a + s * b) acc.1 T, s)

theorem glueTablesA_eq (lam : E) (W : Array E) (Ts : List (Array E)) :
    glueTablesA lam W Ts = (Ts.foldl (glueStep lam) (W, 1)).1 := rfl

/-- The specification's glue, entry by entry, from a running table `acc` and scale `s`. -/
theorem glue_foldl (lam : E) :
    ∀ (Ts : List (Array E)) (acc : Array E) (s : E), (∀ T ∈ Ts, T.size = acc.size) →
      (Ts.foldl (glueStep lam) (acc, s)).1 =
        Array.ofFn (n := acc.size) fun j ↦
          (Ts.zip (powersFrom (s * lam) lam Ts.length)).foldl
            (fun a ts ↦ a + ts.2 * ts.1.getD j 0) (acc.getD j 0)
  | [], acc, _, _ => by
    apply Array.ext
    · simp
    · intro i h1 h2
      simp [Array.getD_eq_getD_getElem?]
  | T :: Ts, acc, s, hT => by
    have hTs : T.size = acc.size := hT T (by simp)
    have hstep : glueStep lam (acc, s) T = (Array.zipWith (fun x y ↦ x + s * lam * y) acc T, s * lam) :=
      rfl
    rw [List.foldl_cons, hstep]
    have hz : (Array.zipWith (fun x y ↦ x + s * lam * y) acc T).size = acc.size := by
      simp [hTs]
    rw [glue_foldl lam Ts _ _ (fun T' h' ↦ by rw [hz]; exact hT T' (by simp [h'])), hz]
    apply Array.ext
    · simp
    · intro i h1 h2
      rw [Array.getElem_ofFn, Array.getElem_ofFn]
      simp only [List.length_cons, powersFrom, List.zip_cons_cons, List.foldl_cons]
      congr 1
      have hi : i < acc.size := by simpa using h1
      simp [Array.getD_eq_getD_getElem?, hi, hTs]

/-- **`glue`'s weight is the specification's `glueTablesA`**, for any chunk size and tables of the
weight's size. -/
theorem glueW_eq (w : Array E) (chunk : Nat) (Ts : List (Array E)) (lam : E)
    (hT : ∀ T ∈ Ts, T.size = w.size) :
    glueW w chunk Ts ((powers lam (Ts.length + 1)).drop 1) = glueTablesA lam w Ts := by
  rw [glueTablesA_eq]
  unfold glueW
  rw [glue_foldl lam Ts w 1 hT]
  simp only [powers, powersFrom, List.drop_succ_cons, List.drop_zero]
  refine congrArg Array.ofFn (funext fun j ↦ ?_)
  simp only [Nat.add_sub_cancel' (Nat.div_mul_le_self j.val chunk)]

end ProverAsm.Model.Whir.Recursive

end
