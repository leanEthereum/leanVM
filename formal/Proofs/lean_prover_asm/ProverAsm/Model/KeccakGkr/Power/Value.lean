module

public import ProverAsm.Model.KeccakGkr.Power.Model
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# The values of `power.rs`'s kernels

Read through `to_field` (`wordsAt`), each kernel of `power.rs` computes in `E`: `reduce4` keeps a
polynomial's value, `split` multiplies by `x^64` and `x^128`, `mul_split` multiplies,
`quad_sums` sums the products of `quad_terms`, `fold_row` folds rows at weights, and
`reduce_row` reduces a row, all given `PowerField.Valid`.
-/

namespace ProverAsm.Model.KeccakGkr.Power

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr
open ProverAsm.Model.KeccakGkr.Layer (mulWide sumRange_eq)
open ProverAsm.Model.KeccakGkr.Eval

@[expose] public section

/-- `to_field(get(row, width, j))`: entry `j` of a row at `s`. -/
def entryAt (row : Nat → Nat) (width j : Nat) (s : E) : E := wordsAt 3 (get row width j) s

/-- `quad_terms`' products at `s`, from the values of `b`, `y` and `c`. -/
def quadTermAt (b y : Fin 4 → E) (c : E) : Fin 8 → E :=
  fun m ↦ match m with
    | 0 => (b 0 + c) * y 0
    | 1 => (b 0 + b 1) * (y 0 + y 1)
    | 2 => (b 2 + c) * y 2
    | 3 => (b 2 + b 3) * (y 2 + y 3)
    | 4 => (b 1 + c) * y 1
    | 5 => (b 0 + b 2) * (y 0 + y 2)
    | 6 => (b 1 + b 3) * (y 1 + y 3)
    | 7 => (b 0 + b 2 + (b 1 + b 3)) * (y 0 + y 2 + (y 1 + y 3))

/-! ## Words and loops -/

private theorem two_eq_zero : (2 : E) = 0 := CharTwo.two_eq_zero

/-- A sum of words is words. -/
theorem words_add {n : Nat} {a b : Nat → Nat} (ha : Words n a) (hb : Words n b) :
    Words n (add a b) := fun k hk ↦ Nat.xor_lt_two_pow (ha k hk) (hb k hk)

/-- The value of a sum (`power::add`) is the sum of the values. -/
theorem wordsAt_add (n : Nat) (a b : Nat → Nat) (s : E) :
    wordsAt n (add a b) s = wordsAt n a s + wordsAt n b s := wordsAt_xor n a b s

/-- Zero is words. -/
theorem words_zero (n : Nat) : Words n fun _ ↦ 0 := fun _ _ ↦ Nat.two_pow_pos _

/-- Entry `j < width` of a row of `u64`s is three words. -/
theorem words_get {width j : Nat} (hj : j < width) {row : Nat → Nat} (h : Words (3 * width) row) :
    Words 3 (get row width j) := by
  intro k hk
  have : k * width ≤ 2 * width := Nat.mul_le_mul_right _ (by omega)
  exact h _ (by omega)

/-- Entry `j < width` of a row written by `setRow`. -/
theorem get_setRow {width j : Nat} (hj : j < width) (dst : Nat → Nat) (f : Nat → Nat → Nat)
    {k : Nat} (hk : k < 3) : get (setRow dst width f) width j k = f j k := by
  have hlt : k * width + j < 3 * width := by
    have : k * width ≤ 2 * width := Nat.mul_le_mul_right _ (by omega)
    omega
  have hw : 0 < width := by omega
  simp only [get, setRow, hlt, ite_true]
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj, Nat.add_mul_div_right _ _ hw,
    Nat.div_eq_of_lt hj, Nat.zero_add]

/-- A loop whose steps keep `P` and add `f i` to the value `v` adds their sum. -/
theorem foldl_range_at {α : Type} (P : α → Prop) (v : α → E) (step : α → Nat → α) (f : Nat → E)
    (n : Nat) (hstep : ∀ acc, ∀ i < n, P acc → P (step acc i) ∧ v (step acc i) = v acc + f i)
    (x : α) (hx : P x) :
    P ((List.range n).foldl step x) ∧ v ((List.range n).foldl step x) = v x + sumRange n f := by
  induction n with
  | zero => simp [sumRange_eq, hx]
  | succ n ih =>
    obtain ⟨hP, hv⟩ := ih (fun acc i hi ↦ hstep acc i (by omega))
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨hP', hv'⟩ := hstep _ n (by omega) hP
    refine ⟨hP', ?_⟩
    rw [hv', hv, sumRange_eq, sumRange_eq, Finset.sum_range_succ, add_assoc]

/-- Loops over `range n` whose steps agree there agree. -/
theorem foldl_range_congr {α : Type} (n : Nat) {f g : α → Nat → α}
    (h : ∀ acc, ∀ i < n, f acc i = g acc i) (x : α) :
    (List.range n).foldl f x = (List.range n).foldl g x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_append, ih fun acc i hi ↦ h acc i (by omega)]
    simp [h _ n (by omega)]

/-- `add_mul` reads the first `A` and `B` words of its factors. -/
theorem addMul_congr {A B : Nat} {a a' b b' : Nat → Nat} (ha : ∀ i < A, a i = a' i)
    (hb : ∀ k < B, b k = b' k) (acc : Nat → Nat) : addMul A B a b acc = addMul A B a' b' acc :=
  foldl_range_congr A (fun acc i hi ↦ foldl_range_congr B
    (fun acc k hk ↦ by rw [ha i hi, hb k hk]) acc) acc

/-! ## Reduction and products -/

namespace PowerField

variable {F : PowerField} {s : E}

/-- `reduce4`'s quotient of a word is a word. -/
private theorem quot_lt (hv : F.Valid s) {h : Nat} (hh : h < 2 ^ 64) : F.quot h < 2 ^ 64 :=
  Nat.xor_lt_two_pow hh (mulWide_shiftRight_lt hh (hv.barrett_words 2 (by decide)))

/-- `reduce4`'s remainder term is four words. -/
private theorem words_rem (hv : F.Valid s) {h : Nat} (hh : h < 2 ^ 64) : Words 4 (F.rem h) :=
  words_addMul (fun _ _ ↦ quot_lt hv hh) hv.modulus_words (words_zero 4)

/-- **`reduce4` keeps the value**: Barrett's exact quotient times `x^192 + modulus`, which is
zero at `s`, added to a polynomial of four words. -/
theorem reduce4_at (hv : F.Valid s) {p : Nat → Nat} (hp : p 3 < 2 ^ 64) :
    wordsAt 3 (F.reduce4 p) s = wordsAt 4 p s := by
  have hrem4 : wordsAt 4 (F.rem (p 3)) s = bitsAt 64 (F.quot (p 3)) s * s ^ 192 := by
    rw [PowerField.rem, wordsAt_addMul le_rfl (fun _ _ ↦ quot_lt hv hp) hv.modulus_words,
      wordsAt_zero_words, wordsAt_one, hv.modulus_at, zero_add]
  have htop : wordsAt 3 (F.rem (p 3)) s +
      s ^ 192 * (bitsAt 64 (F.quot (p 3)) s + bitsAt 64 (p 3) s) =
      bitsAt 64 (F.quot (p 3)) s * s ^ 192 := by
    rw [← hrem4, wordsAt_succ 3, hv.exact _ hp, bitsAt_xor]
  rw [wordsAt_congr (w := fun k ↦ p k ^^^ F.rem (p 3) k) (fun k hk ↦ by simp [reduce4, hk]),
    wordsAt_xor, wordsAt_succ 3 p]
  linear_combination htop - s ^ 192 * bitsAt 64 (p 3) s * two_eq_zero

/-- `reduce4` gives three words. -/
theorem words_reduce4 (hv : F.Valid s) {p : Nat → Nat} (hp : Words 4 p) :
    Words 3 (F.reduce4 p) := by
  intro k hk
  simp only [reduce4, hk, ite_true]
  exact Nat.xor_lt_two_pow (hp k (by omega)) (words_rem hv (hp 3 (by decide)) k (by omega))

private theorem words_words4 {a b c d : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (hc : c < 2 ^ 64) (hd : d < 2 ^ 64) : Words 4 (words4 a b c d) := by
  intro k hk
  interval_cases k <;> assumption

private theorem wordsAt_shift (c : Nat → Nat) (s : E) :
    wordsAt 4 (words4 0 (c 0) (c 1) (c 2)) s = s ^ 64 * wordsAt 3 c s := by
  simp only [wordsAt_succ, wordsAt_zero, words4, bitsAt_zero_poly]
  ring

private theorem shift_at (hv : F.Valid s) {c : Nat → Nat} (hc : Words 3 c) :
    Words 3 (F.reduce4 (words4 0 (c 0) (c 1) (c 2))) ∧
      wordsAt 3 (F.reduce4 (words4 0 (c 0) (c 1) (c 2))) s = s ^ 64 * wordsAt 3 c s :=
  ⟨words_reduce4 hv (words_words4 (Nat.two_pow_pos _) (hc 0 (by decide)) (hc 1 (by decide))
      (hc 2 (by decide))),
    by rw [reduce4_at hv (hc 2 (by decide)), wordsAt_shift]⟩

/-- **`split`'s constants**: entry `k < 3` is `c·s^(64k)`, three words. -/
theorem split_at (hv : F.Valid s) {c : Nat → Nat} (hc : Words 3 c) {k : Nat} (hk : k < 3) :
    Words 3 (F.split c k) ∧ wordsAt 3 (F.split c k) s = s ^ (64 * k) * wordsAt 3 c s := by
  obtain ⟨h1w, h1⟩ := shift_at hv hc
  obtain ⟨h2w, h2⟩ := shift_at hv h1w
  interval_cases k
  · exact ⟨hc, by simp [split]⟩
  · exact ⟨h1w, h1⟩
  · exact ⟨h2w, by simp only [split]; rw [h2, h1]; ring⟩

/-- **`add_split` adds the product** `a·c`, four words, `c` by its split constants. -/
theorem addSplit_at (hv : F.Valid s) {acc a c : Nat → Nat} (hacc : Words 4 acc) (ha : Words 3 a)
    (hc : Words 3 c) :
    Words 4 (addSplit acc a (F.split c)) ∧
      wordsAt 4 (addSplit acc a (F.split c)) s = wordsAt 4 acc s + wordsAt 3 a s * wordsAt 3 c s := by
  have h := foldl_range_at (fun acc ↦ Words 4 acc) (fun acc ↦ wordsAt 4 acc s)
    (fun acc k ↦ addMul 1 3 (fun _ ↦ a k) (F.split c k) acc)
    (fun k ↦ bitsAt 64 (a k) s * (s ^ (64 * k) * wordsAt 3 c s)) 3
    (fun acc k hk hacc ↦ by
      obtain ⟨hsw, hs⟩ := split_at hv hc hk
      refine ⟨words_addMul (fun _ _ ↦ ha k hk) hsw hacc, ?_⟩
      rw [wordsAt_addMul le_rfl (fun _ _ ↦ ha k hk) hsw, wordsAt_one, hs]) acc hacc
  refine ⟨h.1, ?_⟩
  rw [addSplit, h.2]
  simp only [sumRange_eq, Finset.sum_range_succ, Finset.sum_range_zero, wordsAt_succ, wordsAt_zero]
  ring

/-- `mul_split` reads three words of the first three split constants. -/
theorem mulSplit_congr {a : Nat → Nat} {sp sp' : Nat → Nat → Nat}
    (h : ∀ k < 3, ∀ kk < 3, sp k kk = sp' k kk) : F.mulSplit a sp = F.mulSplit a sp' := by
  unfold mulSplit addSplit
  rw [foldl_range_congr 3 (g := fun acc k ↦ addMul 1 3 (fun _ ↦ a k) (sp' k) acc)
    (fun acc k hk ↦ addMul_congr (fun _ _ ↦ rfl) (h k hk) acc)]

/-- **`mul_split` multiplies**: `a·c`, reduced. -/
theorem mulSplit_at (hv : F.Valid s) {a c : Nat → Nat} (ha : Words 3 a) (hc : Words 3 c) :
    Words 3 (F.mulSplit a (F.split c)) ∧
      wordsAt 3 (F.mulSplit a (F.split c)) s = wordsAt 3 a s * wordsAt 3 c s := by
  obtain ⟨hw, h⟩ := addSplit_at hv (words_zero 4) ha hc
  exact ⟨words_reduce4 hv hw, by rw [mulSplit, reduce4_at hv (hw 3 (by decide)), h,
    wordsAt_zero_words, zero_add]⟩

/-! ## Rows -/

/-- Split constant `k` of entry `j` of `split_row`. -/
theorem get_splitRow (row : Nat → Nat) {width j k : Nat} (hj : j < width) (hk : k < 3) {kk : Nat}
    (hkk : kk < 3) :
    get (fun n ↦ F.splitRow row width (3 * k * width + n)) width j kk =
      F.split (get row width j) k kk := by
  have hw : 0 < width := by omega
  have hin : kk * width + j < 3 * width := by
    have : kk * width ≤ 2 * width := Nat.mul_le_mul_right _ (by omega)
    omega
  have hlt : 3 * k * width + (kk * width + j) < 9 * width := by
    have : 3 * k * width ≤ 3 * 2 * width := Nat.mul_le_mul_right _ (by omega)
    omega
  have hdiv : (3 * k * width + (kk * width + j)) / (3 * width) = k := by
    rw [show 3 * k * width = 3 * width * k by ring, Nat.add_comm, Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt hin, Nat.zero_add]
  have hmod : (3 * k * width + (kk * width + j)) % (3 * width) = kk * width + j := by
    rw [show 3 * k * width = 3 * width * k by ring, Nat.add_comm, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hin]
  simp only [get, splitRow, hlt, ite_true, hdiv, hmod]
  rw [Nat.add_comm (kk * width), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj,
    Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt hj, Nat.zero_add]

/-- `quad_terms`' products at `s`. -/
private theorem quadTerms_at {b y : Fin 4 → Nat → Nat} {c : Nat → Nat}
    (hb : ∀ i, Words 3 (b i)) (hy : ∀ i, Words 3 (y i)) (hc : Words 3 c) (m : Fin 8) :
    Words 3 (quadTerms b y c m).1 ∧ Words 3 (quadTerms b y c m).2 ∧
      wordsAt 3 (quadTerms b y c m).1 s * wordsAt 3 (quadTerms b y c m).2 s =
        quadTermAt (fun i ↦ wordsAt 3 (b i) s) (fun i ↦ wordsAt 3 (y i) s) (wordsAt 3 c s) m := by
  fin_cases m <;>
    simp [quadTerms, quadTermAt, wordsAt_add, words_add, hb, hy, hc]

/-- **`quad_sums` at `s`**: sum `m` is the sum over the runs and their entries `j = run·idx + o`
of `quad_terms`' product `m`, with `b_i = w_j·T_i[s1 + o]`, `y_i = T_i[s2 + o]` and `c_j`, the
first argument the split constants of the row `w`. -/
theorem quadSumsPortable_words_at (hv : F.Valid s) {w c : Nat → Nat} {t : Fin 4 → Nat → Nat}
    {width run : Nat} {src : Nat → Nat × Nat} (hw : Words (3 * width) w)
    (hc : Words (3 * width) c) (ht : ∀ i, Words (3 * width) (t i))
    (hsrc : ∀ idx < width / run, (src idx).1 + run ≤ width ∧ (src idx).2 + run ≤ width)
    (m : Fin 8) :
    (∀ m', Words 6 (F.quadSumsPortable (F.splitRow w width) c t width run src m')) ∧
    wordsAt 6 (F.quadSumsPortable (F.splitRow w width) c t width run src m) s =
      sumRange (width / run) fun idx ↦ sumRange run fun o ↦
        quadTermAt (fun i ↦ entryAt w width (run * idx + o) s * entryAt (t i) width ((src idx).1 + o) s)
          (fun i ↦ entryAt (t i) width ((src idx).2 + o) s) (entryAt c width (run * idx + o) s) m := by
  let P : (Fin 8 → Nat → Nat) → Prop := fun sums ↦ ∀ m', Words 6 (sums m')
  rw [quadSumsPortable]
  refine And.imp id (fun h ↦ h.trans (by rw [wordsAt_zero_words, zero_add]))
    (foldl_range_at P (fun sums ↦ wordsAt 6 (sums m) s) _ (fun idx ↦ sumRange run fun o ↦
      quadTermAt (fun i ↦ entryAt w width (run * idx + o) s * entryAt (t i) width ((src idx).1 + o) s)
        (fun i ↦ entryAt (t i) width ((src idx).2 + o) s) (entryAt c width (run * idx + o) s) m)
    (width / run) ?_ _ (fun _ ↦ words_zero 6))
  intro sums idx hidx hP
  refine foldl_range_at P (fun sums ↦ wordsAt 6 (sums m) s) _ _ run ?_ sums hP
  intro sums o ho hP
  have hjo : run * idx + o < width := by
    have h1 : run * (idx + 1) ≤ run * (width / run) := Nat.mul_le_mul_left _ hidx
    have h2 : run * (width / run) ≤ width := Nat.mul_div_le width run
    rw [Nat.mul_succ] at h1
    omega
  have hs1 : (src idx).1 + o < width := by have := (hsrc idx hidx).1; omega
  have hs2 : (src idx).2 + o < width := by have := (hsrc idx hidx).2; omega
  have hwj := words_get hjo hw
  have hb : ∀ i, F.mulSplit (get (t i) width ((src idx).1 + o))
      (fun k ↦ get (fun n ↦ F.splitRow w width (3 * k * width + n)) width (run * idx + o)) =
      F.mulSplit (get (t i) width ((src idx).1 + o)) (F.split (get w width (run * idx + o))) :=
    fun i ↦ mulSplit_congr fun k hk kk hkk ↦ get_splitRow w hjo hk hkk
  have hq := fun m' ↦ quadTerms_at (s := s)
    (fun i ↦ (mulSplit_at hv (words_get hs1 (ht i)) hwj).1) (fun i ↦ words_get hs2 (ht i))
    (words_get hjo hc) m'
  dsimp only
  simp only [hb]
  refine ⟨fun m' ↦ words_addMul (hq m').1 (hq m').2.1 (hP m'), ?_⟩
  rw [wordsAt_addMul (by norm_num) (hq m).1 (hq m).2.1, (hq m).2.2]
  congr 2
  funext i
  rw [(mulSplit_at hv (words_get hs1 (ht i)) hwj).2, mul_comm]
  rfl

/-- **`quad_sums` at `s`**: `quadSumsPortable_words_at`'s value. -/
theorem quadSumsPortable_at (hv : F.Valid s) {w c : Nat → Nat} {t : Fin 4 → Nat → Nat}
    {width run : Nat} {src : Nat → Nat × Nat} (hw : Words (3 * width) w)
    (hc : Words (3 * width) c) (ht : ∀ i, Words (3 * width) (t i))
    (hsrc : ∀ idx < width / run, (src idx).1 + run ≤ width ∧ (src idx).2 + run ≤ width)
    (m : Fin 8) :
    wordsAt 6 (F.quadSumsPortable (F.splitRow w width) c t width run src m) s =
      sumRange (width / run) fun idx ↦ sumRange run fun o ↦
        quadTermAt (fun i ↦ entryAt w width (run * idx + o) s * entryAt (t i) width ((src idx).1 + o) s)
          (fun i ↦ entryAt (t i) width ((src idx).2 + o) s) (entryAt c width (run * idx + o) s) m :=
  (F.quadSumsPortable_words_at hv hw hc ht hsrc m).2

/-- `quad_sums` writes `u64` words. -/
theorem words_quadSumsPortable (hv : F.Valid s) {w c : Nat → Nat} {t : Fin 4 → Nat → Nat}
    {width run : Nat} {src : Nat → Nat × Nat} (hw : Words (3 * width) w)
    (hc : Words (3 * width) c) (ht : ∀ i, Words (3 * width) (t i))
    (hsrc : ∀ idx < width / run, (src idx).1 + run ≤ width ∧ (src idx).2 + run ≤ width)
    (m : Fin 8) : Words 6 (F.quadSumsPortable (F.splitRow w width) c t width run src m) :=
  (F.quadSumsPortable_words_at hv hw hc ht hsrc 0).1 m

/-- A row whose entries are three words is `3·width` words. -/
theorem words_setRow {width : Nat} {dst : Nat → Nat} {f : Nat → Nat → Nat}
    (hf : ∀ j < width, Words 3 (f j)) : Words (3 * width) (setRow dst width f) := by
  intro n hn
  have hw : 0 < width := by omega
  simp only [setRow, hn, ite_true]
  exact hf _ (Nat.mod_lt _ hw) _ (by rw [Nat.div_lt_iff_lt_mul hw]; omega)

/-- Entry `j` of a row written by `setRow`, at `s`. -/
theorem entryAt_setRow {width j : Nat} (hj : j < width) (dst : Nat → Nat) (f : Nat → Nat → Nat) :
    entryAt (setRow dst width f) width j s = wordsAt 3 (f j) s :=
  wordsAt_congr (fun _ hk ↦ get_setRow hj dst f hk) s

private theorem foldRow_entry (hv : F.Valid s) {lo : Nat → Nat} {N width j : Nat} (hj : j < width)
    {others : Nat → (Nat → Nat) × (Nat → Nat)} (hlo : Words (3 * width) lo)
    (hrows : ∀ b < N, Words (3 * width) (others b).1) (hwts : ∀ b < N, Words 3 (others b).2) :
    Words 4 ((List.range N).foldl (fun acc b ↦ addSplit acc
        (add (get lo width j) (get (others b).1 width j)) (F.split (others b).2)) fun _ ↦ 0) ∧
      wordsAt 4 ((List.range N).foldl (fun acc b ↦ addSplit acc
        (add (get lo width j) (get (others b).1 width j)) (F.split (others b).2)) fun _ ↦ 0) s =
        sumRange N fun b ↦
          wordsAt 3 (others b).2 s * (entryAt lo width j s + entryAt (others b).1 width j s) := by
  have h := foldl_range_at (Words 4) (fun acc ↦ wordsAt 4 acc s) _
    (fun b ↦ wordsAt 3 (others b).2 s * (entryAt lo width j s + entryAt (others b).1 width j s)) N
    (fun acc b hb hacc ↦ by
      obtain ⟨hw, hval⟩ := addSplit_at hv hacc
        (words_add (words_get hj hlo) (words_get hj (hrows b hb))) (hwts b hb)
      refine ⟨hw, ?_⟩
      rw [hval, wordsAt_add, mul_comm]
      rfl) _ (words_zero 4)
  exact ⟨h.1, by rw [h.2, wordsAt_zero_words, zero_add]⟩

/-- **`fold_row` folds**: entry `j` is `lo[j] + Σ_b weight_b·(lo[j] + row_b[j])`. -/
theorem foldRowPortable_at (hv : F.Valid s) {dst lo : Nat → Nat} {N width j : Nat}
    (hj : j < width) {others : Nat → (Nat → Nat) × (Nat → Nat)} (hlo : Words (3 * width) lo)
    (hrows : ∀ b < N, Words (3 * width) (others b).1) (hwts : ∀ b < N, Words 3 (others b).2) :
    entryAt (F.foldRowPortable dst lo N others width) width j s =
      entryAt lo width j s + sumRange N fun b ↦
        wordsAt 3 (others b).2 s * (entryAt lo width j s + entryAt (others b).1 width j s) := by
  obtain ⟨hw, hval⟩ := foldRow_entry hv hj hlo hrows hwts
  rw [foldRowPortable, entryAt_setRow hj]
  dsimp only
  rw [wordsAt_add, reduce4_at hv (hw 3 (by decide)), hval]
  rfl

/-- `fold_row` writes a row of words. -/
theorem words_foldRowPortable (hv : F.Valid s) {dst lo : Nat → Nat} {N width : Nat}
    {others : Nat → (Nat → Nat) × (Nat → Nat)} (hlo : Words (3 * width) lo)
    (hrows : ∀ b < N, Words (3 * width) (others b).1) (hwts : ∀ b < N, Words 3 (others b).2) :
    Words (3 * width) (F.foldRowPortable dst lo N others width) :=
  words_setRow fun _ hj ↦ words_add (words_get hj hlo)
    (words_reduce4 hv (foldRow_entry (s := s) hv hj hlo hrows hwts).1)

/-- **`reduce_row` reduces**: entry `j` is the value of the four-word column `j` of `wide`. -/
theorem reduceRowPortable_at (hv : F.Valid s) {dst wide : Nat → Nat} {width j : Nat}
    (hj : j < width) (hwide : get wide width j 3 < 2 ^ 64) :
    entryAt (F.reduceRowPortable dst wide width) width j s = wordsAt 4 (get wide width j) s := by
  rw [reduceRowPortable, entryAt_setRow hj, reduce4_at hv hwide]

/-- `reduce_row` writes a row of words. -/
theorem words_reduceRowPortable (hv : F.Valid s) {dst wide : Nat → Nat} {width : Nat}
    (hwide : Words (4 * width) wide) : Words (3 * width) (F.reduceRowPortable dst wide width) :=
  words_setRow fun j hj ↦ words_reduce4 hv fun k hk ↦ by
    have : k * width ≤ 3 * width := Nat.mul_le_mul_right _ (by omega)
    exact hwide _ (by omega)

end PowerField

end

end ProverAsm.Model.KeccakGkr.Power
