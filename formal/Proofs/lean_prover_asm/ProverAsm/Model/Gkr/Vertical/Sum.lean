module

public import ProverAsm.Model.Gkr.Vertical.Pair

/-!
# A task's message is its groups' weighted pair messages

A `Message` stands for its total with its sums flushed (`Message.value`): a new one for zero, and
`add` adds the group's eight pairs' messages, each weighted by its pair's split `eq` weight
(`value_add`, `groupMsg`), whatever the block it was in. A loop of `add`s over some groups adds
theirs (`value_foldl`), and tasks of `TASK` consecutive groups cover the groups once, in order
(`flatMap_chunks`).

The groups of a logical table `L` (`loadL`), weighted by `SplitEq.new vars`, sum to a tree's message
of its round polynomial (`sum_groupMsg`), the pairs past the groups being the identity.
-/

@[expose] public section

namespace ProverAsm.Model.Gkr.Vertical

open LeanVM.Parameters LeanVM.Prover

/-! ## Sums -/

theorem listSum_range {M : Type} [AddCommMonoid M] (f : Nat → M) (n : Nat) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-- The tasks' chunks of `TASK` groups. -/
def chunk (n k : Nat) : List Nat := List.range' (k * TASK) (min (k * TASK + TASK) n - k * TASK)

/-- **The first `K` tasks' chunks are the groups below `min (TASK·K) n`, in order.** -/
theorem flatMap_chunks (n : Nat) : ∀ K, (List.range K).flatMap (chunk n) = List.range (min (TASK * K) n)
  | 0 => by simp
  | K + 1 => by
    rw [List.range_succ, List.flatMap_append, flatMap_chunks n K, List.flatMap_singleton, chunk]
    rw [show TASK = 32 from rfl] at *
    by_cases h : 32 * K < n
    · rw [List.range_eq_range', List.range_eq_range', show min (32 * K) n = 32 * K by omega,
        show K * 32 = 0 + 1 * (32 * K) by omega, List.range'_append]
      congr 1; omega
    · rw [show min (K * 32 + 32) n - K * 32 = 0 by omega, List.range'_zero, List.append_nil]
      congr 1; omega

/-- A sum over the tasks' chunks is the sum over the groups. -/
theorem sum_chunks {M : Type} [AddCommMonoid M] (n : Nat) (f : Nat → M) :
    ∑ k ∈ Finset.range ((n + TASK - 1) / TASK), ((chunk n k).map f).sum = ∑ g ∈ Finset.range n, f g := by
  have h : ∀ K, ∑ k ∈ Finset.range K, ((chunk n k).map f).sum =
      (((List.range K).flatMap (chunk n)).map f).sum := by
    intro K
    induction K with
    | zero => rfl
    | succ K ih =>
      rw [Finset.sum_range_succ, ih, List.range_succ, List.flatMap_append, List.flatMap_singleton,
        List.map_append, List.sum_append]
  rw [h, flatMap_chunks, listSum_range, show TASK = 32 from rfl]
  congr 2
  omega

/-! ## The weights -/

/-- Pair `b`'s weight under a split table: its low factor times its high one. -/
def wt (eq : SplitEq) (b : Nat) : E :=
  eq.lo.getD (b % 2 ^ eq.loBits) 0 * eq.hi.getD (b / 2 ^ eq.loBits) 0

private theorem split8 (g q s : Nat) (hq : q < 8) :
    (8 * g + q) % 2 ^ (s + 3) = 8 * (g % 2 ^ s) + q ∧ (8 * g + q) / 2 ^ (s + 3) = g / 2 ^ s := by
  have hM : 2 ^ (s + 3) = 2 ^ s * 8 := by rw [Nat.pow_add]
  have hdiv : (8 * g + q) / 2 ^ (s + 3) = g / 2 ^ s := by
    rw [hM, Nat.mul_comm (2 ^ s), ← Nat.div_div_eq_div_mul, show (8 * g + q) / 8 = g by omega]
  refine ⟨?_, hdiv⟩
  have h1 := Nat.mod_add_div (8 * g + q) (2 ^ (s + 3))
  have h2 := Nat.mod_add_div g (2 ^ s)
  generalize (8 * g + q) % 2 ^ (s + 3) = R at h1 ⊢
  rw [hdiv, hM, Nat.mul_comm (2 ^ s) 8, Nat.mul_assoc] at h1
  generalize 2 ^ s * (g / 2 ^ s) = X at h1 h2
  omega

/-- Lane `q` of a group's low `eq` factors times its block's high factor is pair `8g + q`'s
weight. -/
theorem wt_eq (eq : SplitEq) (h3 : 3 ≤ eq.loBits) (g q : Nat) (hq : q < 8) :
    eq.hi.getD (g / 2 ^ (eq.loBits - 3)) 0 * eq.lo.getD (8 * (g % 2 ^ (eq.loBits - 3)) + q) 0 =
      wt eq (8 * g + q) := by
  have := split8 g q (eq.loBits - 3) hq
  rw [show eq.loBits - 3 + 3 = eq.loBits by omega] at this
  rw [wt, this.1, this.2, mul_comm]

/-! ## A task's message -/

/-- A group's eight pairs' messages, each weighted: lane `p`'s pair is `8g + p`. -/
def groupMsg (eq : SplitEq) (g : Nat) (G : Group) : Msg :=
  ∑ p : Fin 8, wt eq (8 * g + p.1) • pairMsg fun j ↦ G j p

/-- What a `Message` stands for: its total, its sums flushed. -/
def Message.value (eq : SplitEq) (m : Message) : Msg := (m.flush eq).total

theorem Message.finish_eq (eq : SplitEq) (m : Message) : m.finish eq = m.value eq := rfl

theorem Message.value_new (eq : SplitEq) (first : Nat) : (Message.new eq first).value eq = 0 := by
  funext i
  simp [Message.value, Message.flush, Message.new, add4]

private theorem value_sums (eq : SplitEq) (m : Message) (S : Msg) :
    ({ m with sums := S } : Message).value eq = m.value eq + eq.hi.getD m.block 0 • (S - m.sums) := by
  funext i
  simp only [Message.value, Message.flush, add4, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

/-- **`add` adds the group's weighted pair messages.** -/
theorem Message.value_add (eq : SplitEq) (h3 : 3 ≤ eq.loBits) (m : Message) (g : Nat) (G : Group) :
    (m.add eq g G).value eq = m.value eq + groupMsg eq g G := by
  -- after the flush, the message is in `g`'s block and stands for the same
  set e := halves (eq.lo8 (g % 2 ^ (eq.loBits - 3)))
  set h := fun j ↦ halves (G j)
  obtain ⟨m₁, hb, hv, he⟩ : ∃ m₁ : Message, m₁.block = g / 2 ^ (eq.loBits - 3) ∧
      m₁.value eq = m.value eq ∧
      m.add eq g G = { m₁ with
        sums := addMessage (fun j ↦ h j 1) (e 1) (addMessage (fun j ↦ h j 0) (e 0) m₁.sums) } := by
    by_cases hc : g / 2 ^ (eq.loBits - 3) ≠ m.block
    · refine ⟨{ Message.flush eq m with block := g / 2 ^ (eq.loBits - 3) }, rfl, ?_, ?_⟩
      · funext i
        simp [Message.value, Message.flush, add4]
      · simp only [Message.add, hc, ↓reduceIte, ne_eq, not_false_eq_true]
        rfl
    · refine ⟨m, by omega, rfl, ?_⟩
      simp only [Message.add, hc, ↓reduceIte]
      rfl
  have hg : groupMsg eq g G = ∑ p : Fin 8, (eq.hi.getD (g / 2 ^ (eq.loBits - 3)) 0 *
      eq.lo.getD (8 * (g % 2 ^ (eq.loBits - 3)) + p.1) 0) • pairMsg fun j ↦ G j p :=
    Finset.sum_congr rfl fun p _ ↦ by rw [wt_eq eq h3 g p.1 p.2]
  rw [he, value_sums, hv, addMessage_eq, addMessage_eq, hb, hg]
  congr 1
  simp only [laneMsg_eq, Fin.sum_univ_eight, Fin.sum_univ_four, e, h, halves, SplitEq.lo8]
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  simp
  ring

/-- **A loop of `add`s over some groups, those `skip` names left out, adds their weighted pair
messages.** -/
theorem Message.value_foldl (eq : SplitEq) (h3 : 3 ≤ eq.loBits) (G : Nat → Group) (skip : Nat → Bool) :
    ∀ (gs : List Nat) (m : Message),
      (gs.foldl (fun m g ↦ if skip g then m else m.add eq g (G g)) m).value eq =
        m.value eq + (gs.map fun g ↦ if skip g then 0 else groupMsg eq g (G g)).sum
  | [], m => by simp
  | g :: gs, m => by
    rw [List.foldl_cons, Message.value_foldl eq h3 G skip gs, List.map_cons, List.sum_cons]
    by_cases hs : skip g
    · simp [hs]
    · simp [hs, Message.value_add eq h3, add_assoc]

/-! ## The groups of a logical table -/

/-- Group `g` of the logical table `L`: vector `j` lane `p` is entry `64g + 8p + j`. -/
def loadL (L : Nat → E) (g : Nat) : Group := fun j p ↦ L (64 * g + 8 * p.1 + j.1)

theorem msg4_treeRound (T : Array E) (x : E) (vars : List E) :
    msg4 (treeRound T (x :: vars)) =
      ∑ b ∈ Finset.range (2 ^ vars.length), (eqTable vars).getD b 0 • msg4 (lineProd 2 T b) := by
  funext i
  fin_cases i <;> simp only [msg4, getD_treeRound] <;>
    simp [Finset.sum_apply, ← Finset.sum_add_distrib, mul_add]

/-- **The groups of a logical table, weighted by `SplitEq.new vars`, sum to a tree's message**,
the table `T` holding the logical one's entries and the pairs past the groups the identity. -/
theorem sum_groupMsg (vars : List E) (x : E) (L : Nat → E) (N : Nat)
    (hN : 8 * N ≤ 2 ^ vars.length) (hone : ∀ i, 64 * N ≤ i → L i = 1) (T : Array E)
    (hT : ∀ i < 8 * 2 ^ vars.length, T.getD i 0 = L i) :
    ∑ g ∈ Finset.range N, groupMsg (SplitEq.new vars) g (loadL L g) = msg4 (treeRound T (x :: vars)) := by
  set F : Nat → Msg := fun b ↦ wt (SplitEq.new vars) b • pairMsg fun j ↦ L (8 * b + j.1)
  have hg : ∀ g, groupMsg (SplitEq.new vars) g (loadL L g) = ∑ p ∈ Finset.range 8, F (8 * g + p) := by
    intro g
    rw [groupMsg, ← Fin.sum_univ_eq_sum_range (fun p ↦ F (8 * g + p))]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [F, loadL]
    congr 2
    funext j
    congr 1
    ring
  have hsum : ∀ n, ∑ g ∈ Finset.range n, ∑ p ∈ Finset.range 8, F (8 * g + p) =
      ∑ b ∈ Finset.range (8 * n), F b := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, show 8 * (n + 1) = 8 * n + 8 by ring, Finset.sum_range_add]
  rw [Finset.sum_congr rfl fun g _ ↦ hg g, hsum, msg4_treeRound,
    show 2 ^ vars.length = 8 * N + (2 ^ vars.length - 8 * N) by omega, Finset.sum_range_add]
  have hzero : ∀ y ∈ Finset.range (2 ^ vars.length - 8 * N),
      (eqTable vars).getD (8 * N + y) 0 • msg4 (lineProd 2 T (8 * N + y)) = 0 := by
    intro y hy
    have hy := Finset.mem_range.mp hy
    have : (fun j : Fin 8 ↦ T.getD (8 * (8 * N + y) + j.1) 0) = fun _ ↦ 1 := by
      funext j; rw [hT _ (by omega)]; exact hone _ (by omega)
    rw [msg4_lineProd, this, pairMsg_ones, smul_zero]
  rw [Finset.sum_eq_zero hzero, add_zero]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hb : b < 8 * N := Finset.mem_range.mp hb
  have hw : wt (SplitEq.new vars) b = (eqTable vars).getD b 0 := SplitEq.weight vars (by omega)
  rw [msg4_lineProd]
  simp only [F, hw]
  congr 2
  funext j
  exact (hT _ (by omega)).symm

end ProverAsm.Model.Gkr.Vertical

end
