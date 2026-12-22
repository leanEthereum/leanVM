/-
  LeanVM.Guest.Budget.RawPcsCount

  `main`'s raw leanPCS statements' loop (`main_loop5`): its trees' instructions and its words, linear in the statements and their claims.
-/

module

public import LeanVM.Guest.B1.Main.RawPcsAt
public import LeanVM.Guest.B1.Main.WordsDefs
public import LeanVM.Guest.Budget.Chain
public import LeanVM.Guest.Budget.Kids
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# The raw leanPCS statements' loop's instructions and words

* `lp_weight_le`: the iterations of `main_loop5` from statement `j` (`LpFrom`) weigh at most its frame's weight and `verify_lean_pcs_statement`'s bound `V i` each; `lp_weight_le_lin`: with `V i = a + s · cnt i`, at most `(ω main_loop5 + a) · n + s · Σ cnt` over the `n` statements;
* `lpChain_le`, `lpB_le`: the loop's words `lpB` are at most its last call's phantom (`lpA0`), each statement's frame and `verify_lean_pcs_statement`'s bound `Bp j`; `lpB_le_lin`: with `Bp j = a + s · cnt j`, at most `lpA0 + n · (fs main_loop5 + a) + s · Σ cnt`;
* `RawPData.opened_eq`: the claims of the first `n` raw statements together, `Σ cnt` for `cnt j` the claims of statement `j`, are the chain's exponent `opened n` less `opened 0`.
-/

namespace LeanVM.Guest.Budget

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest
open LeanVM.Guest.B1.Main (LpFrom lpCallList lpTs lpEvs lp_walk lp_idx lp_calls lpB lpA0 loopChainB RawPData)

@[expose] public section

/-! ## Sums over the statements -/

/-- A constant and a multiple, summed over iterations. -/
theorem iterSum_affine (a s : ℕ) (cnt : ℕ → ℕ) : ∀ m j,
    iterSum (fun i => a + s * cnt i) j m = a * m + s * iterSum cnt j m
  | 0, _ => by simp [iterSum]
  | m + 1, j => by
    rw [iterSum_succ, iterSum_succ, iterSum_affine a s cnt m (j + 1)]
    ring

/-- The sum over one more iteration, the last one split off. -/
theorem iterSum_succ_last (B : ℕ → ℕ) (c m : ℕ) : iterSum B c (m + 1) = iterSum B c m + B (c + m) := by
  simp [iterSum, List.range_succ]

/-- The sum over the iterations from `c` as a sum over a range. -/
theorem iterSum_eq_sum_range (B : ℕ → ℕ) (c : ℕ) : ∀ m, iterSum B c m = ∑ i ∈ Finset.range m, B (c + i)
  | 0 => by simp [iterSum]
  | m + 1 => by rw [Finset.sum_range_succ, iterSum_succ_last, iterSum_eq_sum_range B c m]

/-- **The claims of the first `n` raw statements together** are the chain's exponent `opened n` less `opened 0`. -/
theorem _root_.LeanVM.Guest.B1.Main.RawPData.opened_eq {nrp P nrx nrs cv tb op sq : ℕ} {Lin : B1.Main.Layout}
    (D : RawPData nrp P nrx nrs cv tb op sq Lin) : ∀ n ≤ nrp,
    D.opened n = D.opened 0 + iterSum (fun j => (D.wj j).length) 0 n := by
  intro n
  induction n with
  | zero => intro _; simp [iterSum]
  | succ n ih =>
    intro hn
    rw [D.opened_succ n (by omega), ih (by omega), iterSum_succ_last, Nat.zero_add, Nat.add_assoc]

/-! ## Instructions -/

/-- **The raw leanPCS statements' loop's instructions**: the iterations from statement `j` weigh at most `main_loop5`'s frame and `verify_lean_pcs_statement`'s bound `V i` each. -/
theorem lp_weight_le (ω : FnId → ℕ) {slot : ℕ → ℕ} {Pps : ℕ → Tree → Prop} (V : ℕ → ℕ) (N : ℕ)
    (hV : ∀ j, j < N → ∀ (rd : Reader) (t : Tree) (args rets : List E), Pps j t →
      t.Valid coreProgram rd args rets → t.BufsOk coreProgram → t.weight ω ≤ V j) :
    ∀ m j (rd : Reader) (t : Tree) (args rets : List E), j + m ≤ N → LpFrom slot Pps m j t →
      t.Valid coreProgram rd args rets → t.BufsOk coreProgram →
        t.weight ω ≤ iterSum (fun i => ω fn_idx% «main_loop5» + V i) j m
  | 0, _, _, _, _, _, _, h, _, _ => h.elim
  | m + 1, j, rd, t, args, rets, hN, h, hv, hb => by
    obtain ⟨σ, bufs, ks, rfl, -, hKT⟩ := h
    have hv' := hv
    obtain ⟨fn, hf, -, es', vs', hw, -, hes, hk⟩ := hv'
    rw [lp_idx, Option.some.injEq] at hf
    subst hf
    have hw' : walk σ (fn% «main_loop5»).body = .ret (lpEvs σ) [] := lp_walk σ
    rw [hw'] at hw
    injection hw with he
    subst he
    rw [lp_calls σ] at hk
    have hk' := kids_weight_leL ω (lpCallList σ) (lpTs (Pps j) (LpFrom slot Pps m (j + 1)))
      [V j, iterSum (fun i => ω fn_idx% «main_loop5» + V i) (j + 1) m]
      ks hk hb.2 hKT (by simp [lpCallList, lpTs]) (by simp [lpCallList])
      (fun i hi _ _ ht t' rets' hn hv'' hb'' hT' => by
        have hi2 : i < 2 := by simpa [lpCallList] using hi
        interval_cases i <;>
          simp only [lpCallList, lpTs, List.getElem_cons_zero, List.getElem_cons_succ] at ht hn hv'' hT' ⊢
        · exact hV j (by omega) rd t' _ rets' hT' hv'' hb''
        · exact lp_weight_le ω V N hV m (j + 1) rd t' _ rets' (by omega) hT' hv'' hb'')
    rw [Tree.weight, iterSum_succ]
    simp only [List.sum_cons, List.sum_nil] at hk'
    omega

/-- **The loop's instructions, linear**: each statement's `verify_lean_pcs_statement` tree within `a + s · cnt j`, the `n` iterations from the first weigh at most `(ω main_loop5 + a) · n + s · Σ cnt`. -/
theorem lp_weight_le_lin (ω : FnId → ℕ) {slot : ℕ → ℕ} {Pps : ℕ → Tree → Prop} (a s : ℕ) (cnt : ℕ → ℕ) (n : ℕ)
    (hV : ∀ j, j < n → ∀ (rd : Reader) (t : Tree) (args rets : List E), Pps j t →
      t.Valid coreProgram rd args rets → t.BufsOk coreProgram → t.weight ω ≤ a + s * cnt j)
    {rd : Reader} {t : Tree} {args rets : List E} (hT : LpFrom slot Pps n 0 t)
    (hv : t.Valid coreProgram rd args rets) (hb : t.BufsOk coreProgram) :
    t.weight ω ≤ (ω fn_idx% «main_loop5» + a) * n + s * iterSum cnt 0 n := by
  have h := lp_weight_le ω (fun j => a + s * cnt j) n hV n 0 rd t args rets (by omega) hT hv hb
  have e : iterSum (fun i => ω fn_idx% «main_loop5» + (a + s * cnt i)) 0 n =
      (ω fn_idx% «main_loop5» + a) * n + s * iterSum cnt 0 n := by
    rw [← iterSum_affine (ω fn_idx% «main_loop5» + a) s cnt n 0]
    exact congrArg (iterSum · 0 n) (funext fun i => (Nat.add_assoc _ _ _).symm)
  rwa [e] at h

/-! ## Words -/

variable (fs : FnId → ℕ)

/-- A loop's chain's words: its iterations' frames, its last call's phantom, and each iteration's constant part. -/
theorem lpChain_le (g : FnId) (K : ℕ → ℕ) : ∀ t c, loopChainB fs g K t c ≤
    (t + 1) * fs g + fs (tailKey g) + iterSum K c (t + 1)
  | 0, c => by simp [loopChainB, iterSum]
  | t + 1, c => by
    have ih := lpChain_le g K t (c + 1)
    rw [loopChainB, iterSum_succ]
    have e : (t + 1 + 1) * fs g = fs g + (t + 1) * fs g := by ring
    omega

/-- **The raw leanPCS statements' loop's words**: its last call's phantom, each statement's frame and `verify_lean_pcs_statement`'s bound `Bp j`. -/
theorem lpB_le (Bp : ℕ → ℕ) {n : ℕ} (hn : n ≠ 0) :
    lpB fs Bp n ≤ lpA0 fs + n * fs fn_idx% «main_loop5» + ∑ j ∈ Finset.range n, Bp j := by
  have h := lpChain_le fs fn_idx% «main_loop5» Bp (n - 1) 0
  rw [show n - 1 + 1 = n by omega, iterSum_eq_sum_range] at h
  simp only [Nat.zero_add] at h
  unfold lpB lpA0
  omega

/-- **The loop's words, linear**: each statement's `verify_lean_pcs_statement` within `a + s · cnt j` words, the loop is within `lpA0 + n · (fs main_loop5 + a) + s · Σ cnt`. -/
theorem lpB_le_lin (a s : ℕ) (cnt : ℕ → ℕ) {n : ℕ} (hn : n ≠ 0) :
    lpB fs (fun j => a + s * cnt j) n ≤
      lpA0 fs + n * (fs fn_idx% «main_loop5» + a) + s * iterSum cnt 0 n := by
  have h := lpChain_le fs fn_idx% «main_loop5» (fun j => a + s * cnt j) (n - 1) 0
  rw [show n - 1 + 1 = n by omega, iterSum_affine] at h
  have e : n * (fs fn_idx% «main_loop5» + a) = n * fs fn_idx% «main_loop5» + a * n := by ring
  unfold lpB lpA0
  omega

end
end LeanVM.Guest.Budget
