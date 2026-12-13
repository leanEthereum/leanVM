/-
  Guest.Functions.Whir.LrpComplete

  `level_repeats`' loop at its honest arguments.
-/

module

import Guest.Functions.Whir.LrpSound
public import Guest.Memory.LowDef
import Guest.StmtsAppend
public import Guest.Functions.Whir.Loops
public import Guest.Functions.Whir.DataSpecP
public import Guest.Functions.Whir.HelperT
import Guest.Value.Bits

/-!
# `level_repeats`, honestly

At a level of `n ≤ 2^κ` queries at `Q`, with `R` repeats, repeat `d` being query `other d`, opened
by query `opener d` (`LrpMem`: the opener's mark `1`, the repeat's mark `g^(d+1)`, their positions
equal, their folds equal), on a memory defined below `2^κ`:

* `lrpLoop_slots`: an iteration that holds names its hinted slots, the repeat `r` and its opener `o`, below `n`;
* `lrpLoop_iter`: iteration `d` of the loop holds on the hinted pair `g^(other d)`, `g^(opener d)`,
  the two range checks passing below `n`.
-/

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.Functions
open LeanVM.Guest.Value LeanVM.Protocol.Verifier
open Common.Parameters

@[expose] public section

variable {rd : Reader}

/-- **The repeats in memory**: repeat `r < R` is query `other r`, opened by query `opener r`: the
opener's mark is `1`, the repeat's `g^(r+1)`, and they hold one position and one fold. -/
def LrpMem (rd : Reader) (Q : E) (R : ℕ) (other opener : ℕ → ℕ) : Prop :=
  ∀ r < R, LoadHolds rd Q (qMark + opener r) 1 ∧ LoadHolds rd Q (qMark + other r) (gen ^ (r + 1)) ∧
    (∃ x, LoadHolds rd Q (opener r) x ∧ LoadHolds rd Q (other r) x) ∧
    ∃ f, LoadHolds rd Q (qFold + opener r) f ∧ LoadHolds rd Q (qFold + other r) f

/-- The loop's values at iteration `d`: the hinted pair `g^r`, `g^o`, the range checks' witnesses,
the two queries, the marks, the position `x` and the fold `f`, then the tail's. -/
noncomputable def lrpVals (rd : Reader) (Q N : E) (n d r o : ℕ) (x f : E) : List E :=
  [gen ^ d, N, gen ^ (n - 1), Q, gen ^ r, gen ^ o,
    (rcLow rd r n).1, (rcLow rd r n).2.1, (rcLow rd r n).2.2,
    (rcLow rd o n).1, (rcLow rd o n).2.1, (rcLow rd o n).2.2,
    Q * gen ^ r, Q * gen ^ o, gw 0, gw 1, gen ^ d * gw 1, x, f,
    gw 1, gen ^ d * gw 1, gen ^ d * gw 1 + N, gw 1, gen ^ d * gw 1]

/-- **An iteration of the loop, its hinted slots named**: the hinted pair is `g^r`, `g^o`, `r, o < n`, the repeat's
and the opener's records are at `Q·g^r` and `Q·g^o`, the opener's mark is `1`, and at `x = g^d` the repeat's is
`g^(d+1)`. -/
theorem lrpLoop_slots {κ : ℕ} (hκ : κ ≤ 32) (L : MemoryImage κ) {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ 2 ^ κ)
    {C : CallRel} {rd : Reader} (hrd : rd = L.read) (σ : Val) (x N Q : E)
    (hp : (osParams 4).map σ = [x, N, gen ^ (n - 1), Q]) (hA : AllOk C rd σ lrpLoopA) :
    ∃ r < n, ∃ o < n, σ (.n 4) = gen ^ r ∧ σ (.n 5) = gen ^ o ∧ σ (.n 12) = Q * gen ^ r ∧
      σ (.n 13) = Q * gen ^ o ∧ LoadHolds rd Q (qMark + o) 1 ∧
      ∀ d, x = gen ^ d → LoadHolds rd Q (qMark + r) (gen ^ (d + 1)) := by
  simp only [osParams, List.range_succ, List.range_zero, List.map_cons, List.map_nil,
    List.nil_append, List.cons.injEq, and_true, List.cons_append] at hp
  obtain ⟨h0, -, h2, h3⟩ := hp
  simp only [lrpLoopA, allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_mul, holds_load,
    holds_const, osMul, osLd, osCst] at hA
  obtain ⟨-, ⟨r1, r2, r3⟩, ⟨s1, s2, s3⟩, m12, m13, c14, l14, c15, m16, l16, -, -, -, -⟩ := hA
  obtain ⟨r, hr, e4⟩ := rc_lt hκ L hn1 hn (by rw [← hrd]; exact r1) (by rw [← h2]; exact r2) (by rw [← hrd]; exact r3)
  obtain ⟨o, ho, e5⟩ := rc_lt hκ L hn1 hn (by rw [← hrd]; exact s1) (by rw [← h2]; exact s2) (by rw [← hrd]; exact s3)
  have h12 : σ (.n 12) = Q * gen ^ r := by rw [m12, h3, e4]
  have h13 : σ (.n 13) = Q * gen ^ o := by rw [m13, h3, e5]
  have h14 : σ (.n 14) = 1 := by rw [c14, gw_eq (by decide), pow_zero]
  rw [h13, loadHolds_mul_gen_pow, h14, Nat.add_comm] at l14
  refine ⟨r, hr, o, ho, e4, e5, h12, h13, l14, fun d hx ↦ ?_⟩
  have h16 : σ (.n 16) = gen ^ (d + 1) := by
    rw [m16, c15, h0, hx, gw_eq (by decide), pow_one, ← pow_succ]
  rw [h12, loadHolds_mul_gen_pow, h16, Nat.add_comm] at l16
  exact l16

/-- **One iteration of the loop, honestly**, at `x = g^d`: on the pair `g^r`, `g^o`, `r, o < n`. -/
theorem lrpLoop_iter {κ : ℕ} (hl : LowDef κ rd) {n : ℕ} (hn : n ≤ 2 ^ κ) {Q N : E} {d r o : ℕ}
    (hr : r < n) (ho : o < n) {x f : E} (h1 : LoadHolds rd Q (qMark + o) 1)
    (hm : LoadHolds rd Q (qMark + r) (gen ^ (d + 1))) (hxo : LoadHolds rd Q o x)
    (hxr : LoadHolds rd Q r x) (hfo : LoadHolds rd Q (qFold + o) f)
    (hfr : LoadHolds rd Q (qFold + r) f) {C : CallRel} :
    (osParams 4).map (Val.ofArgs (lrpVals rd Q N n d r o x f)) = [gen ^ d, N, gen ^ (n - 1), Q] ∧
      AllOk C rd (Val.ofArgs (lrpVals rd Q N n d r o x f)) (lrpLoopA ++ osLoopTailA 19) ∧
      Val.ofArgs (lrpVals rd Q N n d r o x f) (.n (19 + 2)) = gen ^ d * gen + N ∧
      (.n (19 + 4) :: (List.range (4 - 1)).map fun i ↦ V.n (i + 1)).map
          (Val.ofArgs (lrpVals rd Q N n d r o x f)) = gen ^ d * gen :: [N, gen ^ (n - 1), Q] := by
  have hg0 : gw 0 = 1 := by rw [gw_eq (by decide), pow_zero]
  have hg1 : gw 1 = gen := by rw [gw_eq (by decide), pow_one]
  obtain ⟨r1, r2, r3⟩ := rc_complete_low hl hn hr
  obtain ⟨s1, s2, s3⟩ := rc_complete_low hl hn ho
  rw [← gen_pow_eq_ofK] at r1 s1
  rw [← gen_pow_eq_ofK, ← gen_pow_eq_ofK] at r2 s2
  have l14 : LoadHolds rd (Q * gen ^ o) qMark (gw 0) := by
    rw [hg0, loadHolds_mul_gen_pow, Nat.add_comm]; exact h1
  have l16 : LoadHolds rd (Q * gen ^ r) qMark (gen ^ d * gw 1) := by
    rw [hg1, ← pow_succ, loadHolds_mul_gen_pow, Nat.add_comm]; exact hm
  have pa : LoadHolds rd (Q * gen ^ o) 0 x := by rw [loadHolds_mul_gen_pow, Nat.add_zero]; exact hxo
  have pb : LoadHolds rd (Q * gen ^ r) 0 x := by rw [loadHolds_mul_gen_pow, Nat.add_zero]; exact hxr
  have fa : LoadHolds rd (Q * gen ^ o) qFold f := by
    rw [loadHolds_mul_gen_pow, Nat.add_comm]; exact hfo
  have fb : LoadHolds rd (Q * gen ^ r) qFold f := by
    rw [loadHolds_mul_gen_pow, Nat.add_comm]; exact hfr
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rw [allOk_append]
    refine ⟨?_, ?_⟩
    · simp only [lrpLoopA, allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_mul, holds_load,
        holds_const, osMul, osLd, osCst]
      exact ⟨trivial, ⟨r1, r2, r3⟩, ⟨s1, s2, s3⟩, rfl, rfl, rfl, l14, rfl, rfl, l16, pa, pb, fa, fb⟩
    · simp only [osLoopTailA, allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_mul, holds_add,
        holds_const, osMul, osAdd, osCst]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · show gen ^ d * gw 1 + N = gen ^ d * gen + N
    rw [hg1]
  · show [gen ^ d * gw 1, N, gen ^ (n - 1), Q] = _
    rw [hg1]

end
end LeanVM.Guest.Functions.Whir
