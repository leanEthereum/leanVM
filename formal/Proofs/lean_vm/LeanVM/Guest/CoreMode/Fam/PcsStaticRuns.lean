/-
  LeanVM.Guest.CoreMode.Fam.PcsStaticRuns

  The runs the static contracts of `squeeze_point_from`, `decode_query_windows` and
  `level_positions` guarantee, and the cells they hold.
-/

module

public import LeanVM.Guest.CoreMode.Core
public import LeanVM.Guest.CoreMode.Fam.PcsGluedDefs
import LeanVM.Guest.CoreMode.HeapCRun
import LeanVM.Guest.B1.Common.Basic
import LeanVM.Guest.Value.Bits

/-!
# Static runs a semantic obligation cites

A hand proof of a semantic obligation (`CoreMode.SemF`) may take as written a run of a callee's heap
signature (`FnReg.semPosts`). These are the runs of three shared helpers, in the callee's slots, and
their cells.

* `slotRun b n`: the `n` cells behind slot `b`. `squeeze_point_from__L{n}` guarantees `slotRun 2 n`
  (its `point`) at `n ≥ 8` and the `n` cells one by one at `n = 6, 7`;
  `decode_query_windows__L{d}_L{cd}` guarantees `slotRun 1 (192 / d)` (the positions at its
  `queries`).
* `strandRun b pw r h`: the cells `pw·i + r` behind slot `b`, `i` from `1` to below the exponent of
  slot `h`.
* `positionsRuns pw`: `level_positions__L{d}_L{cd}`'s runs over its `queries` (slot `2`) at
  `pw = 192 / d` positions a squeeze, the squeezes' count the exponent of slot `4`: the first
  squeeze's positions (`slotRun 2 pw`), and a strand a residue for the others. `positionsRuns_set`:
  together they hold every position below `pw·s`.
* `writtenS_run`: a cell of a callee's run is written after its call.
* `pointPost_written`, `positionsPost_written`: the sets a level's contract names (`pointPost`,
  `positionsPost`, `Fam/PcsGluedDefs.lean`) are written after the call of a callee whose heap
  signature has the runs. `pointPost_written_cells`: the same for a callee whose heap signature
  states the point's cells one by one.
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- **The run of the `n` cells behind slot `b`**. -/
def slotRun (b n : ℕ) : CRun := ⟨⟨[(b, 1)], 0⟩, 1, .num 0, .num n⟩

/-- **A strand of stride `pw`** behind slot `b`: the cells `pw·i + r`, `i` from `1` to below the
exponent of slot `h`'s word. -/
def strandRun (b pw r h : ℕ) : CRun := ⟨⟨[(b, 1)], r⟩, pw, .num 1, .val h⟩

/-- **`level_positions`' runs of positions**, `pw` a squeeze, over its `queries` (slot `2`), its
squeezes' count the exponent of slot `4`. -/
def positionsRuns (pw : ℕ) :
    List CRun := slotRun 2 pw :: (List.range pw).map fun r ↦ strandRun 2 pw r 4

end

public section

/-- **A cell of a slot's run**: cell `j < n` behind slot `b`. -/
theorem slotRun_set {ws : List E} {b n j : ℕ} (hn : n < capE) (hj : j < n) :
    (slotRun b n).Set (slotW ws) ((slotW ws b).limb 0 * addressOfIndex j) := by
  refine ⟨0, n, j, ?_, ?_, Nat.zero_le _, hj, ?_⟩
  · simp only [slotRun, idxC, CCell.valW, prodW, one_mul]
    exact rep_of (by decide)
  · simp only [slotRun, idxC, CCell.valW, prodW, one_mul]
    exact rep_of hn
  · simp only [slotRun, CCell.valW, prodW, pow_one, mul_one, one_mul]
    rw [show addressOfIndex 0 = 1 from pow_zero _, ofK_one, mul_one, B1.limb0_mul_ofK]

/-- **A cell of a strand**: cell `r + pw·i` behind slot `b`, `1 ≤ i < s`, where slot `h` holds
`g^s`. -/
theorem strandRun_set {ws : List E} {b pw r h s i : ℕ} (hs : slotW ws h = gen ^ s)
    (hs32 : s < 2 ^ 32) (hi1 : 1 ≤ i) (his : i < s) :
    (strandRun b pw r h).Set (slotW ws) ((slotW ws b).limb 0 * addressOfIndex (r + pw * i)) := by
  refine ⟨1, s, i, ?_, ?_, hi1, his, ?_⟩
  · simp only [strandRun, idxC, CCell.valW, prodW, one_mul]
    exact rep_of (by decide)
  · have hv : CCell.valW (slotW ws) { bases := [(h, 1)], off := 0 } = ofK (addressOfIndex s) := by
      simp only [CCell.valW, prodW, pow_one, mul_one, hs]
      rw [show addressOfIndex 0 = 1 from pow_zero _, ofK_one, mul_one, Value.gen_pow_eq_ofK]
    simp only [strandRun, idxC, baseC]
    rw [hv]
    exact rep_of (lt_trans hs32 (by decide))
  · simp only [strandRun, CCell.valW, prodW, pow_one, mul_one]
    rw [B1.limb0_mul_ofK, B1.limb0_mul_ofK, mul_assoc, addressOfIndex, addressOfIndex,
        addressOfIndex, ← pow_add]

/-- **`level_positions`' runs hold every position**: position `j < pw·s` behind `queries`, where
`squeezes_g` (slot `4`) is `g^s`, is a cell of one of `positionsRuns pw`. -/
theorem positionsRuns_set {ws : List E} {pw s j : ℕ} (hpw : pw < capE) (hs : slotW ws 4 = gen ^ s)
    (hs32 : s < 2 ^ 32) (hj : j < pw * s) :
    ∃ q ∈ positionsRuns pw, q.Set (slotW ws) ((slotW ws 2).limb 0 * addressOfIndex j) := by
  have hpos : 0 < pw := Nat.pos_of_ne_zero fun h ↦ by
    rw [h, Nat.zero_mul] at hj; exact absurd hj (Nat.not_lt_zero _)
  by_cases hlt : j < pw
  · exact ⟨slotRun 2 pw, List.mem_cons_self, slotRun_set hpw hlt⟩
  · refine ⟨strandRun 2 pw (j % pw) 4, List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨j % pw, List.mem_range.mpr (Nat.mod_lt _ hpos), rfl⟩), ?_⟩
    have h := strandRun_set (ws := ws) (b := 2) (pw := pw) (r := j % pw) hs hs32
      (Nat.div_pos (Nat.le_of_not_lt hlt) hpos) (Nat.div_lt_of_lt_mul hj)
    rwa [Nat.mod_add_div] at h

/-- **A cell of a callee's run is written after its call** (`WrittenS`), where the run is one of the
callee's heap signature (`FnReg.semPosts`). -/
theorem writtenS_run {sigOf : FnId → HSig} {H : HCert} {rd : Reader} {σ : Val} {ws0 : List E}
    {es : List Ev} {g : FnId} {args rets : List V} {q : CRun} {y : K}
    (hmem : Ev.call g args rets ∈ es) (hq : q ∈ (sigOf g).postR)
    (hset : q.Set (slotW ((args ++ rets).map σ)) y) : WrittenS sigOf H rd σ ws0 es y :=
  .of_callR hmem hq hset

/-- **A cell of a callee's guaranteed cells is written after its call** (`WrittenS`). -/
theorem writtenS_cell {sigOf : FnId → HSig} {H : HCert} {rd : Reader} {σ : Val} {ws0 : List E}
    {es : List Ev} {g : FnId} {args rets : List V} {c : CCell} (hmem : Ev.call g args rets ∈ es)
    (hc : c ∈ (sigOf g).post) :
    WrittenS sigOf H rd σ ws0 es (c.addrW (slotW ((args ++ rets).map σ))) :=
  .of_callC hmem hc

/-- **The point a callee writes** (`pointPost 2 n`, at the call's words) is written after its call,
where the callee's heap signature has the run of the `n` cells behind its slot `2`
(`squeeze_point_from__L{n}`). -/
theorem pointPost_written {sigOf : FnId → HSig} {H : HCert} {rd : Reader} {σ : Val} {ws0 : List E}
    {es : List Ev} {g : FnId} {args rets : List V} {n : ℕ} (hn : n < 2 ^ 32)
    (hq : slotRun 2 n ∈ (sigOf g).postR) (he : Ev.call g args rets ∈ es) {y : K}
    (hy : pointPost 2 n rd ((args ++ rets).map σ) y) :
    WrittenS sigOf H rd σ ws0 es y := by
  obtain ⟨j, hj, rfl⟩ := hy
  exact writtenS_run he hq (slotRun_set (lt_trans hn (by decide)) hj)

/-- **The point a callee writes, from its cells** (`pointPost slot n`, at the call's words) is
written after its call, where the callee's heap signature has each of the `n` cells behind its slot
`slot`: the form of a signature that states the cells one by one (`squeeze_point_from__L6`, `__L7`).
-/
theorem pointPost_written_cells {sigOf : FnId → HSig} {H : HCert} {rd : Reader} {σ : Val}
    {ws0 : List E} {es : List Ev} {g : FnId} {args rets : List V} {slot n : ℕ}
    (hc : ∀ j < n, (⟨[(slot, 1)], j⟩ : CCell) ∈ (sigOf g).post) (he : Ev.call g args rets ∈ es)
    {y : K} (hy : pointPost slot n rd ((args ++ rets).map σ) y) :
    WrittenS sigOf H rd σ ws0 es y := by
  obtain ⟨j, hj, rfl⟩ := hy
  have h := writtenS_cell (sigOf := sigOf) (H := H) (rd := rd) (σ := σ) (ws0 := ws0) he (hc j hj)
  simp only [CCell.addrW, CCell.valW, prodW, pow_one, mul_one] at h
  rw [B1.limb0_mul_ofK] at h
  exact h

/-- **The positions a callee writes** (`positionsPost pw`, at the call's words) are written after
its call, where the callee's heap signature has `level_positions`' runs at `pw` positions a squeeze
(`positionsRuns pw`). -/
theorem positionsPost_written {sigOf : FnId → HSig} {H : HCert} {rd : Reader} {σ : Val}
    {ws0 : List E} {es : List Ev} {g : FnId} {args rets : List V} {pw : ℕ} (hpw : pw < 2 ^ 32)
    (hq : ∀ q ∈ positionsRuns pw, q ∈ (sigOf g).postR) (he : Ev.call g args rets ∈ es) {y : K}
    (hy : positionsPost pw rd ((args ++ rets).map σ) y) :
    WrittenS sigOf H rd σ ws0 es y := by
  obtain ⟨s, hs32, hs, j, hj, rfl⟩ := hy
  obtain ⟨q, hqm, hset⟩ :=
      positionsRuns_set (ws := (args ++ rets).map σ) (lt_trans hpw (by decide)) hs hs32 hj
  exact writtenS_run he (hq q hqm) hset

end

end LeanVM.Guest.CoreMode
