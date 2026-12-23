/-
  LeanVM.Guest.CoreMode.Fam.PcsWindowsRuns

  The pointer runs `level_positions` guarantees over the queries' windows pointers, and the cells
  behind them.
-/

module

public import LeanVM.Guest.CoreMode.Core
public import LeanVM.Guest.CoreMode.Fam.PcsRecDefs
public import LeanVM.Guest.CoreMode.Fam.PcsStaticRuns
import LeanVM.Guest.CoreMode.HeapCRun
import LeanVM.Guest.B1.Common.Basic

/-!
# The windows behind the queries' pointers

`level_positions__L{depth}_L{cap}` decodes `pw = 192 / depth` positions a squeeze and leaves, behind
the windows pointer of each, `nw = (depth - cap) / QW + 1` cells: the position's windows and its cap
leaf's index. Its heap signature states them as pointer runs.

* `windowsPtrRuns pw nw`: those pointer runs, `nw` cells behind each pointer: the pointers of the
  first squeeze as a block, then one strand of stride `pw` for each place in a squeeze;
  `windowsPtrRuns_set`: every pointer below `pw` times the squeezes is in one of them.
* `windowsPost pw w`: the cells `0 .. w` behind the pointers of the `pw·s` queries of `s` squeezes
  (`QWin`); `windowsPost_written`: they are written after the call of a callee whose heap signature
  has the pointer runs (`FnReg.semPosts`).
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.B1 (qWins)
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- **The run of the `n` cells from `off` behind slot `b`.** -/
def offRun (b off n : ℕ) : CRun := ⟨⟨[(b, 1)], off⟩, 1, .num 0, .num n⟩

/-- **`level_positions`' pointer runs over the queries' windows pointers**, `pw` positions a
squeeze, the cells `0 .. nw - 1` behind each pointer: over its `queries` (slot `2`), the pointers of
the first squeeze as a block, then the strand of each place `t` of a squeeze, its squeezes' count
the exponent of slot `4`. -/
def windowsPtrRuns (pw nw : ℕ) : List (CRun × List ℕ) :=
  (offRun 2 qWins pw, List.range nw) ::
    (List.range pw).map fun t ↦ (strandRun 2 pw (qWins + t) 4, List.range nw)

/-- **The windows' cells `level_positions` leaves**, over its slots' words: for `squeezes_g = g^s`,
the cells `0 .. w` behind the windows pointer of each of the `pw·s` queries at `queries` (`QWin`).
-/
def windowsPost (pw w : ℕ) (rd : Reader) (ws : List E) (y : K) : Prop :=
  ∃ s < 2 ^ 32, ws.getD 4 0 = gen ^ s ∧ QWin w rd (ws.getD 2 0) (pw * s) y

end

public section

/-- **A cell of a run from an offset**: cell `off + j`, `j < n`, behind slot `b`. -/
theorem offRun_set {ws : List E} {b off n j : ℕ} (hn : n < capE) (hj : j < n) :
    (offRun b off n).Set (slotW ws) ((slotW ws b).limb 0 * addressOfIndex (off + j)) := by
  refine ⟨0, n, j, ?_, ?_, Nat.zero_le _, hj, ?_⟩
  · simp only [offRun, idxC, CCell.valW, prodW, one_mul]
    exact rep_of (by decide)
  · simp only [offRun, idxC, CCell.valW, prodW, one_mul]
    exact rep_of hn
  · simp only [offRun, CCell.valW, prodW, pow_one, mul_one, one_mul]
    rw [B1.limb0_mul_ofK, B1.limb0_mul_ofK, mul_assoc, addressOfIndex, addressOfIndex,
        addressOfIndex, ← pow_add]

/-- **`level_positions`' pointer runs hold every windows pointer**: that of the query `j < pw·s`,
where `squeezes_g` (slot `4`) is `g^s`, is a cell of one of `windowsPtrRuns pw nw`, with the offsets
`0 .. nw - 1`. -/
theorem windowsPtrRuns_set {ws : List E} {pw nw s j : ℕ} (hpw : pw < capE)
    (hs : slotW ws 4 = gen ^ s) (hs32 : s < 2 ^ 32) (hj : j < pw * s) :
    ∃ p ∈ windowsPtrRuns pw nw, p.2 = List.range nw ∧
      p.1.Set (slotW ws) ((slotW ws 2).limb 0 * addressOfIndex (qWins + j)) := by
  have hpos : 0 < pw := Nat.pos_of_ne_zero fun h ↦ by
    rw [h, Nat.zero_mul] at hj; exact absurd hj (Nat.not_lt_zero _)
  by_cases hlt : j < pw
  · exact ⟨(offRun 2 qWins pw, List.range nw), List.mem_cons_self, rfl, offRun_set hpw hlt⟩
  · refine ⟨(strandRun 2 pw (qWins + j % pw) 4, List.range nw), List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨j % pw, List.mem_range.mpr (Nat.mod_lt _ hpos), rfl⟩), rfl, ?_⟩
    have h := strandRun_set (ws := ws) (b := 2) (pw := pw) (r := qWins + j % pw) hs hs32
      (Nat.div_pos (Nat.le_of_not_lt hlt) hpos) (Nat.div_lt_of_lt_mul hj)
    rwa [Nat.add_assoc, Nat.mod_add_div] at h

/-- **The windows' cells `level_positions` leaves are written after its call** (`windowsPost pw w`,
at the call's words), where the callee's heap signature has the pointer runs with more than `w`
cells behind each pointer. -/
theorem windowsPost_written {sigOf : FnId → HSig} {H : HCert} {rd : Reader} {σ : Val} {ws0 : List E}
    {es : List Ev} {g : FnId} {args rets : List V} {pw w nw : ℕ} (hpw : pw < 2 ^ 32) (hwn : w < nw)
    (hq : ∀ p ∈ windowsPtrRuns pw nw, p ∈ (sigOf g).postPR) (he : Ev.call g args rets ∈ es) {y : K}
    (hy : windowsPost pw w rd ((args ++ rets).map σ) y) : WrittenS sigOf H rd σ ws0 es y := by
  obtain ⟨s, hs32, hs, j, hj, p, ⟨-, hrd⟩, i, hi, rfl⟩ := hy
  obtain ⟨c, hc, hoff, hset⟩ := windowsPtrRuns_set (ws := (args ++ rets).map σ) (nw := nw)
    (lt_trans hpw (by decide)) hs hs32 hj
  exact .of_callPR he (hq c hc) hset
    ⟨p, hrd, i, by rw [hoff]; exact List.mem_range.mpr (lt_of_le_of_lt hi hwn), rfl⟩

end

end LeanVM.Guest.CoreMode
