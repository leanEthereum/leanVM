/-
  LeanVM.Guest.WalkOsPre

  What `open_stacked`'s dispatch into `level_positions` writes: at the rate's arm, the squeezes'
  decodes, whose records hold pointers to path windows (`QWins`) below the level's last query.
-/

module

public import LeanVM.Guest.B1.Whir.Loops
public import LeanVM.Guest.B1.Bits.QueryWindowsT
public import LeanVM.Guest.B1.Whir.HelperTables
public import LeanVM.Guest.CoreData
public import LeanVM.Guest.B1.Whir.LpSound
import LeanVM.Guest.B1.Opening.QueriesWalk
import LeanVM.Guest.B1.Bits.QueryWindowsAll
import LeanVM.Guest.B1.Whir.HelperAll
import LeanVM.Core.Value.Bits

/-!
# `level_positions`' records

* `qWins_of_lp`: from `level_positions`' meaning (`MeaningLevelPositions`, `Whir/LpSound`), the
  records at `queries` hold pointers to the path windows of every query its `S·192/d` decodes
  cover.
* `lp_walk`: from a call of a specialization of `lpTable` at `[w0, t0, queries, tabs, g^S]`,
  `QWins` below `g^n` for `n + 1 ≤ S·192/d` records.
-/

namespace LeanVM.Guest.End

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.B1.Whir LeanVM.Core.Value LeanVM.Protocol.Verifier

@[expose] public section

variable {rd : Reader}

/-- The decode's numbers the records `0 .. n` at depth `d` and cap depth `cd` need of `sq`
squeezes. -/
def lpCovers (sq n d cd : ℕ) : Bool :=
  Nat.ble (n + 1) (sq * (192 / d)) && Nat.ble 1 (192 / d) &&
    digitsVal (osPowDigits (192 / d)) 1 == 192 / d && Nat.blt 0 sq && Nat.blt sq ordG &&
    queryWindowsShapes.contains (dqwName d cd, d, cd)

/-- **The records hold pointers to path windows**: those of every query `S·192/d` decodes
cover, the record of query `e` at `queries·g^e`. -/
theorem qWins_of_lp {S d cd n : ℕ} (hd : 1 ≤ 192 / d) (hq : n + 1 ≤ S * (192 / d)) (hn : n < 992)
    {args rets : List E} (h : MeaningLevelPositions S d cd rd args rets) :
    QWins rd (d - cd) (args.getD 2 0) (gen ^ n) := by
  intro m e hm hm33 hem w hw
  obtain rfl : n = m := gen_pow_inj (by omega) (by omega) hm
  have hjj : e / (192 / d) < S := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    omega
  have he : e / (192 / d) * (192 / d) + (qWins + e % (192 / d)) = qWins + e := by
    have := Nat.div_add_mod e (192 / d)
    rw [Nat.mul_comm] at this
    omega
  obtain ⟨rs, t, -, hdec0, -⟩ := h
  have hdec := hdec0 (e / (192 / d)) hjj
  simp only [MeaningDecodeQueryWindows] at hdec
  obtain ⟨-, p, hptr, hrun⟩ := hdec.2 (e % (192 / d)) (Nat.mod_lt _ (by omega))
  rw [loadHolds_mul_gen_pow, he] at hptr
  rw [loadHolds_unique hw hptr]
  exact winsP_of_run hrun

/-- **A call of `level_positions`** of `lpTable` at `[w0, t0, queries, tabs, g^S]`, the table at
`tabs`: the records below `g^n` at `queries` hold pointers to path windows, `n + 1` queries its
`S` squeezes cover. -/
theorem lp_walk {κ : ℕ} (hκ : κ ≤ 32) (L : MemoryImage κ) (hrd : rd = L.read)
    {e : FnId × FnId × ℕ × ℕ}
    (he : e ∈ lpTable) {S n : ℕ} (hn : n < 992) (hcov : lpCovers S n e.2.2.1 e.2.2.2 = true)
    {args rets : List E} (hwt : WinTabs rd (args.getD 3 0)) (hSg : args.getD 4 0 = gen ^ S)
    (hrel : coreProgram.Rel rd e.1 args rets) :
    QWins rd (e.2.2.1 - e.2.2.2) (args.getD 2 0) (gen ^ n) := by
  obtain ⟨hf, hl⟩ := lpTable_ok e he
  simp only [lpCovers, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq,
    List.contains_iff_mem] at hcov
  obtain ⟨⟨⟨⟨⟨hq, hper⟩, hpw⟩, hs0⟩, hso⟩, hshape⟩ := hcov
  have hm := Whir.lp_sound hf hl hpw hs0 hso
    (fun a r ha hc ↦ hrd ▸ decode_query_windows_all_holds _ hshape hκ L rd hrd a r (hrd ▸ ha) hc)
    hwt hSg hrel
  exact qWins_of_lp hper hq hn hm

end
end LeanVM.Guest.End
