/-
  LeanVM.Guest.B1.Pcs.LevelPartsC

  What a leanPCS level's range checks, dispatches and inline grind ask of an honest valuation, for
  the level before the final one and the final one alike.
-/

module

public import LeanVM.Guest.B1.Pcs.LevelParts
public import LeanVM.Guest.Memory.LowDef
public import LeanVM.Guest.B1.Whir.Flat
import LeanVM.Guest.B1.Bits.GrindRc
import LeanVM.Guest.B1.Bits.GrindData
import LeanVM.Guest.B1.Bits.Grind
import LeanVM.Guest.Pow
import LeanVM.Guest.Value.Bits
import Mathlib.Data.List.GetD

/-!
# The parts a level and the final level share, completely

The converses of `pcs_level` and `pcs_final` build the body's honest valuation. Both bodies range
check what they dispatch on, dispatch on words `g^k`, and inline the query grind:

* `rcBound_eq`, **`rcT_complete`**: a range check `assert log(x) < n` holds at `x = g^e`, `e < n`,
  on a memory defined below `2^κ ≥ n` (`LowDef`), at the honest words `rcLow`;
* `dispatch_of`: a dispatch on `g^k` holds where its arm `k` does;
* **`queryGrind_complete`**: the inline query grind holds at the grind's honest values (`gcVals`)
  on a lane of `K` that passes the proof of work;
* `levelSqueezes_lt`: a level's squeezes pass the level's range check, one kernel check.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Whir (queryGrind AllOk StmtOk allOk_cons allOk_nil holdsList_flat
  gcInlineT_flat)
open LeanPcs

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val}

/-! ## Range checks -/

/-- A range check's bound is `g^(n - 1)`. -/
theorem rcBound_eq {n : ℕ} (hn : n - 1 < 2 ^ 20) : rcBound n = ofK (addressOfIndex (n - 1)) := by
  rw [rcBound, word_eOfNat]
  show ofK (K.ofBits (Pow.gpowM (n - 1))) = _
  rw [Pow.ofBits_gpowM hn]

/-- **`assert log(x) < n` holds** at `x = g^e`, `e < n`, on a memory defined below `2^κ ≥ n`: the
bound at the value `b`, then the complement and the two words the memory holds (`rcLow`). -/
theorem rcT_complete {κ : ℕ} (hlow : LowDef κ rd) {x b n e : ℕ} (hn : n ≤ 2 ^ κ)
    (hn20 : n - 1 < 2 ^ 20) (he : e < n) (hx : σ (.n x) = gen ^ e) (hb : σ (.n b) = rcBound n)
    (h1 : σ (.n (b + 1)) = (rcLow rd e n).1) (h2 : σ (.n (b + 2)) = (rcLow rd e n).2.1)
    (h3 : σ (.n (b + 3)) = (rcLow rd e n).2.2) : AllOk C rd σ (rcT x b n) := by
  obtain ⟨la, hk, lb⟩ := rc_complete_low hlow hn he
  simp only [rcT, allOk_cons, allOk_nil, and_true, StmtOk, Atom.Holds]
  rw [hx, hb, h1, h2, h3, gen_pow_eq_ofK, rcBound_eq hn20]
  exact ⟨rfl, la, hk, lb⟩

/-! ## Dispatches -/

/-- **A dispatch on `g^k` holds where its arm `k` does.** -/
theorem dispatch_of {x : V} {fs : List FnId} {args rets : List V} {k : ℕ} (hk : k < fs.length)
    (hx : σ x = gen ^ k) (hc : C (fs.getD k 0) (args.map σ) (rets.map σ)) :
    StmtOk C rd σ (.dispatch x fs args rets) :=
  ⟨k, hk, by rw [hx, gen_pow_eq_ofK], by rw [← List.getD_eq_getElem fs 0 hk]; exact hc⟩

/-! ## The query grind -/

/-- The inline query grind has `49` values of its own. -/
theorem gcLen_queryGrind : gcLen queryGrind = 51 := by decide

/-- **The inline query grind holds** on a memory defined below `2^κ`, `11 ≤ κ`, holding the window
table: at a lane of `K` whose low `QUERY_GRIND_BITS` bits are zero, on a valuation holding the
grind's honest values (`gcVals`) from the value `o` on. -/
theorem queryGrind_complete {κ : ℕ} (hκ : 11 ≤ κ) (hlow : LowDef κ rd) {o : ℕ} {w tabs : V}
    {pow tb : E} (hw : σ w = pow) (htb : σ tabs = tb) (ht : WinTabs rd tb) (hpk : IsInK pow)
    (hpow : (pow.limb 0).lane.toNat % 2 ^ queryGrind = 0)
    (hσ : ∀ k, 2 ≤ k → k < 51 → σ (.n (o + k - 2)) = gcVals rd queryGrind pow tb k) :
    AllOk C rd σ (gcInlineT queryGrind o w tabs) := by
  refine ((holdsList_flat _ (gcInlineT_flat _ _ _ _) True (fun _ ↦ True)).mp ?_).1
  refine gcInline_complete_of (gcRc_of_lowDef hκ hlow) (by decide) (by rw [htb]; exact ht)
    (by rw [hw]; exact hpk) (by rw [hw]; exact hpow) (fun k h2 hk ↦ ?_) trivial
  rw [hw, htb]
  exact hσ k h2 (by rw [gcLen_queryGrind] at hk; exact hk)

/-! ## The squeezes -/

/-- **Every level's squeezes are below the level's range check.** -/
theorem levelSqueezes_lt_all : (List.range' 16 17).all (fun n ↦
    (List.range (levelCount n)).all fun i ↦
      decide (levelSqueezes n i < guest_const% PCS_SQZ_CAP)) = true := by
  decide +kernel

theorem levelSqueezes_lt {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hi : i < levelCount n) :
    levelSqueezes n i < guest_const% PCS_SQZ_CAP :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp levelSqueezes_lt_all n
    (List.mem_range'_1.mpr ⟨h16, by omega⟩)) i (List.mem_range.mpr hi))

end
end LeanVM.Guest.B1.Pcs
