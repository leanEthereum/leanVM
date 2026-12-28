/-
  LeanVM.Guest.CoreMode.Fn.merge_lean_pcs_statements.Sound

  `merge_lean_pcs_statements`' own routing facts, sound (`CoreMode/FnReg.lean`): its family at the
  honest instances.
-/

module

public import LeanVM.Guest.CoreMode.Fn.merge_lean_pcs_statements.Fam
public import LeanVM.Guest.EndExecCoreFn
import LeanVM.Guest.CoreMode.HeapCRun
import LeanVM.Guest.CoreMode.Fam.ResF
import LeanVM.Guest.CoreMode.Fam.PRef
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Common.Basic
import LeanVM.Core.Value.Bits
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«merge_lean_pcs_statements»
import LeanVM.Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts
import Mathlib.Tactic.Ring

/-!
# `merge_lean_pcs_statements`' registry entries, sound

At an honest instance the hinted counts `m[0] = g^x` and `m[1] = g^y` are powers of `g` below
`LEAN_PCS_MAX_CLAIMS` by its top-level range checks (`merge_rc`), so `a = x + 1 < x + y + 2`
(`countLt`), and the second statement's lane `j < y + 1` of strand `d`, at
`hl · g^(5x + 5 + d + 5j)`, is the loop's lane `x + 1 + j < x + y + 2` of that strand (`laneSub`).
-/

namespace LeanVM.Guest.CoreMode.Own.merge_lean_pcs_statements

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Core.Memory
    LeanVM.Guest.EndExec LeanVM.Guest.CoreMode
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Core.Value (gen_pow_eq_ofK)

public section

/-- The hinted counts' range checks: `m[0]` and `m[1]` below `g^LEAN_PCS_MAX_CLAIMS`. -/
theorem merge_rc :
    Res.rcBound (Res.topAtoms (fn% «merge_lean_pcs_statements»).body)
        (.n (val% «merge_lean_pcs_statements» "m[0]")) = some (guest_const% LEAN_PCS_MAX_CLAIMS) ∧
      Res.rcBound (Res.topAtoms (fn% «merge_lean_pcs_statements»).body)
        (.n (val% «merge_lean_pcs_statements» "m[1]")) = some (guest_const% LEAN_PCS_MAX_CLAIMS) := by
  decide +kernel

/-- A word `g^n` read as its exponent. -/
theorem rep_gen_pow {x : E} {n : ℕ} (hx : x = gen ^ n) (hn : n < capE) : rep x = some n := by
  rw [hx, gen_pow_eq_ofK]
  exact rep_of hn

/-- **Its residuals hold** where the counts are `g^x` and `g^y`, `x, y < LEAN_PCS_MAX_CLAIMS`. -/
theorem mergeRes_holds {σ : Val} {x y : ℕ} (hx : x < guest_const% LEAN_PCS_MAX_CLAIMS)
    (hy : y < guest_const% LEAN_PCS_MAX_CLAIMS)
    (h5 : σ (.n (val% «merge_lean_pcs_statements» "m[0]")) = gen ^ x)
    (h6 : σ (.n (val% «merge_lean_pcs_statements» "m[1]")) = gen ^ y) : ∀ r ∈ mergeRes, r.Holds σ := by
  have hc : ∀ n, n < 1024 → n < capE := fun n hn ↦ by unfold capE; omega
  have hA : countA.valW (vw σ) = gen ^ (x + 1) := by
    show σ (.n _) ^ 1 * 1 * ofK (addressOfIndex 1) = _
    rw [h5, ← gen_pow_eq_ofK]
    ring
  have hB : countB.valW (vw σ) = gen ^ (y + 1) := by
    show σ (.n _) ^ 1 * 1 * ofK (addressOfIndex 1) = _
    rw [h6, ← gen_pow_eq_ofK]
    ring
  have hAB : countAB.valW (vw σ) = gen ^ (x + y + 2) := by
    show σ (.n _) ^ 1 * (σ (.n _) ^ 1 * 1) * ofK (addressOfIndex 2) = _
    rw [h5, h6, ← gen_pow_eq_ofK]
    ring
  intro r hr
  simp only [mergeRes, List.mem_cons, List.mem_map, List.mem_range] at hr
  rcases hr with rfl | ⟨d, -, rfl⟩
  · exact ⟨x + 1, x + y + 2, rep_gen_pow hA (hc _ (by omega)), rep_gen_pow hAB (hc _ (by omega)),
      by omega⟩
  · rintro z ⟨ylo, yhi, j, hlo, hhi, hj1, hj2, hz⟩
    obtain rfl : ylo = 0 := Option.some.inj (hlo.symm.trans (rep_const (by unfold capE; omega)))
    obtain rfl : yhi = y + 1 := Option.some.inj (hhi.symm.trans (rep_gen_pow hB (hc _ (by omega))))
    refine ⟨0, x + y + 2, x + 1 + j, rep_const (by unfold capE; omega),
      rep_gen_pow hAB (hc _ (by omega)), by omega, by omega, ?_⟩
    refine hz.trans (congrArg (fun e : E ↦ e.limb 0) ?_)
    show σ (.n _) ^ 5 * (σ (.n _) ^ 1 * 1) * ofK (addressOfIndex (5 + d)) *
        ofK (addressOfIndex (5 * j)) =
      σ (.n _) ^ 1 * 1 * ofK (addressOfIndex d) * ofK (addressOfIndex (5 * (x + 1 + j)))
    rw [h5, ← gen_pow_eq_ofK, ← gen_pow_eq_ofK, ← gen_pow_eq_ofK, ← gen_pow_eq_ofK]
    ring

/-- **Its family holds** where the counts are below `g^LEAN_PCS_MAX_CLAIMS`. -/
theorem mergeFam_holds {σ : Val} {x y : ℕ} (hx : x < guest_const% LEAN_PCS_MAX_CLAIMS)
    (hy : y < guest_const% LEAN_PCS_MAX_CLAIMS)
    (h5 : σ (.n (val% «merge_lean_pcs_statements» "m[0]")) = gen ^ x)
    (h6 : σ (.n (val% «merge_lean_pcs_statements» "m[1]")) = gen ^ y) :
    ∀ r, mergeFam r = true → r.Holds σ := by
  intro r hr
  cases r with
  | under g r => exact fun _ ↦ mergeRes_holds hx hy h5 h6 r (of_decide_eq_true hr)
  | _ => exact mergeRes_holds hx hy h5 h6 _ (of_decide_eq_true hr)

/-- **Its family holds** at every honest instance: `m[0]` and `m[1]` are powers of `g` below
`LEAN_PCS_MAX_CLAIMS` by its top-level range checks (`merge_rc`). -/
theorem fams_ok : ∀ c ∈ fams, OwnOk c := by
  simp only [fams, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
  intro r hr I hI σ bufs kids ht fn hf x hx
  have hκ : r.κ ≤ 32 := le_trans hr.log28 (by norm_num)
  obtain rfl : fn = fn% «merge_lean_pcs_statements» :=
    Option.some.inj (hf.symm.trans (find% «merge_lean_pcs_statements»))
  obtain ⟨args, rets, hval⟩ := inst_valid' hr hI ht
  obtain ⟨fn', hf', -, es, vs, hw, -, hes, -⟩ := hval
  obtain rfl : fn% «merge_lean_pcs_statements» = fn' :=
    Option.some.inj ((find% «merge_lean_pcs_statements»).symm.trans hf')
  have htop : ∀ a ∈ Res.topAtoms (fn% «merge_lean_pcs_statements»).body, a.Holds r.img.read σ :=
    fun a ha ↦ hes _ (EndExec.topAtoms_on_path hw ha)
  obtain ⟨e0, he0, h0⟩ := rcBound_sound hκ r.img htop merge_rc.1
  obtain ⟨e1, he1, h1⟩ := rcBound_sound hκ r.img htop merge_rc.2
  exact mergeFam_holds he0 he1 h0 h1 x hx

end

end LeanVM.Guest.CoreMode.Own.merge_lean_pcs_statements
