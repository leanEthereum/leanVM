/-
  LeanVM.Guest.B1.Tables.VtC.SAll

  `verify_tables`' statements before the bus sides hold on the honest valuation.
-/

module

public import LeanVM.Guest.B1.Tables.VtC.SP2
import LeanVM.Guest.LitRef
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_tables
import Mathlib.Data.List.GetD

/-!
# Statements `0 ..< block_index_mle`

`vtS_complete`: for the memory's log-size `lm ≤ 32`, the bus point (`|point| < 33`) and the
tables' heights `τ t = max (log2Ceil (n t)) floor < 31`, `τ t ≤ |point|`, on a memory defined
below `2^14` holding `dims_g` (`g^lm` and the heights), `table_rows`, the exponent tables, the
bus point, the group buffers, `zeta1` and the shared tables, the oracle returning
`padding_weight`'s outcomes and `plus_one_run`'s `0`: every statement before the bus sides holds,
and the values later statements read are the honest ones.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value
open LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Fwd

@[expose] public section

section
variable {rd : Reader} {w : ℕ → E} {args : List E}

local notation "σv" => vtσ rd w args

theorem vtTauList_getD {τ : ℕ → ℕ} {t : ℕ} (ht : t < 6) : (vtTauList τ).getD t 0 = τ t := by
  rw [List.getD_eq_getElem _ _ (by simp [vtTauList]; exact ht)]
  simp [vtTauList]

/-- **`verify_tables`' statements `0 ..< block_index_mle` complete.** -/
theorem vtS_complete (hl : args.length = 16) (hlow : LowDefB 14 rd) {lm : ℕ} (hlm : lm ≤ 32)
    (point : List E) (hμ33 : point.length < 33) (τ n : ℕ → ℕ)
    (hτ : ∀ t < 6, τ t = max (log2Ceil (n t)) (tableLogFloors.getD t 0))
    (hτ31 : ∀ t < 6, τ t < 31) (hτμ : ∀ t < 6, τ t ≤ point.length)
    -- the arguments' buffers
    (hz : ReadsAt rd (σv (.n (val% «verify_tables» "zeta"))) point) (h9 : σv (.n (val% «verify_tables» "g_bus_mu")) = gen ^ point.length)
    (hdims : ReadsAt rd (σv (.n (val% «verify_tables» "dims_g"))) (gen ^ lm :: (vtTauList τ).map (gen ^ ·)))
    (hrows : ∀ t < 6, LoadHolds rd (σv (.n (val% «verify_tables» "table_rows"))) t (eOfNat (n t)))
    (hE : ExpTablesAt rd (σv (.n (val% «verify_tables» "g_squares"))))
    -- the own buffers
    (hkeyW : ReadsAt rd (w (val% «verify_tables» "group_key")) (vtGKeyW lm τ))
    (hszW : ReadsAt rd (w (val% «verify_tables» "group_size")) (vtGSizeW lm τ))
    (hbaseW : ReadsAt rd (w (val% «verify_tables» "group_base")) (vtGBaseW lm τ))
    (hordW : ReadsAt rd (w (val% «verify_tables» "group_order")) (vtGOrdW lm τ))
    (hz1 : ReadsAt rd (w (val% «verify_tables» "zeta1")) (point.map (1 + ·)))
    (hrun : ∀ t < 6, RunTables rd (w (vtShV t + 11)) (w (vtShV t + 15))
      (point.length - τ t) (point.drop (τ t)) ((point.map (1 + ·)).drop (τ t))
      ((gSquaresList.drop (τ t)).take (point.length - τ t)))
    (hpad : ∀ t < 6, RunPads rd (w (vtShV t + 11)) (w (vtShV t + 15))
      (point.length - τ t) (point.drop (τ t)))
    -- the callees' returns
    (hwp : ∀ t < 6, w (vtPadV t) = paddingWeight (point.take (τ t)) (n t) ∧
      w (vtPadV t + 1) = PadLead (τ t) (n t) ∧ w (vtPadV t + 2) = PadRest (τ t) (n t))
    (hw704 : w (val% «verify_tables» "zeta1_done") = 0) :
    (∀ s ∈ (vtPre.drop 0).take (pos% «verify_tables» "block_index_mle"), VSH (coreProgram.Rel rd) rd σv s) ∧
      (∀ i < 8, σv (.n ((val% «verify_tables» "kb[0]") + i)) = gen ^ ([0, lm] ++ vtTauList τ).getD i 0) ∧
      (∀ i < 4, σv (.n ((val% «verify_tables» "group_key") + i)) = w ((val% «verify_tables» "group_key") + i)) ∧
      (∀ x < lit% nSideBlocks, σv (.n (vtBoffV x)) =
        gen ^ (stackOffsets ((List.range lit% nSideBlocks).map (vtKap lm τ))).1.getD x 0) ∧
      (∀ x < lit% nCountBlocks, σv (.n (vtBoffV (lit% countBlock0 + x))) =
        gen ^ (stackOffsets ((List.range lit% nCountBlocks).map fun c ↦ vtKap lm τ (lit% countBlock0 + c))).1.getD x 0) ∧
      (∀ t < 6, σv (.n (vtPadV t)) = paddingWeight (point.take (τ t)) (n t)) ∧
      (∀ t < 6, σv (.n (vtShLen t)) = gen ^ (point.length - τ t)) ∧
      σv (.n (val% «verify_tables» "zeta1")) = w (val% «verify_tables» "zeta1") ∧
      (∀ t < 6, σv (.n (vtShV t + 10)) = gen ^ (8 * (point.length - τ t + 1)) ∧
        σv (.n (vtShV t + 14)) = gen ^ (4 * (point.length - τ t + 1))) ∧
      ∀ t < 6, σv (.n (vtEqV t)) = w (vtShV t + 11) ∧ σv (.n (vtGV t)) = w (vtShV t + 15) := by
  have hτ' : ∀ t < 6, τ t < 33 := fun t ht ↦ by have := hτ31 t ht; omega
  obtain ⟨h1, hkb, hal, hP, hC⟩ :=
    vtS_sort hl hlow hlm hτ' hdims hE hkeyW hszW hbaseW hordW
  have hkbt : ∀ t < 6, σv (.n ((val% «verify_tables» "kb[2]") + t)) = gen ^ τ t := by
    intro t ht
    have := hkb (2 + t) (by omega)
    rw [show val% «verify_tables» "kb[0]" + (2 + t) = val% «verify_tables» "kb[2]" + t by
      show val% «verify_tables» "kb[0]" + (2 + t) = val% «verify_tables» "kb[2]" + t; omega] at this
    rw [this]
    rw [show 2 + t = t + 1 + 1 by omega]
    simp only [List.cons_append, List.nil_append, List.getD_cons_succ]
    rw [vtTauList_getD ht]
  obtain ⟨h2, hpw, hsl, e703, e705, e706⟩ := vtS_p2 hl hlow point hμ33 τ n hτ hτ31
    hτμ hkbt hz h9 hrows hE.1 hwp hz1 hw704 hrun hpad
  exact ⟨forall_slice_join (a := 0) (l1 := pos% «verify_tables» "s16.u0.s0#0") (l2 := 177) h1 h2, hkb, hal, hP, hC,
    hpw, hsl, e703, e705, e706⟩

end

end
end LeanVM.Guest.B1.Tables
