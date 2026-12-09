/-
  LeanVM.Guest.B1.Main.AggPlainMain

  `main`'s `aggregate_claims` call reads, but its token loads, only `main`'s words or off its token cells (`PlainOn`).
-/

module

public import LeanVM.Guest.B1.Main.AggPlain
public import LeanVM.Guest.B1.Main.PlainKids
public import LeanVM.Guest.B1.Main.MainHonestBudgetB
import LeanVM.Guest.B1.Main.MainGoalsF
import LeanVM.Guest.B1.Da.AtBase
import LeanVM.Guest.Batch.Node

/-!
# `aggregate_claims`' plain reads at `main`

`agPlainOn`: `main`'s `aggregate_claims` trees of honest shape read in `main`'s words (the children's public inputs,
claims and deferred claims, the window tables, the deferred claim's cells) or off their token cells (`agg_plainIn`).
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {fp : ℕ} {iv : Digest256} {s : NodeStatement} {w : NodeWitness}

/-- Buffer `i` of `main`'s words is in its region. -/
theorem hLmain_region {i : ℕ} (hi : i < 10) {j : ℕ} (hj : j < ((hOwn iv s w).getD i []).length) :
    RegionL (hLmain fs fp iv s w) ((mPos (hData iv s w) (fp + fs fn_idx% «main»)).getD i 0 + j) :=
  Da.regionL_of_mem (mem_hLmain fs fp iv s w hi) hj

/-- **`main`'s `aggregate_claims` trees of honest shape read in `main`'s words or off their token cells.** -/
theorem agPlainOn {bytecode : List K} (hbl : bytecode.length = 2 ^ bytecodeVars) (hrel : NodeRelation bytecode iv s w)
    (hl : GuestLimits s w) (hnc : (hm fs fp iv s w).nc ≠ 0) {T : Reader → Memory.Tree → Prop}
    (hT : ∀ rd t, T rd t → aggHonest (hm fs fp iv s w).nc (hKids iv w) w.batchingHints t) :
    PlainOn fs cert fn_idx% «aggregate_claims» (hLmain fs fp iv s w)
      [gen ^ (hm fs fp iv s w).nc, (hm fs fp iv s w).a394, (hm fs fp iv s w).a400, (hm fs fp iv s w).a406,
        (hm fs fp iv s w).a417, (hm fs fp iv s w).et * word 133823759239872512 0] T := by
  intro rd t rets fp' _ hv _ hp _ hTt
  have hsh := kid_shapes hbl hrel
  have hb : bytecodeVars = 23 := rfl
  have hnc' : (hm fs fp iv s w).nc = w.children.length := rfl
  have l5 : ((hOwn iv s w).getD 5 []).length = 2 * w.children.length :=
    length_flatMap_of _ fun _ _ => rfl
  have l6 : ((hOwn iv s w).getD 6 []).length = 24 * w.children.length :=
    length_flatMap_of _ fun a ha => by simp [BytecodeClaim.toWords, (hsh a ha).1, hb]
  have l7 : ((hOwn iv s w).getD 7 []).length = 24 * w.children.length :=
    length_flatMap_of _ fun a ha => by simp [BytecodeClaim.toWords, (hsh a ha).2, hb]
  have l9 : ((hOwn iv s w).getD 9 []).length = 24 := by
    show s.deferredClaim.toWords.length = 24
    have h1 : s.deferredClaim.bytecodePoint.length = Nat.log2 bytecode.length := hrel.hasBytecodeShape
    rw [hbl, Nat.log2_two_pow] at h1
    simp [BytecodeClaim.toWords, h1, hb]
  exact agg_plainIn (by omega) (by rw [hnc']; exact hl.children_le_sixteen)
    (aP := (mPos (hData iv s w) (fp + fs fn_idx% «main»)).getD 5 0)
    (aF := (mPos (hData iv s w) (fp + fs fn_idx% «main»)).getD 6 0)
    (aC := (mPos (hData iv s w) (fp + fs fn_idx% «main»)).getD 7 0)
    (ds := (mPos (hData iv s w) (fp + fs fn_idx% «main»)).getD 9 0)
    (fun j hj => hLmain_region (by omega) (by rw [l5]; rw [hnc'] at hj; omega))
    (fun j hj => hLmain_region (by omega) (by rw [l6]; rw [hnc'] at hj; omega))
    (fun j hj => hLmain_region (by omega) (by rw [l7]; rw [hnc'] at hj; omega))
    (fun j hj => hLmain_region (by omega) (by rw [l9]; omega))
    (hLmain_tabsIn fs fp) hv hp (hT rd t hTt)

end
end LeanVM.Guest.B1.Main
