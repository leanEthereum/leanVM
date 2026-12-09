/-
  LeanVM.Guest.B1.VerifySub.H.ShiftKids

  `verify_sub`'s callees `verify_shift` and `verify_keccak` on an honest child, complete from their
  owners' statements.
-/

module

public import LeanVM.Guest.B1.VerifySub.H.Kids
public import LeanVM.Guest.B1.VerifySub.BoundsB
public import LeanVM.Guest.B1.Shift.Placed
public import LeanVM.Guest.B1.KeccakGkr.VkCW
import LeanVM.Guest.B1.Shift.RunShape
import LeanVM.Guest.B1.KeccakGkr.VkRun
import LeanVM.Guest.B1.Gkr.SpecInv
public import LeanVM.Guest.B1.VerifySub.H.Runs
public import LeanVM.Guest.B1.VerifySub.H.Vt
public import LeanVM.Guest.B1.VerifySub.H.Claims
import LeanVM.Guest.B1.VerifySub.H.Sig
import LeanVM.Guest.B1.VerifySub.H.TermCtx
import LeanVM.ToMathlib.List

/-!
# `verify_shift` and `verify_keccak` on an honest child

The `KECCAK` table's virtual claims are claims `65 .. 223`, at `chi` cut to the table's height
`τ` (`ChildSegs.virt_point`), so the point `verifyShift` takes has `τ` coordinates
(`ChildSegs.shiftIn_point_length`), `9 ≤ τ ≤ 24` (`ChildSegs.shift_tau_bounds`).

* `ChildSegs.vsh_kidE`: callee `10`, `verify_shift`, from `VshCompleteAtBKE` on `runSh`;
* `ChildSegs.slices_length`: the `64` slices `runKk` returns;
* `ChildSegs.vk_kidE`: callee `11`, `verify_keccak`, from `VkCompleteAtBKE` on `runKk`, the shift's
  run read by `vsh_shape` (its weights, the input words' value waiting);
* `VshKidExact`: `verify_shift` on every honest child within `W.Bsh`, exact at every node.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Guest.Memory LeanVM.Guest.B1.Tables

@[expose] public section

theorem vtAll_length : vtAllColumns.length = 226 := by decide +kernel

/-- The claims before the `KECCAK` table's are on no virtual column. -/
theorem vtAll_front : ∀ x ∈ vtAllColumns.take 65, x ∉ keccakVirtualColumns := by decide +kernel

/-- The public input's two claims are on no virtual column. -/
theorem vtAll_back : ∀ x ∈ vtAllColumns.drop 224, x ∉ keccakVirtualColumns := by decide +kernel

theorem vtAll_virt_ne : vtAllColumns.filter (fun x ↦ decide (x ∈ keccakVirtualColumns)) ≠ [] := by
  decide +kernel

/-- Evaluations `61 .. 219` are the `KECCAK` table's. -/
theorem vsEvTab_keccak : ∀ k < 159, vsEvTab (61 + k) = 5 := by decide +kernel

private theorem ptr_add' (a b : ℕ) :
    ofK (addressOfIndex (a + b)) = ofK (addressOfIndex a) * gen ^ b := by
  rw [gen_pow_eq_ofK, ← ofK_mul, Parameters.addressOfIndex, Parameters.addressOfIndex,
    Parameters.addressOfIndex, pow_add]

namespace ChildSegs

variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)

theorem τ_heights : S.τ = (tableHeightsOf S.rowsN).getD 5 0 := by
  show S.layout.tableLogHeights.getD opKeccak 0 = _
  rw [S.hlayout]
  rfl

/-- **The `KECCAK` table's virtual claims are at `chi` cut to its height.** -/
theorem virt_point (hbl : bytecode.length = 2 ^ 23) :
    ∀ c ∈ keccakVirt S.claims, c.point = S.H.chiW.take S.τ := by
  obtain ⟨h, -, -, -⟩ := S.H_run hbl
  have hr : S.H.rows.length = 6 := S.hrowsL
  have hcol := S.claims_columns hbl
  have hl : S.claims.length = 226 := by rw [← List.length_map (f := (·.column)), hcol, vtAll_length]
  intro c hc
  obtain ⟨hc, hv⟩ := List.mem_filter.mp hc
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
  have hjl : j < vtAllColumns.length := by rw [vtAll_length]; omega
  have hcj : vtAllColumns[j] = S.claims[j].column := by simp only [← hcol, List.getElem_map]
  have hv' : vtAllColumns[j] ∈ keccakVirtualColumns := by rw [hcj]; simpa using hv
  have hj65 : 65 ≤ j := by
    by_contra hlt
    refine vtAll_front _ ?_ hv'
    rw [← List.getElem_take (j := 65) (h := by simp; omega)]
    exact List.getElem_mem _
  have hj224 : j < 224 := by
    by_contra hlt
    refine vtAll_back _ ?_ hv'
    have e : (vtAllColumns.drop 224)[j - 224]? = some vtAllColumns[j] := by
      rw [List.getElem?_drop, show 224 + (j - 224) = j by omega, List.getElem?_eq_getElem hjl]
    exact List.mem_of_getElem? e
  have e : (S.claims.map (·.point))[j]? = _ := congrArg (fun l ↦ l[j]?) (VtHonest.vtH_points h hr hbl)
  simp only [List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some] at e
  rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by simp; omega),
    List.getElem?_append_right (by simp; omega), List.getElem?_append_left (by simp; omega)] at e
  simp only [List.length_replicate, List.length_cons, List.length_nil, List.getElem?_map,
    List.getElem?_range (show j - 3 - 1 < 220 by omega), Option.map_some, Option.some.injEq] at e
  rw [show j - 3 - 1 = 61 + (j - 65) by omega, vsEvTab_keccak _ (by omega)] at e
  rw [e, S.τ_heights]
  rfl

/-- `chi` has at least the `KECCAK` table's height of coordinates. -/
theorem τ_le_chiW : S.τ ≤ S.H.chiW.length := by
  rw [VtHonest.chiW_length, S.τ_heights]
  have hl := vt_tableHeightsOf_length S.hrowsL
  have hm : (tableHeightsOf S.rowsN).getD 5 0 ∈ tableHeightsOf S.rowsN := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  exact (List.foldl_max_ge _ 0).2 _ hm

/-- **The point `verifyShift` takes has the `KECCAK` table's height of coordinates.** -/
theorem shiftIn_point_length (hbl : bytecode.length = 2 ^ 23) : (shiftIn S.claims).1.length = S.τ := by
  have e : (keccakVirt S.claims).map (·.column) =
      vtAllColumns.filter (fun x ↦ decide (x ∈ keccakVirtualColumns)) := by
    rw [← S.claims_columns hbl, List.filter_map]
    rfl
  obtain ⟨a, l, hal⟩ : ∃ a l, keccakVirt S.claims = a :: l := by
    cases h0 : keccakVirt S.claims with
    | nil => rw [h0] at e; exact absurd e.symm vtAll_virt_ne
    | cons a l => exact ⟨a, l, rfl⟩
  have hpt := S.virt_point hbl a (by rw [hal]; exact List.mem_cons_self)
  have hle := S.τ_le_chiW
  show ((keccakVirt S.claims).headD default).point.length = S.τ
  rw [hal, List.headD_cons, hpt, List.length_take]
  omega

/-- **The `KECCAK` table's height**: `9 ≤ τ ≤ 24`. -/
theorem shift_tau_bounds (hbl : bytecode.length = 2 ^ 23) : 9 ≤ S.τ ∧ S.τ ≤ 24 := by
  refine ⟨?_, by rw [S.τ_heights]; exact (S.hs_bounds hbl).2⟩
  have hl := vt_tableHeightsOf_length S.hrowsL
  rw [S.τ_heights, List.getD_eq_getElem _ _ (by omega)]
  simp only [tableHeightsOf, List.getElem_zipWith]
  refine le_max_of_le_right ?_
  simp [tableLogFloors, keccakMinStepsLog]

/-- `verify_tables` leaves nothing waiting. -/
theorem s5_eta (hbl : bytecode.length = 2 ^ 23) : S.s5 = ⟨S.s5.state, []⟩ := (S.H_run hbl).2.2.1

/-- The shift's run from `verify_tables`' last sponge, its point cut to `τ`. -/
theorem runSh' (hbl : bytecode.length = 2 ^ 23) :
    RunsTo (verifyShift ((shiftIn S.claims).1.take S.τ) (shiftIn S.claims).2.1 (shiftIn S.claims).2.2.1
      (shiftIn S.claims).2.2.2) ⟨S.s5.state, []⟩ S.xsSh (S.sh.1, S.sh.2.1, S.sh.2.2) S.sSh := by
  rw [List.take_of_length_le (by rw [S.shiftIn_point_length hbl])]
  have h := S.runSh
  rw [S.s5_eta hbl] at h
  exact h

/-- **The slices `verify_keccak` returns**: `64`. -/
theorem slices_length (_hbl : bytecode.length = 2 ^ 23) : S.kc.2.2.length = 64 := by
  have e := RunsTo.toT S.runKk (sp := ⟨S.sSh.state, S.sSh.pend, none⟩) ⟨rfl, rfl, rfl⟩ []
  rw [List.append_nil] at e
  obtain ⟨-, -, -, -, -, hsl, -⟩ := vi_vk e
  exact hsl

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **`verify_shift` on the honest child, exact.** -/
theorem vsh_kidE (hbl : bytecode.length = 2 ^ 23) {κ Bsh : ℕ} (hsh : VshCompleteAtBKE fs cert κ Bsh)
    (bs : List ℕ) (sqE : ℕ) (tk : ℕ → E) (Q : VsKidSlots) (pv : List (List E × Main.Layout)) :
    CompleteAtDTBR fs cert κ fn_idx% «verify_shift» ((S.kids bs sqE tk Q).getD 10 noKid pv).Lin
      ((S.kids bs sqE tk Q).getD 10 noKid pv).args ((S.kids bs sqE tk Q).getD 10 noKid pv).Out
      (fun rd t => t.Every (ExactAt coreProgram rd)) Bsh := by
  obtain ⟨h9, h24⟩ := S.shift_tau_bounds hbl
  have hcl := S.shiftIn_point_length hbl
  have h := hsh S.τ S.s5.state (shiftIn S.claims).1 (shiftIn S.claims).2.1 (shiftIn S.claims).2.2.1
    (shiftIn S.claims).2.2.2 S.xsSh S.sh.1 S.sh.2.1 S.sh.2.2 S.sSh ((vtRes pv).getD 0 0) (tk 3) (S.cSh bs)
    (vb bs 9) (S.cL bs) (vb bs 14) (vb bs 15) (sqE + winTabAt) (by omega) (by omega) (by omega)
    (by simp [shiftIn]) (by simp [shiftIn]) (by simp [shiftIn]) (S.runSh' hbl)
  rw [List.take_of_length_le (by omega), ptr_add'] at h
  exact h

/-- **`verify_keccak` on the honest child, exact.** -/
theorem vk_kidE (hbl : bytecode.length = 2 ^ 23) {κ Bvk : ℕ} (hvk : VkCompleteAtBKE fs cert κ Bvk)
    (bs : List ℕ) (sqE : ℕ) (tk : ℕ → E) (Q : VsKidSlots) (pv : List (List E × Main.Layout)) :
    CompleteAtDTBR fs cert κ fn_idx% «verify_keccak» ((S.kids bs sqE tk Q).getD 11 noKid pv).Lin
      ((S.kids bs sqE tk Q).getD 11 noKid pv).args ((S.kids bs sqE tk Q).getD 11 noKid pv).Out
      (fun rd t => t.Every (ExactAt coreProgram rd)) Bvk := by
  obtain ⟨h9, h24⟩ := S.shift_tau_bounds hbl
  have hcl := S.shiftIn_point_length hbl
  obtain ⟨hpl, hil, ⟨cs, hoc, hcsl, hw⟩, hs'⟩ := vsh_shape (S.runSh' hbl)
  rw [List.length_take, hcl, Nat.min_self] at hpl
  rw [List.take_of_length_le (by omega)] at hw
  have hT : S.sh.1.take S.τ = S.sh.1 := List.take_of_length_le (by omega)
  have hrk : RunsTo (verifyKeccak S.τ (S.sh.1.take S.τ) (keccakOutputWeights cs, S.sh.2.1.2)
      (S.sh.2.2.1, S.sh.2.2.2)) ⟨S.sSh.state, [(S.sh.2.2.2, dsObserve)]⟩ S.xsKk (S.kc.2.1, S.kc.2.2) S.s6 := by
    rw [hT, ← hoc, ← hs']
    exact S.runKk
  have h := hvk S.τ S.sSh.state S.sh.1 cs S.sh.2.2.1 S.xsKk S.kc.2.1 S.kc.2.2 S.sh.2.1.2 S.sh.2.2.2
    ((shRes pv).getD 0 0) (tk 4) (ptr (vb bs 1)) S.s6 (S.cK bs) (vb bs 14) (vb bs 15) (vb bs 12) (vb bs 13)
    (sqE + winTabAt) h9 (by omega) (by omega) hcsl hil ⟨⟨_, _, none⟩, rfl, rfl, rfl⟩ hrk
  rw [hT, ← hw] at h
  exact h

end ChildSegs

/-- **`verify_shift` on every honest child within `W.Bsh` words, exact at every node.** -/
def VshKidExact (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) (W : VsWordsOs fs) : Prop :=
  ∀ {bytecode : List K}, bytecode.length = 2 ^ 23 → ∀ {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)
    (bs : List ℕ) (sqE : ℕ) (tk : ℕ → E) (Q : VsKidSlots) (pv : List (List E × Main.Layout)),
    CompleteAtDTBR fs cert κ fn_idx% «verify_shift» ((S.kids bs sqE tk Q).getD 10 noKid pv).Lin
      ((S.kids bs sqE tk Q).getD 10 noKid pv).args ((S.kids bs sqE tk Q).getD 10 noKid pv).Out
      (fun rd t => t.Every (ExactAt coreProgram rd)) W.Bsh

/-- **`VshKidExact` from `verify_shift`'s statement** within `W.Bsh`. -/
theorem vshKidExact_of {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ} (W : VsWordsOs fs)
    (hsh : VshCompleteAtBKE fs cert κ W.Bsh) : VshKidExact fs cert κ W :=
  by intro _ hbl _ _ S bs sqE tk Q pv; exact S.vsh_kidE hbl hsh bs sqE tk Q pv

end
end LeanVM.Guest.B1.VerifySub
