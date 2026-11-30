/-
  Rv64mc.Proof.WalkC.S8Fun

  `extend_desugared`'s functional precondition `ExtendDesugaredF.Fun` at `walk`'s one call (template label 664),
  from `I661E`'s facts: the iterator's count and claims, their points `Away`, the placements (`PlacementsAt` from
  `BuiltLayoutAt.placements`), `stack_log`, `Bound`, `PtNe`, `PlAway` and the vector's length.

  **`Bound` of the ghost layout.** `GhOk` gives `g.layout` as `build_layout`'s value but not its six rows, so
  `OnStackBound.of_buildLayout` does not apply. Every placement `build_layout` returns has at most `36` variables
  (`buildLayoutRust_vars`, its kappas' bound); the no-abort cut's layout `l'` (`LayM`, `LayoutOkI`) is read from the
  same words, so each placement's `variables` and `stack_log` are `l'`'s (`bound_of`).

  **`PtNe`.** Each claim's point is as long as its placement's `variables` (`ItFit`'s `ClaimOk`, read through the
  claim's and the placement's words, `ptNe_at`), and `stack_log` is positive.

  ## Main results

  * `buildLayoutRust_vars`, `bound_of`, `placementsAt_of`, `ptNe_at`, `fun_at`
-/

import Rv64mc.Proof.WalkC.S8Defs
import Rv64mc.Proof.Runtime.ExtendDesugaredF.Defs
import Rv64mc.Proof.Layout.LayoutOkModel
import Rv64mc.Proof.Layout.LayoutOkI

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.WalkW (Gh GhOk FrF slot sclA lay)
open Rv64mc.Proof.WalkB (ItFit)
open Rv64mc.Spec.Layout.BuildLayout (BuiltLayoutAt)
open Rv64mc.Proof.Layout.LayoutOkB (LayoutOk LayoutOkI)
open Rv64mc.Proof.Runtime.ExtendDesugaredB (ClaimOk)
open Rv64mc.Proof.Bus.OnStackBL (plAt)

variable {env : Env}

/-! ## The Model: every placement has at most `36` variables -/

theorem mapM_mem {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {r : List β}, l.mapM f = some r → ∀ x ∈ r, ∃ a ∈ l, f a = some x
  | [], r, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    simp
  | a :: l, r, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, r', hr', rfl⟩ := h
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨a, List.mem_cons_self .., hb⟩
    · obtain ⟨a', ha', h'⟩ := mapM_mem hr' x hx
      exact ⟨a', List.mem_cons_of_mem _ ha', h'⟩

theorem placementRust_vars {offs : List (Option (BitVec 64))} {kc : ℕ × ℕ} {q : Model.PlacementRust}
    (h : Model.placementRust offs kc = some (some q)) : q.variableCount = kc.1 := by
  unfold Model.placementRust at h
  split at h
  · simp only [Option.map_eq_some_iff, Option.some.injEq] at h
    obtain ⟨o, -, rfl⟩ := h
    rfl
  · split_ifs at h
    · simp at h
    cases ho : offs.getD kc.2 none with
    | none => rw [ho] at h; simp at h
    | some o =>
      rw [ho] at h
      simp only [Option.map_some, Option.some.injEq] at h
      exact h ▸ rfl

/-- **Every placement `build_layout` returns has at most `36` variables**, whatever the rows' count. -/
theorem buildLayoutRust_vars {len : ℕ} {lm : BitVec 64} {rows : List (BitVec 64)} {l : Model.LayoutRust}
    (h : Model.buildLayoutRust len lm rows = some l) :
    ∀ q ∈ l.placements, ∀ pl, q = some pl → pl.variableCount ≤ 36 := by
  unfold Model.buildLayoutRust at h
  cases hs : Model.log2StrictRust (BitVec.ofNat 64 len) with
  | none => rw [hs] at h; cases h
  | some logLength =>
    rw [hs] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    split_ifs at h with hc
    simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨ps, hps, rfl⟩ := h
    obtain ⟨-, h2, h3, -, h5⟩ := hc
    have hrows' : ∀ r ∈ rows.map BitVec.toNat, r ≤ 2 ^ 30 := by
      intro r hr
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
      have := List.all_eq_true.mp h3 x hx
      simp only [decide_eq_true_eq, BitVec.le_def] at this
      simpa using this
    have hH := Model.tableLogHeights_le _ hrows'
    rw [← Model.tableLogHeightsRust_eq] at hH
    have hlm : lm.toNat ≤ 30 := by rw [BitVec.le_def] at h2; simpa using h2
    intro q hq pl hpl
    subst hpl
    obtain ⟨a, ha, hpa⟩ := mapM_mem hps _ hq
    rw [placementRust_vars hpa]
    have hk := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 ha)
    rw [Layout.LayoutOkModel.columnKappasRust_src] at hk
    obtain ⟨s, -, hs⟩ := List.mem_map.mp hk
    rw [← hs]
    exact Layout.LayoutOkModel.src_eval_le hlm (by omega) hH s

/-! ## The ghost layout's `Bound` -/

/-- A length below `2 ^ 64` from its word. -/
theorem len_eq_of {a b : Nat} (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    a = b := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

/-- **`Bound` of a layout read from the words of one satisfying `LayoutOk`**, its placements at most `36` variables
    and its `stack_log` at most `30`. -/
theorem bound_of {M : MachineState} {a : Word} {l l' : Model.LayoutRust} {bc bc' : Model.BytecodeRust}
    (hB : BuiltLayoutAt env M a l bc) (hB' : BuiltLayoutAt env M a l' bc') (hOk : LayoutOk l')
    (hs : l.stackLog ≤ 30) (hv : ∀ q ∈ l.placements, ∀ pl, q = some pl → pl.variableCount ≤ 36) :
    Bus.OnStackW.Bound l := by
  have hnx := (env.next M).isLt
  obtain ⟨p1, c1, v1, l1⟩ := hB.placements
  obtain ⟨p2, c2, v2, l2⟩ := hB'.placements
  unfold Env.Live at l1 l2
  simp only [Layouts.OptionPlacement.byteSize] at l1 l2
  have hlen : l.placements.length = l'.placements.length :=
    len_eq_of (v1.len_eq.symm.trans v2.len_eq) (by omega) (by omega)
  have hp : p1 = p2 := v1.ptr_eq.symm.trans v2.ptr_eq
  subst hp
  have hsl : l.stackLog = l'.stackLog :=
    len_eq_of (hB.stackLog.symm.trans hB'.stackLog) (by omega) (by have := hOk.stackLog.2; omega)
  intro q hq pl hpl
  subst hpl
  obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.1 hq
  have hk' : k < l'.placements.length := hlen ▸ hk
  have e1 := v1.elems k hk
  have e2 := v2.elems k hk'
  rw [he] at e1
  have hv36 := hv _ hq pl rfl
  cases hq' : l'.placements[k] with
  | none =>
    rw [hq'] at e2
    simp only [Spec.Layout.OptPlacementAt] at e1 e2
    rw [e1.1] at e2
    exact absurd e2 (by decide)
  | some pl' =>
    rw [hq'] at e2
    simp only [Spec.Layout.OptPlacementAt] at e1 e2
    have hv' := hOk.vars k pl' (by rw [List.getElem?_eq_getElem hk', hq'])
    have := len_eq_of (e1.2.1.symm.trans e2.2.1) (by omega) (by have := hOk.stackLog.2; omega)
    omega

/-! ## The placements -/

/-- **`PlacementsAt` from `BuiltLayoutAt`'s placements.** -/
theorem placementsAt_of {M : MachineState} {a : Word} {l : Model.LayoutRust} {bc : Model.BytecodeRust}
    (hB : BuiltLayoutAt env M a l bc) : Spec.Bus.OnStack.PlacementsAt env M a l.placements := by
  obtain ⟨ptr, cap, v, hl⟩ := hB.placements
  have hnx := (env.next M).isLt
  have hl' := hl
  unfold Env.Live at hl'
  refine ⟨?_, v.len_eq, by rw [v.ptr_eq]; exact hl⟩
  rw [v.ptr_eq]
  exact ⟨by omega, v.elems⟩

/-! ## `PtNe` -/

/-- The placement `plAt` reads, for a column below the placements' count. -/
theorem plAt_eq {M : MachineState} {c la : Word} {col n : Nat} (hc : M.getMem (c + 24#64) = BitVec.ofNat 64 col)
    (hcol : col < n) (hn : (M.getMem (la + 104#64)).toNat + 24 * n < 2 ^ 64) :
    plAt c la M = M.getMem (la + 104#64) + BitVec.ofNat 64 (24 * col) := by
  unfold plAt
  rw [hc]
  apply BitVec.eq_of_toNat_eq
  have hcl : col < 2 ^ 64 := by omega
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt hcl]
  omega

/-- **Every stacked point nonempty**: each claim's point as long as its placement's `variables` (`ClaimOk`, through
    the claim's and the placement's words), `stack_log` positive. -/
theorem ptNe_at {M : MachineState} {q la : Word} {l : Model.LayoutRust} {cs : List ColumnClaim}
    (hA : ArrayAt Layouts.ColumnClaim.byteSize (Spec.Bus.ColumnClaimAt env) M q cs)
    (hok : ∀ j, j < cs.length → ClaimOk (q + BitVec.ofNat 64 (48 * j)) la M)
    (hP : Spec.Bus.OnStack.PlacementsAt env M la l.placements) (hB : Bus.OnStackW.Bound l)
    (hs : 0 < l.stackLog) (hs30 : l.stackLog ≤ 30) : Runtime.ExtendDesugaredF.PtNe l cs := by
  refine Runtime.ExtendDesugaredF.ptNe_of (fun c hc pl hpl => ?_) hs
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hc
  have hnx := (env.next M).isLt
  obtain ⟨⟨hE1, hE2⟩, hPl, hPlv⟩ := hP
  have e104 : vecPtr M (la + BitVec.ofNat 64 Layouts.Layout.placements) = M.getMem (la + 104#64) := by
    unfold vecPtr; rw [BitVec.add_assoc]; rfl
  rw [e104] at hE1 hE2 hPlv
  unfold Env.Live at hPlv
  simp only [Layouts.OptionPlacement.byteSize] at hE1 hE2 hPlv
  have hcol : cs[j].column < l.placements.length := by
    rw [List.getD_eq_getElem?_getD] at hpl
    by_contra hge
    rw [List.getElem?_eq_none (by omega)] at hpl
    simp at hpl
  have hpk : l.placements[cs[j].column] = some pl := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcol] at hpl
    simpa using hpl
  obtain ⟨hcw, -, ⟨cap, hv⟩, hlv, -⟩ := hA j hj
  simp only [Layouts.ColumnClaim.byteSize, Layouts.ColumnClaim.column, Layouts.ColumnClaim.point] at hcw hv hlv
  have hcw' : M.getMem (q + BitVec.ofNat 64 (48 * j) + 24#64) = BitVec.ofNat 64 cs[j].column := hcw
  have hpe := plAt_eq hcw' hcol (by omega)
  have hel := hE2 _ hcol
  rw [hpk] at hel
  simp only [Spec.Layout.OptPlacementAt, Layouts.OptionPlacement.tagOffset, Layouts.OptionPlacement.Some.tag,
    Layouts.OptionPlacement.Some.f0, Layouts.Placement.variables] at hel
  obtain ⟨-, htag⟩ := hok j hj
  rw [hpe] at htag
  have ht : M.getMem (M.getMem (la + 104#64) + BitVec.ofNat 64 (24 * cs[j].column)) = 1#64 := by
    have := hel.1; rwa [show BitVec.ofNat 64 0 = (0#64 : Word) from rfl, BitVec.add_zero] at this
  have hv8 : M.getMem (M.getMem (la + 104#64) + BitVec.ofNat 64 (24 * cs[j].column) + 8#64) =
      BitVec.ofNat 64 pl.variableCount := hel.2.1
  rw [ht] at htag
  obtain ⟨-, hlen⟩ := htag (by decide)
  rw [hv8] at hlen
  have hl16 : M.getMem (q + BitVec.ofNat 64 (48 * j) + 16#64) = BitVec.ofNat 64 cs[j].point.length := by
    have := hv.len_eq
    unfold vecLen at this
    simp only [Layouts.Vec.len, List.length_map] at this
    rwa [show BitVec.ofNat 64 0 = (0#64 : Word) from rfl, BitVec.add_zero] at this
  rw [hl16] at hlen
  have hvl : pl.variableCount ≤ 30 := le_trans (hB _ (by rw [← hpk]; exact List.getElem_mem _) pl rfl) hs30
  simp only [BitVec.toNat_ofNat] at hlen
  rw [Nat.mod_eq_of_lt (by unfold Env.Live at hlv; simp only [Layouts.E.byteSize] at hlv; omega),
    Nat.mod_eq_of_lt (by omega)] at hlen
  exact hlen

/-! ## `Fun` at the call -/

/-- **`extend_desugared`'s `Fun` at `walk`'s call**, the vector at `sclA`, the iterator at `slot`: from `F661E`'s
    claims (`CCs`, the end word, the points `Away`), the ghosts (`FrF`, `GhOk`), the iterator's layout word, the
    no-abort cut's layout (`LayoutOkI`), `ItFit`, the placements `Away` and the vector's length. -/
theorem fun_at {M : MachineState} {top n : Word} {r : Reg → Word} {g : Gh} {bc : Model.BytecodeRust}
    {cl : List ColumnClaim} (e10 : r .x10 = sclA top) (e11 : r .x11 = slot top)
    (hF : FrF env bc top M g) (hGh : GhOk bc g) (hCC : WalkW.CCs env M (M.getMem (slot top)) n cl)
    (hend : M.getMem (top + 18446744073709551064#64) = M.getMem (slot top) + BitVec.ofNat 64 (48 * n.toNat))
    (hAw : ∀ k (hk : k < cl.length), Runtime.ExtendDesugaredT.Away M (sclA top)
      (vecPtr M (M.getMem (slot top) + BitVec.ofNat 64 (Layouts.ColumnClaim.byteSize * k) +
        BitVec.ofNat 64 Layouts.ColumnClaim.point)) (Layouts.E.byteSize * cl[k].point.length))
    (h72 : M.getMem (top + 18446744073709551072#64) = lay top)
    (hLM : ∃ l' bc', BuiltLayoutAt env M (lay top) l' bc' ∧ LayoutOkI l')
    (hIt : ItFit top M)
    (hPA : Runtime.ExtendDesugaredT.Away M (sclA top) (M.getMem (lay top + 104#64))
      (24 * (M.getMem (lay top + 112#64)).toNat))
    (hlen : vecLen M (sclA top) = 1#64) : Runtime.ExtendDesugaredF.Fun env g.layout cl r M := by
  have hnx := (env.next M).isLt
  have e8 : slot top + 8#64 = top + 18446744073709551064#64 := by rw [BitVec.add_assoc]; rfl
  have e16 : slot top + 16#64 = top + 18446744073709551072#64 := by rw [BitVec.add_assoc]; rfl
  obtain ⟨⟨hn, hA⟩, hlv⟩ := hCC
  unfold Env.Live at hlv
  simp only [Layouts.ColumnClaim.byteSize] at hlv
  have hnt : n.toNat = cl.length := by rw [hn, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hdiff : (M.getMem (slot top + 8#64)).toNat - (M.getMem (slot top)).toNat = 48 * cl.length := by
    rw [e8, hend, toNat_add_ofNat (by rw [hnt]; omega), hnt]; omega
  obtain ⟨l', bc', hB', hOk⟩ := hLM
  have hBd : Bus.OnStackW.Bound g.layout :=
    bound_of hF.1 hB' hOk.ok hGh.2.2.1 (buildLayoutRust_vars hGh.1.choose_spec)
  have hPl := placementsAt_of hF.1
  refine Runtime.ExtendDesugaredF.fun_iff.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, hBd, ?_, ?_, ?_⟩
  · rw [e11]; exact hdiff
  · rw [e11]; exact hA
  · rw [e10, e11]; exact hAw
  · rw [e11, e16, h72]; exact hPl
  · rw [e11, e16, h72]; exact hF.1.stackLog
  · have := hGh.2.2.1; omega
  · unfold Runtime.ExtendDesugaredB.PlAway; rw [e10, e11, e16, h72]; exact hPA
  · refine ptNe_at hA (fun j hj => ?_) hPl hBd (by have := hGh.2.1; omega) hGh.2.2.1
    have h := hIt.2 j (by rw [hdiff]; omega)
    rwa [e16, h72] at h
  · rw [e10, hlen]; decide

end Rv64mc.Proof.WalkC
