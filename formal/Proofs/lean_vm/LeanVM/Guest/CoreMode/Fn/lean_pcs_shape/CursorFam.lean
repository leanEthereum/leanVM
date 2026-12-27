/-
  LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.CursorFam

  The cursor families hold at the honest instances of the level functions, the stream's word the
  enclosing `lean_pcs_open`'s (`level1_fam`, `level0_fam`, `final_fam`).
-/

module

import LeanVM.Guest.CoreMode.Fam.RefAll
public import LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.CursorData
public import LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.CursorQ
public import LeanVM.Guest.CoreMode.HeapCSig
import LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.CursorSound
import LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.CursorBody
import LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.RowFns
import LeanVM.Guest.EndExecW
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Common.Basic
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.lean_pcs_final
import LeanVM.Guest.Data.Consts
import LeanVM.Core.Value.Bits

/-!
# The cursor families, sound

At an honest instance of a level function and a stream `M` passed down to it (`LkW`), `CursorM`
gives the row its parameters are at and its record's cursor in `M`. Its listed
counts are at the row (`level_rows`, with the rows family's body checks), and its cursor values are
`M` moved on by the row's offsets: the one it loads is the record's, the one its fold rounds return
is that past the rounds' words (`foldDisp_sound`), and at the final level the one the message
returns is that past the final polynomial and the nonce (`msgDisp_sound`). So a residual its family
accepts holds at any valuation that agrees with the instance's below the ghosts and whose value `v`
is `M` (`curFam_sound`).
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.B1.LeanPcs LeanPcs
open LeanVM.Guest.B1 (loadHolds_unique)
open LeanVM.Core.Value (gen_pow_inj gen_pow_eq_ofK)
open LeanVM.Guest.CoreMode.Own.lean_pcs_shape
open LeanVM.Protocol.Verifier (gen)

public section

variable {r : PRef}

/-- **A cursor value's offset at a row**, in the verifier's numbers. -/
theorem curField_eq {n l : ℕ} (h16 : leanPcsMinVars ≤ n) (h32 : n ≤ leanPcsMaxVars)
    (hl : l < levelCount n) :
    curField n l 0 = streamCursorAt n l ∧
    curField n l 1 = streamCursorAt n l + (if levelFoldGrind n l = 0 then 2 else 3) * levelFold l ∧
    curField n l 2 = streamCursorAt n l + (if levelFoldGrind n l = 0 then 2 else 3) * levelFold l +
      (2 ^ residualVars n + 1) := by
  obtain ⟨-, -, -, -, -, hg, -⟩ := field_level h16 h32 hl
  obtain ⟨-, -, -, -, -, -, -, -, hy⟩ := field_size h16 h32 l
  have e := curOff_eq h16 h32 l (by omega)
  refine ⟨e, ?_, ?_⟩
  · show curOff n l + roundReads (field n l 5) * foldsOf l = _
    rw [e, roundReads_eq, foldsOf_eq, hg]
  · show curOff n l + roundReads (field n l 5) * foldsOf l + (2 ^ field n l 23 + 1) = _
    rw [e, roundReads_eq, foldsOf_eq, hg, hy]

/-- **A level's cursor values at an honest instance**: the one it loads is its record's, the one its
fold rounds return is that past the rounds' words. -/
theorem fold_cursors {fn : Fn} {lv ls cur0 cur1 sel F : ℕ}
    (hd : foldDispB fn lv ls cur0 cur1 sel F = true) (hr : r.Ok) {I : Inst}
    (hI : I ∈ honestInsts coreProgram r.fs r.H r.hdr r.T) {f : FnId} {σ : Val} {bufs : List ℕ}
    {kids : List Tree} (ht : I.t = .node f σ bufs kids) (hf : coreProgram.find? f = some fn) {M : E}
    {q b : ℕ} (hb : b < 2 ^ 32) (hc : LoadHolds r.img.read (σ (.n lv)) lvCursor (M * gen ^ q))
    (hg : LoadHolds r.img.read (σ (.n ls)) lsGrind (gen ^ b)) :
    σ (.n cur0) = M * gen ^ q ∧ σ (.n cur1) = M * gen ^ (q + (if b = 0 then 2 else 3) * F) := by
  obtain ⟨args, rets, fn', hf', -, es, vs, hw, -, hh, hk⟩ := inst_valid' hr hI ht
  obtain rfl : fn = fn' := Option.some.inj (hf.symm.trans hf')
  obtain ⟨h0, b', hb', hg', h1⟩ := foldDisp_sound hd hw hh hk
  obtain rfl : b' = b := gen_pow_inj (by omega) (by omega) (loadHolds_unique hg' hg)
  have e0 := loadHolds_unique h0 hc
  refine ⟨e0, ?_⟩
  rw [h1, e0, pow_add, mul_assoc]
  rfl

/-- The listed values of the families are below the ghosts. -/
theorem curs_lt : (∀ vc ∈ levelVals ++ levelCurs, vc.1 < CoreMode.GB) ∧
    ∀ vc ∈ finalVals ++ finalCurs, vc.1 < CoreMode.GB := by decide

/-- The statement of a cursor family at an honest instance of valuation `σ` and a stream `M`: the family's
residuals hold at a valuation agreeing with `σ` below the ghosts whose value `v` is `M`. -/
@[expose] def FamAt (σ : Val) (M : E) (fam : ℕ → CoreMode.CRes → Bool) : Prop :=
  ∀ (σ' : Val) (v : ℕ), (∀ x : V, x.idx < CoreMode.GB → σ' x = σ x) → σ' (.n v) = M →
    ∀ x, fam v x = true → x.Holds σ'

/-- **Level `0`'s cursor family holds** at an honest instance of it and a stream passed down to it. -/
theorem level1_fam (hS : ShapeSound) (hr : r.Ok) {I : Inst}
    (hI : I ∈ honestInsts coreProgram r.fs r.H r.hdr r.T) {σ : Val} {bufs : List ℕ}
    {kids : List Tree} (ht : I.t = .node fn_idx% «lean_pcs_level__L1_L6» σ bufs kids) {M : E} (hlk : LkW r I M) :
    FamAt σ M fun v x ↦
        curFam v 4 levelVals levelCurs (fn% «lean_pcs_level__L1_L6») x := by
  obtain ⟨-, ql1, -, -⟩ := cursorM_of hS hr hlk
  obtain ⟨n, hq, hc⟩ := ql1 σ bufs kids ht
  intro σ' v hag hM x hx
  obtain ⟨h16, h32, hl, hsh⟩ := hq.shape
  have hlv := (levelCount_bounds h16 h32).1
  obtain ⟨hrow, hv⟩ := level_rows hr hI ht (find% «lean_pcs_level__L1_L6») hq
    ((levelsAt_mem h16 h32).2.2.2.1 rfl).2 (Or.inr ⟨rfl, by omega⟩) level1_loads.1 level1_loads.2
  obtain ⟨⟨hd, -⟩, -⟩ := level1_cur
  obtain ⟨-, -, -, -, hgr, -⟩ := hsh
  obtain ⟨e0, e1⟩ := fold_cursors hd hr hI ht (find% «lean_pcs_level__L1_L6»)
    (by have := (level_bounds h16 h32 hl).2.2.1; omega) hc hgr
  obtain ⟨f0, f1, -⟩ := curField_eq h16 h32 hl
  have hlt := curs_lt.1
  refine curFam_sound ⟨(n, 0), hrow, fun vc hvc ↦ ?_, fun vc hvc ↦ ?_⟩ hx
  · rw [hag _ (hlt vc (List.mem_append_left _ hvc))]
    exact hv vc hvc
  · rw [hag _ (hlt vc (List.mem_append_right _ hvc)), hM]
    simp only [levelCurs, List.mem_cons, List.not_mem_nil, or_false] at hvc
    rcases hvc with rfl | rfl
    · rw [e0, ← gen_pow_eq_ofK]
      exact congrArg (fun k ↦ M * gen ^ k) f0.symm
    · rw [e1, ← gen_pow_eq_ofK, show leanPcsFold0 = levelFold 0 from constTables.fold0_eq]
      exact congrArg (fun k ↦ M * gen ^ k) f1.symm

/-- **A level between's cursor family holds** at an honest instance of it and a stream passed down to it. -/
theorem level0_fam (hS : ShapeSound) (hr : r.Ok) {I : Inst}
    (hI : I ∈ honestInsts coreProgram r.fs r.H r.hdr r.T) {σ : Val} {bufs : List ℕ}
    {kids : List Tree} (ht : I.t = .node fn_idx% «lean_pcs_level__L0_L5» σ bufs kids) {M : E} (hlk : LkW r I M) :
    FamAt σ M fun v x ↦
        curFam v 5 levelVals levelCurs (fn% «lean_pcs_level__L0_L5») x := by
  obtain ⟨-, -, ql0, -⟩ := cursorM_of hS hr hlk
  obtain ⟨n, l, h0, hlt1, hq, hc⟩ := ql0 σ bufs kids ht
  intro σ' v hag hM x hx
  obtain ⟨h16, h32, hl, hsh⟩ := hq.shape
  obtain ⟨hrow, hv⟩ := level_rows hr hI ht (find% «lean_pcs_level__L0_L5») hq
    ((levelsAt_mem h16 h32).2.2.2.2.1 h0 hlt1) (Or.inr ⟨rfl, hlt1⟩) level0_loads.1 level0_loads.2
  obtain ⟨⟨hd, -⟩, -⟩ := level0_cur
  obtain ⟨-, -, -, -, hgr, -⟩ := hsh
  obtain ⟨e0, e1⟩ := fold_cursors hd hr hI ht (find% «lean_pcs_level__L0_L5»)
    (by have := (level_bounds h16 h32 hl).2.2.1; omega) hc hgr
  obtain ⟨f0, f1, -⟩ := curField_eq h16 h32 hl
  have hlt := curs_lt.1
  have hF : leanPcsFold = levelFold l := by
    have e : levelFold l = levelFold 1 := by
      have : l ≠ 0 := by omega
      simp [levelFold, this]
    rw [e]
    exact constTables.fold_eq
  refine curFam_sound ⟨(n, l), hrow, fun vc hvc ↦ ?_, fun vc hvc ↦ ?_⟩ hx
  · rw [hag _ (hlt vc (List.mem_append_left _ hvc))]
    exact hv vc hvc
  · rw [hag _ (hlt vc (List.mem_append_right _ hvc)), hM]
    simp only [levelCurs, List.mem_cons, List.not_mem_nil, or_false] at hvc
    rcases hvc with rfl | rfl
    · rw [e0, ← gen_pow_eq_ofK]
      exact congrArg (fun k ↦ M * gen ^ k) f0.symm
    · rw [e1, ← gen_pow_eq_ofK, hF]
      exact congrArg (fun k ↦ M * gen ^ k) f1.symm

/-- **The final level's cursor family holds** at an honest instance of it and a stream passed down to it. -/
theorem final_fam (hS : ShapeSound) (hr : r.Ok) {I : Inst}
    (hI : I ∈ honestInsts coreProgram r.fs r.H r.hdr r.T) {σ : Val} {bufs : List ℕ}
    {kids : List Tree} (ht : I.t = .node fn_idx% «lean_pcs_final» σ bufs kids) {M : E} (hlk : LkW r I M) :
    FamAt σ M fun v x ↦ curFam v 3 finalVals finalCurs (fn% «lean_pcs_final») x := by
  obtain ⟨-, -, -, qf⟩ := cursorM_of hS hr hlk
  obtain ⟨n, hq, hyr, hc⟩ := qf σ bufs kids ht
  intro σ' v hag hM x hx
  obtain ⟨h16, h32, hl, hsh⟩ := hq.shape
  have hlv := (levelCount_bounds h16 h32).1
  obtain ⟨hrow, hv⟩ := level_rows hr hI ht (find% «lean_pcs_final») hq
    ((levelsAt_mem h16 h32).2.2.1 (by omega)) (Or.inl rfl) final_loads.1 final_loads.2
  obtain ⟨⟨hd, hmsg⟩, -⟩ := final_cur
  obtain ⟨-, -, -, -, hgr, -⟩ := hsh
  obtain ⟨e0, e1⟩ := fold_cursors hd hr hI ht (find% «lean_pcs_final»)
    (by have := (level_bounds h16 h32 hl).2.2.1; omega) hc hgr
  obtain ⟨f0, f1, f2⟩ := curField_eq h16 h32 hl
  have hlt := curs_lt.2
  have hF : leanPcsFold = levelFold (levelCount n - 1) := by
    have e : levelFold (levelCount n - 1) = levelFold 1 := by
      have : levelCount n - 1 ≠ 0 := by omega
      simp [levelFold, this]
    rw [e]
    exact constTables.fold_eq
  -- the cursor past the final polynomial and the nonce
  have e2 : σ (.n (val% «lean_pcs_final» "cursor@3")) = σ (.n (val% «lean_pcs_final» "cursor@2")) *
      gen ^ (2 ^ residualVars n + 1) := by
    obtain ⟨args, rets, fn', hf', -, es, vs, hw, -, hh, hk⟩ := inst_valid' hr hI ht
    obtain rfl : fn' = fn% «lean_pcs_final» := Option.some.inj (hf'.symm.trans (find% «lean_pcs_final»))
    obtain ⟨y, hy5, hy, hcur⟩ := msgDisp_sound hmsg hw hk
    have hyr1 : 1 ≤ residualVars n := by unfold residualVars; omega
    have hyr6 : residualVars n ≤ 5 := by unfold residualVars; omega
    obtain rfl : y = residualVars n - 1 := gen_pow_inj (by omega) (by omega) (hy.symm.trans hyr)
    rw [hcur, show residualVars n - 1 + 1 = residualVars n by omega]
  refine curFam_sound ⟨(n, levelCount n - 1), hrow, fun vc hvc ↦ ?_, fun vc hvc ↦ ?_⟩ hx
  · rw [hag _ (hlt vc (List.mem_append_left _ hvc))]
    rcases List.mem_append.mp hvc with h | h
    · exact hv vc (List.mem_append_left _ h)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact hv _ (List.mem_append_right _ List.mem_cons_self)
      · rw [← gen_pow_eq_ofK, (field_size h16 h32 (levelCount n - 1)).2.2.1]
        exact hyr
  · rw [hag _ (hlt vc (List.mem_append_right _ hvc)), hM]
    simp only [finalCurs, List.mem_cons, List.not_mem_nil, or_false] at hvc
    rcases hvc with rfl | rfl | rfl
    · rw [e0, ← gen_pow_eq_ofK]
      exact congrArg (fun k ↦ M * gen ^ k) f0.symm
    · rw [e1, ← gen_pow_eq_ofK, hF]
      exact congrArg (fun k ↦ M * gen ^ k) f1.symm
    · rw [e2, e1, ← gen_pow_eq_ofK, hF, mul_assoc, ← pow_add]
      exact congrArg (fun k ↦ M * gen ^ k) f2.symm

end

end LeanVM.Guest.EndExec
