/-
  LeanVM.Guest.CoreMode.Fn.pcs_shape.StreamLk

  The linked stream's families, sound (`EndExec.LkFnOk`): the levels' loop, the levels and the final
  level of a leanPCS opening, and `pcs_open`, which hints the stream and enters them.
-/

module

public meta import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreMode.Fn.pcs_shape.Fam
public import LeanVM.Guest.CoreMode.Fn.pcs_shape.StreamSem
public import LeanVM.Guest.CoreMode.Gen.FnFams
public import LeanVM.Guest.EndExecCoreFn
public import LeanVM.Guest.CoreMode.Fn.pcs_shape.CursorQ
public import LeanVM.Guest.CoreMode.Fn.pcs_shape.ShapeDefs
import LeanVM.Guest.CoreMode.Fn.pcs_shape.CursorFam
import LeanVM.Guest.CoreMode.Fn.pcs_shape.CursorOpen
import LeanVM.Guest.Memory.SizeTotal
import LeanVM.Guest.B1.Common.Find

/-!
# The stream's link, sound

What `LkFnOk` asks of a function with a linked stream in sight, at an honest instance: a word `M`,
the one its link names; its family's residuals at a valuation whose ghost is `M`; and before each
call of a function with a link, that function's run written.

* The word and the link are `CursorQ`'s: `Link1` is a link of one hop to the cell `streamCell` of
  `pcs_open`'s frame (`lkAt_link1`), `Link2` one of two hops (`lkAt_link2`).
* The residuals are the cursor families' (`level1_fam`, `level0_fam`, `final_fam`).
* A level and the final level call no function with a link (`lk_callees`), so they owe no run
  (`level_lk`).
* The loop calls the levels between, whose link is one hop more than its own: the same word, and the
  run is the loop's own precondition (`loop_lk`).
* `pcs_open` has no link. A callee with one is the loop, level `0` or the final level, each one hop
  below: the word is its stream, which it hinted whole before the call (`open_lk`).
-/

namespace LeanVM.Guest.CoreMode.Own.pcs_shape

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
    LeanVM.Guest.EndExec
open LeanVM.Guest.B1.Pcs
open LeanVM.Prover.Exec (maxCells)

public section

/-! ## The link -/

/-- The cell `CursorQ` names is the rows'. -/
theorem openD_cell : openD = streamCell := streamCell_eq

/-- **One header hop to the stream** is a link of one hop, from a frame with that header. -/
theorem lkAt_link1 {r : Ref} {fp : ℕ} {h M : E}
    (hhd : r.img.read (addressOfIndex (fp + 1)) = some h) (hl : Link1 r h M) :
    LkAt r.img.read 1 fp streamCell M := by
  obtain ⟨a, rfl, ha, hrd⟩ := hl
  rw [openD_cell] at hrd
  exact ⟨a, hhd, ha, hrd⟩

/-- **Two header hops to the stream** are a link of two hops. -/
theorem lkAt_link2 {r : Ref} {fp : ℕ} {h M : E}
    (hhd : r.img.read (addressOfIndex (fp + 1)) = some h) (hl : Link2 r h M) :
    LkAt r.img.read 2 fp streamCell M := by
  obtain ⟨b, h', rfl, hb, hrd, hl1⟩ := hl
  exact ⟨b, hhd, hb, lkAt_link1 hrd hl1⟩

/-! ## What the kernel reads off the bodies and the registry -/

/-- **The callees with a link**: none of a level's or of the final level's; of the loop's, itself
and the level between; of `pcs_open`'s, the loop, level `0` and the final level. -/
theorem lk_callees :
    (∀ g ∈ Stmt.blockCallees (fn% «pcs_level__L1_L6»).body, lkSemBits.testBit g = false) ∧
    (∀ g ∈ Stmt.blockCallees (fn% «pcs_level__L0_L5»).body, lkSemBits.testBit g = false) ∧
    (∀ g ∈ Stmt.blockCallees (fn% «pcs_final»).body, lkSemBits.testBit g = false) ∧
    (∀ g ∈ Stmt.blockCallees (fn% «pcs_open_loop0»).body, lkSemBits.testBit g = false ∨
      g = fn_idx% «pcs_open_loop0» ∨ g = fn_idx% «pcs_level__L0_L5») ∧
    ∀ g ∈ Stmt.blockCallees (fn% «pcs_open»).body, lkSemBits.testBit g = false ∨
      g = fn_idx% «pcs_open_loop0» ∨ g = fn_idx% «pcs_level__L1_L6» ∨ g = fn_idx% «pcs_final» := by
  decide +kernel

/-- **The registry's linked streams**: the four functions', of the rows' length; none of `pcs_open`.
-/
theorem lk_loops : FnReg.lkLoops.lookup fn_idx% «pcs_open_loop0» = some pcsStreamCap ∧
    FnReg.lkLoops.lookup fn_idx% «pcs_level__L1_L6» = some pcsStreamCap ∧
    FnReg.lkLoops.lookup fn_idx% «pcs_level__L0_L5» = some pcsStreamCap ∧
    FnReg.lkLoops.lookup fn_idx% «pcs_final» = some pcsStreamCap ∧
    FnReg.lkLoops.lookup fn_idx% «pcs_open» = none := by
  decide +kernel

/-- The rows family's kind and counts of each level function (`RowData.lean`'s `rows`). -/
theorem rows_levels : rows.lookup fn_idx% «pcs_level__L1_L6» = some (4, levelVals) ∧
    rows.lookup fn_idx% «pcs_level__L0_L5» = some (5, levelVals) ∧
    rows.lookup fn_idx% «pcs_final» = some (3, finalVals) := by
  decide +kernel

/-- A call of a returning path is of a callee of the body. -/
theorem callee_mem {σ : Val} {body : List Stmt} {pre es : List Ev} {vs : List V} {g : FnId}
    {args rets : List V} (hw : walk σ body = .ret (pre ++ Ev.call g args rets :: es) vs) :
    g ∈ Stmt.blockCallees body :=
  walk_callees body (c := ⟨g, args, rets, true⟩)
    (by rw [hw]; exact mem_calls_of_call (List.mem_append_right _ List.mem_cons_self))

/-! ## The families -/

/-- **A function with a link that calls none**: `LkFnOk` from its row, its link and its family's
residuals at each honest instance. -/
theorem level_lk {f : FnId} {S : SemC} {h : ℕ} {fam : Fn → ℕ → CRes → Bool} {fn : Fn}
    (hfn : coreProgram.find? f = some fn) (hloop : FnReg.lkLoops.lookup f = some pcsStreamCap)
    (hsem : FnReg.semOf f = some S) (hlk : S.lk = some (h + 1, streamCell, pcsStreamCap))
    (hcal : ∀ g ∈ Stmt.blockCallees fn.body, lkSemBits.testBit g = false)
    (hfam : ∀ {r : Ref}, r.Ok → ∀ I ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T, ∀ σ bufs kids,
      I.t = .node f σ bufs kids → r.img.read (addressOfIndex (I.fp + 1)) = some I.hdr.2 →
      ∃ M, LkAt r.img.read (h + 1) I.fp streamCell M ∧ ∀ (σ' : Val) (v : ℕ),
        (∀ x : V, x.idx < GB → σ' x = σ x) → σ' (.n v) = M → ∀ x, fam fn v x = true → x.Holds σ') :
    LkFnOk (f, fam) := by
  intro r hr I hI σ bufs kids hIt Cf hfind hsm hhd
  obtain ⟨M, hM, hres⟩ := hfam hr I hI σ bufs kids hIt hhd
  obtain rfl : fn = Cf.fn := Option.some.inj (hfn.symm.trans hfind)
  refine ⟨M, fun L hL ↦ ?_, fun hn ↦ ?_, fun σ' hag ↦ ⟨fun v _ hv x hx ↦ hres σ' v hag hv x hx,
    fun _ _ _ t g _ _ pre args rets es vs S p hw hS hp ↦ ?_⟩⟩
  · obtain rfl : pcsStreamCap = L := Option.some.inj (hloop.symm.trans hL)
    exact ⟨_, h + 1, streamCell, hsem, hlk, Nat.succ_ne_zero h, hM⟩
  · cases hloop.symm.trans hn
  · rw [lkSem_none (by rw [← hsm]; exact hS) (hcal g (callee_mem hw))] at hp
    cases hp

/-- **The levels' loop**: its link `CursorQ`'s; it reads nothing through the stream; the level it
calls is one hop below it, at the same word, whose run is the loop's own precondition. -/
theorem loop_lk (hS : ShapeSound) : LkFnOk (fn_idx% «pcs_open_loop0», fun _ _ _ ↦ false) := by
  intro r hr I hI σ bufs kids hIt Cf hfind hsm hhd
  obtain ⟨ql, -, -, -⟩ := cursorQ_all hS hr I hI
  obtain ⟨n, l, M, -, -, -, hlk⟩ := ql σ bufs kids hIt
  have hM := lkAt_link1 hhd hlk
  have hfn : Cf.fn = fn% «pcs_open_loop0» :=
      Option.some.inj (hfind.symm.trans (find% «pcs_open_loop0»))
  refine ⟨M, fun L hL ↦ ?_, fun hn ↦ ?_, fun σ' hag ↦
      ⟨fun v _ _ x hx ↦ (Bool.false_ne_true hx).elim,
    fun _ _ hself t g _ hne pre args rets es vs S p hw hS hp ↦ ?_⟩⟩
  · obtain rfl : pcsStreamCap = L := Option.some.inj (lk_loops.1.symm.trans hL)
    exact ⟨_, 1, streamCell, sem_entry (e := (_, streamLoopSem)) (by simp [sems]), rfl,
        Nat.one_ne_zero, hM⟩
  · cases lk_loops.1.symm.trans hn
  · have hS' : FnReg.semOf g = some S := by rw [← hsm]; exact hS
    rw [hfn] at hw
    rcases lk_callees.2.2.2.1 g (callee_mem hw) with hb | rfl | rfl
    · rw [lkSem_none hS' hb] at hp
      cases hp
    · exact absurd (Program.id_of_find? hfind).symm hne
    · -- the level between: two hops, the loop's word
      obtain rfl : streamLevelSem = S :=
        Option.some.inj ((sem_entry (e := (_, streamLevelSem)) (by simp [sems])).symm.trans hS')
      obtain rfl : (2, streamCell, pcsStreamCap) = p := Option.some.inj hp
      refine ⟨1, rfl, fun M' hM' j hj ↦ Or.inl (Or.inl ?_)⟩
      obtain rfl : M' = M := LkAt.unique hM' hM
      exact hself pcsStreamCap lk_loops.1 j hj

/-- **`pcs_open`**: no link of its own; a callee with one is one hop below it, at its stream, which
it hinted whole before the call. -/
theorem open_lk : LkFnOk (fn_idx% «pcs_open», fun _ _ _ ↦ false) := by
  intro r hr I hI σ bufs kids hIt Cf hfind hsm hhd
  obtain ⟨-, hrd⟩ := open_stream hr hI hIt
  have hfn : Cf.fn = fn% «pcs_open» := Option.some.inj (hfind.symm.trans (find% «pcs_open»))
  refine ⟨σ openStream, fun L hL ↦ ?_, fun _ S hS ↦ ?_, fun σ' hag ↦
    ⟨fun v _ _ x hx ↦ (Bool.false_ne_true hx).elim,
      fun _ _ _ t g _ _ pre args rets es vs S p hw hS hp ↦ ?_⟩⟩
  · cases lk_loops.2.2.2.2.symm.trans hL
  · have h := semOf_isNone fn_idx% «pcs_open»
    rw [hS, stream_own.2] at h
    cases h
  · have hS' : FnReg.semOf g = some S := by rw [← hsm]; exact hS
    rw [hfn] at hw
    rcases lk_callees.2.2.2.2 g (callee_mem hw) with hb | hg
    · rw [lkSem_none hS' hb] at hp
      cases hp
    · -- a linked callee: one hop, the stream's hint before it
      have hlinked : g ∈ linkedFns := by
        rcases hg with rfl | rfl | rfl <;> simp [linkedFns]
      obtain ⟨Sn, hSn⟩ := open_hint_pre hw hlinked
      have hp1 : p = (1, streamCell, pcsStreamCap) := by
        rcases hg with rfl | rfl | rfl
        · obtain rfl : streamLoopSem = S :=
            Option.some.inj ((sem_entry (e := (_, streamLoopSem)) (by simp [sems])).symm.trans hS')
          exact (Option.some.inj hp).symm
        · obtain rfl : streamFirstSem = S :=
            Option.some.inj ((sem_entry (e := (_, streamFirstSem)) (by simp [sems])).symm.trans hS')
          exact (Option.some.inj hp).symm
        · obtain rfl : streamFinalSem = S :=
            Option.some.inj ((sem_entry (e := (_, streamFinalSem)) (by simp [sems])).symm.trans hS')
          exact (Option.some.inj hp).symm
      subst hp1
      refine ⟨0, rfl, fun M' hM' j hj ↦ Or.inl (Or.inr ⟨_, hSn, ?_⟩)⟩
      have h1 : r.img.read (addressOfIndex (I.fp + streamCell)) = some M' := hM'
      rw [← openD_cell, hrd] at h1
      obtain rfl : σ openStream = M' := Option.some.inj h1
      rw [← hag openStream (by decide)]
      exact open_hint_writes σ' Sn hj

/-- **The linked stream's families, sound**: the levels' from their cursor families (`level1_fam`,
`level0_fam`, `final_fam`), then the loop's and `pcs_open`'s. -/
theorem streamLk_ok (hS : ShapeSound) : ∀ c ∈ lkFams, LkFnOk c := by
  intro c hc
  simp only [lkFams, curFams, curVals, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · refine level_lk (h := 0) (find% «pcs_level__L1_L6») lk_loops.2.1
      (sem_entry (e := (_, streamFirstSem)) (by simp [sems]))
          rfl lk_callees.1 fun hr I hI σ bufs kids ht hhd ↦ ?_
    obtain ⟨M, hlk, hf⟩ := level1_fam hS hr hI ht
    exact ⟨M, lkAt_link1 hhd hlk, fun σ' v hag hv x hx ↦
      hf σ' v hag hv x (by simpa only [rows_levels.1] using hx)⟩
  · refine level_lk (h := 1) (find% «pcs_level__L0_L5») lk_loops.2.2.1
      (sem_entry (e := (_, streamLevelSem)) (by simp [sems]))
          rfl lk_callees.2.1 fun hr I hI σ bufs kids ht hhd ↦ ?_
    obtain ⟨M, hlk, hf⟩ := level0_fam hS hr hI ht
    exact ⟨M, lkAt_link2 hhd hlk, fun σ' v hag hv x hx ↦
      hf σ' v hag hv x (by simpa only [rows_levels.2.1] using hx)⟩
  · refine level_lk (h := 0) (find% «pcs_final») lk_loops.2.2.2.1
      (sem_entry (e := (_, streamFinalSem)) (by simp [sems]))
          rfl lk_callees.2.2.1 fun hr I hI σ bufs kids ht hhd ↦ ?_
    obtain ⟨M, hlk, hf⟩ := final_fam hS hr hI ht
    exact ⟨M, lkAt_link1 hhd hlk, fun σ' v hag hv x hx ↦
      hf σ' v hag hv x (by simpa only [rows_levels.2.2] using hx)⟩
  · exact loop_lk hS
  · exact open_lk

end

end LeanVM.Guest.CoreMode.Own.pcs_shape
