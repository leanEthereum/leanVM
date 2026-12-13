/-
  Guest.Functions.Tables.VerifyTablesComplete.BGlue

  Tools for `verify_tables`' completeness on its bus sides: the honest valuation satisfies `VtP`,
  the statements' relations from it (reads, range checks, dispatches, equality checks), and the
  statements between the selectors: a constant's word, a stream read (`fs_next`).
-/

module

public import Guest.Functions.FiatShamir.Templates
public import Guest.Functions.Common.Run
public import Guest.Functions.Tables.VerifyTablesComplete.Hon
import Guest.ValRef
import Guest.Data.ValNames.verify_tables
import Mathlib.Tactic.IntervalCases

/-!
# Tools for the bus sides

`VtP rd σ` (`VerifyTables/Base.lean`): every atom of `vtPre` that `okP` selects (constants, sums, copies,
products of older values, reads of the bus weights `fp_w` below `16`) holds. `vtP_honest`: the
honest valuation satisfies it when the memory holds `16` weights at `fp_w`, so the bus sides'
algebraic lemmas, stated on `VtP`, hold of it.

`vtB_readM`: a read of a word the memory holds; `vtB_retsM`: a dispatch's returns, the oracle's;
`vtB_blockA`: a block holds when its statements beyond evaluation do.
-/

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Guest.Functions.ForwardEval LeanVM.Protocol.Verifier

@[expose] public section

/-- No store goes through `fp_w`. -/
theorem vtSL_no13 : vtSL.all (fun a ↦ match a with
    | .load _ p _ => !decide (p = .n (val% «verify_tables» "fp_w"))
    | _ => true) = true := by decide +kernel

section
variable {rd : Reader} {w : ℕ → E} {args : List E}

/-- **The honest valuation satisfies `VtP`.** -/
theorem vtP_honest (hl : args.length = 18) {W : List E} (hW16 : 16 ≤ W.length)
    (hW : ReadsAt rd (vtσ rd w args (.n (val% «verify_tables» "fp_w"))) W) : VtP rd (vtσ rd w args) := by
  intro n a heq hok
  have hs : Stmt.atom a ∈ vtPre := vt_mem_slice (blk := [_]) heq List.mem_cons_self
  have hg := vt_goodS (rd := rd) (w := w) hl hs
  rw [fixNe_atom] at hg
  cases a with
  | load d p off =>
    simp only [okP, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨rfl, hoff⟩ := hok
    have hS : Atom.load d (.n (val% «verify_tables» "fp_w")) off ∉ vtSL := by
      intro hm
      have := List.all_eq_true.mp vtSL_no13 _ hm
      simp at this
    simp only [fixA, GoodS, Good] at hg
    have hm := hW off (by omega)
    show LoadHolds rd _ off _
    rw [hg.resolve_left hS, rdAt, hm.2]
    exact hm
  | const => exact hg
  | add => exact hg
  | copy => exact hg
  | mul d x y =>
    simp only [okP, Bool.and_eq_true, decide_eq_true_eq] at hok
    simp only [fixA, GoodS, Good] at hg
    rw [ite_pos' hok] at hg
    exact hg
  | _ => simp [okP] at hok

/-! ## By membership -/

/-- A read of a word the memory holds, the statement in `vtPre`. -/
theorem vtB_readM (hl : args.length = 18) {d p : V} {off : ℕ}
    (hs : Stmt.atom (.load d p off) ∈ vtPre) (hS : Atom.load d p off ∉ vtSL) {v : E}
    (hm : LoadHolds rd (vtσ rd w args p) off v) :
    vtσ rd w args d = v ∧ VSH (coreProgram.Rel rd) rd (vtσ rd w args) (.atom (.load d p off)) := by
  have hg := vt_goodS (rd := rd) (w := w) hl hs
  simp only [fixNe, GoodS, Good] at hg
  have e : vtσ rd w args d = v := by rw [hg.resolve_left hS, rdAt, hm.2]; rfl
  refine ⟨e, ?_⟩
  show LoadHolds rd _ _ _
  rw [e]; exact hm

/-- The returns of a dispatch in `vtPre`: the oracle's. -/
theorem vtB_retsM (hl : args.length = 18) {x : V} {fs : List FnId} {args' rets : List V}
    (hs : Stmt.dispatch x fs args' rets ∈ vtPre) : ∀ v ∈ rets, vtσ rd w args v = w v.idx :=
  vt_goodS (rd := rd) (w := w) hl hs

/-- **A block's statements hold** when those evaluation alone does not settle do. -/
theorem vtB_blockA (hl : args.length = 18) (n : ℕ) (blk : List Stmt)
    (heq : stmtsEqb blk ((vtPre.drop n).take blk.length) = true)
    (h : ∀ s ∈ blk, autoB s = false → VSH (coreProgram.Rel rd) rd (vtσ rd w args) s) :
    ∀ s ∈ blk, VSH (coreProgram.Rel rd) rd (vtσ rd w args) s := by
  intro s hs
  cases ha : autoB s
  · exact h s hs ha
  · exact vsh_auto hl (vt_mem_slice heq hs) ha

end

end
end LeanVM.Guest.Functions.Tables

/-!
# Between the selectors

`vtc_fsNext`: a
stream read `fsNextT` of a word the memory holds holds, its word the memory's and its cells
`fsPackVals`.
-/

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Protocol.Compile LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value Common.Parameters
open LeanVM.Guest.Functions.ForwardEval LeanVM.Protocol LeanVM.Protocol.Verifier
  LeanVM.Protocol.Compile Common.Transcript

@[expose] public section

section
variable {rd : Reader} {wo : ℕ → E} {args : List E}

/-- **A Fiat-Shamir permutation holds by evaluation** once its value slots are zero: the evaluator computes its
outputs from the cells it reads. -/
theorem vtB_keccakAt {ins outs : List V} {z : ℕ} (hl : args.length = 18) (n : ℕ)
    (heq : stmtsEqb [.atom (.keccak (ins ++ zeroSlots z) outs fsFlags)] ((vtAt n).take 1) = true)
    (hi : ins.length = 13) (ho : outs.length = 13)
    (hz : vtσ rd wo args (.n z) = 0 ∧ vtσ rd wo args (.n (z + 1)) = 0) :
    VSH (coreProgram.Rel rd) rd (vtσ rd wo args) (.atom (.keccak (ins ++ zeroSlots z) outs fsFlags)) := by
  have hg : Good rd vtSL wo (vtσ rd wo args) (.keccak (ins ++ zeroSlots z) outs fsFlags) :=
    vt_goodAt (rd := rd) (w := wo) hl n _ heq
  set σ := vtσ rd wo args
  have hn : ((ins ++ zeroSlots z).map σ).length = 17 := by simp [hi, zeroSlots]
  have hz' : ∀ k : Fin 4, ((ins ++ zeroSlots z).map σ).getD (13 + k.val) 0 = 0 := by
    intro k
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hn]; omega), Option.getD_some,
      List.getElem_map, List.getElem_append_right (by omega)]
    match k with
    | 0 => simpa [hi, zeroSlots] using hz.1
    | 1 => simpa [hi, zeroSlots] using hz.2
    | 2 => simpa [hi, zeroSlots] using hz.1
    | 3 => simpa [hi, zeroSlots] using hz.2
  obtain ⟨input, hin, -⟩ := (keccakHolds_fs (ins := (ins ++ zeroSlots z).map σ)
    (outs := (List.finRange 13).map (cellsOfState (permOf ((ins ++ zeroSlots z).map σ)) false))).mpr
    ⟨hz', fun c ↦ by simp [List.getD_eq_getElem?_getD]⟩
  refine holds_of_good hg ?_
  simp only [Side, hin]
  simp [ho, keccakOutCount, KeccakFlagBits.written]

/-- **A stream read, complete.** -/
theorem vtc_fsNext (hl : args.length = 18) {cur : V} {off b pos : ℕ}
    (hcheck : stmtsEqb (fsNextT cur off b) ((vtPre.drop pos).take (fsNextT cur off b).length) =
      true) (hS : Atom.load (.n b) cur off ∉ vtSL) {x : E}
    (hx : LoadHolds rd (vtσ rd wo args cur) off x) :
    (∀ s ∈ fsNextT cur off b, VSH (coreProgram.Rel rd) rd (vtσ rd wo args) s) ∧
      vtσ rd wo args (.n b) = x ∧
      ∀ i < 2, vtσ rd wo args (.n (b + 1 + i)) = fsPackVals x dsObserve i := by
  have hmem : ∀ s ∈ fsNextT cur off b, s ∈ vtPre := fun s hs ↦ vt_mem_slice hcheck hs
  have r := vtB_readM hl (hmem _ (by simp [fsNextT])) hS hx
  have hG : ∀ s ∈ fsNextT cur off b, GoodS rd vtSL wo (vtσ rd wo args) (fixNe s) :=
    fun s hs ↦ vt_goodS hl (hmem s hs)
  have g0 := hG (.atom (.copy (.n (b + 1)) (.n b))) (by simp [fsNextT, fsPackT])
  have g1 := hG (.atom (.const (.n (b + 1 + 1)) (word 0 dsObserve))) (by simp [fsNextT, fsPackT])
  simp only [fixNe, GoodS, Good] at g0 g1
  have hv : ∀ i < 2, vtσ rd wo args (.n (b + 1 + i)) = fsPackVals x dsObserve i := by
    intro i hi
    interval_cases i
    · rw [show b + 1 + 0 = b + 1 by rfl, g0, r.1]; rfl
    · exact g1
  refine ⟨vtB_blockA hl pos _ hcheck fun s hs ha ↦ ?_, r.1, hv⟩
  simp only [fsNextT, fsPackT, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact r.2
  all_goals simp [autoB, pureB, hintB] at ha

end

end
end LeanVM.Guest.Functions.Tables
