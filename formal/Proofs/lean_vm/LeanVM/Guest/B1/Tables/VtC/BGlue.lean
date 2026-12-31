/-
  LeanVM.Guest.B1.Tables.VtC.BGlue

  Tools for `verify_tables`' completeness on its bus sides: the honest valuation satisfies `VtP`,
  the statements' relations from it (reads, range checks, dispatches, equality checks), and the
  statements between the selectors: a constant's word, a stream read (`fs_next`).
-/

module

public import LeanVM.Guest.B1.Fs.Templates
public import LeanVM.Guest.B1.Common.Run
public import LeanVM.Guest.B1.Tables.VtC.Hon
public import LeanVM.Guest.B1.Tables.Vt.EvalsT
import LeanVM.Guest.ValRef
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Core.Value.Tower
import LeanVM.Guest.Data.ValNames.verify_tables
import Mathlib.Tactic.IntervalCases

/-!
# Tools for the bus sides

`VtP rd σ` (`Vt/Base.lean`): every atom of `vtPre` that `okP` selects (constants, sums, copies,
products of older values, reads of the bus weights `fp_w` below `16`) holds. `vtP_honest`: the
honest valuation satisfies it when the memory holds `16` weights at `fp_w`, so the bus sides'
algebraic lemmas, stated on `VtP`, hold of it.

`vtB_readM`: a read of a word the memory holds; `vtB_retsM`: a dispatch's returns, the oracle's;
`vtB_blockA`: a block holds when its statements beyond evaluation do.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value
open LeanVM.Guest.B1.Fwd LeanVM.Protocol.Verifier

@[expose] public section

/-- No store goes through `fp_w`. -/
theorem vtSL_no13 : vtSL.all (fun a ↦ match a with
    | .load _ p _ => !decide (p = .n (val% «verify_tables» "fp_w"))
    | _ => true) = true := by decide +kernel

section
variable {rd : Reader} {w : ℕ → E} {args : List E}

/-- **The honest valuation satisfies `VtP`.** -/
theorem vtP_honest (hl : args.length = 16) {W : List E} (hW16 : 16 ≤ W.length)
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
theorem vtB_readM (hl : args.length = 16) {d p : V} {off : ℕ}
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
theorem vtB_retsM (hl : args.length = 16) {x : V} {fs : List FnId} {args' rets : List V}
    (hs : Stmt.dispatch x fs args' rets ∈ vtPre) : ∀ v ∈ rets, vtσ rd w args v = w v.idx :=
  vt_goodS (rd := rd) (w := w) hl hs

/-- **A block's statements hold** when those evaluation alone does not settle do. -/
theorem vtB_blockA (hl : args.length = 16) (n : ℕ) (blk : List Stmt)
    (heq : stmtsEqb blk ((vtPre.drop n).take blk.length) = true)
    (h : ∀ s ∈ blk, autoB s = false → VSH (coreProgram.Rel rd) rd (vtσ rd w args) s) :
    ∀ s ∈ blk, VSH (coreProgram.Rel rd) rd (vtσ rd w args) s := by
  intro s hs
  cases ha : autoB s
  · exact h s hs ha
  · exact vsh_auto hl (vt_mem_slice heq hs) ha

end

end
end LeanVM.Guest.B1.Tables

/-!
# Between the selectors

`vtc_fsNext`: a
stream read `fsNextT` of a word the memory holds holds, its word the memory's and its cells
`fsPackVals`. `vt_addAt`: a sum on the honest valuation. `vtB_keccakOut`: a Fiat-Shamir
permutation's outputs are `KECCAK` cells once its inputs are.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value
open LeanVM.Guest.B1.Fwd LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile

@[expose] public section

section
variable {rd : Reader} {wo : ℕ → E} {args : List E}

local notation "σv" => vtσ rd wo args

/-- **A Fiat-Shamir permutation holds by evaluation** once its value slots are zero and its cells
are `KECCAK` cells: the evaluator computes its outputs from the cells it reads. -/
theorem vtB_keccakAt {ins outs : List V} {z : ℕ} (hl : args.length = 16) (n : ℕ)
    (heq : stmtsEqb [.atom (.keccak (ins ++ zeroSlots z) outs fsFlags)] ((vtAt n).take 1) = true)
    (hi : ins.length = 13) (ho : outs.length = 13)
    (hz : vtσ rd wo args (.n z) = 0 ∧ vtσ rd wo args (.n (z + 1)) = 0)
    (htop : ∀ v ∈ ins, (vtσ rd wo args v).limb 2 = 0) :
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
  have ht : ∀ k : Fin 13, (((ins ++ zeroSlots z).map σ).getD k.val 0).limb 2 = 0 := by
    intro k
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hn]; omega), Option.getD_some,
      List.getElem_map, List.getElem_append_left (by omega)]
    exact htop _ (List.getElem_mem _)
  obtain ⟨input, hin, -⟩ := (keccakHolds_fs (ins := (ins ++ zeroSlots z).map σ)
    (outs := (List.finRange 13).map (cellsOfState (permOf ((ins ++ zeroSlots z).map σ)) false))).mpr
    ⟨ht, hz', fun c ↦ by simp [List.getD_eq_getElem?_getD]⟩
  refine holds_of_good hg ?_
  simp only [Side, KecSide, hin, Option.isSome_some, true_and]
  simp [ho, keccakOutCount, KeccakFlagBits.written]

/-- **A stream read, complete.** -/
theorem vtc_fsNext (hl : args.length = 16) {cur : V} {off b pos : ℕ}
    (hcheck : stmtsEqb (fsNextT cur off b) ((vtPre.drop pos).take (fsNextT cur off b).length) =
      true) (hS : Atom.load (.n b) cur off ∉ vtSL) {x : E}
    (hx : LoadHolds rd (vtσ rd wo args cur) off x) :
    (∀ s ∈ fsNextT cur off b, VSH (coreProgram.Rel rd) rd (vtσ rd wo args) s) ∧
      vtσ rd wo args (.n b) = x ∧
      ∀ i < 8, vtσ rd wo args (.n (b + 1 + i)) = fsPackVals x dsObserve i := by
  have hmem : ∀ s ∈ fsNextT cur off b, s ∈ vtPre := fun s hs ↦ vt_mem_slice hcheck hs
  have r := vtB_readM hl (hmem _ (by simp [fsNextT])) hS hx
  have hG : ∀ s ∈ fsNextT cur off b, GoodS rd vtSL wo (vtσ rd wo args) (fixNe s) :=
    fun s hs ↦ vt_goodS hl (hmem s hs)
  set σ := vtσ rd wo args
  have g0 := hG (.atom (.const (.n (b + 1)) (word 0 1))) (by simp [fsNextT, fsPackT])
  have g1 := hG (.atom (.mul (.n (b + 1 + 1)) (.n b) (.n (b + 1)))) (by simp [fsNextT, fsPackT])
  have g2 := hG (.atom (.hint (.limbs (.n (b + 1 + 1)) [.n (b + 1 + 2)]))) (by simp [fsNextT, fsPackT])
  have g3 := hG (.atom (.const (.n (b + 1 + 3)) (word 0 0 1))) (by simp [fsNextT, fsPackT])
  have g4 := hG (.atom (.mul (.n (b + 1 + 4)) (.n (b + 1 + 3)) (.n (b + 1 + 2)))) (by simp [fsNextT, fsPackT])
  have g5 := hG (.atom (.add (.n (b + 1 + 5)) (.n b) (.n (b + 1 + 4)))) (by simp [fsNextT, fsPackT])
  have g6 := hG (.atom (.const (.n (b + 1 + 6)) (word 0 dsObserve))) (by simp [fsNextT, fsPackT])
  have g7 := hG (.atom (.add (.n (b + 1 + 7)) (.n (b + 1 + 2)) (.n (b + 1 + 6)))) (by simp [fsNextT, fsPackT])
  simp only [fixNe, GoodS, Good] at g0 g1 g2 g3 g4 g5 g6 g7
  rw [ite_eq_left (by omega)] at g1
  rw [ite_eq_left (by omega)] at g4
  have e1 : σ (.n (b + 1 + 1)) = x * word 0 1 := by rw [g1, r.1, g0]
  have e2 : σ (.n (b + 1 + 2)) = ofK (x.limb 2) := by
    have := g2 0 (by simp)
    simp only [List.getElem_cons_zero, limbAt] at this
    rw [this, e1, dite_eq_left (by omega)]
    exact congrArg ofK (mul_y_limb0 x)
  have hv : ∀ i < 8, σ (.n (b + 1 + i)) = fsPackVals x dsObserve i := by
    intro i hi
    interval_cases i
    · exact g0
    · exact e1
    · exact e2
    · exact g3
    · rw [g4, g3, e2]; rfl
    · rw [g5, r.1, g4, g3, e2]; exact (congrArg Prod.fst (scalarCells_eq x dsObserve)).symm
    · exact g6
    · rw [g7, e2, g6]; exact (congrArg Prod.snd (scalarCells_eq x dsObserve)).symm
  refine ⟨vtB_blockA hl pos _ hcheck fun s hs ha ↦ ?_, r.1, hv⟩
  simp only [fsNextT, fsPackT, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact r.2
  · simp [autoB, pureB] at ha
  · simp [autoB, pureB] at ha
    omega
  · simp [autoB, pureB, hintB] at ha
  · have e : vtσ rd wo args (.n (b + 1 + 2)) = ofK (x.limb 2) := hv 2 (by omega)
    exact ⟨by rw [e]; exact ofK_isInK _, by rw [e]; exact ofK_isInK _⟩
  all_goals simp [autoB, pureB] at ha

/-- **`fs_pack`'s cells are `KECCAK` cells** on the honest valuation, whatever the word: the
evaluator hints the word's top limb. -/
theorem vtc_packTopM (hl : args.length = 16) {x : V} {b t : ℕ} (hx : x.idx < b)
    (hmem : ∀ s ∈ fsPackT x b t, s ∈ vtPre) :
    (vtσ rd wo args (.n (b + 5))).limb 2 = 0 ∧ (vtσ rd wo args (.n (b + 7))).limb 2 = 0 := by
  have hG : ∀ s ∈ fsPackT x b t, GoodS rd vtSL wo (vtσ rd wo args) (fixNe s) :=
    fun s hs ↦ vt_goodS hl (hmem s hs)
  set σ := vtσ rd wo args
  have g0 := hG (.atom (.const (.n b) (word 0 1))) (by simp [fsPackT])
  have g1 := hG (.atom (.mul (.n (b + 1)) x (.n b))) (by simp [fsPackT])
  have g2 := hG (.atom (.hint (.limbs (.n (b + 1)) [.n (b + 2)]))) (by simp [fsPackT])
  have g3 := hG (.atom (.const (.n (b + 3)) (word 0 0 1))) (by simp [fsPackT])
  have g4 := hG (.atom (.mul (.n (b + 4)) (.n (b + 3)) (.n (b + 2)))) (by simp [fsPackT])
  have g5 := hG (.atom (.add (.n (b + 5)) x (.n (b + 4)))) (by simp [fsPackT])
  have g6 := hG (.atom (.const (.n (b + 6)) (word 0 t))) (by simp [fsPackT])
  have g7 := hG (.atom (.add (.n (b + 7)) (.n (b + 2)) (.n (b + 6)))) (by simp [fsPackT])
  simp only [fixNe, GoodS, Good] at g0 g1 g2 g3 g4 g5 g6 g7
  rw [ite_eq_left (by omega)] at g1
  rw [ite_eq_left (by omega)] at g4
  have e2 : σ (.n (b + 2)) = ofK ((σ x).limb 2) := by
    have := g2 0 (by simp)
    simp only [List.getElem_cons_zero, limbAt] at this
    rw [this, g1, g0, dite_eq_left (by omega)]
    exact congrArg ofK (mul_y_limb0 _)
  have h := fsPack_honest (σ x) t
  refine ⟨?_, ?_⟩
  · rw [g5, g4, g3, e2, word_y_sq]; exact h.2.1
  · rw [g7, e2, g6]; exact h.2.2

theorem vt_addAt (hl : args.length = 16) (n : ℕ) {d x y : V}
    (heq : stmtsEqb [.atom (.add d x y)] ((vtAt n).take 1) = true) : σv d = σv x + σv y :=
  vt_goodAt (rd := rd) (w := wo) hl n _ heq

/-- **A Fiat-Shamir permutation's outputs are `KECCAK` cells** on the honest valuation once its
inputs are and its value slots are zero: the evaluator computes them from the state. -/
theorem vtB_keccakOut (hl : args.length = 16) {ins outs : List V} {z : ℕ} (n : ℕ)
    (heq : stmtsEqb [.atom (.keccak (ins ++ zeroSlots z) outs fsFlags)] ((vtAt n).take 1) = true)
    (hi : ins.length = 13) (hz : σv (.n z) = 0 ∧ σv (.n (z + 1)) = 0)
    (htop : ∀ v ∈ ins, (σv v).limb 2 = 0) : ∀ v ∈ outs, (σv v).limb 2 = 0 := by
  have hg : Good rd vtSL wo σv (.keccak (ins ++ zeroSlots z) outs fsFlags) :=
    vt_goodAt (rd := rd) (w := wo) hl n _ heq
  have hn : ((ins ++ zeroSlots z).map σv).length = 17 := by simp [hi, zeroSlots]
  have hz' : ∀ k : Fin 4, ((ins ++ zeroSlots z).map σv).getD (13 + k.val) 0 = 0 := by
    intro k
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hn]; omega), Option.getD_some,
      List.getElem_map, List.getElem_append_right (by omega)]
    match k with
    | 0 => simpa [hi, zeroSlots] using hz.1
    | 1 => simpa [hi, zeroSlots] using hz.2
    | 2 => simpa [hi, zeroSlots] using hz.1
    | 3 => simpa [hi, zeroSlots] using hz.2
  have ht : ∀ k : Fin 13, (((ins ++ zeroSlots z).map σv).getD k.val 0).limb 2 = 0 := by
    intro k
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hn]; omega), Option.getD_some,
      List.getElem_map, List.getElem_append_left (by omega)]
    exact htop _ (List.getElem_mem _)
  obtain ⟨input, hin, -⟩ := (keccakHolds_fs (ins := (ins ++ zeroSlots z).map σv)
    (outs := (List.finRange 13).map (cellsOfState (permOf ((ins ++ zeroSlots z).map σv)) false))).mpr
    ⟨ht, hz', fun c ↦ by simp [List.getD_eq_getElem?_getD]⟩
  obtain ⟨-, -, hj⟩ := hg
  intro v hv
  obtain ⟨j, hj', rfl⟩ := List.getElem_of_mem hv
  rw [hj j hj']
  simp only [kecOut, hin, Option.elim]
  split
  · simp [cellsOfState]
  · rfl

/-- `vtc_packTopM` at a position. -/
theorem vtc_packTop (hl : args.length = 16) {x : V} {b t pos : ℕ} (hx : x.idx < b)
    (hcheck : stmtsEqb (fsPackT x b t) ((vtAt pos).take (fsPackT x b t).length) = true) :
    (vtσ rd wo args (.n (b + 5))).limb 2 = 0 ∧ (vtσ rd wo args (.n (b + 7))).limb 2 = 0 :=
  vtc_packTopM hl hx fun _ hs ↦ vt_mem_slice (vtPre_drop pos ▸ hcheck) hs

/-- Evaluation `k`'s `fs_pack` statements are the body's. -/
theorem vtF_packMem {k : ℕ} (hk : k < vtNEv) :
    ∀ s ∈ fsPackT (.n (vtEvB k)) (vtEvB k + 1) dsObserve, s ∈ vtPre := fun s hs ↦
  vt_mem_slice (vtPre_drop _ ▸ vtEval_check k hk) (by
    rw [← vtEvB_eq]; simp only [vtEvalT, fsNextT]; simp [hs])

/-- The rate values of `n` evaluations from `k`, the evaluations' `fs_pack` cells, are `KECCAK`
cells. -/
theorem vtc_rateTop (hl : args.length = 16) {k n : ℕ} (hk : k + n ≤ vtNEv) :
    ∀ v ∈ vtRate k n, (vtσ rd wo args v).limb 2 = 0 := by
  intro v hv
  simp only [vtRate, vtCells, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at hv
  obtain ⟨b, ⟨i, hi, rfl⟩, hb⟩ := hv
  have h := vtc_packTopM (rd := rd) (wo := wo) hl (x := .n (vtEvB (k + i))) (b := vtEvB (k + i) + 1)
    (t := dsObserve) (by simp) (vtF_packMem (by omega))
  rcases hb with rfl | rfl
  · exact h.1
  · exact h.2

end

end
end LeanVM.Guest.B1.Tables
