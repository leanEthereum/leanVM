/-
  LeanVM.Guest.Count.RatioBase

  A set of guest functions given by core indices, closed under calls, within ratios of
  instructions per word: the counts of its valid trees within those ratios of their words.
-/

module

public import LeanVM.Guest.CoreRef
public import LeanVM.Guest.B2C.Cells
public import LeanVM.Guest.Memory.WeightRatio
public import LeanVM.Guest.B2C.ArmBound
public import LeanVM.Guest.Memory.GuestIdx
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreMode.StmtWalk

/-!
# Counts within a ratio of the words, by index

`krIn J` is the set of the core functions of indices `J`. `krClosedAt J C i` checks that the calls
of function `i` are the functions of indices `C i`, all in `J`; `krRatioAt A i` that function `i`
has at most `A op / 1000` of `op`'s instructions (`B2C.pathMax`) per frame word (`B2C.fs`), read
from the compiled data by index. Both are decided over `J`, by index. `kr_weight`: then every valid tree of a function of `J` counts at most `A op / 1000` of
`op`'s instructions per word it allocates.
-/

namespace LeanVM.Guest.Count

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.B2C

@[expose] public section

/-- The core functions of indices `J`. -/
def krIn (J : List ℕ) (g : FnId) : Prop := ∃ i ∈ J, (coreProgram[i]?).map Fn.id = some g

/-- The index (`FnId`) of core function `k`. -/
def krName (k : ℕ) : FnId := k + 1

/-- The functions a statement calls itself, those of the statements nested in it apart. -/
def ownCallees : Stmt → List FnId
  | .call f _ _ => [f]
  | .callIf _ f _ => [f]
  | .dispatch _ fs _ _ => fs
  | _ => []

/-- `Stmt.blockCallees`, one walk of the statements by the recursor (`blockCalleesK_eq`). -/
noncomputable def blockCalleesK (l : List Stmt) : List FnId :=
  CoreMode.stmtsFold (fun s acc ↦ ownCallees s ++ acc) l []

mutual
private theorem callees_own : ∀ s : Stmt,
    ownCallees s ++ (Bridge.stmtsSub s).flatMap ownCallees = Stmt.callees s
  | .ite _ z n => by
    rw [Bridge.stmtsSub, List.flatMap_append, callees_ofList z, callees_ofList n]; rfl
  | .match_ _ arms => by rw [Bridge.stmtsSub, callees_ofArms arms]; rfl
  | .atom _ | .call .. | .callIf .. | .dispatch .. | .ret _ => by simp [ownCallees, Bridge.stmtsSub, Stmt.callees]

private theorem callees_ofList : ∀ l : List Stmt, (Bridge.stmtsOf l).flatMap ownCallees = Stmt.blockCallees l
  | [] => rfl
  | s :: l => by
    rw [Bridge.stmtsOf, List.flatMap_cons, List.flatMap_append, ← List.append_assoc, callees_own s,
      callees_ofList l, Stmt.blockCallees]

private theorem callees_ofArms : ∀ as : List (List Stmt),
    (Bridge.stmtsArms as).flatMap ownCallees = Stmt.armsCallees as
  | [] => rfl
  | a :: as => by rw [Bridge.stmtsArms, List.flatMap_append, callees_ofList a, callees_ofArms as, Stmt.armsCallees]
end

theorem blockCalleesK_eq (l : List Stmt) : blockCalleesK l = Stmt.blockCallees l := by
  rw [blockCalleesK, CoreMode.stmtsFold_eq, ← callees_ofList]
  generalize Bridge.stmtsOf l = L
  induction L with
  | nil => rfl
  | cons s L ih => rw [List.foldr_cons, ih, List.flatMap_cons]

/-- Function `i` calls the functions of indices `C i`, all in `J`: its body read by the recursors (`krClosedAt_eq`). -/
noncomputable def krClosedAt (J : List ℕ) (C : ℕ → List ℕ) (i : ℕ) : Bool :=
  (blockCalleesK (elemR coreProgram i default).body == (C i).map krName) &&
    (C i).all fun k => decide (k ∈ J) && Nat.blt k coreProgram.length

theorem krClosedAt_eq (J : List ℕ) (C : ℕ → List ℕ) (i : ℕ) : krClosedAt J C i =
    ((Stmt.blockCallees ((coreProgram[i]?).getD default).body == (C i).map krName) &&
      (C i).all fun k => decide (k ∈ J) && Nat.blt k coreProgram.length) := by
  rw [krClosedAt, blockCalleesK_eq, elemR_getD, List.getD_eq_getElem?_getD]

/-- Function `i` within the ratios `A op / 1000`: `plumbOf (i + 1)`'s path maxima against `fsN (i + 1)`
(`krRatioAt_spec`), both read from the compiled data by the recursors (`elemR`), for the kernel. -/
noncomputable def krRatioAt (A : Opcode → ℕ) (i : ℕ) : Bool :=
  [Opcode.xor, .mulNative, .setConstant, .deref, .jump, .keccak].all fun op =>
    Nat.ble (1000 * (elemR Data.plumbs (i + 1) {}).pmax.getD (opIdx op) 0)
      (A op * (bif Nat.beq (i + 1) 1 then mainFrame else max 2 (elemR Data.frameSizes (i + 1) 0)))

theorem krRatioAt_spec {A : Opcode → ℕ} {i : ℕ} (h : krRatioAt A i = true) (op : Opcode) :
    1000 * (plumbOf (i + 1)).pmax.getD (opIdx op) 0 ≤ A op * fsN (i + 1) := by
  unfold krRatioAt at h
  rw [elemR_eq, elemR_getD] at h
  exact Nat.le_of_ble_eq_true (List.all_eq_true.mp h op (by cases op <;> simp))

theorem kr_all_append {p : ℕ → Bool} {l1 l2 : List ℕ} (h1 : l1.all p = true) (h2 : l2.all p = true) :
    (l1 ++ l2).all p = true := by
  rw [List.all_append, h1, h2]; rfl

theorem kr_idxOf {i : ℕ} (hi : i < coreProgram.length) : idxOf coreProgram[i].id = some (i + 1) := by
  rw [coreProgram_getElem_id hi]
  exact idxOf_of_lt (by omega) (by have := coreProgram_length_succ; omega)

theorem kr_of_in {J : List ℕ} {g : FnId} (h : krIn J g) :
    ∃ i ∈ J, ∃ hi : i < coreProgram.length, coreProgram[i].id = g := by
  obtain ⟨i, hJ, h⟩ := h
  rcases hc : coreProgram[i]? with _ | fn
  · rw [hc] at h; exact absurd h (by simp)
  · rw [hc] at h
    obtain ⟨hlt, hfn⟩ := List.getElem?_eq_some_iff.mp hc
    simp only [Option.map_some, Option.some.injEq] at h
    exact ⟨i, hJ, hlt, by rw [hfn, h]⟩

/-- **The functions of `J` call only functions of `J`.** -/
theorem kr_callsIn {J : List ℕ} {C : ℕ → List ℕ} (h : J.all (krClosedAt J C) = true) :
    CallsIn coreProgram (krIn J) := by
  refine callsIn_of_callees fun f hs fn hf g hg => ?_
  obtain ⟨i, hJ, hi, rfl⟩ := kr_of_in hs
  rw [coreProgram_find_getElem hi, Option.some.injEq] at hf
  subst hf
  have hc := List.all_eq_true.mp h i hJ
  simp only [krClosedAt_eq, Bool.and_eq_true, beq_iff_eq, List.getElem?_eq_getElem hi, Option.getD_some] at hc
  rw [hc.1] at hg
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg
  have hk' := List.all_eq_true.mp hc.2 k hk
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.blt_eq] at hk'
  have hkl : k < coreProgram.length := hk'.2
  refine ⟨k, hk'.1, ?_⟩
  rw [List.getElem?_eq_getElem hkl, Option.map_some, coreProgram_getElem_id hkl]
  rfl

/-- **Every function of `J` within the ratios.** -/
theorem kr_ratio {J : List ℕ} {A : Opcode → ℕ} (h : J.all (krRatioAt A) = true) (op : Opcode) :
    ∀ g, krIn J g → 1000 * pathMax g op ≤ A op * fs g := by
  intro g hg
  obtain ⟨i, hJ, hi, rfl⟩ := kr_of_in hg
  have hx := kr_idxOf hi
  obtain ⟨_, _, _, _, _, _, hfs, _⟩ := fn_of_idx hx
  have hr := krRatioAt_spec (List.all_eq_true.mp h i hJ) op
  rw [hfs]
  unfold pathMax
  simp only [hx]
  exact hr

/-- Core function `j` is `main_loop2` exactly when `j` is its index `x`. -/
theorem kr_name_xmss {x j : ℕ} (hx : (coreProgram[x]?).map Fn.id = some (fn_idx% main_loop2))
    (hj : j < coreProgram.length) : coreProgram[j].id = (fn_idx% main_loop2) ↔ j = x := by
  constructor
  · intro h
    have := coreIdx_getElem hj
    rw [h, coreIdx_of_name hx] at this
    exact this.symm
  · rintro rfl
    rw [List.getElem?_eq_getElem hj] at hx
    simpa using hx

/-- **Off `main_loop2`, the frame weights are the path maxima.** -/
theorem kr_ratio_om {J : List ℕ} {A : Opcode → ℕ} (h : J.all (krRatioAt A) = true) {x : ℕ}
    (hxn : (coreProgram[x]?).map Fn.id = some (fn_idx% main_loop2)) (hx : x ∉ J)
    (op : Opcode) : ∀ g, krIn J g → 1000 * ωArm xmssArmC op g ≤ A op * fs g := by
  intro g hg
  obtain ⟨i, hJ, hi, rfl⟩ := kr_of_in hg
  have hne : ¬ coreProgram[i].id = (fn_idx% main_loop2) := fun e => hx ((kr_name_xmss hxn hi).mp e ▸ hJ)
  have := kr_ratio h op coreProgram[i].id ⟨i, hJ, by simp [List.getElem?_eq_getElem hi]⟩
  unfold ωArm
  simp only [hne, ↓reduceIte, Nat.add_zero]
  exact this

/-- **A valid tree of a function of `J` within the ratios of its words.** -/
theorem kr_weight {J : List ℕ} {C : ℕ → List ℕ} {A : Opcode → ℕ} (hc : J.all (krClosedAt J C) = true)
    (hr : J.all (krRatioAt A) = true) {x : ℕ} (hxn : (coreProgram[x]?).map Fn.id = some (fn_idx% main_loop2))
    (hx : x ∉ J) {f : FnId} (hf : krIn J f) (op : Opcode)
    {rd : Reader} {t : Tree} {args rets : List E} (hn : t.name = f) (hv : t.Valid coreProgram rd args rets) :
    1000 * t.weight (ωArm xmssArmC op) ≤ A op * t.total fs :=
  weight_le_ratio (S := krIn J) (kr_callsIn hc) (kr_ratio_om hr hxn hx op) t (hn ▸ hf) hv

/-- A weight within the ratio `A / 1000` of at most `B` words. -/
theorem ratio_le {w A t B : ℕ} (h : 1000 * w ≤ A * t) (ht : t ≤ B) : w ≤ A * B / 1000 :=
  (Nat.le_div_iff_mul_le (by norm_num)).mpr (by
    have := Nat.mul_le_mul_left A ht; rw [Nat.mul_comm w]; omega)

end
end LeanVM.Guest.Count
