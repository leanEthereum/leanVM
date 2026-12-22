/-
  LeanVM.Guest.Compiled.Cpl.Advice

  The guest's assembled program `guestAssembled` has the statement's advice: `main`'s frame size
  and the hints by pc, from the entries' hints (`HintsOk`).
-/

module

public import LeanVM.Guest.Compiled.Cpl.Pipeline
public import Spec.Data.AdviceHints
import all Spec.Data.AdviceHints

/-!
# The advice of the guest's assembled program

`assembleAt` lists each function's hints by pc, in layout order (`assembleAt_hints`, `hintsFrom`,
by function `fnHints`), resolved at the layout, which they read only through its frame sizes
(`fnHints_frame`). For the guest the layout's frame sizes are the pieces' layout `layG`'s
(`guest_frame`): the hinted functions have the names, lengths and frame sizes of the emitted ones
(`guest_infoOk`), which the pieces give (`emit_info`). `__jump_tables` holds no hint, and entry `j`
is laid out from `pcOf j` with frame size `frameOf j` (`guest_withTables`), so the per-entry
`HintsOk` gives function `j + 1`'s hints of the statement's advice; `Data.adviceHints` is their
concatenation.

`guestAssembled_mainFrame`, `guestAssembled_hints`: given three facts about the data the kernel
decides (`main`'s frame in `layG`, no hint for `__jump_tables`, the advice's length).
-/

namespace LeanVM.Guest.Compiled.Cpl

open LeanVM.Compiler LeanVM.Core GuestPiece

@[expose] public section

/-! ## The hints `assembleAt` lists -/

/-- The hints by pc of functions laid out from `pc`, as `assembleAt` lists them. -/
def hintsFrom (l : Layout) : List Lowered → ℕ → List (ℕ × List RHint)
  | [], _ => []
  | f :: fs, pc => fnHints l pc f.frameSize f.code.toList ++ hintsFrom l fs (pc + f.code.size)

theorem inner_fold_hints (l : Layout) (pc0 S : ℕ) : ∀ (is : List LInstr)
    (code : Array OffsetInstruction) (hints : Array (ℕ × List RHint)),
    (is.foldl (fun (y : Array OffsetInstruction × Array (ℕ × List RHint)) ins =>
      (y.1.push (resolveOp l pc0 S ins.op),
        if ins.hints.isEmpty then y.2 else y.2.push (y.1.size, ins.hints.map (resolveHint l S))))
      (code, hints)).2.toList = hints.toList ++ fnHints l code.size S is
  | [], _, _ => by simp [fnHints]
  | i :: is, code, hints => by
      rw [List.foldl_cons, inner_fold_hints l pc0 S is]
      by_cases h : i.hints.isEmpty <;> simp [fnHints, h]

theorem asmStep_hints (l : Layout)
    (x : Array OffsetInstruction × Array (ℕ × List RHint) × Array (FnId × ℕ × ℕ)) (f : Lowered) :
    (asmStep l x f).2.1.toList = x.2.1.toList ++ fnHints l x.1.size f.frameSize f.code.toList := by
  simp only [asmStep]
  rw [← Array.foldl_toList]
  exact inner_fold_hints l _ _ _ _ _

theorem asmStep_size (l : Layout)
    (x : Array OffsetInstruction × Array (ℕ × List RHint) × Array (FnId × ℕ × ℕ)) (f : Lowered) :
    (asmStep l x f).1.size = x.1.size + f.code.size := by
  rw [← Array.length_toList, asmStep_code]
  simp [resolvedFn_length]

theorem asm_fold_hints (l : Layout) : ∀ (fns : List Lowered)
    (x : Array OffsetInstruction × Array (ℕ × List RHint) × Array (FnId × ℕ × ℕ)),
    (fns.foldl (asmStep l) x).2.1.toList = x.2.1.toList ++ hintsFrom l fns x.1.size
  | [], x => by simp [hintsFrom]
  | f :: fs, x => by
      rw [List.foldl_cons, asm_fold_hints l fs, asmStep_hints, asmStep_size]
      simp [hintsFrom]

/-- **The hints of an assembled program**, function by function. -/
theorem assembleAt_hints (l : Layout) (size : ℕ) (fns : List Lowered) :
    (assembleAt l size fns).hints.toList = hintsFrom l fns 0 := by
  rw [assembleAt_eq]
  simpa using asm_fold_hints l fns (#[], #[], #[])

theorem resolveHint_frame {l l' : Layout} (h : l.frame = l'.frame) : resolveHint l = resolveHint l' := by
  funext S x
  cases x <;> simp [resolveHint, h]

theorem fnHints_frame {l l' : Layout} (h : l.frame = l'.frame) :
    ∀ (pc S : ℕ) (is : List LInstr), fnHints l pc S is = fnHints l' pc S is
  | _, _, [] => rfl
  | pc, S, i :: is => by rw [fnHints, fnHints, fnHints_frame h (pc + 1) S is, resolveHint_frame h]

theorem hintsFrom_frame {l l' : Layout} (h : l.frame = l'.frame) :
    ∀ (fs : List Lowered) (pc : ℕ), hintsFrom l fs pc = hintsFrom l' fs pc
  | [], _ => rfl
  | f :: fs, pc => by rw [hintsFrom, hintsFrom, fnHints_frame h, hintsFrom_frame h fs]

theorem fnHints_of_nil {l : Layout} {S : ℕ} :
    ∀ {is : List LInstr} (pc : ℕ), (∀ i ∈ is, i.hints = []) → fnHints l pc S is = []
  | [], _, _ => rfl
  | i :: is, pc, h => by
      rw [fnHints, fnHints_of_nil (pc + 1) fun j hj => h j (List.mem_cons_of_mem _ hj),
        h i List.mem_cons_self]
      rfl

/-- The functions' hints, function `k` from the pc past the ones before it. -/
theorem hintsFrom_eq (l : Layout) : ∀ (fs : List Lowered) (pc : ℕ),
    hintsFrom l fs pc = ((List.range fs.length).map fun k =>
      fnHints l (pc + ((fs.take k).map (·.code.size)).sum) (fs.getD k default).frameSize
        (fs.getD k default).code.toList).flatten
  | [], _ => rfl
  | f :: fs, pc => by
      rw [hintsFrom, hintsFrom_eq l fs, List.length_cons, List.range_succ_eq_map, List.map_cons,
        List.flatten_cons, List.map_map]
      congr 1
      congr 1
      apply List.map_congr_left
      intro k _
      simp only [Function.comp_apply, List.take_succ_cons, List.map_cons, List.sum_cons,
        List.getD_cons_succ, Nat.add_assoc]

/-! ## A program laid out from its pieces' outputs

The data the pieces give stay variables here (`p`, `os`, `H`, `slots`): the guest's are literals,
which a tactic would evaluate. -/

/-- The frame size function `j` is resolved with when the functions give `os`. -/
theorem framesOf_getD (n : ℕ) : ∀ (os : List FnOut) (j : ℕ), os ≠ [] →
    (framesOf n os).getD j 0 = if j = 0 then (os.getD 0 default).frame + n else (os.getD j default).frame
  | [], _, h => absurd rfl h
  | o :: os, 0, _ => by simp [framesOf]
  | o :: os, j + 1, _ => by
      simp only [framesOf, List.getD_cons_succ, Nat.add_one_ne_zero, ↓reduceIte]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases os[j]? <;> rfl

theorem framesOf_length' (n : ℕ) : ∀ os : List FnOut, (framesOf n os).length = os.length
  | [] => rfl
  | _ :: _ => by simp [framesOf]

/-- The `__jump_tables` function of an assembled program, `main`'s frame from `base`. -/
def jtFn (base : ℕ) (slots : Array KVal) : Lowered :=
  ⟨0, slots.zipIdx.map fun (k, j) => (⟨.set (base + j) k, []⟩ : LInstr), base + slots.size⟩

theorem jtFn_size (base : ℕ) (slots : Array KVal) : (jtFn base slots).code.size = slots.size := by
  simp [jtFn]

theorem jtFn_hints (base : ℕ) (slots : Array KVal) : ∀ i ∈ (jtFn base slots).code.toList, i.hints = [] := by
  intro i hi
  simp only [jtFn, Array.toList_map, List.mem_map] at hi
  obtain ⟨x, -, rfl⟩ := hi
  rfl

/-- Function `j` as laid out, `H j` with its hints: function `0`, `main`, holds the jump tables in its
frame. -/
def laidOutG (n : ℕ) (os : List FnOut) (H : ℕ → Lowered) (j : ℕ) : Lowered :=
  if j = 0 then { H 0 with frameSize := (framesOf n os).getD 0 0 } else H j

section Gen

variable {p : List TracedFn} {os : List FnOut} {H : ℕ → Lowered}

/-- `H j` has the name, length and frame size the pieces give function `j`. -/
def InfoOk (p : List TracedFn) (os : List FnOut) (H : ℕ → Lowered) : Prop :=
  ∀ j < p.length, Compiler.infoOf (H j) = ((p.getD j default).core.id, (os.getD j default).size,
    (os.getD j default).frame)

theorem withTables_gen (slots : Array KVal) (hN : 0 < p.length) (hsz : slots.isEmpty = false)
    (hos : os ≠ []) (hi : InfoOk p os H) :
    withTables ((List.range p.length).map H) slots =
      (jtFn (os.getD 0 default).frame slots :: (List.range p.length).map (laidOutG slots.size os H),
        (os.getD 0 default).frame) := by
  have hfr : (H 0).frameSize = (os.getD 0 default).frame := by
    have := congrArg (fun x : FnId × ℕ × ℕ => x.2.2) (hi 0 hN)
    simpa [Compiler.infoOf] using this
  obtain ⟨m, hm⟩ : ∃ m, p.length = m + 1 := ⟨p.length - 1, by omega⟩
  rw [hm, List.range_succ_eq_map, List.map_cons, List.map_cons, List.map_map, List.map_map]
  simp only [withTables, hsz, Bool.false_eq_true, ↓reduceIte, hfr, jtFn]
  refine Prod.ext ?_ rfl
  simp only [List.cons.injEq, true_and]
  refine ⟨?_, ?_⟩
  · simp only [laidOutG, ↓reduceIte, framesOf_getD _ _ _ hos]
  · apply List.map_congr_left
    intro k _
    simp [laidOutG]

theorem laidOutG_info (n : ℕ) (hos : os ≠ []) (hi : InfoOk p os H) {j : ℕ} (hj : j < p.length) :
    Compiler.infoOf (laidOutG n os H j) =
      ((p.getD j default).core.id, (os.getD j default).size, (framesOf n os).getD j 0) := by
  have := hi j hj
  simp only [Compiler.infoOf, Prod.mk.injEq] at this
  unfold laidOutG
  by_cases h : j = 0
  · subst h
    simp only [↓reduceIte, Compiler.infoOf, this.1, this.2.1]
  · simp only [h, ↓reduceIte, Compiler.infoOf, this.1, this.2.1, this.2.2, framesOf_getD _ _ _ hos]

theorem infoOfOuts_gen (hlen : os.length = p.length) (hos : os ≠ []) (hi : InfoOk p os H) :
    infoOfOuts p os = (0, (tablesEnd os).len, baseOf os + (tablesEnd os).len) ::
      ((List.range p.length).map (laidOutG (tablesEnd os).len os H)).map Compiler.infoOf := by
  rw [infoOfOuts]
  congr 1
  apply List.ext_getElem
  · simp [hlen, framesOf_length']
  · intro k h1 h2
    have hk : k < p.length := by simpa using h2
    have hko : k < os.length := by rw [hlen]; exact hk
    have hkf : k < (framesOf (tablesEnd os).len os).length := by rw [framesOf_length', hlen]; exact hk
    simp only [List.getElem_map, List.getElem_zip, List.getElem_range]
    rw [laidOutG_info _ hos hi hk, List.getD_eq_getElem _ _ hkf, List.getD_eq_getElem _ _ hk,
      List.getD_eq_getElem _ _ hko]

theorem baseOf_eq (hos : os ≠ []) : baseOf os = (os.getD 0 default).frame := by
  cases os with
  | nil => exact absurd rfl hos
  | cons o os => rfl

/-- **The layout of the functions laid out has the pieces' frame sizes.** -/
theorem layout_frame_gen (slots : Array KVal) (hN : 0 < p.length) (hsz : slots.size = (tablesEnd os).len)
    (hne : (tablesEnd os).len ≠ 0) (hlen : os.length = p.length) (hos : os ≠ []) (hi : InfoOk p os H) :
    (layout (withTables ((List.range p.length).map H) slots).1
      (withTables ((List.range p.length).map H) slots).2).1.frame =
      (layoutInfo (infoOfOuts p os) (baseOf os)).frame := by
  have hse : slots.isEmpty = false := by
    rw [Array.isEmpty_eq_false_iff, ← Array.size_pos_iff, hsz]
    exact Nat.pos_of_ne_zero hne
  rw [layout_eq_info, withTables_gen slots hN hse hos hi, infoOfOuts_gen hlen hos hi, hsz, baseOf_eq hos]
  simp [jtFn, Compiler.infoOf, hsz]

theorem laidOutG_sizes (n : ℕ) (hlen : os.length = p.length) (hos : os ≠ []) (hi : InfoOk p os H)
    {k : ℕ} : ((((List.range p.length).map (laidOutG n os H)).take k).map (·.code.size)).sum =
      ((os.take k).map (·.size)).sum := by
  rw [List.map_take, List.map_take, List.map_map]
  congr 2
  apply List.ext_getElem
  · simp [hlen]
  · intro i h1 h2
    have hi' : i < p.length := by simpa using h1
    have := congrArg (fun x : FnId × ℕ × ℕ => x.2.1) (laidOutG_info n hos hi hi')
    simp only [Compiler.infoOf] at this
    simp only [List.getElem_map, List.getElem_range, Function.comp_apply, this]
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact hi')]

/-- **The hints of the functions laid out**, function `k` from `n` past the jump tables plus the
lengths before it. -/
theorem hints_gen (l : Layout) (n : ℕ) (hlen : os.length = p.length) (hos : os ≠ []) (hi : InfoOk p os H) :
    hintsFrom l ((List.range p.length).map (laidOutG n os H)) n =
      ((List.range p.length).map fun k =>
        fnHints l (n + ((os.take k).map (·.size)).sum) ((framesOf n os).getD k 0) (H k).code.toList).flatten := by
  rw [hintsFrom_eq, List.length_map, List.length_range]
  congr 1
  apply List.map_congr_left
  intro k hk
  have hk' : k < p.length := List.mem_range.mp hk
  have hfs := congrArg (fun x : FnId × ℕ × ℕ => x.2.2) (laidOutG_info n hos hi hk')
  simp only [Compiler.infoOf] at hfs
  have hget : ((List.range p.length).map (laidOutG n os H)).getD k default = laidOutG n os H k := by
    rw [List.getD_eq_getElem _ _ (by simpa using hk'), List.getElem_map, List.getElem_range]
  have hcode : (laidOutG n os H k).code = (H k).code := by
    unfold laidOutG
    split <;> simp_all
  rw [laidOutG_sizes n hlen hos hi, hget, hfs, hcode]

end Gen

/-! ## The guest -/

/-- The names, lengths and frame sizes of the emitted functions of a chain. -/
theorem chainOut_info {l : Layout} : ∀ (placed : List Placed) (tfs : List TracedFn) (os : List FnOut) (frs : List ℕ)
    (cfs : List CompiledFunction) (pc : ℕ), ChainOut l pc placed tfs os frs cfs →
    ∀ (j : ℕ) (pf : Placed), placed[j]? = some pf → Compiler.infoOf (emitFn pf.fn).1 =
      ((tfs.getD j default).core.id, (os.getD j default).size, (os.getD j default).frame)
  | [], _, _, _, _, _, _, _, _, hj => by simp at hj
  | pf :: pfs, tf :: tfs, o :: os, fr :: frs, cf :: cfs, _, ⟨h, hrest⟩, j, pf', hj => by
      cases j with
      | zero =>
          obtain rfl : pf = pf' := by simpa using hj
          obtain ⟨-, hid, hframe, hsize, -⟩ := h
          simp only [Compiler.infoOf, hsize, List.getD_cons_zero, ← hid, ← hframe]
      | succ j => exact chainOut_info pfs tfs os frs cfs _ hrest j pf' (by simpa using hj)

/-- The emissions of the guest's functions are the statement's. -/
theorem guest_chain : ChainOut layG (tablesEnd outsG).len guestPlaced guestTraced outsG
    (framesOf (tablesEnd outsG).len outsG) Data.functions.tail := by
  have hw := List.all_eq_true.mp functions_wellChunked
  have hmem : ∀ x ∈ GuestPlaced.xsG, x.cf ∈ Data.functions.tail := fun x hx => by
    rw [← GuestPlaced.xsG_cf]
    exact List.mem_map_of_mem hx
  rw [guestPlaced, ← GuestPlaced.xsG_pf, ← GuestPlaced.xsG_cf]
  exact chainOut_of_emitted _ _ _ _ _ GuestPlaced.xsG_heads GuestPlaced.xsG_fills GuestPlaced.xsG_ok
    (fun x hx => hw _ (List.mem_of_mem_tail (hmem x hx)))
    fun x hx => Nat.le_of_ble_eq_true (List.all_eq_true.mp GuestPlaced.functions_pos _ (hmem x hx))

/-- **Entry `j` emitted**: its name, length and frame size. -/
theorem emit_info {j : ℕ} (hj : j < guestTraced.length) :
    Compiler.infoOf (emitFn (placedG j).fn).1 =
      ((guestTraced.getD j default).core.id, (outsG.getD j default).size, (outsG.getD j default).frame) :=
  chainOut_info _ _ _ _ _ _ guest_chain j _ (guestPlaced_get hj)

/-- **The hinted entries** have the names, lengths and frame sizes of the emitted ones. -/
theorem guest_infoOk : InfoOk guestTraced outsG hintedG := by
  intro j hj
  have hk := hintedAt_ops (placedG j).fn (hintsG j)
  rw [← emit_info hj]
  simp only [opsKey, Prod.mk.injEq] at hk
  simp only [Compiler.infoOf, hintedG, hk.1, hk.2.2, ← Array.size_map (f := LInstr.op), hk.2.1]

theorem slotsG_len : slotsG.size = (tablesEnd outsG).len := by
  rw [← slotsOfOuts_eq]
  simp [slotsOfOuts, slotsFrom]

theorem outsG_ne : outsG ≠ [] := by
  intro h
  have := outs_length
  rw [h, GuestPiece.guestTraced_length] at this
  cases this

theorem guest_pos : 0 < guestTraced.length := by
  have := GuestPiece.guestTraced_length
  omega

/-- **The guest's layout has the pieces' frame sizes.** -/
theorem guest_frame :
    (layout (withTables guestHinted slotsG).1 (withTables guestHinted slotsG).2).1.frame = layG.frame := by
  rw [guestHinted, layout_frame_gen slotsG guest_pos slotsG_len slots_ne outs_length outsG_ne
    guest_infoOk, layG_eq]

theorem flatten_map_cons_nil {α β : Type} {f : α → List β} {a : α} {as : List α} (h : f a = []) :
    ((a :: as).map f).flatten = (as.map f).flatten := by
  rw [List.map_cons, List.flatten_cons, h, List.nil_append]

theorem guestAssembled_eq :
    guestAssembled = assembleAt (layout (withTables guestHinted slotsG).1 (withTables guestHinted slotsG).2).1
      (layout (withTables guestHinted slotsG).1 (withTables guestHinted slotsG).2).2
      (withTables guestHinted slotsG).1 := assemble_def _ _

/-- **`main`'s frame** in the guest's assembled program is the advice's. -/
theorem guestAssembled_mainFrame (hm : layG.frame.getD 1 0 = Data.adviceMainFrame) :
    guestAssembled.mainFrame = Data.adviceMainFrame := by
  rw [guestAssembled_eq, assembleAt_eq]
  dsimp only
  rw [guest_frame, hm]

set_option linter.concreteInstances false in
/-- **The hints of the guest's assembled program are the advice's.** -/
theorem guestAssembled_hints [GuestChecks] (h0 : (Data.adviceFns.getD 0 default).2.2.isEmpty = true)
    (hlen : Data.adviceFns.length = guestTraced.length + 1) :
    guestAssembled.hints.toList.map (fun q => (q.1, q.2.map Complete.execHint)) = Data.adviceHints := by
  have hse : slotsG.isEmpty = false := by
    rw [Array.isEmpty_eq_false_iff, ← Array.size_pos_iff, slotsG_len]
    exact Nat.pos_of_ne_zero slots_ne
  rw [guestAssembled_eq, assembleAt_hints, hintsFrom_frame guest_frame, guestHinted,
    withTables_gen slotsG guest_pos hse outsG_ne guest_infoOk, hintsFrom,
    fnHints_of_nil _ (jtFn_hints _ _), List.nil_append, Nat.zero_add]
  rw [jtFn_size, hints_gen layG slotsG.size outs_length outsG_ne guest_infoOk, slotsG_len,
    List.map_flatten, List.map_map, Data.adviceHints]
  obtain ⟨a, as, ha⟩ : ∃ a as, Data.adviceFns = a :: as := by
    cases h : Data.adviceFns with
    | nil => rw [h, List.length_nil] at hlen; exact absurd hlen.symm (Nat.add_one_ne_zero _)
    | cons a as => exact ⟨a, as, rfl⟩
  rw [ha] at hlen h0 ⊢
  rw [List.getD_cons_zero, List.isEmpty_iff] at h0
  rw [flatten_map_cons_nil (f := fun x : ℕ × ℕ × List (ℕ × List EHint) => x.2.2) h0]
  rw [List.length_cons, Nat.add_right_cancel_iff] at hlen
  refine congrArg List.flatten ?_
  apply List.ext_getElem
  · simp [hlen]
  · intro k h1 h2
    have hk : k < guestTraced.length := by simpa using h1
    simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
    have hE := (hintsG_spec hk).1.fnHints
    rw [ha, List.getD_cons_succ, List.getD_eq_getElem _ _ (by omega)] at hE
    exact hE

end
end LeanVM.Guest.Compiled.Cpl
