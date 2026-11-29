/-
  LeanVM.Guest.Compiled.Cpl.HoistAt

  The per-function test the kernel evaluates for the guest's pipeline `compileTraced`: each entry's
  `HeapBuf` reservations hoisted (`hoistFnK`), its witness streams' names checked and its hints,
  resolved, compared with the statement's advice; and the frame offsets of the statement's
  functions checked.
-/

module

public import LeanVM.Guest.Compiled.Cpl.At
public import LeanVM.Compiler.Kernel.Hoist
public import LeanVM.Compiler.Kernel.Hints
public import LeanVM.Compiler.Compile
public import LeanVM.Compiler.Complete.ExecSpec
public import Statement.Data.AdviceHints

/-!
# The hoisting of the guest's entries

`compileTraced` runs on the placed functions what `lowerProgram` does not: the hoisting of the
`HeapBuf` reservations (`hoistFns`, each function's argument cells from the signature table
`sigsG`), the witness streams' names (`checkStreams`) and the frame offsets of the assembled code
(`checkCode`). `entryOk j pf` hoists `pf` by `hoistFnK` (which is `hoistFn`, `hoistFnK_eq`), checks
its streams' names and compares its hints with the statement's advice of function `j + 1`
(`adviceOk`); `hoistOkAt j` places entry `j` (`placedAt`) and tests it. `hoistedOf pf` is the
hoisted function.

**The advice.** `assembleAt` lists each instruction's hints, resolved at the layout with the
function's frame size, at its pc (`fnHints`). Entry `j` starts at `pcOf j`, past the jump tables
and the entries before it, with frame size `frameOf j` (`main`'s holds the jump tables), at the
pieces' layout `layG`; `adviceOk j l` compares the executor's hints of `l` so listed with the hints
of function `j + 1` of the statement's advice (`Data.adviceFns`), by `hintsEqB`, which implies
equality (`hintsEqB_eq`).

`offsetsIn a n`: functions `a` to `a + n - 1` of the statement's table (`Data.functions`) have every
frame offset below `2^28` (`offsetsOkB`).

`Cpl/Pipeline.lean` composes the tests into `compileTraced guestTraced = .ok guestAssembled`.
-/

namespace LeanVM.Guest.Compiled.Cpl

open LeanVM.Compiler LeanVM.Core GuestPiece

@[expose] public section

/-- The executor's hints. -/
abbrev EHint := LeanVM.Prover.Exec.Hint

/-- The executor's runs of cells. -/
abbrev EBits := LeanVM.Prover.Exec.BitsDest

/-! ## Equality of the executor's hints, as a test -/

/-- Equality of two `BitsDest`s. -/
def bitsEqB : EBits → EBits → Bool
  | .stack a, .stack b => a == b
  | .heap a, .heap b => a == b
  | _, _ => false

theorem bitsEqB_iff {a b : EBits} : bitsEqB a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [bitsEqB]

/-- Equality of two executor's hints. -/
def hintEqB : EHint → EHint → Bool
  | .frameAddress a, .frameAddress b => a == b
  | .allocFrames a1 a2 a3 a4 a5, .allocFrames b1 b2 b3 b4 b5 =>
      a1 == b1 && a2 == b2 && a3 == b3 && decide (a4 = b4) && a5 == b5
  | .alloc a1 a2, .alloc b1 b2 => a1 == b1 && a2 == b2
  | .allocDyn a1 a2, .allocDyn b1 b2 => a1 == b1 && a2 == b2
  | .allocArm a1 a2 a3, .allocArm b1 b2 b3 => a1 == b1 && a2 == b2 && a3 == b3
  | .cellAddress a1 a2, .cellAddress b1 b2 => a1 == b1 && a2 == b2
  | .witnessStack a1 a2 a3, .witnessStack b1 b2 b3 => a1 == b1 && a2 == b2 && a3 == b3
  | .witnessHeap a1 a2 a3 a4, .witnessHeap b1 b2 b3 b4 => a1 == b1 && a2 == b2 && a3 == b3 && a4 == b4
  | .log2Ceil a1 a2 a3 a4, .log2Ceil b1 b2 b3 b4 => bitsEqB a1 b1 && a2 == b2 && a3 == b3 && a4 == b4
  | .bitDecompose a1 a2 a3, .bitDecompose b1 b2 b3 => a1 == b1 && bitsEqB a2 b2 && a3 == b3
  | .bitDecomposeExp a1 a2 a3, .bitDecomposeExp b1 b2 b3 => a1 == b1 && bitsEqB a2 b2 && a3 == b3
  | .digitDecomposeExp a1 a2 a3 a4 a5 a6 a7, .digitDecomposeExp b1 b2 b3 b4 b5 b6 b7 =>
      a1 == b1 && bitsEqB a2 b2 && a3 == b3 && a4 == b4 && a5 == b5 && a6 == b6 && a7 == b7
  | .windowsExp a1 a2 a3 a4 a5 a6, .windowsExp b1 b2 b3 b4 b5 b6 =>
      a1 == b1 && bitsEqB a2 b2 && a3 == b3 && a4 == b4 && a5 == b5 && a6 == b6
  | .fieldLimbs a1 a2 a3, .fieldLimbs b1 b2 b3 => a1 == b1 && a2 == b2 && a3 == b3
  | .inverse a1 a2, .inverse b1 b2 => a1 == b1 && a2 == b2
  | _, _ => false

theorem hintEqB_eq {a b : EHint} (h : hintEqB a b = true) : a = b := by
  cases a <;> cases b <;> simp_all [hintEqB, bitsEqB_iff]

/-- Equality of two lists of hints by pc. -/
def hintsEqB : List (ℕ × List EHint) → List (ℕ × List EHint) → Bool
  | [], [] => true
  | (p, hs) :: as, (q, gs) :: bs => p == q && hsEqB hs gs && hintsEqB as bs
  | _, _ => false
where
  hsEqB : List EHint → List EHint → Bool
    | [], [] => true
    | a :: as, b :: bs => hintEqB a b && hsEqB as bs
    | _, _ => false

theorem hsEqB_eq : ∀ {as bs : List EHint}, hintsEqB.hsEqB as bs = true → as = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
      simp only [hintsEqB.hsEqB, Bool.and_eq_true] at h
      rw [hintEqB_eq h.1, hsEqB_eq h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [hintsEqB.hsEqB] at h

theorem hintsEqB_eq : ∀ {as bs : List (ℕ × List EHint)}, hintsEqB as bs = true → as = bs
  | [], [], _ => rfl
  | (p, hs) :: as, (q, gs) :: bs, h => by
      simp only [hintsEqB, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1, hsEqB_eq h.1.2, hintsEqB_eq h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [hintsEqB] at h

/-! ## The test of an entry -/

/-- The argument cells `hoistFns` gives a placed function: its signature's in `sigsG`. -/
noncomputable def hoistArg (pf : PFn) : ℕ := ((sigsG[pf.name]?).map (·.1)).getD 0

/-- Every witness stream the function's hints pop has a name `streamNameOk` accepts (in its kernel
form `streamNameOkK`, `streamNameOkK_eq`). -/
def streamsOkL (l : Lowered) : Bool :=
  (l.code.toList.flatMap fun ins => ins.hints.flatMap streamsOf).all streamNameOkK

/-- The hints by pc of instructions `is` from pc `pc`, resolved at the layout `l` with frame size
`fs`, as `assembleAt` lists them. -/
def fnHints (l : Layout) (pc fs : ℕ) : List LInstr → List (ℕ × List RHint)
  | [] => []
  | ins :: is =>
      (if ins.hints.isEmpty then [] else [(pc, ins.hints.map (resolveHint l fs))]) ++
        fnHints l (pc + 1) fs is

/-- The executor's hints of hints by pc. -/
def advOf (hs : List (ℕ × List RHint)) : List (ℕ × List EHint) :=
  hs.map fun q => (q.1, q.2.map Complete.execHint)

/-- Where entry `j` starts: past the jump tables and the entries before it. -/
noncomputable def pcOf (j : ℕ) : ℕ := (tablesEnd outsG).len + ((outsG.take j).map (·.size)).sum

/-- The frame size entry `j` is resolved with (`main`'s holds the jump tables). -/
noncomputable def frameOf (j : ℕ) : ℕ := (framesOf (tablesEnd outsG).len outsG).getD j 0

/-- **The advice of entry `j`**: the executor's hints of `l`, laid out as entry `j`, are those of
function `j + 1` of the statement's advice. -/
noncomputable def adviceOk (j : ℕ) (l : Lowered) : Bool :=
  hintsEqB (advOf (fnHints layG (pcOf j) (frameOf j) l.code.toList)) (Data.adviceFns.getD (j + 1) default).2.2

/-- **The test of entry `j` placed as `pf`**: hoisting succeeds, and the hoisted function's
witness streams have names `streamNameOk` accepts and its hints are the statement's advice. -/
noncomputable def entryOk (j : ℕ) (pf : PFn) : Bool :=
  match hoistFnK (hoistArg pf) pf with
  | .ok l => streamsOkL l && adviceOk j l
  | .error _ => false

/-- **The test of entry `i`**, placed. -/
noncomputable def hoistOkAt (i : ℕ) : Bool := (placedAt i).any fun pf => entryOk i pf.fn

/-- The hoisted function, if hoisting succeeds. -/
noncomputable def hoistedOf (pf : PFn) : Lowered :=
  match hoistFnK (hoistArg pf) pf with
  | .ok l => l
  | .error _ => default

/-- Every entry passes the test. -/
def HoistAll : Prop := ∀ i < guestTraced.length, hoistOkAt i = true

theorem entryOk_spec {j : ℕ} {pf : PFn} (h : entryOk j pf = true) :
    hoistFn (hoistArg pf) pf = .ok (hoistedOf pf) ∧ streamsOkL (hoistedOf pf) = true ∧
      advOf (fnHints layG (pcOf j) (frameOf j) (hoistedOf pf).code.toList) =
        (Data.adviceFns.getD (j + 1) default).2.2 := by
  unfold entryOk at h
  unfold hoistedOf
  rw [← hoistFnK_eq]
  split at h
  · next l hl =>
    rw [hl]
    simp only [Bool.and_eq_true] at h
    exact ⟨rfl, h.1, hintsEqB_eq h.2⟩
  · cases h

/-! ## Frame offsets -/

/-- Every frame offset of functions `a` to `a + n - 1` of the statement's table is below `2^28`. -/
noncomputable def offsetsIn (a n : ℕ) : Bool :=
  ((Data.functions.drop a).take n).all fun cf => cf.chunks.all (·.all offsetsOkB)

/-- Every frame offset of the statement's functions is below `2^28`. -/
def OffsetsAll : Prop := Data.functions.all (fun cf => cf.chunks.all (·.all offsetsOkB)) = true

/-- **The offsets by runs of functions.** -/
theorem offsetsIn_step {a n b m k : ℕ} (h₁ : offsetsIn a n = true) (hb : a + n = b)
    (h₂ : offsetsIn b m = true) (hk : n + m = k) : offsetsIn a k = true := by
  subst hb hk
  unfold offsetsIn at *
  rw [← List.take_append_drop n ((Data.functions.drop a).take (n + m)), List.all_append,
    List.take_take, Nat.min_eq_left (Nat.le_add_right n m), h₁, List.drop_take, List.drop_drop,
    Nat.add_sub_cancel_left, h₂]
  rfl

theorem offsetsAll_of {n : ℕ} (h : offsetsIn 0 n = true) (hn : Data.functions.length ≤ n) :
    OffsetsAll := by
  unfold offsetsIn at h
  rw [List.drop_zero, List.take_of_length_le hn] at h
  exact h

end
end LeanVM.Guest.Compiled.Cpl
