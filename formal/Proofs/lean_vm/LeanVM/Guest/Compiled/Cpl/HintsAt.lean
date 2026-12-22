/-
  LeanVM.Guest.Compiled.Cpl.HintsAt

  The hints of the guest's placed functions, entry by entry, against the statement's advice.
-/

module

public import LeanVM.Guest.Compiled.Cpl.At
public import LeanVM.Compiler.Hoist
public import LeanVM.Compiler.Kernel.Hints
public import LeanVM.Compiler.Kernel.HintRes
public import LeanVM.Compiler.Complete.Checked
public import LeanVM.Compiler.Complete.ExecSpec
public import Spec.Data.AdviceHints

/-!
# The hints of the guest's entries

The executor runs each placed function with hints that come from the statement's advice, and the back end is free to
place them: it moves some `HeapBuf` reservations before a callee's frame. So the hints of an entry are given,
`H`, a list per instruction, and checked. `hintedAt pf H` is the emitted code of `pf` with these hints
(`hintedAt_ops`, `hintedAt_hintsAt`).

**The advice.** `assembleAt` lists each instruction's hints, resolved at the layout with the function's frame size, at
its pc (`fnHints`). Entry `j` starts at `pcOf j`, past the jump tables and the entries before it, with frame size
`frameOf j` (`main`'s holds the jump tables), at the pieces' layout `layG`. `HintsOk j pf H`: the hints `H` so
listed are those of function `j + 1` of the statement's advice (`Data.adviceFns`).

`sparseAre` tests it on the nonempty hint lists by position (`hintsSparse`). `HintsOk.of_body` gives it of the hints of
the placed statements, `HintsOk.of_list` of a list written out, which `spread` puts back at its positions.

`OffsetsAll`: the statement's functions (`Data.functions`) have every frame offset below `2^28` (`offsetsOkB`).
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

/-! ## The hints of an entry -/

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

theorem fnHints_sparse (l : Layout) (S pc : ℕ) : ∀ (is : List LInstr) (k : ℕ),
    fnHints l (pc + k) S is =
      (hintsSparse k (is.map (·.hints))).map fun q => (pc + q.1, q.2.map (resolveHint l S))
  | [], _ => rfl
  | i :: is, k => by
      rw [fnHints, List.map_cons, hintsSparse, show pc + k + 1 = pc + (k + 1) by omega,
        fnHints_sparse l S pc is (k + 1)]
      by_cases h : i.hints.isEmpty <;> simp [h]

/-- The emitted code of `pf` with the hints `H`, a list per instruction. -/
def hintedAt (pf : PFn) (H : List (List LHint)) : Lowered :=
  { (emitFn pf).1 with code := withHints (emitFn pf).1.code H.toArray }

theorem hintedAt_ops (pf : PFn) (H : List (List LHint)) : opsKey (hintedAt pf H) = opsKey (emitFn pf).1 := by
  simp only [opsKey, hintedAt, withHints_ops]

theorem hintedAt_hints {pf : PFn} {H : List (List LHint)} (h : H.length = blockSize pf.body) :
    (hintedAt pf H).code.map (·.hints) = H.toArray :=
  withHints_hints (by rw [List.size_toArray, h, emitFn_size])

theorem hintedAt_hintsAt {pf : PFn} {H : List (List LHint)} (h : H.length = blockSize pf.body) :
    (hintedAt pf H).hintsAt = fun p => H.getD p [] := by
  funext p
  have := congrArg (·[p]?) (hintedAt_hints h)
  simp only [Array.getElem?_map, List.getElem?_toArray] at this
  rw [Lowered.hintsAt, this, List.getD_eq_getElem?_getD]

/-- **The hints `H` of entry `j` placed as `pf`**: one list per instruction, and laid out they are the hints of
function `j + 1` of the statement's advice. -/
structure HintsOk (j : ℕ) (pf : PFn) (H : List (List LHint)) : Prop where
  length : H.length = blockSize pf.body
  advice : advOf ((hintsSparse 0 H).map fun q => (pcOf j + q.1, q.2.map (resolveHint layG (frameOf j)))) =
    (Data.adviceFns.getD (j + 1) default).2.2

/-- The advice of the code with these hints, as `assembleAt` lists it. -/
theorem HintsOk.fnHints {j : ℕ} {pf : PFn} {H : List (List LHint)} (h : HintsOk j pf H) :
    advOf (Cpl.fnHints layG (pcOf j) (frameOf j) (hintedAt pf H).code.toList) =
      (Data.adviceFns.getD (j + 1) default).2.2 := by
  have e : (hintedAt pf H).code.toList.map (·.hints) = H := by
    rw [← Array.toList_map, hintedAt_hints h.length]
  have hs := fnHints_sparse layG (frameOf j) (pcOf j) (hintedAt pf H).code.toList 0
  rw [Nat.add_zero, e] at hs
  rw [hs]
  exact h.advice

/-! ## The test -/

/-- Hints by pc, as the statement's advice lists them. -/
abbrev Adv := List (ℕ × List EHint)

/-- The hints `hs`, resolved, are `gs`. -/
def hintsAre (l : Layout) (fs : ℕ) : List LHint → List EHint → Bool
  | [], [] => true
  | h :: hs, g :: gs => hintEqB (Complete.execHint (resolveHintK l fs h)) g && hintsAre l fs hs gs
  | _, _ => false

theorem hintsAre_spec {l : Layout} {fs : ℕ} : ∀ {hs : List LHint} {gs : List EHint}, hintsAre l fs hs gs = true →
    gs = hs.map fun h => Complete.execHint (resolveHint l fs h)
  | [], [], _ => rfl
  | h :: hs, g :: gs, hw => by
      simp only [hintsAre, resolveHintK_eq, Bool.and_eq_true] at hw
      rw [List.map_cons, hintEqB_eq hw.1, hintsAre_spec hw.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [hintsAre] at h

/-- The hints `hs` by position of a function at `pc`, resolved at the layout `l` with the frame size `fs`, are the
advice `A`. -/
def sparseAre (l : Layout) (fs pc : ℕ) : List (ℕ × List LHint) → Adv → Bool
  | [], [] => true
  | (i, h) :: hs, (q, gs) :: A => Nat.beq (Nat.add pc i) q && (hintsAre l fs h gs && sparseAre l fs pc hs A)
  | _, _ => false

theorem sparseAre_spec {l : Layout} {fs pc : ℕ} : ∀ {hs : List (ℕ × List LHint)} {A : Adv},
    sparseAre l fs pc hs A = true → advOf (hs.map fun q => (pc + q.1, q.2.map (resolveHint l fs))) = A
  | [], [], _ => rfl
  | (i, h) :: hs, (q, gs) :: A, hw => by
      simp only [sparseAre, Bool.and_eq_true] at hw
      obtain ⟨h1, h2, h3⟩ := hw
      obtain rfl := Nat.eq_of_beq_eq_true h1
      obtain rfl := hintsAre_spec h2
      rw [← sparseAre_spec h3]
      simp [advOf, Function.comp_def]
  | [], _ :: _, h | _ :: _, [], h => by simp [sparseAre] at h

/-- The hint lists `hs` by position as the lists of the `n` instructions from `i`. -/
def spread : ℕ → ℕ → List (ℕ × List LHint) → List (List LHint)
  | 0, _, _ => []
  | n + 1, i, [] => [] :: spread n (i + 1) []
  | n + 1, i, q :: hs => if q.1 = i then q.2 :: spread n (i + 1) hs else [] :: spread n (i + 1) (q :: hs)

theorem spread_length : ∀ (n i : ℕ) (hs : List (ℕ × List LHint)), (spread n i hs).length = n
  | 0, _, _ => rfl
  | n + 1, i, [] => by rw [spread, List.length_cons, spread_length n]
  | n + 1, i, q :: hs => by rw [spread]; split <;> rw [List.length_cons, spread_length n]

/-- **The hints `hs` by position are right for entry `j` placed as `pf`.** -/
def SparseOk (j : ℕ) (pf : PFn) (hs : List (ℕ × List LHint)) : Prop := ∃ H, HintsOk j pf H ∧ hintsSparse 0 H = hs

theorem SparseOk.of {j pc fs : ℕ} {pf : PFn} {hs : List (ℕ × List LHint)} {H : List (List LHint)}
    (hH : hintsSparse 0 H = hs) (hl : H.length = blockSize pf.body) (hpc : pcOf j = pc) (hfs : frameOf j = fs)
    (h : sparseAre layG fs pc hs (Data.adviceFns.getD (j + 1) default).2.2 = true) : SparseOk j pf hs :=
  ⟨H, ⟨hl, by rw [hH, hpc, hfs]; exact sparseAre_spec h⟩, hH⟩

/-- The hints of a placed function where its statements have them. -/
theorem SparseOk.of_body {j pc fs : ℕ} {pf : PFn} {hs : List (ℕ × List LHint)}
    (hH : hintsSparse 0 (blockHints pf.body) = hs) (hpc : pcOf j = pc) (hfs : frameOf j = fs)
    (h : sparseAre layG fs pc hs (Data.adviceFns.getD (j + 1) default).2.2 = true) : SparseOk j pf hs :=
  .of hH (blockHints_length _) hpc hfs h

/-- The hints `hs` written out: nonempty lists at ascending positions of the code. -/
theorem SparseOk.of_list {j pc fs : ℕ} {pf : PFn} {hs : List (ℕ × List LHint)}
    (hH : hintsSparse 0 (spread (blockSize pf.body) 0 hs) = hs) (hpc : pcOf j = pc) (hfs : frameOf j = fs)
    (h : sparseAre layG fs pc hs (Data.adviceFns.getD (j + 1) default).2.2 = true) : SparseOk j pf hs :=
  .of hH (spread_length _ _ _) hpc hfs h

/-! ## Frame offsets -/

/-- Every frame offset of the statement's functions is below `2^28`. -/
def OffsetsAll : Prop := Data.functions.all (fun cf => cf.chunks.all (·.all offsetsOkB)) = true

end
end LeanVM.Guest.Compiled.Cpl
