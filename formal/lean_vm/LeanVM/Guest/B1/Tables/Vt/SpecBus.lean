/-
  LeanVM.Guest.B1.Tables.Vt.SpecBus

  The specification's bus after the GKR walk (`busRest`) as a run: it reads the four framework
  words and returns the bus result `vtBus`.
-/

module

public import LeanVM.Guest.B1.Tables.InterfaceP
public import LeanVM.Protocol.EndToEnd.Complete.Table
import LeanVM.Guest.B1.Common.Run

/-!
# Runs of the table loop

* `vt_runsTo_const`: a program that leaves every state as it is and returns `a` runs to `a`,
  reading nothing (the check of the bytecode's value, `BytecodeAt`);
* `vt_runsTo_readCols`: `readTableEvaluations`' loop reads the sent evaluations, the others the
  row index at the point;
* `vt_runsTo_tableTerms`: `tableTerms` over tables with their evaluations reads the sent ones in
  turn (`sentOf`) and returns `termsPure`'s terminal value and claims.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Complete (termsPure sentVals sentOf RowOk)

@[expose] public section

/-- A program that keeps every state and returns `a`. -/
theorem vt_runsTo_const {α : Type} {p : VerifierProgram α} {a : α} (h : ∀ st, runId p st = some
    (a, st))
    (s : Fs) : RunsTo p s [] a s :=
  fun sp hs rest os roots ↦ ⟨sp, hs, by rw [List.nil_append]; exact h _⟩

theorem vt_absorbAll_append (s : Fs) (a b : List E) (t : ℕ) :
    s.absorbAll (a ++ b) t = (s.absorbAll a t).absorbAll b t := by
  simp [Fs.absorbAll, List.foldl_append]

/-- **Reading a table's evaluations as a run**: the sent ones are read, the others are the row
index at the point. -/
theorem vt_runsTo_readCols (op : ℕ) (pt : List E) :
    ∀ (cols : List ℕ) (ev : List E) (s : Fs), cols.length = ev.length →
      (∀ c x, (c, x) ∈ cols.zip ev → sent op c = false → x = indexMle pt) →
      RunsTo (cols.mapM fun c ↦ if sent op c then VerifierProgram.readScalar else pure (indexMle pt))
        s (sentVals op cols ev) ev (s.absorbAll (sentVals op cols ev) dsObserve)
  | [], [], s, _, _ => runsTo_ret ([] : List E) s
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | c :: cols, x :: ev, s, hl, hi => by
    rw [List.mapM_cons]
    by_cases hs : sent op c
    · have ih := vt_runsTo_readCols op pt cols ev (s.absorb x dsObserve) (by simpa using hl)
        fun c' x' hm hs' ↦ hi c' x' (by simp [hm]) hs'
      simp only [sentVals, hs, ↓reduceIte]
      have h := RunsTo.bind (f := fun a ↦ (cols.mapM fun c ↦ if sent op c then
          VerifierProgram.readScalar else pure (indexMle pt)) >>= fun as ↦ pure (a :: as))
        (runsTo_readE s x) (RunsTo.bind (f := fun as ↦ pure (x :: as)) ih (runsTo_ret (x :: ev) _))
      simpa [Fs.absorbAll_cons] using h
    · have hx : x = indexMle pt := hi c x (by simp) (by simpa using hs)
      have ih := vt_runsTo_readCols op pt cols ev s (by simpa using hl)
        fun c' x' hm hs' ↦ hi c' x' (by simp [hm]) hs'
      simp only [sentVals, hs, Bool.false_eq_true, ↓reduceIte]
      subst hx
      have h := RunsTo.bind (f := fun a ↦ (cols.mapM fun c ↦ if sent op c then
          VerifierProgram.readScalar else pure (indexMle pt)) >>= fun as ↦ pure (a :: as))
        (runsTo_ret (indexMle pt) s)
        (RunsTo.bind (f := fun as ↦ pure (indexMle pt :: as)) ih (runsTo_ret (indexMle pt :: ev) _))
      simpa using h

/-- **The table loop as a run**: each table's sent evaluations read in turn (`sentOf`). -/
theorem vt_runsTo_tableTerms (cp fp point : List E) :
    ∀ (pairs : List ((Table × ℕ × List Form × E) × List E)) (cursor : ℕ) (final : E)
      (claims : List ColumnClaim) (s : Fs), (∀ p ∈ pairs, RowOk point p) →
      RunsTo (tableTermsClaims cp fp point (pairs.map (·.1)) cursor final claims) s
        (pairs.flatMap sentOf) (termsPure cp fp point pairs cursor final claims)
        (s.absorbAll (pairs.flatMap sentOf) dsObserve)
  | [], cursor, final, claims, s, _ => by
    simp only [List.map_nil, tableTermsClaims, List.flatMap_nil, termsPure]
    exact runsTo_ret _ _
  | ((table, height, forms, weight), ev) :: rest, cursor, final, claims, s, h => by
    obtain ⟨hev, hidx⟩ := h ((table, height, forms, weight), ev) (by simp)
    have ih := vt_runsTo_tableTerms cp fp point rest (cursor + table.nConstraints)
      (final + weight * (dot ((cp.drop cursor).take table.nConstraints) (table.constraints ev) +
        dot fp (forms.map (·.evaluate (ev.getD · 0)))))
      (claims ++ ev.zipIdx.map fun (value, column) ↦
        ⟨globalColumnBases.getD table.opcode 0 + column, point.take height, value⟩)
      (s.absorbAll (sentOf ((table, height, forms, weight), ev)) dsObserve)
      fun p hp ↦ h p (by simp [hp])
    have hr := vt_runsTo_readCols table.opcode (point.take height) (List.range table.width) ev s
      (by simp [hev]) hidx
    have hb := hr.bind (f := fun evaluations ↦ tableTermsClaims cp fp point (rest.map (·.1))
      (cursor + table.nConstraints)
      (final + weight * (dot ((cp.drop cursor).take table.nConstraints)
        (table.constraints evaluations) + dot fp (forms.map (·.evaluate (evaluations.getD · 0)))))
      (claims ++ evaluations.zipIdx.map fun (value, column) ↦
        ⟨globalColumnBases.getD table.opcode 0 + column, point.take height, value⟩)) ih
    simp only [List.map_cons, tableTermsClaims, List.flatMap_cons, termsPure]
    rw [vt_absorbAll_append]
    exact hb

end
end LeanVM.Guest.B1.Tables

/-!
# `busRest` as a run

`vtBus`: the bus result `busRest` returns for the framework words `memory`, `mf`, `bf`, the
bytecode's share and the slot sumcheck's point. `vt_busRest_run`: from any sponge `s`, `busRest`
reads the four words and the bytecode share's, and returns `vtBus`.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- The framework claims `busRest` returns. -/
def vtBusClaims (layout : Layout) (point memory : List E) (mf bf : E) : List ColumnClaim :=
  (List.zipWith (fun column value ↦ ⟨column, point.take layout.logMemory, value⟩)
    [memory0, memory1] memory) ++
  [⟨memoryFinalCounters, point.take layout.logMemory, mf⟩,
    ⟨bytecodeFinalCounters, point.take layout.logBytecode, bf⟩]

/-- The push side's fingerprints. -/
def vtFpPush (layout : Layout) (weights point memory : List E) (share : E) : List E :=
  fingerprints weights memory (point.take layout.logMemory) (point.take layout.logBytecode)
    share (Verifier.gpow 0) 1 1

/-- The pull side's fingerprints. -/
def vtFpPull (layout : Layout) (weights point memory : List E) (mf bf share : E) : List E :=
  fingerprints weights memory (point.take layout.logMemory) (point.take layout.logBytecode)
    share (Verifier.gpow (2 ^ layout.logBytecode - 1)) mf bf

/-- The forms and total after the push side. -/
def vtAcc0 (layout : Layout) (weights : List E) (beta : E) (point memory : List E) (share tv : E) :
    List (List Form) × E :=
  accumulateSide (tables.map fun _ ↦ [{}, {}, {}]) 0 layout.push
    (busLayout [0, layout.logMemory, layout.logBytecode] layout.push)
    (vtFpPush layout weights point memory share) weights beta point tv

/-- The forms and total after the pull side. -/
def vtAcc1 (layout : Layout) (weights : List E) (beta : E) (point memory : List E)
    (mf bf share tv0 tv1 : E) : List (List Form) × E :=
  accumulateSide (vtAcc0 layout weights beta point memory share tv0).1 1 layout.pull
    (busLayout [0, layout.logMemory, layout.logBytecode] layout.pull)
    (vtFpPull layout weights point memory mf bf share) weights beta point tv1

/-- The forms and total after the count side. -/
def vtAcc2 (layout : Layout) (weights : List E) (beta : E) (point memory : List E)
    (mf bf share tv0 tv1 tv2 : E) : List (List Form) × E :=
  accumulateSide (vtAcc1 layout weights beta point memory mf bf share tv0 tv1).1 2 layout.count
    (busLayout [] layout.count) [] [1] 0 point tv2

/-- **The bus result**, the bytecode's share `share`, the slot sumcheck's point `slots` and the
bytecode's value `bv` there. -/
def vtBus (layout : Layout) (weights : List E) (beta : E) (point treeValues memory : List E)
    (mf bf share : E) (slots : List E) (bv : E) : BusResult :=
  ⟨vtBusClaims layout point memory mf bf, point.take layout.logBytecode ++ slots, bv, point,
    (vtAcc2 layout weights beta point memory mf bf share (treeValues.getD 0 0)
      (treeValues.getD 1 0) (treeValues.getD 2 0)).1,
    [(vtAcc0 layout weights beta point memory share (treeValues.getD 0 0)).2,
      (vtAcc1 layout weights beta point memory mf bf share (treeValues.getD 0 0)
        (treeValues.getD 1 0)).2,
      (vtAcc2 layout weights beta point memory mf bf share (treeValues.getD 0 0)
        (treeValues.getD 1 0) (treeValues.getD 2 0)).2]⟩

/-- **`busRest` as a run**: the four framework words, then the bytecode share's run (`bcWords`,
to the share, the point and the value `bv`, which `ev` accepts). -/
theorem vt_busRest_run (ev : List K → List E → E → VerifierProgram Unit) (layout : Layout)
    (weights : List E) (beta : E) (point treeValues : List E) (memory : List E)
    (hm : memory.length = 2) (mf bf share bv : E) (slots bcWords : List E) (s s' : Fs)
    (hsh : RunsTo (bytecodeShare weights (point.take layout.logBytecode))
      (s.absorbAll (memory ++ [mf, bf]) dsObserve) bcWords
      (share, point.take layout.logBytecode ++ slots, bv) s')
    (hbv : BytecodeAt ev layout.bytecode (point.take layout.logBytecode ++ slots) bv) :
    RunsTo (busRest ev layout weights beta point treeValues) s (memory ++ [mf, bf] ++ bcWords)
      (vtBus layout weights beta point treeValues memory mf bf share slots bv) s' := by
  have h1 := runsTo_readN s memory
  rw [hm] at h1
  have h2 := runsTo_readE (s.absorbAll memory dsObserve) mf
  have h3 := runsTo_readE ((s.absorbAll memory dsObserve).absorb mf dsObserve) bf
  have hs : s.absorbAll (memory ++ [mf, bf]) dsObserve =
      ((s.absorbAll memory dsObserve).absorb mf dsObserve).absorb bf dsObserve := by
    simp [Fs.absorbAll, List.foldl_append]
  rw [hs] at hsh
  have h5 := vt_runsTo_const (p := ev layout.bytecode (point.take layout.logBytecode ++ slots) bv)
    hbv s'
  have h6 := runsTo_ret (vtBus layout weights beta point treeValues memory mf bf share slots bv) s'
  have hx : memory ++ [mf, bf] ++ bcWords = memory ++ ([mf] ++ ([bf] ++ (bcWords ++ ([] ++ [])))) := by
    simp
  rw [hx]
  unfold busRest
  exact h1.bind (h2.bind (h3.bind (hsh.bind (h5.bind h6))))

end
end LeanVM.Guest.B1.Tables
