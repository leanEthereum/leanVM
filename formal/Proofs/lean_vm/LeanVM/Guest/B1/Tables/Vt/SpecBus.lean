/-
  LeanVM.Guest.B1.Tables.Vt.SpecBus

  The specification's bus after the GKR walk (`busRest`) as a run: it reads the five framework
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
* `vt_runsTo_tableTerms`: `tableTerms` over tables with their evaluations reads them in turn and
  returns `termsPure`'s terminal value and claims.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Complete (termsPure)

@[expose] public section

/-- A program that keeps every state and returns `a`. -/
theorem vt_runsTo_const {α : Type} {p : VerifierProgram α} {a : α} (h : ∀ st, runId p st = some
    (a, st))
    (s : Fs) : RunsTo p s [] a s :=
  fun sp hs rest os roots ↦ ⟨sp, hs, by rw [List.nil_append]; exact h _⟩

theorem vt_absorbAll_append (s : Fs) (a b : List E) (t : ℕ) :
    s.absorbAll (a ++ b) t = (s.absorbAll a t).absorbAll b t := by
  simp [Fs.absorbAll, List.foldl_append]

/-- **The table loop as a run**: each table's evaluations read in turn. -/
theorem vt_runsTo_tableTerms (fp point : List E) :
    ∀ (pairs : List ((Table × ℕ × List Form × E) × List E)) (final : E)
      (claims : List ColumnClaim) (s : Fs), (∀ p ∈ pairs, p.2.length = p.1.1.width) →
      RunsTo (tableTermsClaims fp point (pairs.map (·.1)) final claims) s
        (pairs.flatMap (·.2)) (termsPure fp point pairs final claims)
        (s.absorbAll (pairs.flatMap (·.2)) dsObserve)
  | [], final, claims, s, _ => by
    simp only [List.map_nil, tableTermsClaims, List.flatMap_nil, termsPure]
    exact runsTo_ret _ _
  | ((table, height, forms, weight), ev) :: rest, final, claims, s, h => by
    have hev : ev.length = table.width := h ((table, height, forms, weight), ev) (by simp)
    have ih := vt_runsTo_tableTerms fp point rest
      (final + weight * dot fp (forms.map (·.evaluate (ev.getD · 0))))
      (claims ++ ev.zipIdx.map fun (value, column) ↦
        ⟨globalColumnBases.getD table.opcode 0 + column, point.take height, value⟩)
      (s.absorbAll ev dsObserve) fun p hp ↦ h p (by simp [hp])
    have hr := runsTo_readN s ev
    rw [hev] at hr
    simp only [List.map_cons, tableTermsClaims, List.flatMap_cons, termsPure]
    rw [vt_absorbAll_append]
    exact hr.bind ih

end
end LeanVM.Guest.B1.Tables

/-!
# `busRest` as a run

`vtBus`: the bus result `busRest` returns for the framework words `memory`, `mf`, `bf`, the slot
point and the bytecode's value there. `vt_busRest_run`: from any sponge `s`, `busRest` reads the
five words and the value, and returns `vtBus`.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- The framework claims `busRest` returns. -/
def vtBusClaims (layout : Layout) (point memory : List E) (mf bf : E) : List ColumnClaim :=
  (List.zipWith (fun column value ↦ ⟨column, point.take layout.logMemory, value⟩)
    [memory0, memory1, memory2] memory) ++
  [⟨memoryFinalCounters, point.take layout.logMemory, mf⟩,
    ⟨bytecodeFinalCounters, point.take layout.logBytecode, bf⟩]

/-- The public input's limbs in its block's leaf: the line through the two halves' limbs at the
point's first coordinate. -/
def vtInput (pi : Digest256) (point : List E) : List E :=
  ([0, 1, 2] : List (Fin 3)).map fun limb ↦
    (1 + point.headD 0) * ofK ((digestHalves pi).1.limb limb) +
      point.headD 0 * ofK ((digestHalves pi).2.limb limb)

/-- The push side's fingerprints. -/
def vtFpPush (layout : Layout) (weights point input memory : List E) (share : E) : List E :=
  fingerprints weights input (point.take 1) memory (point.take layout.logMemory) (point.take layout.logBytecode)
    share (Verifier.gpow 0) (Verifier.gpow 1) 1 1

/-- The pull side's fingerprints. -/
def vtFpPull (layout : Layout) (weights point input memory : List E) (mf bf share : E) : List E :=
  fingerprints weights input (point.take 1) memory (point.take layout.logMemory) (point.take layout.logBytecode)
    share (Verifier.gpow (2 ^ layout.logBytecode - 1)) 1 mf bf

/-- The forms and total after the push side. -/
def vtAcc0 (layout : Layout) (weights : List E) (beta : E) (point input memory : List E) (share tv : E) :
    List (List Form) × E :=
  accumulateSide (tables.map fun _ ↦ [{}, {}, {}]) 0 layout.push
    (busLayout [0, 1, layout.logMemory, layout.logBytecode] layout.push)
    (vtFpPush layout weights point input memory share) weights beta point tv

/-- The forms and total after the pull side. -/
def vtAcc1 (layout : Layout) (weights : List E) (beta : E) (point input memory : List E)
    (mf bf share tv0 tv1 : E) : List (List Form) × E :=
  accumulateSide (vtAcc0 layout weights beta point input memory share tv0).1 1 layout.pull
    (busLayout [0, 1, layout.logMemory, layout.logBytecode] layout.pull)
    (vtFpPull layout weights point input memory mf bf share) weights beta point tv1

/-- The forms and total after the count side. -/
def vtAcc2 (layout : Layout) (weights : List E) (beta : E) (point input memory : List E)
    (mf bf share tv0 tv1 tv2 : E) : List (List Form) × E :=
  accumulateSide (vtAcc1 layout weights beta point input memory mf bf share tv0 tv1).1 2 layout.count
    (busLayout [] layout.count) [] [1] 0 point tv2

/-- **The bus result**, the slot weights `weights`, the slot point `slots` and the bytecode's
value `bv` there, which is also its share of a leaf. -/
def vtBus (layout : Layout) (weights : List E) (beta : E) (point treeValues input memory : List E)
    (mf bf : E) (slots : List E) (bv : E) : BusResult :=
  ⟨vtBusClaims layout point memory mf bf, point.take layout.logBytecode ++ slots, bv, point,
    (vtAcc2 layout weights beta point input memory mf bf bv (treeValues.getD 0 0)
      (treeValues.getD 1 0) (treeValues.getD 2 0)).1,
    [(vtAcc0 layout weights beta point input memory bv (treeValues.getD 0 0)).2,
      (vtAcc1 layout weights beta point input memory mf bf bv (treeValues.getD 0 0)
        (treeValues.getD 1 0)).2,
      (vtAcc2 layout weights beta point input memory mf bf bv (treeValues.getD 0 0)
        (treeValues.getD 1 0) (treeValues.getD 2 0)).2]⟩

/-- **`busRest` as a run**: the five framework words and the bytecode's value `bv`, which `ev`
accepts at the slot point `slots`. -/
theorem vt_busRest_run (ev : List K → List E → E → VerifierProgram Unit) (layout : Layout)
    (pi : Digest256) (slots : List E) (beta : E) (point treeValues : List E) (memory : List E)
    (hm : memory.length = 3) (mf bf bv : E) (s : Fs)
    (hbv : BytecodeAt ev layout.bytecode (point.take layout.logBytecode ++ slots) bv) :
    RunsTo (busRest ev layout pi slots beta point treeValues) s (memory ++ [mf, bf, bv])
      (vtBus layout (eqKernel slots) beta point treeValues (vtInput pi point) memory mf bf slots bv)
      (s.absorbAll (memory ++ [mf, bf, bv]) dsObserve) := by
  have h1 := runsTo_readN s memory
  rw [hm] at h1
  have h2 := runsTo_readE (s.absorbAll memory dsObserve) mf
  have h3 := runsTo_readE ((s.absorbAll memory dsObserve).absorb mf dsObserve) bf
  have h4 := runsTo_readE (((s.absorbAll memory dsObserve).absorb mf dsObserve).absorb bf dsObserve)
    bv
  have hs : s.absorbAll (memory ++ [mf, bf, bv]) dsObserve =
      (((s.absorbAll memory dsObserve).absorb mf dsObserve).absorb bf dsObserve).absorb bv
        dsObserve := by
    simp [Fs.absorbAll, List.foldl_append]
  rw [hs]
  have h5 := vt_runsTo_const (p := ev layout.bytecode (point.take layout.logBytecode ++ slots) bv)
    hbv ((((s.absorbAll memory dsObserve).absorb mf dsObserve).absorb bf dsObserve).absorb bv
      dsObserve)
  have h6 := runsTo_ret (vtBus layout (eqKernel slots) beta point treeValues (vtInput pi point) memory mf bf slots bv)
    ((((s.absorbAll memory dsObserve).absorb mf dsObserve).absorb bf dsObserve).absorb bv
      dsObserve)
  have hx : memory ++ [mf, bf, bv] = memory ++ ([mf] ++ ([bf] ++ ([bv] ++ ([] ++ [])))) := by
    simp
  rw [hx]
  unfold busRest
  exact h1.bind (h2.bind (h3.bind (h4.bind (h5.bind h6))))

end
end LeanVM.Guest.B1.Tables
