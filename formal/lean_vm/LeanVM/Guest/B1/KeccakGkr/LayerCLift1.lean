/-
  LeanVM.Guest.B1.KeccakGkr.LayerCLift1

  `keccak_layer`'s body without its return, and the facts its placement takes from the kernel.
-/

module

public import LeanVM.Guest.B1.Tables.FlatAt
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.keccak_layer__L
import LeanVM.Guest.StmtsAppend
public import LeanVM.Guest.B1.KeccakGkr.LayerCF
public import LeanVM.Guest.B1.KeccakGkr.LayerCB
public import LeanVM.Guest.B1.KeccakGkr.LayerCA
public import LeanVM.Guest.B1.KeccakGkr.StoreFacts
public import LeanVM.Guest.Exact.Atoms
public import LeanVM.Guest.Memory.Straight
import LeanVM.Guest.B1.KeccakGkr.LayerCG1
import LeanVM.Guest.B1.KeccakGkr.LayerHolds
import LeanVM.Guest.B1.KeccakGkr.LayerBody265
import LeanVM.Guest.B1.KeccakGkr.LayerBody264
import Mathlib.Tactic.IntervalCases

/-!
# A layer's placement facts

`layerPre first`: the body but its return (`layerT_pre`). By the kernel (`layerPre_kernel`), it
is flat, places two runs (`s`'s, whose address the first round record holds, and `β`'s, whose
address the layer returns: `layerAddrs`), allocates the pack challenges (`y` words), the round
records (`33`), the local point (`11`), the next claim's lanes (`25`) and flips (`7`), dispatches
nothing (`layerPre_disp`), calls the two pack loops (`layerCalls`, `layerPre_callSF`), and loads
only through the pointers `layerGroups` below their bounds and the inlined `grind_check`'s table
pointers `grindPtrs`.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- The body but its return. -/
def layerPre (first : ℕ) : List Stmt :=
  secA1 first ⧺ (secA2 first ++ (rmfeBlockT (layOff first + 127) ++ (hornerS first ++
    (packSetupT (layOff first) first ++ (lastT (layOff first) ++ (layerLocalT first ++
      (tReadsT (layOff first) ++ (eqfS (layOff first) ++ (weightT first (layOff first) ++
        tailPre (layOff first) (tW first) (tV first) (zeroV first))))))))))

/-- The returned values: the address of `β`'s run, the cursor past `t`. -/
def layerVs (first : ℕ) : List V := [.n (topV (tW first + 14) + 306), .n (topV (tW first + 14) + 309)]

/-- The inlined `grind_check`'s statements are the body's. -/
theorem gcInline_mem_layerT {first : ℕ} (hf : first < 2) :
    ∀ s ∈ gcInlineT 3 (layOff first + 546) (.n (layOff first + 534))
      (.n (valf% «keccak_layer» "tabs")), s ∈ layerT first := by
  intro s hs
  have h' : s ∈ sqT first := by
    interval_cases first
    · simp only [sqT, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact List.mem_append_right _ hs
    · simp only [sqT, ↓reduceIte]; exact List.mem_append_right _ hs
  unfold layerT
  simp only [List.mem_append, h', true_or, or_true]

theorem layerT_pre (first : ℕ) : layerT first = layerPre first ⧺ [.ret (layerVs first)] := by
  rw [layerT_sections, tailT_split]
  simp only [layerPre, layerVs, List.append_assoc]

theorem layer_fn {first : ℕ} (hf : first < 2) :
    ∃ fn, coreProgram.find? (layerName first) = some fn ∧ fn.body = layerT first ∧
      fn.params = (List.range 12).map V.n := by
  interval_cases first
  · exact ⟨_, find_layer265, layer_body265, rfl⟩
  · exact ⟨_, find_layer264, layer_body264, rfl⟩

theorem layer_loop {first : ℕ} (hf : first < 2) :
    coreProgram.loop (layerName first) = false := by
  interval_cases first <;> decide +kernel

/-- A dispatch. -/
def dispB : Stmt → Bool
  | .dispatch .. => true
  | _ => false

/-- The pointers the body loads through, each with a bound on the offsets. -/
def layerGroups (first : ℕ) : List (V × ℕ) :=
  [(V.n (valf% «keccak_layer» "cursor@1"), 48), (.n (valf% «keccak_layer» "claim"), 22),
    (.n (valf% «keccak_layer» "out"), 22), (.n (valf% «keccak_layer» "sp@1"), 13),
    (.n (layOff first + 785), 33), (.n (layOff first + 804), 23), (.n (layOff first + 805), 13),
    (.n (layOff first + 806), 36),
    (.n (layOff first + 1266), if first = 1 then keccakOutputWords else 25),
    (.n (layOff first + 808), 11),
    (.n (tW first + 26), 25), (.n (topV (tW first + 14) + 3), 7)] ++
    if first = 1 then [] else [(V.n (layOff first + 1267), 11)]

/-- The pointers of the inlined `grind_check`'s table reads. -/
def grindPtrs (first : ℕ) : List V :=
  .n (layOff first + 546 + gcW 3 + 5) ::
    (List.range (gcW 3)).map fun i ↦ .n (layOff first + 546 + gcW 3 + 9 * (i + 1) + 4)

/-- The calls of the body: the eight-round loop and the remainder loop. -/
def layerCalls (first : ℕ) : List (Option V × FnId × List V × List V) :=
  [ (some (.n (layOff first + 790)), packLoopName first,
      [.n (layOff first + 791), .n (valf% «keccak_layer» "step_g"), .n (layOff first + 785),
        .n (layOff first + 783), .n (layOff first + 784), .n (valf% «keccak_layer» "tabs")], []),
    (some (.n (layOff first + 802)), remLoopName first,
      [.n (layOff first + 803), .n (valf% «keccak_layer» "rem_g"), .n (layOff first + 792),
        .n (layOff first + 796), .n (valf% «keccak_layer» "tabs"), .n (layOff first + 800)], [])]

/-- The runs the body places: its pointer and its run's first value. -/
def layerAddrs (first : ℕ) : List (V × V) :=
  [(.n (layOff first + 786), .n (layOff first + 533)),
    (.n (topV (tW first + 14) + 305), .n (tW first + 9))]

/-- The inlined `grind_check`'s computed hints, its windows: the body's only computed hints not
pinned by their next atom. -/
def layerSites (first : ℕ) : List Atom :=
  (gcInlineT 3 (layOff first + 546) (.n (layOff first + 534))
      (.n (valf% «keccak_layer» "tabs"))).filterMap
    fun s ↦ match s with
      | .atom a => if isComputed a then some a else none
      | _ => none

theorem layer_pinnedSites {first : ℕ} (hf : first < 2) :
    Stmt.blockNextOk (fun a ↦ isComputed a && !decide (a ∈ layerSites first)) pinsInverse
      (layerT first) = true := by
  interval_cases first <;> decide +kernel

theorem layerPre_kernel {first : ℕ} (hf : first < 2) :
    (layerPre first).all Stmt.flat = true ∧
    (layerPre first).filterMap Stmt.addrS = layerAddrs first ∧
    (layerPre first).filterMap Stmt.allocSz =
      [(.n (layOff first + 784), .inr (.n (valf% «keccak_layer» "y_g"))),
        (.n (layOff first + 785), .inl 33), (.n (layOff first + 808), .inl 11),
        (.n (tW first + 26), .inl 25), (.n (topV (tW first + 14) + 3), .inl 7)] ∧
    (layerPre first).all (fun s ↦ !dispB s) = true ∧
    (layerPre first).filterMap Stmt.callS = layerCalls first ∧
    ((layerPre first).filterMap Stmt.loadS).all
      (fun q ↦ (layerGroups first).any (fun g ↦ g.1 == q.1 && decide (q.2 < g.2)) ||
        decide (q.1 ∈ grindPtrs first ∧ q.2 = 0)) = true := by
  interval_cases first
  all_goals decide +kernel

theorem layerPre_disp {first : ℕ} (hf : first < 2) (σ : Val) :
    ∀ s ∈ layerPre first, DispOk σ s := by
  obtain ⟨-, -, -, hd, -, -⟩ := layerPre_kernel hf
  intro s hs
  have := List.all_eq_true.mp hd s hs
  cases s <;> simp_all [dispB, DispOk]

end
end LeanVM.Guest.B1.VerifySub
