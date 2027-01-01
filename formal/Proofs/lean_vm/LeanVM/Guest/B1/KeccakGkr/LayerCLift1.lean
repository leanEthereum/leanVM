/-
  LeanVM.Guest.B1.KeccakGkr.LayerCLift1

  `keccak_layer`'s body without its return, and the facts its placement takes from the kernel.
-/

module

public import LeanVM.Guest.B1.Tables.FlatAt
import LeanVM.Guest.ValRef
import LeanVM.Core.StmtsAppend
public import LeanVM.Guest.B1.KeccakGkr.LayerCF
public import LeanVM.Guest.B1.KeccakGkr.LayerCB
public import LeanVM.Guest.B1.KeccakGkr.LayerCA
public import LeanVM.Guest.B1.KeccakGkr.StoreFacts
public import LeanVM.Guest.Exact.Atoms
public import LeanVM.Core.Memory.Straight
import LeanVM.Guest.B1.KeccakGkr.LayerCG1
import LeanVM.Guest.B1.KeccakGkr.LayerHolds
import LeanVM.Guest.B1.KeccakGkr.LayerBody265
import LeanVM.Guest.B1.KeccakGkr.LayerBody264
import Mathlib.Tactic.IntervalCases
import LeanVM.Guest.Data.ValNames.«keccak_layer__L0»
import LeanVM.Guest.Data.ValNames.«keccak_layer__L1»

/-!
# A layer's placement facts

`layerPre first`: the body but its return (`layerT_pre`). By the kernel (`layerPre_kernel`), it
is flat, places two runs (`s`'s, whose address the first round record holds, and `β`'s, whose
address the layer returns: `layerAddrs`), allocates the pack challenges (`y` words), the round
records (`33`), the local point (`11`), the next claim's lanes (`25`) and flips (`7`), dispatches
nothing (`layerPre_disp`), calls the two pack loops (`layerCalls`, `layerPre_callSF`), and loads
only through the pointers `layerGroups` below their bounds. Its computed hints but the `limbs`
ones (`layerSites`) are pinned by their next atoms (`layer_pinnedSites`).
-/

namespace LeanVM.Guest.B1.VerifySub

set_option guest.valFn "keccak_layer__L1"

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- The body but its return. -/
def layerPre (first : ℕ) : List Stmt :=
  secA1 first ⧺ (secA2 first ++ (pointT (layOff first) ++ (rmfeBlockT (layOff first + v% "s") ++
    (hornerS first ++ (packSetupT (layOff first) first ++ (lastT (layOff first) ++
      (layerLocalT first ++ (tReadsT (layOff first) (locOff first) ++ (eqfS (layOff first) (locOff first) ++
        (weightT first (layOff first) (locOff first) ++
          tailPre (layOff first) (locOff first) (tW first) (tV first) (zeroV first)))))))))))

/-- The returned values: the address of `β`'s run, the cursor past `t`. -/
def layerVs (first : ℕ) : List V := [.n (topV (tW first + 12) + 306), .n (topV (tW first + 12) + 309)]

theorem layerT_pre (first : ℕ) : layerT first = layerPre first ⧺ [.ret (layerVs first)] := by
  rw [layerT_sections, tailT_split]
  simp only [layerPre, layerVs, List.append_assoc]

theorem layer_fn {first : ℕ} (hf : first < 2) :
    ∃ fn, coreProgram.find? (layerName first) = some fn ∧ fn.body = layerT first ∧
      fn.params = (List.range 11).map V.n := by
  interval_cases first
  · exact ⟨_, find_layer_L0, layer_body265, rfl⟩
  · exact ⟨_, find_layer_L1, layer_body264, rfl⟩

theorem layer_loop {first : ℕ} (hf : first < 2) :
    coreProgram.loop (layerName first) = false := by
  interval_cases first <;> decide +kernel

/-- A dispatch. -/
def dispB : Stmt → Bool
  | .dispatch .. => true
  | _ => false

/-- The pointers the body loads through, each with a bound on the offsets. -/
def layerGroups (first : ℕ) : List (V × ℕ) :=
  [(V.n v% "cursor@1", 48), (.n v% "claim", 22),
    (.n v% "out", 22), (.n v% "sp@1", 12),
    (.n (layOff first + v% "rounds"), 33), (.n (layOff first + v% "last_rec"), 23),
        (.n (layOff first + v% "last_fs"), 12),
    (.n (layOff first + v% "last_cursor"), 36),
    (.n (locOff first + val% «keccak_layer__L0» "claim_lanes"), if first = 1 then keccakOutputWords else 25),
    (.n (layOff first + v% "local_point"), 11),
    (.n (tW first + 24), 25), (.n (topV (tW first + 12) + 3), 7)] ++
    if first = 1 then [] else [(V.n (locOff first + val% «keccak_layer__L0» "claim_local"), 11)]

/-- The calls of the body: the eight-round loop and the remainder loop. -/
def layerCalls (first : ℕ) : List (Option V × FnId × List V × List V) :=
  [ (some (.n (layOff first + v% "pack_more")), packLoopName first,
      [.n (layOff first + v% "pack_one"), .n v% "step_g", .n (layOff first + v% "rounds"),
        .n (layOff first + v% "prev_point"), .n (layOff first + v% "points")], []),
    (some (.n (layOff first + v% "rem_more")), remLoopName first,
      [.n (layOff first + v% "rem_one"), .n v% "rem_g", .n (layOff first + v% "rem_rounds"),
        .n (layOff first + v% "rem_prev"), .n (layOff first + v% "rem_point")], [])]

/-- The runs the body places: its pointer and its run's first value. -/
def layerAddrs (first : ℕ) : List (V × V) :=
  [(.n (layOff first + v% "s_addr"), .n (layOff first + v% "s_run")),
    (.n (topV (tW first + 12) + 305), .n (tW first + 5))]

/-- The body's `limbs` hints: its only computed hints not pinned by their next atom. -/
def layerSites (first : ℕ) : List Atom :=
  (layerT first).filterMap fun s ↦ match s with
    | .atom (.hint (.limbs v ds)) => some (.hint (.limbs v ds))
    | _ => none

theorem layer_pinnedSites {first : ℕ} (hf : first < 2) :
    Stmt.blockNextOk (fun a ↦ isComputed a && !decide (a ∈ layerSites first)) pinsInverse
      (layerT first) = true := by
  interval_cases first <;> decide +kernel

theorem layerPre_kernel {first : ℕ} (hf : first < 2) :
    (layerPre first).all Stmt.flat = true ∧
    (layerPre first).filterMap Stmt.addrS = layerAddrs first ∧
    (layerPre first).filterMap Stmt.allocSz =
      [(.n (layOff first + v% "points"), .inr (.n v% "y_g")),
        (.n (layOff first + v% "rounds"), .inl 33), (.n (layOff first + v% "local_point"), .inl 11),
        (.n (tW first + 24), .inl 25), (.n (topV (tW first + 12) + 3), .inl 7)] ∧
    (layerPre first).all (fun s ↦ !dispB s) = true ∧
    (layerPre first).filterMap Stmt.callS = layerCalls first ∧
    ((layerPre first).filterMap Stmt.loadS).all
      (fun q ↦ (layerGroups first).any (fun g ↦ g.1 == q.1 && decide (q.2 < g.2))) = true := by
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
