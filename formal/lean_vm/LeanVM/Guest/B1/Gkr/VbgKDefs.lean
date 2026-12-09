/-
  LeanVM.Guest.B1.Gkr.VbgKDefs

  The bus GKR's decoration data: the Spec's sponge states of its slots and round records, their token cells, the
  combiner pin, the values re-chosen and their Spec words.
-/

module

public import LeanVM.Guest.B1.Gkr.GlC
public import LeanVM.Guest.B1.Gkr.VbgLay
public import LeanVM.Guest.B1.Gkr.GkrKNode
public import LeanVM.Guest.B1.KeccakGkr.Reout
public import LeanVM.Guest.B1.Tables.VtKSpec
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_bus_gkr»

/-!
# The bus GKR's decoration data

The walk (`gkSl`) from the state `S` over the words `xs`, at the depth's parity `sh`:

* `gkSlotS S xs sh k`: the sponge state of slot `k`, which radix-four layer `j = k + sh - 1` reads and layer
  `j - 1` (or `verify_bus_gkr`) stores; `gkRecS S xs sh j y`: the state of layer `j`'s round record `y`, after its
  step's first `2 (j % 4) + 8y` rounds (`gkRunL`).
* `gkSlotCell L sh k`, `gkRecCell R sh j y`: their token cells, `layers` at `L`, `rounds` at `R` (`vbgLay`).
* `glQ S xs sh`: a layer's combiner (`.n 20`) the walk's at its `x_j = g^j` (`.n 4`). The combiner is a challenge
  the layer keeps but stores nowhere, so its completeness pins it in each node.
* `gkU g`: the values of `verify_bus_gkr`, a layer or a layer's loop read only as `KECCAK` outputs (`outsOf`: its
  chains' challenge cells and second cells its body keeps nowhere else). `gkNu S xs sh g σ`: their Spec words, a
  node's chains from the states its arguments name (`verify_bus_gkr`'s from `S`, a layer's from its slot and its
  last record, an iteration of its loop from its record).
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash

@[expose] public section

/-! ## The Spec's states and their cells -/

/-- **The sponge state of slot `k`.** -/
noncomputable def gkSlotS (S : KeccakState) (xs : List E) (sh k : ℕ) : KeccakState := (gkSl S xs sh k).1.state

/-- **The sponge state of radix-four layer `j`'s round record `y`**: after the first `2 (j % 4) + 8y` rounds of its
step `j + 1 - sh`. -/
noncomputable def gkRecS (S : KeccakState) (xs : List E) (sh j y : ℕ) : KeccakState :=
  (gkRunL (gkSl S xs sh (j + 1 - sh)).1 (gkSl S xs sh (j + 1 - sh)).2.1 (gkD S xs sh (j + 1 - sh))
    (2 * (j % 4) + 8 * y)).2.2.state

/-- Slot `k`'s token cell, `layers` at `L`: binary layer `2k + sh`, six words a slot. -/
def gkSlotCell (L : E) (sh k : ℕ) : K := recCell L (6 * (2 * k + sh))

/-- Radix-four layer `j`'s round record `y`'s token cell, `rounds` at `R`: three words a record, its first record
`gkPos sh (j + 1 - sh)`. -/
def gkRecCell (R : E) (sh j y : ℕ) : K := recCell R (3 * (gkPos sh (j + 1 - sh) + y))

/-! ## The combiner pin -/

/-- **A layer's combiner the walk's**: at `x_j = g^j`, the challenge of slot `j + 1 - sh`'s sponge. -/
def glQ (S : KeccakState) (xs : List E) (sh : ℕ) (g : FnId) (σ : Val) : Prop :=
  ∀ p < 4, ∀ o < 2, g = glLayerName p o →
    σ (.n 20) = (gkSl S xs sh (logG (σ (.n 4)) + 1 - sh)).1.squeeze.1

/-! ## The values re-chosen -/

/-- **A body's chains' outputs it keeps nowhere else**: their challenge cells and second cells off its parameters
and the values its body keeps. -/
def outsOf (fn : Fn) (cs : List (List PermSpec)) : List V :=
  (cs.flatten.flatMap fun p => [p.c, p.d]).filter fun v => !(fn.params ++ Stmt.keptList fn.body).contains v

/-- Member `i` of the layers' family: `gkr_layer__L{i % 4}_L{i / 4}`. -/
noncomputable def glMem (i : ℕ) : ChainFn := gkrLayerFam.getD i ⟨0, fn% «verify_bus_gkr», [], [], []⟩

/-- Member `i` of the loops' family: `gkr_layer__L{i % 4}_L{i / 4}_loop0`. -/
noncomputable def glLoopMem (i : ℕ) : ChainFn := gkrLayerLoopFam.getD i ⟨0, fn% «verify_bus_gkr», [], [], []⟩

/-- `gkr_layer__L{i % 4}_L{i / 4}`'s chains. -/
noncomputable abbrev glChains (i : ℕ) : List (List PermSpec) := (glMem i).cs

/-- `gkr_layer__L{i % 4}_L{i / 4}_loop0`'s chains. -/
noncomputable abbrev glLoopChains (i : ℕ) : List (List PermSpec) := (glLoopMem i).cs

/-- `gkr_layer__L{i % 4}_L{i / 4}`'s body. -/
noncomputable abbrev glMemFn (i : ℕ) : Fn := (glMem i).fn

/-- `gkr_layer__L{i % 4}_L{i / 4}_loop0`'s body. -/
noncomputable abbrev glLoopMemFn (i : ℕ) : Fn := (glLoopMem i).fn

/-- `verify_bus_gkr`'s chains: the root's, then each arm's continuing it. -/
noncomputable abbrev vbgNuChains : List (List PermSpec) :=
  [vbgChains.getD 0 [] ++ vbgThenChains.getD 0 [], vbgChains.getD 0 [] ++ vbgElseChains.getD 0 []]

/-- The layer member of a function: `i` with `g = gkr_layer__L{i % 4}_L{i / 4}`. -/
def glIdx (g : FnId) : Option ℕ := (List.range 8).find? fun i => decide (glLayerName (i % 4) (i / 4) = g)

/-- The loop member of a function: `i` with `g = gkr_layer__L{i % 4}_L{i / 4}_loop0`. -/
def glLoopIdx (g : FnId) : Option ℕ := (List.range 8).find? fun i => decide (glLoopName (i % 4) (i / 4) = g)

/-- **The values re-chosen in the bus GKR's trees.** -/
noncomputable def gkU (g : FnId) : List V :=
  if g = fn_idx% «verify_bus_gkr» then outsOf (fn% «verify_bus_gkr») vbgAll
  else match glIdx g with
    | some i => outsOf (glMemFn i) (glChains i)
    | none => match glLoopIdx g with
      | some i => outsOf (glLoopMemFn i) (glLoopChains i)
      | none => []

/-- **The Spec's words of the values re-chosen**: `verify_bus_gkr`'s chains from `S`; layer `j = log x_j`'s from its
slot `j + 1 - sh` and from its last record `log x_m`; an iteration of layer `4 log x_m + i % 4`'s loop at the
counter `y` from its record `log y`. -/
noncomputable def gkNu (S : KeccakState) (xs : List E) (sh : ℕ) (g : FnId) (σ : Val) : V → E :=
  if g = fn_idx% «verify_bus_gkr» then specOut σ (fun _ => S) vbgNuChains
  else match glIdx g with
    | some i => specOut σ (fun k => if k = 0 then gkSlotS S xs sh (logG (σ (.n 4)) + 1 - sh)
        else gkRecS S xs sh (logG (σ (.n 4))) (logG (σ (.n 3)))) (glChains i)
    | none => match glLoopIdx g with
      | some i => specOut σ (fun _ => gkRecS S xs sh (4 * logG (σ (.n 1)) + i % 4) (logG (σ (.n 0))))
          (glLoopChains i)
      | none => fun _ => 0

/-! ## Kernel facts -/

theorem glIdx_name : ∀ i < 8, glIdx (glLayerName (i % 4) (i / 4)) = some i := by decide +kernel

theorem glLoopIdx_name : ∀ i < 8, glLoopIdx (glLoopName (i % 4) (i / 4)) = some i := by decide +kernel

theorem glMem_f : ∀ i < 8, (glMem i).f = glLayerName (i % 4) (i / 4) ∧
    (glLoopMem i).f = glLoopName (i % 4) (i / 4) := by decide +kernel

theorem glMem_mem {i : ℕ} (hi : i < 8) : glMem i ∈ gkrLayerFam ∧ glLoopMem i ∈ gkrLayerLoopFam := by
  have h1 : gkrLayerFam.length = 8 := by decide +kernel
  have h2 : gkrLayerLoopFam.length = 8 := by decide +kernel
  exact ⟨by rw [glMem, List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _,
    by rw [glLoopMem, List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _⟩

theorem glMemFn_find {i : ℕ} (hi : i < 8) : coreProgram.find? (glLayerName (i % 4) (i / 4)) = some (glMemFn i) := by
  rw [← (glMem_f i hi).1]; exact gkrLayerFam_find _ (glMem_mem hi).1

theorem glLoopMemFn_find {i : ℕ} (hi : i < 8) :
    coreProgram.find? (glLoopName (i % 4) (i / 4)) = some (glLoopMemFn i) := by
  rw [← (glMem_f i hi).2]; exact gkrLayerLoopFam_find _ (glMem_mem hi).2

theorem glIdx_spec {g : FnId} {i : ℕ} (h : glIdx g = some i) : i < 8 ∧ glLayerName (i % 4) (i / 4) = g :=
  ⟨List.mem_range.mp (List.mem_of_find?_eq_some h), by simpa using List.find?_some h⟩

theorem glLoopIdx_spec {g : FnId} {i : ℕ} (h : glLoopIdx g = some i) : i < 8 ∧ glLoopName (i % 4) (i / 4) = g :=
  ⟨List.mem_range.mp (List.mem_of_find?_eq_some h), by simpa using List.find?_some h⟩

/-- Every member's re-chosen values occur in its body only as `KECCAK` outputs, and its chains' data leaves them
free. -/
theorem gkU_ok : outOnly (outsOf (fn% «verify_bus_gkr») vbgAll) (fn% «verify_bus_gkr») = true ∧
    ∀ i < 8, outOnly (outsOf (glMemFn i) (glChains i)) (glMemFn i) = true ∧
      outOnly (outsOf (glLoopMemFn i) (glLoopChains i)) (glLoopMemFn i) = true ∧
      dataOk (glChains i) (outsOf (glMemFn i) (glChains i)) = true ∧
      dataOk (glLoopChains i) (outsOf (glLoopMemFn i) (glLoopChains i)) = true := by
  decide +kernel

theorem vbg_findK : coreProgram.find? fn_idx% «verify_bus_gkr» = some (fn% «verify_bus_gkr») :=
  coreProgram_find?_at (j := idx% «verify_bus_gkr») rfl

/-- **`gkU` re-chooses only `KECCAK` outputs**, in every function. -/
theorem gkU_outOnly : ∀ g fn, coreProgram.find? g = some fn → outOnly (gkU g) fn = true := by
  intro g fn hf
  unfold gkU
  split_ifs with hv
  · subst hv
    rw [vbg_findK, Option.some.injEq] at hf
    subst hf
    exact gkU_ok.1
  · split
    · rename_i i hi
      obtain ⟨hi8, rfl⟩ := glIdx_spec hi
      rw [glMemFn_find hi8, Option.some.injEq] at hf
      subst hf
      exact (gkU_ok.2 i hi8).1
    · split
      · rename_i i hi
        obtain ⟨hi8, rfl⟩ := glLoopIdx_spec hi
        rw [glLoopMemFn_find hi8, Option.some.injEq] at hf
        subst hf
        exact (gkU_ok.2 i hi8).2.1
      · exact outOnly_nil fn

end
end LeanVM.Guest.B1.Tables
