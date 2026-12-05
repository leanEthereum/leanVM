/-
  Rv64mcFaithful.FinalF.Env

  **The faithful image's environment** (`envF : EnvH`): the static data are the image's words below the allocator's
  static (`.rodata`, `[0xa0000000, 0xa0002008)`), the allocator is `AllocEnv.image` (its static `ALLOCATOR` in
  `.bss`, `[0xa0002008, 0xa0002038)`, which `ImageOfElf` reads as six zero words but the allocator writes, so they
  are not static data), and the stack runs from `_start`'s `sp` (`stackTopF`) down to the word after the allocator's
  static (`stackLimitF`). Every fact about the image is the kernel's evaluation of a check on `GenF.image`
  (`kernel_eq`), as `Final/End.lean` and `Final/EndT.lean` do for the legacy image.

  ## Main definitions

  * `stackTopF`, `stackLimitF`, `needF`, `dataF`, `StaticF`, `envF`

  ## Main results

  * `envF_alloc`, `envF_static`, `envF_sl`, `needF_ge`, `envF_stack`
  * `envF_windows`: `WindowsH envF stackTopF` at every state whose code map is the image's
-/

import Rv64mc.GenF.Image
import Rv64mc.GenF.Needs
import Rv64mc.CoreH.HoldsT
import Tools.ToLean

namespace Rv64mc.FinalF

open RiscvZkvm.Rv64 MachineChecked.RiscV.Sym Rv64mc.Heap Tools.ToLean

/-! ## The layout -/

/-- The stack top `_start` sets (`sp`). -/
def stackTopF : Word := 0xbffffff0

/-- The lowest stack address: the address after the allocator's static, the end of the image's `.bss`. -/
def stackLimitF : Word := 0xa0002038

/-- The stack `main` may use, from `stackTopF` down to `stackLimitF`. -/
def needF : Nat := stackTopF.toNat - stackLimitF.toNat

/-- **The static data**: the image's data words below the allocator's static. -/
noncomputable def dataF : List (Word × Word) := GenF.image.data.filter fun p => decide (p.1.toNat < 0xa0002008)

/-- The static data hold in `m`. -/
def StaticF (m : MachineState) : Prop := ∀ p ∈ dataF, m.getMem p.1 = p.2

kernel_eq dataF_range_check : (dataF.all fun p => decide (0xa0000000 ≤ p.1.toNat)) = true

theorem dataF_range {p : Word × Word} (hp : p ∈ dataF) : 0xa0000000 ≤ p.1.toNat ∧ p.1.toNat < 0xa0002008 :=
  ⟨by simpa using List.all_eq_true.1 dataF_range_check p hp, by simpa [dataF] using (List.mem_filter.1 hp).2⟩

theorem staticF_frame (m m' : MachineState)
    (h : ∀ a : Word, 0xa0000000 ≤ a.toNat → a.toNat < 0xa0002008 → m'.getMem a = m.getMem a)
    (hs : StaticF m) : StaticF m' := fun p hp => by
  rw [h p.1 (dataF_range hp).1 (dataF_range hp).2, hs p hp]

/-- **The faithful image's environment.** -/
noncomputable def envF : EnvH where
  Static := StaticF
  staticLo := 0xa0000000
  staticHi := 0xa0002008
  static_frame := staticF_frame
  data := dataF
  static_data := fun _ hs => hs
  stackLimit := stackLimitF
  alloc := AllocEnv.image
  alloc_ok := by unfold AllocEnv.Ok AllocEnv.image stackLimitF; decide
  alloc_fields := AllocEnv.image_fields
  layout := by unfold AllocEnv.image; decide

theorem envF_alloc : envF.alloc = AllocEnv.image := rfl

/-- The image's data in place give the static data. -/
theorem envF_static {m : MachineState} (h : ∀ p ∈ GenF.image.data, m.getMem p.1 = p.2) : envF.Static m :=
  fun p hp => h p (List.mem_filter.1 hp).1

theorem envF_sl : envF.stackLimit.toNat % 8 = 0 := by decide

theorem needF_ge : GenF.Needs.Main ≤ needF := by decide

theorem envF_stack : envF.stackLimit.toNat + needF ≤ stackTopF.toNat := by decide

/-! ## The windows -/

kernel_eq code_between_check : (decide (0x78000000 ≤ GenF.image.codeBase.toNat) &&
  decide (GenF.image.codeBase.toNat + 4 * GenF.image.code.length ≤ 0xa0000000)) = true

kernel_eq data_ok_check : (dataF.all fun p => inWindow p.1 8 && decide (p.1.toNat % 8 = 0)) = true

/-- A code word lies in the image's code range. From `Rv64mc/Final/EndT.lean`'s `Image.codeAt_range`, copied so
that this module does not import the legacy end theorems. -/
theorem codeAt_range {img : Image} {a : Word} (h : img.codeAt a ≠ none) :
    img.codeBase.toNat ≤ a.toNat ∧ a.toNat < img.codeBase.toNat + 4 * img.code.length := by
  unfold Image.codeAt at h
  split_ifs at h with hc
  · refine ⟨hc.1, ?_⟩
    cases hi : img.code[(a.toNat - img.codeBase.toNat) / 4]? with
    | none => rw [hi] at h; exact absurd rfl h
    | some _ =>
      have := (List.getElem?_eq_some_iff.1 hi).1
      omega
  · exact absurd rfl h

/-- **The windows of `envF`** at every state whose code map is the image's: the stack top and the allocator's static
in the stack window, the heap in the input and heap window, the static data words in a window and 8-aligned, the code
between the windows. -/
theorem envF_windows {m : MachineState} (hc : m.code = GenF.image.codeAt) : WindowsH envF stackTopF m where
  top_le := by decide
  alloc_ge := by decide
  heap_ge := by decide
  heapEnd_le := by decide
  data_ok q hq := by simpa using List.all_eq_true.1 data_ok_check q hq
  code_within a h := by
    rw [hc] at h
    have := codeAt_range h
    have hb := code_between_check
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    omega

end Rv64mc.FinalF

/-- info: 'Rv64mc.FinalF.envF_static' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.FinalF.envF_static

/-- info: 'Rv64mc.FinalF.envF_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.FinalF.envF_windows

/-- info: 'Rv64mc.FinalF.needF_ge' does not depend on any axioms -/
#guard_msgs in #print axioms Rv64mc.FinalF.needF_ge
