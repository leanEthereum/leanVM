/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.DvIn

  **The weights' data from the inputs**: under `Mx` whose `Out` lies in the transcript, the heights' and
  `equality_point`'s words (`KeptH` at the entry, apart from the transcript) and `equality_point`'s length (stack word
  0) are `RdS` and unchanged since the entry; with the point's words, `Dv`.

  ## Main results

  * `kept_rds`, `Dv.of_in`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.WtMid
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.ModelR

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters
open Rv64mc.ProofF.Shared.Contracts (ESliceH)
open Rv64mc.Spec.Transcript (Apart)
open Rv64mc.ProofF.Bytecode.Evaluate (Rd)

variable {env : EnvH} {Out : Word → Prop} {live lv : List Hole} {τ : Nat} {top ret : Word} {regs : Reg → Word}
  {m M : MachineState}

/-- **A word kept at the entry** (`KeptH`'s) and outside `Out`, in a window and aligned: `RdS` and unchanged since
`m`. -/
theorem kept_rds (hM : Mx env Out live lv τ top ret regs m M) (hx2 : regs .x2 = top) (hl : ∀ b ∈ live, b ∈ lv)
    {x : Word} (hK : ¬ MayWriteH env.stackLimit env.alloc live [] top (fun _ => False) x) (hO : ¬ Out x)
    (hw : inWindow x 8 = true) (ha : x.toNat % 8 = 0) : RdS env top lv x ∧ M.getMem x = m.getMem x := by
  refine ⟨⟨⟨hw, ha, fun ⟨h1, h2⟩ => hK (.inl ⟨h1, by omega⟩)⟩, fun h => hK (.inr (.inr (.inl h))), ?_⟩,
    hM.2.1 x fun h => ?_⟩
  · by_cases hh : env.alloc.bottom ≤ x.toNat ∧ x.toNat < env.alloc.top
    · refine .inr (Classical.byContradiction fun hp => hK (.inr (.inr (.inr ⟨hh.1, hh.2, ?_⟩))))
      rintro ⟨b, hb, -, hm⟩
      exact hp ⟨b, hl b hb, hm⟩
    · exact .inl hh
  · rw [hx2] at h
    rcases h with h | h | h | h
    · exact hK (.inl h)
    · exact hO h
    · exact hK (.inr (.inr (.inl h)))
    · exact hK (.inr (.inr (.inr h)))

/-- **`Dv` from the inputs**: the heights at `a3` (`UsizeSliceH`, `KeptH`), `equality_point` at `a7` with its length
at stack word 0 (`ESliceH`, `KeptH`), each apart from the transcript where nonempty, the stack words apart from it,
the point `pt` of `maxHeight heights` coordinates at `pp` (`RdS`, its words in `M`). -/
theorem Dv.of_in (hM : Mx env Out live lv τ top ret regs m M) (hx2 : regs .x2 = top) (hl : ∀ b ∈ live, b ∈ lv)
    (h16 : top.toNat % 16 = 0) (hlim : env.stackLimit.toNat + 104 ≤ top.toNat)
    (hOt : ∀ y, Out y → (trAddr regs m).toNat ≤ y.toNat ∧
      y.toNat < (trAddr regs m).toNat + GenF.Layouts.Transcript.byteSize)
    {heights : List Nat} {eqp pt : List E} {T : Nat}
    (hU : UsizeSliceH env top (regs .x13) (regs .x14) heights m)
    (hKh : KeptH env live [] top (regs .x13) (usizeBytes * heights.length))
    (hE : ESliceH env top (regs .x31) (arg regs m 0) eqp m)
    (hKe : KeptH env live [] top (regs .x31) (GenF.Layouts.E.byteSize * eqp.length))
    (h32 : top.toNat + 32 ≤ 0xc0000000)
    (hAs : Apart top 32 (trAddr regs m) GenF.Layouts.Transcript.byteSize)
    (hAh : heights = [] ∨ Apart (regs .x13) (usizeBytes * heights.length) (trAddr regs m)
      GenF.Layouts.Transcript.byteSize)
    (hAe : eqp = [] ∨ Apart (regs .x31) (GenF.Layouts.E.byteSize * eqp.length) (trAddr regs m)
      GenF.Layouts.Transcript.byteSize)
    (hle : heights.length ≤ T) (hme : maxHeight heights ≤ eqp.length) (hn : pt.length = maxHeight heights)
    {pp : Word} (hpt : ∀ j (h : j < pt.length), RdS env top lv (pp + BitVec.ofNat 64 (16 * j)) ∧
      RdS env top lv (pp + BitVec.ofNat 64 (16 * j) + 8#64) ∧
      M.getMem (pp + BitVec.ofNat 64 (16 * j)) = (Model.limbs pt[j]).1 ∧
      M.getMem (pp + BitVec.ofNat 64 (16 * j) + 8#64) = (Model.limbs pt[j]).2) :
    Dv env top lv M pp (regs .x31) (regs .x13) heights eqp pt T := by
  have hW := hM.2.2.2.2.1
  have hsl := hW.stackLimit_ge
  have hlay := env.layout
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env hW
  have hOt' : ∀ y, Out y → ¬ Apart y 8 (trAddr regs m) GenF.Layouts.Transcript.byteSize := by
    intro y hy ha; have := hOt y hy; simp only [Apart] at ha; omega
  -- `equality_point`'s window bounds its length
  have hel : eqp.length < 2 ^ 28 := by
    rcases hE.2.2 with h | ⟨-, hw, -⟩
    · simp [h]
    · have := inWindow_iff.1 hw; simp only [GenF.Layouts.E.byteSize] at this; omega
  have hEb := hE.2.1.1
  -- a word of a nonempty slice, by its offset
  have word : ∀ (q : Word) (n o : Nat), q.toNat % 8 = 0 → inWindow q n = true → o % 8 = 0 → o + 8 ≤ n →
      q.toNat + n < 2 ^ 64 → inWindow (q + BitVec.ofNat 64 o) 8 = true ∧ (q + BitVec.ofNat 64 o).toNat % 8 = 0 ∧
        (q + BitVec.ofNat 64 o).toNat = q.toNat + o := by
    intro q n o hq hw ho hon hb
    have e : (q + BitVec.ofNat 64 o).toNat = q.toNat + o := toNat_off (by omega)
    have := inWindow_iff.1 hw
    exact ⟨inWindow_iff.2 (by rw [e]; omega), by rw [e]; omega, e⟩
  refine ⟨hpt, fun j hj => ?_, fun j hj => ?_, ?_, hle, fun h hh => hn ▸ le_maxHeight hh, hn ▸ hme,
    by omega, by omega, fun h => ?_⟩
  · -- `equality_point`'s coordinate `j`
    have hj' : j < eqp.length := by omega
    have hne : eqp ≠ [] := List.ne_nil_of_length_pos (by omega)
    obtain ⟨hal, hw, -⟩ := hE.2.2.resolve_left hne
    have hA := hAe.resolve_left hne
    simp only [GenF.Layouts.E.byteSize, List.length_map] at hw hA hKe hEb
    obtain ⟨w0, a0, e0⟩ := word _ _ (16 * j) hal hw (by omega) (by omega) (by omega)
    have e8 : (regs .x31 + BitVec.ofNat 64 (16 * j) + 8#64).toNat = (regs .x31).toNat + 16 * j + 8 :=
      toNat_off8 (by omega)
    have hw8 : inWindow (regs .x31 + BitVec.ofNat 64 (16 * j) + 8#64) 8 = true := by
      have := inWindow_iff.1 hw; exact inWindow_iff.2 (by rw [e8]; omega)
    obtain ⟨r0, v0⟩ := kept_rds hM hx2 hl (x := regs .x31 + BitVec.ofNat 64 (16 * j)) (hKe _ (by omega) (by omega))
      (fun h => hOt' _ h (by simp only [Apart] at hA ⊢; omega)) w0 a0
    obtain ⟨r8, v8⟩ := kept_rds hM hx2 hl (x := regs .x31 + BitVec.ofNat 64 (16 * j) + 8#64)
      (hKe _ (by omega) (by omega))
      (fun h => hOt' _ h (by simp only [Apart] at hA ⊢; omega)) hw8 (by omega)
    have hv := hE.2.1.2 j (by simpa using hj')
    simp only [EAtH, GenF.Layouts.E.byteSize, GenF.Layouts.E.c0, GenF.Layouts.E.c1, List.getElem_map] at hv
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hv
    rw [List.getD_eq_getElem _ _ hj']
    exact ⟨r0, r8, v0.trans hv.1, v8.trans hv.2⟩
  · -- the height `j`
    have hne : heights ≠ [] := List.ne_nil_of_length_pos (by omega)
    obtain ⟨hal, hw, -⟩ := hU.2.2.2.resolve_left hne
    have hA := hAh.resolve_left hne
    have hUb := hU.2.1
    simp only [usizeBytes, GenF.Layouts.RawVecInner.ptr] at hw hA hKh hUb
    obtain ⟨w0, a0, e0⟩ := word _ _ (8 * j) hal hw (by omega) (by omega) (by omega)
    obtain ⟨r0, v0⟩ := kept_rds hM hx2 hl (x := regs .x13 + BitVec.ofNat 64 (8 * j)) (hKh _ (by omega) (by omega))
      (fun h => hOt' _ h (by simp only [Apart] at hA ⊢; omega)) w0 a0
    have hv := (hU.2.2.1 j hj).2
    simp only [usizeBytes, GenF.Layouts.RawVecInner.ptr] at hv
    exact ⟨r0, v0.trans hv⟩
  · -- `equality_point`'s length, stack word 0
    have hw : inWindow top 8 = true := inWindow_iff.2 (.inr ⟨by omega, by omega⟩)
    obtain ⟨r0, v0⟩ := kept_rds hM hx2 hl (x := top) (fun h => by
        rcases h with ⟨-, h⟩ | h | ⟨-, h⟩ | ⟨-, h, -⟩
        · omega
        · exact h
        · omega
        · omega)
      (fun h => hOt' _ h (by simp only [Apart] at hAs ⊢; omega)) hw (by omega)
    refine ⟨r0, v0.trans ?_⟩
    have := hE.1
    simp only [arg, hx2, Nat.mul_zero, BitVec.add_zero] at this
    exact this
  · -- a coordinate needs a height
    rcases heights with _ | ⟨a, l⟩
    · rw [maxHeight_nil] at hn; omega
    · simp

end Rv64mc.ProofF.Bus.TableSumcheck
