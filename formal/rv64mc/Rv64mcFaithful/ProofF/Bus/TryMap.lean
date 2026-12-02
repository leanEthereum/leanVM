/-
  Rv64mcFaithful.ProofF.Bus.TryMap

  **`[usize; 2]::try_map` with `verify_bus_balance`'s closure 1 meets `TryMapC`** (wave B1b), over any program holding
  its template, on the image's allocator; and at the faithful image (`total_image`), from `memcpy`'s frozen
  `MemcpyGH` and track T's panic stub.

  The run is cut in four (`TryMap/Cut.lean`): `run` here (the saves, `memory`'s header, column 0's bounds check and
  its value, `memory_low`'s length), then `nz1` (label 27 to 51: the first copy), `nz2` (label 51 to 76: the second
  column and the second copy), `nz3` (the stores and the return) on a nonempty `memory_low`, and `z` (label 78 to the
  return) on an empty one.

  ## Main results

  * `run`: the exact-stop contract over a fixed ghost allocator; `total`, `total_image`
-/

import Rv64mcFaithful.ProofF.Bus.TryMap.Nz1
import Rv64mcFaithful.ProofF.Bus.TryMap.Z
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitImage
import Rv64mcFaithful.ProofF.Alloc.Halt
import Rv64mc.GenF.Link.Core
import Rv64mc.GenF.Needs

namespace Rv64mc.ProofF.Bus.TryMap

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT AffW AffPost)
open Rv64mc.ProofF.BytecodeNew (MemcpyGH)
open Rv64mc.ProofF.Bus.Claim (SliceAt)
open Rv64mc.GenF.Core.Array.ArrUsizeN2.TryMapNeverShortCircuitCH2be087e3 (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat}

set_option maxHeartbeats 250000 in -- one executor run to labels 27 and 78, column 0's check
set_option rv_sym.heap true in
/-- **The run over a fixed ghost allocator `g`**: `TryMapC`'s contract with `AllocAt g live` in place of `HeapPre`. -/
theorem run (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hD : L.d_ALLOCATOR.addr = 0xa0002008#64)
    {needM needB : Nat} (hn : 144 + needM ≤ need) (hnB : 144 + needB ≤ need) (hae : env.alloc = AllocEnv.image)
    (hF : AffSpecT env p L.allocateFirstFit.idx) (hM : MemcpyGH env p L.memcpy.idx needM)
    (hH : HaltH env p L.halt.idx) (hB : AbortsH env p L.panicBoundsCheck.idx needB)
    (g : LHeap) (live : List Hole) (τ : Nat) (low mem : List E) (bm : List Hole) :
    HoldsTH env p i need
      (fun regs m => TryMapPre low mem bm live [] τ regs m ∧ AllocAt env.alloc m g live ∧ g.list.hi ≤ τ)
      (fun regs m r' m' => HeapPost env.alloc live [] τ (tryMapP regs m)
        (TryMapPost low mem bm live [] τ regs m r' m') m')
      (HeapW env live [] TryMapOut)
      (fun regs m r' _ => r' .x10 = 2 ∧
        (¬ Room env.alloc τ (tryMapP regs m) ∨ TryMapFail mem live [] τ regs m)) := by
  rv_autoTH hp stop [54, 156] with [hL] using [hB]
  all_goals
    have hP : TryMapPre low mem bm live [] τ regs m := ⟨hpre_5, hpre_6, hpre_7, hpre_8, hpre_9, hpre_10, hpre_11,
      hpre_12, ⟨hpre_13, hpre_14, hpre_15⟩, hpre_16, hpre_17, hpre_18, hpre_19, hpre_20, hpre_21⟩
  all_goals
    have hA : AllocAt env.alloc m g live := ⟨⟨hpre_22, hpre_23, hpre_24, hpre_25⟩, hpre_26, hpre_27, hpre_28,
      hpre_29, hpre_30, hpre_31⟩
  all_goals
    have hEV : EVecAtH m (mref regs m) (mem.map Model.limbs) bm := hpre_20
  all_goals obtain ⟨hmlen, hmpb, hmbuf, hmel⟩ := evec_facts hEV
  all_goals simp only [List.length_map] at hmlen hmpb hmbuf
  -- column 0's bounds check
  · refine .inr fun ⟨h, _⟩ => ?_
    have := BitVec.le_def.1 hc
    have e : (MachineState.getMem m (MachineState.getMem m (regs .x13 + 24#64) + 16#64)).toNat = mem.length := hmlen
    omega
  all_goals
    have hc1 : regs .x11 < m.getMem (mref regs m + 16#64) := by first | exact hc | exact hc_1
  all_goals have hc0 : (regs .x11).toNat < mem.length := by rw [← hmlen]; exact BitVec.lt_def.1 hc1
  all_goals obtain ⟨bM, hbM, hbMa, hbMs⟩ := hmbuf.resolve_left (by omega)
  all_goals have hbMk := hpre_24.block bM (hpre_21 bM hbM)
  all_goals rw [hpre_22, hpre_23] at hbMk
  all_goals simp only [Hole.stop] at hbMk
  all_goals
    have hs : (regs .x11 <<< 4).toNat = 16 * (regs .x11).toNat := shl4 (by omega)
  all_goals
    have he1 : (MachineState.getMem m (MachineState.getMem m (regs .x13 + 24#64) + 8#64) + regs .x11 <<< 4).toNat =
        (MachineState.getMem m (MachineState.getMem m (regs .x13 + 24#64) + 8#64)).toNat + 16 * (regs .x11).toNat :=
      by rw [BitVec.toNat_add, hs]
         have : (MachineState.getMem m (MachineState.getMem m (regs .x13 + 24#64) + 8#64)).toNat +
           16 * mem.length < 2 ^ 64 := hmpb
         omega
  all_goals
    have hbMa' : bM.addr = (MachineState.getMem m (MachineState.getMem m (regs .x13 + 24#64) + 8#64)).toNat := hbMa
  -- column 0's element
  · exact hpre_34.heap (by rw [he1]; omega) (by rw [he1]; omega)
  · rw [he1]; have := hbMk.2.1; omega
  · exact hpre_34.heap (by rw [toNat_add_lt (by rw [he1]; omega), he1]; omega)
      (by rw [toNat_add_lt (by rw [he1]; omega), he1]; omega)
  · rw [toNat_add_lt (by rw [he1]; omega), he1]; have := hbMk.2.1; omega
  -- the empty `memory_low` and the nonempty one
  · exact z hp hL hnB hB hstop hk hpre_2 hpre_3 hpre_4 hpre_33 hpre_34 hP hA hc1 hc
  · exact nz1 hp hL hD hn hnB hae hF hM hH hB hstop hk hpre_1 hpre_2 hpre_3 hpre_4 hpre_33 hpre_34 hP hA hpre_32 hc1
      hc

/-- **`[usize; 2]::try_map` with closure 1 meets `TryMapC`**, with its 144 bytes of frame above its callees'. -/
theorem total (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hD : L.d_ALLOCATOR.addr = 0xa0002008#64)
    {needM needB : Nat} (hn : 144 + needM ≤ need) (hnB : 144 + needB ≤ need) (hae : env.alloc = AllocEnv.image)
    (hF : AffSpecT env p L.allocateFirstFit.idx) (hM : MemcpyGH env p L.memcpy.idx needM)
    (hH : HaltH env p L.halt.idx) (hB : AbortsH env p L.panicBoundsCheck.idx needB) : TryMapC env p i need := by
  intro low mem bm live own τ
  refine HoldsTH.of_forall (fun x => run hp hL hD hn hnB hae hF hM hH hB x live τ low mem bm)
    fun _ _ _ _ ⟨hpre, g, hat, hown, hτ⟩ => ?_
  obtain ⟨rfl, -⟩ := id hpre
  exact ⟨g, ⟨hpre, hat, hτ⟩, fun _ _ h => h, fun _ h => h, fun _ _ h => h⟩

open MachineChecked.RiscV.Lift in
/-- **`[usize; 2]::try_map` with closure 1 of the faithful image meets `TryMapC`**, from `memcpy`'s frozen
`MemcpyGH` and track T's panic stub `panic_bounds_check`, for every `need` at least its own. -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image) {need : Nat}
    (hn : GenF.Needs.Core.Array.ArrUsizeN2.TryMapNeverShortCircuitCH2be087e3 ≤ need)
    (hM : MemcpyGH env (liftProg GenF.fns) GenF.Idx.Memcpy GenF.Needs.Memcpy)
    (hB : AbortsH env (liftProg GenF.fns) GenF.Idx.Core.Panicking.PanicBoundsCheck
      GenF.Needs.Core.Panicking.PanicBoundsCheck) :
    TryMapC env (liftProg GenF.fns) GenF.Idx.Core.Array.ArrUsizeN2.TryMapNeverShortCircuitCH2be087e3 need :=
  total GenF.Core.Array.ArrUsizeN2.TryMapNeverShortCircuitCH2be087e3.tmpl_eq
    GenF.Core.Array.ArrUsizeN2.TryMapNeverShortCircuitCH2be087e3.wf rfl (needM := GenF.Needs.Memcpy)
    (needB := GenF.Needs.Core.Panicking.PanicBoundsCheck)
    (by unfold GenF.Needs.Core.Array.ArrUsizeN2.TryMapNeverShortCircuitCH2be087e3 at hn; unfold GenF.Needs.Memcpy
        omega)
    (by unfold GenF.Needs.Core.Array.ArrUsizeN2.TryMapNeverShortCircuitCH2be087e3 at hn
        unfold GenF.Needs.Core.Panicking.PanicBoundsCheck; omega)
    hae (Alloc.AllocateFirstFit.total_image env) hM (Alloc.Halt.halt_image env) hB

end Rv64mc.ProofF.Bus.TryMap

/-- info: 'Rv64mc.ProofF.Bus.TryMap.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.TryMap.total

/-- info: 'Rv64mc.ProofF.Bus.TryMap.total_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.TryMap.total_image
