/-
  Rv64mcFaithful.ProofF.Runtime.ConcatSlice.Next

  **One slice appended** (the copy loop's state, no code): from the state after `k` slices (`Stg … k`), a memory that
  changed only on the callee's stack and on the `k`-th slice's range of the buffer, which now holds its limbs, then
  the length's store at `top - 72`, give the state after `k + 1` slices (`Stg.next`); `memcpy` of the `k`-th slice
  to the buffer after the first `k` slices' puts its limbs there (`copy_els`).

  ## Main results

  * `Stg.next`, `Stg.dst`, `copy_els`
-/

import Rv64mcFaithful.ProofF.Runtime.ConcatSlice.Exit

namespace Rv64mc.ProofF.Runtime.ConcatSlice

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Parameters
open Rv64mc.GenF.Alloc.Slice.SliceRefSliceE.AsConcatE.Concat (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needC : Nat} {top ret : Word}
  {m0 : MachineState} {R0 : Reg → Word} {live : List Hole} {τ : Nat} {ss : List (List E)}

/-- **The state after `k + 1` slices**: from `Stg … k`, a memory `M1` changed only on the callee's stack below
`top - 96` and on the `k`-th slice's range of the buffer, holding that slice's limbs there, then the length's store. -/
theorem Stg.next (F : Fx env p i L needC top m0 R0 live τ ss) {k : Nat} (hk : k < ss.length) {q : Word}
    {M : MachineState} {g : LHeap} {lv : List Hole} (hS : Stg env top ret R0 m0 live τ ss k q M g lv)
    {M1 : MachineState}
    (hfr1 : FrameW (fun a => (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat - 96) ∨
      (q.toNat + 16 * preLen ss k ≤ a.toNat ∧ a.toNat < q.toNat + 16 * preLen ss (k + 1))) M M1)
    (hel1 : ∀ t (ht : t < ss[k].length),
      EAtH M1 (q + BitVec.ofNat 64 (16 * (preLen ss k + t))) (Model.limbs ss[k][t]))
    (hst1 : env.Static M1) (hcd1 : M1.code = M.code) :
    Stg env top ret R0 m0 live τ ss (k + 1) q
      (M1.setMem (top + 18446744073709551544#64) (BitVec.ofNat 64 (preLen ss (k + 1)))) g lv := by
  have hstk := F.stk
  have hl : ((ss.take k).flatten.map Model.limbs).length = preLen ss k := List.length_map ..
  have hz : (ss[k].map Model.limbs).length = ss[k].length := List.length_map ..
  have hps : preLen ss (k + 1) = preLen ss k + ss[k].length := preLen_succ hk
  have hle := preLen_le ss (k + 1)
  have hV := hS.app (by omega) F.win (zs := ss[k].map Model.limbs) (by omega)
    (by rw [hl, hz, ← hps]; exact hfr1) (fun t ht => by
      simp only [List.getElem_map]; rw [hl]; exact hel1 t (by omega)) hst1 hcd1
  rw [← List.map_append, ← flatten_take_succ hk] at hV
  exact ⟨hV.store (by omega) F.win _, MachineState.getMem_setMem_eq ..⟩

/-- **The buffer's start for slice `k`**, as the code computes it. -/
theorem Stg.dst {k : Nat} (hk : k < ss.length) {q : Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : Stg env top ret R0 m0 live τ ss k q M g lv) :
    (q + BitVec.ofNat 64 (preLen ss k) <<< 4).toNat = q.toNat + 16 * preLen ss k := by
  have hqlt := hS.qlt
  have hpk : preLen ss (k + 1) ≤ ss.flatten.length := preLen_le ss (k + 1)
  have hps : preLen ss (k + 1) = preLen ss k + ss[k].length := preLen_succ hk
  simp only [eB, GenF.Layouts.E.byteSize] at hqlt
  rw [shl4_eq, toNat_add_ofNat (by omega)]

/-- **The `k`-th slice's limbs copied** after the first `k` slices' in the buffer. -/
theorem copy_els (F : Fx env p i L needC top m0 R0 live τ ss) {k : Nat} (hk : k < ss.length) {q : Word}
    {M : MachineState} {g : LHeap} {lv : List Hole} (hS : Stg env top ret R0 m0 live τ ss k q M g lv)
    (hne : ss[k] ≠ []) {m1 : MachineState}
    (hb : ∀ j, j < 16 * ss[k].length → m1.getByte (q + BitVec.ofNat 64 (preLen ss k) <<< 4 + BitVec.ofNat 64 j) =
      M.getByte (M.getMem (R0 .x11 + BitVec.ofNat 64 (16 * k)) + BitVec.ofNat 64 j)) :
    ∀ t (ht : t < ss[k].length),
      EAtH m1 (q + BitVec.ofNat 64 (16 * (preLen ss k + t))) (Model.limbs ss[k][t]) := by
  have hl := F.arr_lt
  have hP : M.getMem (R0 .x11 + BitVec.ofNat 64 (16 * k)) = m0.getMem (R0 .x11 + BitVec.ofNat 64 (16 * k)) :=
    F.arr_kept hS.frame (by omega)
  obtain ⟨hP8, -, -, -⟩ := F.slice_facts hk hne
  have hps : preLen ss (k + 1) = preLen ss k + ss[k].length := preLen_succ hk
  have hle := preLen_le ss (k + 1)
  rw [hP] at hb
  have hz : (ss[k].map Model.limbs).length = ss[k].length := List.length_map ..
  have hc := hS.copy_els (n := preLen ss k) (zs := ss[k].map Model.limbs) (by omega)
    (by simpa only [ne_eq, List.map_eq_nil_iff] using hne) hP8 (F.slice_kept hS.frame hk) (by rw [hz]; exact hb)
  intro t ht
  have h := hc t (by omega)
  rwa [List.getElem_map] at h

end Rv64mc.ProofF.Runtime.ConcatSlice
