/-
  Rv64mc.Proof.Runtime.ConcatSliceEW.Model

  What `ConcatSliceEW`'s loop carries about the slices: `pre xss j`, the first `j` slices' elements as limbs, one
  slice more per `spec_extend` (`pre_succ`); the lengths `ConcatSliceET.lenSum` sums are theirs (`lenSum_pre`); each
  slice read where the loop reads it, through the frame since the entry (`slice_in`); `spec_extend`'s values at the
  call (`vals_at`).

  ## Main definitions

  * `pre`

  ## Main results

  * `pre_succ`, `pre_full`, `lenSum_pre`, `slice_in`, `vals_at`
-/

import Rv64mc.Proof.Runtime.ConcatSliceET
import Rv64mc.Proof.Runtime.SpecExtendW
import Rv64mc.Spec.Runtime.ConcatSlice

namespace Rv64mc.Proof.Runtime.ConcatSliceEW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime LeanVM.Parameters
open Rv64mc.Proof.Runtime.ConcatSliceET (sptr slen lenSum)

/-- The first `j` slices' elements, as limbs. -/
def pre (xss : List (List E)) (j : Nat) : List (Word × Word) := ((xss.take j).flatten).map Model.limbs

theorem pre_zero (xss : List (List E)) : pre xss 0 = [] := by simp [pre]

theorem pre_succ {xss : List (List E)} {j : Nat} (h : j < xss.length) :
    pre xss (j + 1) = pre xss j ++ xss[j].map Model.limbs := by
  simp only [pre, List.take_succ_eq_append_getElem h, List.flatten_append, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.map_append]

theorem pre_full {xss : List (List E)} {n : Nat} (h : xss.length = n) : pre xss n = xss.flatten.map Model.limbs := by
  rw [pre, List.take_of_length_le (by omega)]

/-- Slice `k`'s length is its elements'. -/
theorem slen_eq {env : Env} {m : MachineState} {sp a : Word} {k : Nat} {xs : List E}
    (h : ConcatSlice.Slice env m sp a k xs) : (slen m a k).toNat = xs.length := by
  obtain ⟨⟨hl, he⟩, -⟩ := h
  have := he.1
  simp only [List.length_map, Layouts.E.byteSize] at hl this
  simp only [slen, hl, BitVec.toNat_ofNat]
  omega

/-- The lengths `lenSum` sums are the slices'. -/
theorem lenSum_pre {env : Env} {m : MachineState} {sp a : Word} {xss : List (List E)}
    (h : ∀ k (hk : k < xss.length), ConcatSlice.Slice env m sp a k xss[k]) :
    ∀ j, j ≤ xss.length → lenSum m a j = (pre xss j).length
  | 0, _ => by simp [lenSum, pre]
  | j + 1, hj => by
    rw [lenSum, lenSum_pre h j (by omega), pre_succ (by omega), List.length_append, List.length_map,
      slen_eq (h j (by omega))]

/-- **Slice `k` in `M`**, kept by a frame since the entry that writes nothing of the caller's. -/
theorem slice_in {env : Env} {m M : MachineState} {top a : Word} {k : Nat} {xs : List E}
    (h : ConcatSlice.Slice env m top a k xs) (hF : env.Frame top Tactic.F m M)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hlim : env.stackLimit.toNat ≤ top.toNat) :
    EListAt M (sptr m a k) (xs.map Model.limbs) := by
  obtain ⟨⟨-, he⟩, h0 | ⟨-, ho⟩⟩ := h
  · subst h0; exact EBufW.nil (BitVec.isLt _)
  · exact EBufW.frame he hF hnx hlim (by simpa [Layouts.E.byteSize] using ho) fun _ _ h => h

/-- **`spec_extend`'s values at the call** on slice `j`: the header at `top - 72` holding the first `j` slices, the
    slice `[S, S + 16 L)` read through the frame, aligned and a caller's object apart from the header. -/
theorem vals_at {env : Env} {m M : MachineState} {top : Word} {regs R : Reg → Word} {xss : List (List E)} {j : Nat}
    (hp : ConcatSlice.Pre env xss regs m) (h2 : regs .x2 = top) (hF : env.Frame top Tactic.F m M)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hlim : env.stackLimit.toNat + 80 ≤ top.toNat)
    (hj : j < xss.length)
    (he : EListAt M (vecPtr M (top + 18446744073709551544#64)) (pre xss j))
    (hlen : (vecLen M (top + 18446744073709551544#64)).toNat = lenSum m (regs .x11) j)
    (r2 : R .x2 = top + 18446744073709551536#64) (r10 : R .x10 = top + 18446744073709551544#64)
    (r11 : R .x11 = sptr m (regs .x11) j) (r12 : (R .x12).toNat = (R .x11).toNat + 16 * (slen m (regs .x11) j).toNat) :
    SpecExtendW.Vals env (pre xss j) (xss[j].map Model.limbs) R M := by
  have hlay := env.layout
  have hs := hp.2 j hj
  rw [h2] at hs
  have hsl := slen_eq hs
  have e72 : (top + 18446744073709551544#64).toNat = top.toNat - 72 := CloneT.toNat_add_neg rfl (by omega)
  have e80 : (top + 18446744073709551536#64).toNat = top.toNat - 80 := CloneT.toNat_add_neg rfl (by omega)
  have hX := slice_in hs hF hnx (by omega)
  refine ⟨by rw [r10]; exact he, by rw [r10, hlen, lenSum_pre hp.2 j hj.le], by rw [r11]; exact hX,
    by rw [r12, hsl, List.length_map]; omega, ?_⟩
  rcases hs.2 with h0 | ⟨hal, ho⟩
  · exact .inl (by rw [h0]; rfl)
  · have hn1 := hF.1
    unfold Env.Owned at ho
    refine .inr ⟨by rw [r11]; exact hal, ⟨?_, ?_⟩, ?_⟩ <;> rw [r11] <;> simp only [sptr, List.length_map] <;>
      try rw [r2]
    · rw [e80]; omega
    · omega
    · rw [r10, e72]; omega

end Rv64mc.Proof.Runtime.ConcatSliceEW
