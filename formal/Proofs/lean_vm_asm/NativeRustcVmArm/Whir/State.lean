module

public import NativeRustcVmArm.Whir.GlueLevel.Mem

/-!
# Plain WHIR state updates

A round batch replaces the claim and extends the alpha buffer. Finishing a non-final level
updates the claim and appends the single slot holding that level's two glued claims.
-/

namespace NativeRustcVmArm.Whir

open NativeVm.Model NativeRustcVm.Whir
open NativeRustcVm (WordAt EWAt EWsAt BufEWAt)
open NativeRustcVm.Transcript (off off_off Agree)

public section

variable {d d' : Mem 64} {p : BitVec 64} {w : WhirStateW}

private theorem gluedSlot_le {i : Nat} (hi : i < gluedCap) :
    gluedOff + 8 + gluedBytes * i + gluedBytes ≤ stateBytes := by
  rw [stateBytes_eq]
  rw [show gluedOff + 8 + gluedBytes * i + gluedBytes = gluedOff + 8 + gluedBytes * (i + 1) by
    rw [Nat.mul_succ, Nat.add_assoc]]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hi)) _

/-- The state is kept when none of its bytes are written. -/
theorem _root_.NativeRustcVm.Whir.WhirStateAt.agree (h : WhirStateAt d p w)
    (hA : Agree d d' p stateBytes (fun _ ↦ False)) : WhirStateAt d' p w where
  claim := ewAt_of_agree hA (by native_decide) h.claim
  alphas := bufEWAt_of_agree (agree_sub hA (o := 24) (k := 728) (by native_decide) fun _ _ ↦ id)
    (by native_decide) h.alphas
  glued_le := h.glued_le
  glued_len := wordAt_of_agree (agree_sub hA (o := 752) (k := 8) (by native_decide) fun _ _ ↦ id)
    le_rfl h.glued_len
  glued i hi := gluedAt_of_agree (agree_sub hA (gluedSlot_le (Nat.lt_of_lt_of_le hi h.glued_le))
    fun _ _ ↦ id) (h.glued i hi)

/-- The old challenges and glued slots survive resizing and running a plain fold sumcheck. -/
theorem _root_.NativeRustcVm.Whir.WhirStateAt.fold (h : WhirStateAt d p w)
    {c : EW} {xs : Array EW} (hle : w.alphas.size + xs.size ≤ stackCap)
    (hA : Agree d d' p stateBytes fun j ↦ j < 32 ∨
      (32 + 24 * w.alphas.size ≤ j ∧ j < 32 + 24 * (w.alphas.size + xs.size)))
    (hc : EWAt d' p c) (hn : WordAt d' (off p alphasOff) (w.alphas.size + xs.size).toUInt64)
    (hx : EWsAt d' (off p (32 + 24 * w.alphas.size)) xs.toList) :
    WhirStateAt d' p { w with claim := c, alphas := w.alphas ++ xs } := by
  have ho : off p alphasOff + 8#64 = off p 32 := off_off p 24 8
  have hs : w.alphas.size + xs.size ≤ 30 := hle
  refine ⟨hc, ⟨by simpa using hle, by simpa using hn, ?_⟩, h.glued_le, ?_, ?_⟩
  · have hold : EWsAt d (off p 32) w.alphas.toList := ho ▸ h.alphas.2.2
    have hprefix : EWsAt d' (off p 32) w.alphas.toList :=
      bytesAt_of_agree (bs := w.alphas.toList.flatMap NativeRustcVm.ewBytes)
        (agree_sub hA (o := 32) (k := 24 * w.alphas.size) (by
          show 32 + 24 * w.alphas.size ≤ 13640
          omega) fun j hj hw ↦ by omega)
        (by rw [NativeRustcVm.length_ewsBytes]; simp) hold
    rw [ho, Array.toList_append, NativeRustcVm.ewsAt_append_iff]
    refine ⟨hprefix, ?_⟩
    rw [show off p 32 + BitVec.ofNat 64 (24 * w.alphas.toList.length) =
        off p (32 + 24 * w.alphas.size) by
      simpa only [Array.length_toList] using off_off p 32 (24 * w.alphas.size)]
    exact hx
  · refine wordAt_of_agree (agree_sub hA (o := 752) (k := 8) (by native_decide) ?_) le_rfl h.glued_len
    intro j hj hw
    omega
  · intro i hi
    refine gluedAt_of_agree (agree_sub hA (gluedSlot_le (Nat.lt_of_lt_of_le hi h.glued_le)) ?_) (h.glued i hi)
    change ∀ j < gluedBytes, ¬ (gluedOff + 8 + gluedBytes * i + j < 32 ∨ _)
    simp only [gluedOff, gluedBytes]
    intro j hj hw
    omega

/-- The newly written claim and slot, with the old alpha buffer and glued slots preserved. -/
theorem _root_.NativeRustcVm.Whir.WhirStateAt.glue (h : WhirStateAt d p w)
    {c : EW} {g : GluedClaimW} (hlt : w.glued.size < gluedCap)
    (hA : Agree d d' p stateBytes fun j ↦ j < 24 ∨
      (gluedOff ≤ j ∧ j < gluedOff + 8) ∨ gluedOff + 8 + gluedBytes * w.glued.size ≤ j)
    (hc : EWAt d' p c) (hn : WordAt d' (off p gluedOff) (w.glued.size + 1).toUInt64)
    (hg : GluedAt d' (off p (gluedOff + 8 + gluedBytes * w.glued.size)) g) :
    WhirStateAt d' p { w with claim := c, glued := w.glued.push g } := by
  refine ⟨hc, ?_, by simpa only [Array.size_push] using Nat.succ_le_of_lt hlt, by simpa using hn, ?_⟩
  · refine bufEWAt_of_agree (agree_sub hA (o := 24) (k := 728) (by native_decide) ?_) (by native_decide) h.alphas
    simp only [gluedOff, gluedBytes]
    intro j hj hw
    omega
  · intro i hi
    simp only [Array.size_push] at hi
    by_cases hlt' : i < w.glued.size
    · rw [Array.getElem_push_lt hlt']
      refine gluedAt_of_agree (agree_sub hA (gluedSlot_le (Nat.lt_trans hlt' hlt)) ?_) (h.glued i hlt')
      simp only [gluedBytes, gluedOff]
      intro j hj hw
      omega
    · have he : i = w.glued.size := by omega
      subst i
      simpa only [Array.getElem_push_eq] using hg

end

end NativeRustcVmArm.Whir
