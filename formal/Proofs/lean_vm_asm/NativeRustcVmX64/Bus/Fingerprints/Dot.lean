module

public import NativeRustcVmX64.Bus.Fingerprints.Frame

namespace NativeRustcVmX64.Bus.Fingerprints

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.Bus
open NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVm (EWAt EWsAt ewOf ewsOf)

public section

variable {m d d' : MachineData} {o : Nat}

-- All offsets below name bytes from the frame including the nested return address.
theorem sub_readable {a : BitVec 64} {size off' len : Nat} (h : Readable d a size)
    (hle : off' + len ≤ size) (hpos : 0 < len) : Readable d (off a off') len := by
  refine ⟨mapped_off h.1 hle, ?_⟩
  have hw := h.2
  change (off a off').toNat + len ≤ 2 ^ 64
  change a.toNat + size ≤ 2 ^ 64 at hw
  rw [toNat_off (by omega)]
  omega

theorem apart_sub_left {a b : BitVec 64} {size off' len nb : Nat} (h : NativeRustcVm.Apart a size b nb)
    (hw : NativeRustcVm.NoWrap a size) (hle : off' + len ≤ size) (hpos : 0 < len) :
    NativeRustcVm.Apart (off a off') len b nb := by
  unfold NativeRustcVm.NoWrap at hw
  unfold NativeRustcVm.Apart at h ⊢
  rw [toNat_off (by omega)]
  omega

theorem BF.local_slice (h : BF m 0 d) (hst : StackOk m N) {j n : Nat} (hj : 8 ≤ j)
    (hend : j + 24 * n ≤ F) (hn : 0 < n) : SliceOk d (off (base m) j) (BitVec.ofNat 64 n) dotStack := by
  change j + 24 * n ≤ 368 at hend
  have hnum : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hread : Readable d (base m) (F + 8) :=
    ⟨Mapped.keeps (frame_mapped hst frame_le) h.frame.kept, frame_noWrap hst frame_le⟩
  constructor
  · rw [hnum]; exact sub_readable hread (by change j + 24 * n ≤ 376; omega) (by omega)
  · have hs := hst.1
    have ht := hst.2.1
    have hf := frame_noWrap hst frame_le
    unfold NativeRustcVm.NoWrap at hf
    change (base m).toNat + 376 ≤ 2 ^ 64 at hf
    unfold OffStack NativeRustcX64.Apart
    rw [hnum, stackBelow_callee h.sp0 hst.1, toNat_off (by omega)]
    change (base m).toNat + j + 24 * n ≤ (stackBelow m N).toNat ∨
      (stackBelow m N).toNat + (dotStack + 8) ≤ (base m).toNat + j
    rw [show (base m).toNat = (rspOf m).toNat - 368 from stackBelow_toNat (by
      have := frame_le; omega), stackBelow_toNat hs]
    change 368 + dotStack ≤ (rspOf m).toNat at hs
    change (rspOf m).toNat - 368 + j + 24 * n ≤ (rspOf m).toNat - (368 + dotStack) ∨
      (rspOf m).toNat - (368 + dotStack) + (dotStack + 8) ≤ (rspOf m).toNat - 368 + j
    omega

theorem BF.weights (h : BF m 0 d) (hst : StackOk m N) (hw : EWsOk m (reg m .rsi) 6 N)
    {n : Nat} (hn : n ≤ 6) : SliceOk d (reg m .rsi) (BitVec.ofNat 64 n) dotStack := by
  have hnum : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  constructor
  · rw [hnum]
    exact ⟨NativeRustcVm.Mapped.mono (Mapped.keeps hw.1.1 h.frame.kept) (by omega),
      NativeRustcVm.NoWrap.mono hw.1.2 (by omega)⟩
  · rw [hnum]
    exact apart_callee (Arrays.apart_symm (Arrays.apart_mono (Arrays.apart_symm hw.2) (by omega)))
      h.sp0 hst.1 dot_le

theorem BF.dot_frame (h : BF m 0 d) (hst : StackOk m N)
    {a : BitVec 64} (hsv : Saved d d') (hsp : rspOf d' = rspOf d + 8#64)
    (hch : Changes d d' dotStack a 24)
    (ha : ∀ q, NativeRustcVm.InRange a 24 q →
      (NativeRustcVm.InRange (out m) 72 q ∨ NativeRustcVm.InRange (stackBelow m N) N q) ∧
      ∀ j, 320 ≤ j → j < F + 8 → q ≠ off (base m) j) : BF m 8 d' := by
  have hall : ∀ q, (NativeRustcVm.InRange a 24 q ∨ NativeRustcVm.InRange (stackBelow d dotStack) dotStack q) →
      (NativeRustcVm.InRange (out m) 72 q ∨ NativeRustcVm.InRange (stackBelow m N) N q) ∧
      ∀ j, 320 ≤ j → j < F + 8 → q ≠ off (base m) j := by
    intro q hq
    rcases hq with hq | hq
    · exact ha q hq
    · have hq' := inRange_callee h.sp0 hst.2.1 hst.1 dot_le hq
      refine ⟨.inr hq'.1, fun j _ hj he ↦ hq'.2 ?_⟩
      rw [he]
      exact inRange_off_self hj (by native_decide)
  have hslot : ∀ p ∈ slots, 320 ≤ p.1 ∧ p.1 + 8 ≤ F := by native_decide
  refine ⟨Frame.call_slots h.frame hsv hsp hch (fun p hp i hi he ↦ ?_)
      (fun j hj he ↦ (hall _ he).2 _ (by change 320 ≤ 368 + j; omega) (by omega) rfl),
    (fun q hq ↦ (hch q fun e ↦ hq (hall q e).1).trans (h.change q hq)),
    (hsv.1 .rbx rfl).trans h.bx, (hsv.1 .rbp rfl).trans h.bp, (hsv.1 .r12 rfl).trans h.r12,
    (hsv.1 .r13 rfl).trans h.r13, (hsv.1 .r14 rfl).trans h.r14, (hsv.1 .r15 rfl).trans h.r15⟩
  have := hslot p hp
  exact (hall _ he).2 _ (by omega) (by omega) rfl

theorem apart_out_frame (hst : StackOk m N) (ho : EWsOk m (out m) 3 N) :
    NativeRustcVm.Apart (out m) 72 (base m) (F + 8) := apart_frame ho.2 hst.1 frame_le

theorem dot_external_change (hst : StackOk m N) (ho : EWsOk m (out m) 3 N) {j : Nat} (hj : j + 24 ≤ 72)
    {q : BitVec 64} (hq : NativeRustcVm.InRange (off (out m) j) 24 q) :
    (NativeRustcVm.InRange (out m) 72 q ∨ NativeRustcVm.InRange (stackBelow m N) N q) ∧
      ∀ k, 320 ≤ k → k < F + 8 → q ≠ off (base m) k := by
  have hin := inRange_of_off ho.1.2 hj hq
  refine ⟨.inl hin, fun k _ hk eq ↦ ?_⟩
  exact not_inRange_of_apart (apart_out_frame hst ho) ho.1.2 (frame_noWrap hst frame_le) hin
    (eq ▸ inRange_off_self hk (by native_decide))

theorem dot_local_change (hst : StackOk m N) {q : BitVec 64}
    (hq : NativeRustcVm.InRange (off (base m) 8) 24 q) :
    (NativeRustcVm.InRange (out m) 72 q ∨ NativeRustcVm.InRange (stackBelow m N) N q) ∧
      ∀ k, 320 ≤ k → k < F + 8 → q ≠ off (base m) k := by
  have hf := frame_noWrap hst frame_le
  refine ⟨.inr (inRange_frame_stack hst.2.1 hst.1 frame_le (inRange_of_off (hf.mono (by native_decide)) (by native_decide) hq)), ?_⟩
  rintro k hk hk' rfl
  unfold NativeRustcVm.NoWrap at hf
  rw [inRange_off_iff (by omega) (by omega)] at hq
  omega

set_option linter.concreteInstances false in
theorem keep_output_block [Labels] (hst : StackOk m N) (ho : EWsOk m (out m) 3 N)
    {rs : List (BitVec 64 × Nat)} {ret : BitVec 64} {s : SState} {p : Option Reg64} {o' lo hi : Nat}
    (hwf : (env m d rs ret).WF) (hm : Match (env m d rs ret) s d') (hs : Shape p o' lo hi s)
    {xs : List EW} (hn : 24 * xs.length ≤ 72) (hx : EWsAt d.dmem (out m) xs) : EWsAt d'.dmem (out m) xs := by
  apply bytesAt_congr hx
  intro i hi
  have hi' : i < 72 := by rw [NativeRustcVm.length_ewsBytes] at hi; omega
  refine hm.get?_mem0 hwf fun hw ↦ ?_
  have hf := written_low hwf (fun w hw ↦ (hs.2.2 w hw).1) (belowRet_of_mid hs.1) hw
  exact NativeRustcVm.Apart.not_inRange_add (apart_out_frame hst ho) ho.1.2
    (frame_noWrap hst frame_le) hi' (inRange_le hf (by omega))

theorem keep_output_dot (h : BF m 0 d) (hst : StackOk m N) (ho : EWsOk m (out m) 3 N)
    {a : BitVec 64} (hch : Changes d d' dotStack a 24)
    {xs : List EW} (hn : 24 * xs.length ≤ 72) (ha : ∀ i < 24 * xs.length,
      ¬NativeRustcVm.InRange a 24 (out m + BitVec.ofNat 64 i))
    (hx : EWsAt d.dmem (out m) xs) : EWsAt d'.dmem (out m) xs := by
  apply bytesAt_congr hx
  intro i hi
  rw [NativeRustcVm.length_ewsBytes] at hi
  refine hch _ (fun hq ↦ hq.elim (ha i hi) fun e ↦ ?_)
  have hf := (inRange_callee h.sp0 hst.2.1 hst.1 dot_le e).1
  exact NativeRustcVm.Apart.not_inRange_add ho.2 ho.1.2 (noWrap_stackBelow hst) (by omega)
    (inRange_le hf (by omega))

end
end NativeRustcVmX64.Bus.Fingerprints
