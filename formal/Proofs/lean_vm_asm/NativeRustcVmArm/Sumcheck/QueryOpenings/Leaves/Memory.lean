module

public import NativeRustcVmArm.Sumcheck.QueryOpenings.Leaves.Blocks
public import NativeRustcVm.Transcript.Update

/-! The leaf loop writes the digest temporary, callee stack and first node array. -/

namespace NativeRustcVmArm.Sumcheck.QueryOpenings

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Transcript NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVm (Region WordAt WordsAt)

@[expose] public section

abbrev leafStackBase (m0 : MachineData) := stackBelow m0 (frameBytes + keccak256WordsLeafStack)
abbrev leafDigest (m0 : MachineData) := off (fb m0) 80
abbrev leafNodes (m0 : MachineData) := off (merkle m0) 1808

/-- The loop may change the hash's stack, the temporary digest and the first node array. -/
def LeafWrites (m0 : MachineData) (p : BitVec 64) : Prop :=
  InRange (leafStackBase m0) keccak256WordsLeafStack p ∨ InRange (leafDigest m0) 32 p ∨
    InRange (leafNodes m0) 9040 p

end

public section

variable [Labels] {a : Region} {s : TState} {Q : Array UInt64} {m0 d d' : MachineData}

omit [Labels] in
/-- An interval contained in a non-wrapping region also does not wrap. -/
theorem leafNwOff {b : BitVec 64} {N o n : Nat} (h : NoWrap b N) (hn : o + n ≤ N) (hp : 0 < n) :
    NoWrap (off b o) n := by
  unfold NoWrap at h ⊢
  rw [toNat_off (by omega)]
  omega

theorem leafStackEq (h : QueryOpeningsPre a s Q m0) (hd : BodyAt m0 d) :
    stackBelow d keccak256WordsLeafStack = leafStackBase m0 := by
  have hn := h.1.2.1
  have := leaf_stack_le
  have hF := frame_le
  have he := stackBelow_frame (n := frameBytes + keccak256WordsLeafStack) hd.frame.sp (by omega) (Nat.le_add_right _ _)
  rw [Nat.add_sub_cancel_left] at he
  exact he

theorem leafStackOk (h : QueryOpeningsPre a s Q m0) (hd : BodyAt m0 d) : StackOk d keccak256WordsLeafStack :=
  stackOk_callee h.1 hd.frame.kept hd.frame.sp frame_le (by native_decide) leaf_stack_le

theorem leafFullNw (h : QueryOpeningsPre a s Q m0) :
    NoWrap (stackBelow m0 queryOpeningsStack) queryOpeningsStack := by
  unfold NoWrap
  rw [toNat_stackBelow h.1.2.1]
  have := m0.regs.SP.toNat_lt
  have := h.1.2.1
  omega

theorem leafRangeStack (h : QueryOpeningsPre a s Q m0) {p : BitVec 64}
    (hp : InRange (leafStackBase m0) keccak256WordsLeafStack p) :
    InRange (stackBelow m0 queryOpeningsStack) queryOpeningsStack p ∧ ¬ InRange (fb m0) frameBytes p := by
  have hn := h.1.2.1
  have := leaf_stack_le
  have hF := frame_le
  have hN : frameBytes + keccak256WordsLeafStack ≤ queryOpeningsStack := by omega
  have he : leafStackBase m0 = off (stackBelow m0 queryOpeningsStack)
      (queryOpeningsStack - (frameBytes + keccak256WordsLeafStack)) := by
    apply BitVec.eq_of_toNat_eq
    rw [show (leafStackBase m0).toNat = m0.regs.SP.toNat - (frameBytes + keccak256WordsLeafStack) from
      toNat_stackBelow (by omega), toNat_off (by rw [toNat_stackBelow hn]; have := m0.regs.SP.toNat_lt; omega),
      toNat_stackBelow hn]
    omega
  refine ⟨inRange_of_off (leafFullNw h) (by omega) (he ▸ hp), ?_⟩
  exact not_frame_of_callee (n := frameBytes + keccak256WordsLeafStack) (F := frameBytes)
    (by omega) (Nat.le_add_right _ _) hp

omit [Labels] in
theorem leafApartPoint {b c p : BitVec 64} {n k : Nat} (hb : NoWrap b n) (hc : NoWrap c k)
    (ha : Apart b n c k) (hp : InRange b n p) (hq : InRange c k p) : False := by
  rw [inRange_iff hb] at hp
  rw [inRange_iff hc] at hq
  unfold Apart at ha
  omega

theorem leafNotFrame (h : QueryOpeningsPre a s Q m0) {j : Nat} (hj : j < frameBytes)
    (ho : j < 80 ∨ 112 ≤ j) : ¬ LeafWrites m0 (off (fb m0) j) := by
  have hf := frame_no_wrap h
  have hm := pre_merkle h
  have hi : InRange (fb m0) frameBytes (off (fb m0) j) := inRange_off_self hj (by native_decide)
  rintro (hs | hs | hs)
  · exact (leafRangeStack h hs).2 hi
  · have hj64 : j < 2 ^ 64 := lt_trans hj (by native_decide)
    change NativeRustcVm.InRange (off (fb m0) 80) 32 (off (fb m0) j) at hs
    rw [inRange_off_iff hj64 (by native_decide)] at hs
    omega
  · have hm' := inRange_of_off hm.2.1 (o := 1808) (n := 9040) (by native_decide) hs
    exact leafApartPoint hm.2.1 hf (apart_frame hm.2.2.2.2.1 h.1.2.1 frame_le) hm' hi

theorem leafNotPos (h : QueryOpeningsPre a s Q m0) {j : Nat} (hj : j < 1808) :
    ¬ LeafWrites m0 (off (merkle m0) j) := by
  have hm := pre_merkle h
  have hi : InRange (merkle m0) merkleBytes (off (merkle m0) j) :=
    inRange_off_self (lt_of_lt_of_le hj (by native_decide)) (by native_decide)
  rintro (hs | hs | hs)
  · exact leafApartPoint hm.2.1 (leafFullNw h) hm.2.2.2.2.1 hi (leafRangeStack h hs).1
  · exact leafApartPoint hm.2.1 (frame_no_wrap h)
      (apart_frame hm.2.2.2.2.1 h.1.2.1 frame_le) hi (inRange_of_off (frame_no_wrap h) (by native_decide) hs)
  · have hj64 : j < 2 ^ 64 := lt_trans hj (by native_decide)
    change NativeRustcVm.InRange (off (merkle m0) 1808) 9040 (off (merkle m0) j) at hs
    rw [inRange_off_iff hj64 (by native_decide)] at hs
    omega

theorem leafNotArea (h : QueryOpeningsPre a s Q m0) {j : Nat} (hj : j < a.size) :
    ¬ LeafWrites m0 (off a.addr j) := by
  have ha : NoWrap a.addr a.size := Nat.le_of_lt (pre_tstate h).proof_end
  have hm := pre_merkle h
  have hp : InRange a.addr a.size (off a.addr j) := inRange_off_self hj (by unfold NoWrap at ha; omega)
  have hap := (pre_state_ok h).2.1
  rintro (hs | hs | hs)
  · exact leafApartPoint ha (leafFullNw h) hap hp (leafRangeStack h hs).1
  · exact leafApartPoint ha (leafFullNw h) hap hp
      (inRange_frame_stack h.1.2.1 frame_le (inRange_of_off (frame_no_wrap h) (by native_decide) hs))
  · exact leafApartPoint hm.2.1 ha hm.2.2.2.1
      (inRange_of_off hm.2.1 (o := 1808) (n := 9040) (by native_decide) hs) hp

theorem rows_leaf_keep (h : QueryOpeningsPre a s Q m0) {rows : RowsW}
    (hs : SameOutside d.dmem d'.dmem (LeafWrites m0)) (hr : RowsAt d.dmem (off (fb m0) 32) a (merkle m0) rows) :
    RowsAt d'.dmem (off (fb m0) 32) a (merkle m0) rows := by
  have hF : Agree d.dmem d'.dmem (fb m0) frameBytes (fun j ↦ 80 ≤ j ∧ j < 112) :=
    fun j hj ho ↦ hs _ (leafNotFrame h hj (by omega))
  have hA : Agree d.dmem d'.dmem a.addr a.size (fun _ ↦ False) := fun j hj _ ↦ hs _ (leafNotArea h hj)
  have hw : ∀ {o : Nat} {w : UInt64}, o + 8 ≤ 80 → WordAt d.dmem (off (fb m0) o) w →
      WordAt d'.dmem (off (fb m0) o) w := fun ho hh ↦
    wordAt_agree hF (ho.trans (by native_decide)) (fun _ _ hno ↦ by omega) hh
  have hp := hr.positions
  have hpl : 8 * rows.positions.toList.length ≤ 1808 := by
    have := hp.1
    have hcap : queryCap = 226 := rfl
    omega
  refine ⟨SliceAt.agree hF hA (by native_decide) (by omega) hr.bytes, ?_, ?_, ⟨hp.1, ?_⟩, ?_, ?_,
    hr.width_le, hr.bytes_len⟩
  · rw [off_off]; exact hw (by native_decide) (by simpa only [off_off] using hr.positions_ptr)
  · rw [off_off]; exact hw (by native_decide) (by simpa only [off_off] using hr.positions_len)
  · exact bytesAt_congr hp.2 fun j hj ↦ hs _ (leafNotPos h (by rw [length_flatMap_wordBytes] at hj; omega))
  · rw [off_off]; exact hw (by native_decide) (by simpa only [off_off] using hr.row)
  · rw [off_off]; exact hw (by native_decide) (by simpa only [off_off] using hr.zeros)

theorem leafWrites_work (h : QueryOpeningsPre a s Q m0) {p : BitVec 64} (hp : LeafWrites m0 p) : Work m0 p := by
  rcases hp with hp | hp | hp
  · exact Or.inr (Or.inr (leafRangeStack h hp).1)
  · exact frame_work h (inRange_of_off (frame_no_wrap h) (by native_decide) hp)
  · exact Or.inr (Or.inl (inRange_of_off (pre_merkle h).2.1 (o := 1808) (n := 9040) (by native_decide) hp))

end
end NativeRustcVmArm.Sumcheck.QueryOpenings
