module

public import NativeRustcVmArm.Ring.Target.Basic

namespace NativeRustcVmArm.Ring.Target

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Ring

public section

variable {m0 m m' : MachineData}

structure P (m0 : MachineData) : Prop where
  st : StackOk m0 ringTargetStack
  o : Readable m0 (oA m0) 24
  os : OffStack m0 (oA m0) 24 ringTargetStack
  s : Readable m0 (sA m0) 1536
  ss : OffStack m0 (sA m0) 1536 ringTargetStack
  f : Readable m0 (fA m0) 192
  fs : OffStack m0 (fA m0) 192 ringTargetStack
  g : Readable m0 (gA m0) 192
  gs : OffStack m0 (gA m0) 192 ringTargetStack

theorem P.intro (h : RingTargetPre m0) : P m0 :=
  ⟨h.1, h.2.1.1, h.2.1.2, h.2.2.1.1, h.2.2.1.2, h.2.2.2.1.1, h.2.2.2.1.2, h.2.2.2.2.1, h.2.2.2.2.2⟩

theorem P.hN (h : P m0) : ringTargetStack ≤ m0.regs.SP.toNat := h.st.2.1

theorem P.frame (h : P m0) : Readable m0 (fb m0) 1712 :=
  ⟨frame_mapped h.st (by native_decide), base_noWrap (Nat.le_trans (by native_decide) h.hN)⟩

theorem P.atF_nat (h : P m0) {lo : Nat} (hl : lo ≤ 1712) :
    (atF m0 lo).toNat = m0.regs.SP.toNat - 1712 + lo := by
  have hn := h.frame.2
  unfold NoWrap at hn
  have hsp : (fb m0).toNat = m0.regs.SP.toNat - 1712 :=
    base_toNat (Nat.le_trans (by decide : 1712 ≤ ringTargetStack) h.hN)
  exact (NativeRustcVm.toNat_add_ofNat (by have := m0.regs.SP.toNat_lt; omega)).trans (by rw [hsp])

theorem P.argF (h : P m0) (hf : TFr m0 m) {lo n N : Nat} (hl : lo + n ≤ 1712)
    (hle : 1712 + N ≤ ringTargetStack) : Readable m (atF m0 lo) n ∧ OffStack m (atF m0 lo) n N := by
  refine ⟨⟨fun i hi ↦ hf.kept _ (NativeRustcVm.Mapped.sub h.frame.1 hl i hi),
    NativeRustcVm.NoWrap.sub h.frame.2 hl⟩, ?_⟩
  unfold OffStack
  apply Or.inr
  have hN := h.hN
  rw [stackBelow_eq hf.sp (by omega), base_toNat (by omega), h.atF_nat (by omega)]
  omega

theorem P.argExt (h : P m0) (hf : TFr m0 m) {a : BitVec 64} {M lo n N : Nat}
    (ha : Readable m0 a M) (hap : OffStack m0 a M ringTargetStack) (hl : lo+n ≤ M) (hn : 0 < n)
    (hle : 1712 + N ≤ ringTargetStack) :
    Readable m (a + BitVec.ofNat 64 lo) n ∧ OffStack m (a + BitVec.ofNat 64 lo) n N := by
  refine ⟨⟨fun i hi ↦ hf.kept _ (NativeRustcVm.Mapped.sub ha.1 hl i hi), NativeRustcVm.NoWrap.sub ha.2 hl⟩, ?_⟩
  have hap' := hf.apart h.hN hap hle
  have hn' := ha.2
  unfold OffStack Apart NoWrap at *
  rw [NativeRustcVm.toNat_add_ofNat (by omega : a.toNat + lo < 2 ^ 64)]
  omega

theorem P.input (h : P m0) (hf : TFr m0 m) {a : BitVec 64} {n o k : Nat}
    (hr : Readable m0 a n) (ha : OffStack m0 a n ringTargetStack) (ho : o+k ≤ n) :
    ∀ i < k, m.dmem.get? (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      m0.dmem.get? (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  intro i hi
  apply hf.same
  rw [NativeRustcVm.addr_add_add]
  rintro (hh | hh)
  · exact NativeRustcVm.Apart.not_inRange_add ha hr.2 (base_noWrap h.hN) (by omega) hh
  · exact hh

theorem P.inputEW (h : P m0) (hf : TFr m0 m) {a : BitVec 64} {n o : Nat}
    (hr : Readable m0 a n) (ha : OffStack m0 a n ringTargetStack) (ho : o+24 ≤ n) :
    NativeRustcVm.EWAt m.dmem (a + BitVec.ofNat 64 o) (NativeRustcVm.ewOf m0.dmem (a+BitVec.ofNat 64 o)) := by
  intro i hi
  have hi' : i < 24 := by simpa only [NativeRustcVm.length_ewBytes] using hi
  rw [h.input hf hr ha ho i hi']
  exact NativeRustcVm.ewAt_of_mapped (NativeRustcVm.Mapped.sub hr.1 ho) i hi

theorem slots_le : ∀ a ∈ slots, a.1+8 ≤ 1712 := by native_decide


theorem eval_ptr [Labels] (m0 m : MachineData) (o : Nat) :
    (Sym.ptr 0 (o : Int)).eval (envT m0 m) = atF m0 o := by
  simp only [Sym.eval, BitVec.ofInt_natCast]
  rfl

theorem range_sub (h : P m0) {a b n k : Nat} {q : BitVec 64}
    (ha : a+k ≤ 1712) (hb : b + n ≤ k) (hq : InRange (atF m0 (a+b)) n q) :
    InRange (atF m0 a) k q := by
  change InRange (fb m0 + BitVec.ofNat 64 (a+b)) n q at hq
  rw [← NativeRustcVm.addr_add_add] at hq
  exact NativeRustcVm.InRange.of_sub hq (NativeRustcVm.NoWrap.sub h.frame.2 ha) hb
theorem slots_ge : ∀ a ∈ slots, 1632 ≤ a.1 := by native_decide

theorem keep_cs : ∀ r ∈ keep, calleeSaved r = true := by native_decide

theorem env_wf (h : P m0) (hf : TFr m0 m) : (envT m0 m).WF :=
  Env.wf_of ⟨⟨fun i hi ↦ hf.kept _ (h.frame.1 i hi), h.frame.2⟩, trivial⟩ (List.pairwise_singleton _ _)

theorem env_match [Labels] (h : P m0) (hf : TFr m0 m) : Match (envT m0 m) midT m :=
  match_ofMachine ⟨rfl, fun _ ↦ frame_aligned h.st (by decide : 1712 ≤ ringTargetStack) (by native_decide), trivial⟩
    (by simpa [Sym.eval] using hf.sp) trivial trivial trivial trivial

theorem imgs_length : (imgs m0).toList.length = 64 := by simp [arr, coeffCount]

theorem imgs_get {j : Nat} (hj : j < (imgs m0).toList.length) : (imgs m0).toList[j] = img m0 j := by
  simp only [arr, Array.toList_map, List.getElem_map, List.toList_toArray]
  rw [NativeRustcVm.getElem_ewsOf]
  rfl

theorem fl_get {j : Nat} (hj : j < 8) :
    (fl m0).getD j 0 = NativeRustcVm.ewOf m0.dmem (fA m0 + BitVec.ofNat 64 (24*j)) := by
  change (arr m0 m0.regs.X2 ringWidth).getD j 0 = _
  unfold arr
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray,
    List.getElem?_eq_getElem (by rwa [NativeRustcVm.length_ewsOf]), NativeRustcVm.getElem_ewsOf]
  rfl

/-- The subregion used for a block's loaded witnesses is preserved by writes to other offsets. -/
theorem keep_block [Labels] (h : P m0) (hf : TFr m0 m) {S : SState} (hm : Match (envT m0 m) S m')
    {o n : Nat} {bs : List UInt8} (hv : NativeRustcVm.BytesAt m.dmem (atF m0 o) bs)
    (hn : bs.length ≤ n) (ho : o+n ≤ 1712)
    (hw : ∀ w ∈ S.mem, w.r = 0 ∧ (w.off+w.n ≤ o ∨ o+n ≤ w.off)) :
    NativeRustcVm.BytesAt m'.dmem (atF m0 o) bs := by
  refine NativeRustcVm.BytesAt.of_sameOutside hv (hm.sameOutside (env_wf h hf)) fun i hi ⟨w, hw', a, s, ha, h0, h1⟩ ↦ ?_
  obtain ⟨hr, hw⟩ := hw w hw'
  rw [hr] at ha
  change some (fb m0,1712) = some (a,s) at ha
  cases ha
  rw [NativeRustcVm.addr_add_add, h.atF_nat (by omega)] at h0 h1
  rw [base_toNat (Nat.le_trans (by decide : 1712 ≤ ringTargetStack) h.hN)] at h0 h1
  omega

theorem fr_block [Labels] (h : P m0) (hf : TFr m0 m) {S : SState} (hm : Match (envT m0 m) S m')
    (hsp : S.sp = midT.sp) (h27 : S.reg .X27 = some (.reg .X27)) (h28 : S.reg .X28 = some (.reg .X28))
    (hw : ∀ w ∈ S.mem, w.r = 0 ∧ w.off+w.n ≤ 1632) : TFr m0 m' :=
  hf.ofBlockW (env_match h hf) hm (env_wf h hf) rfl hsp
    (fun r hr ↦ by
      rcases (show r = .X27 ∨ r = .X28 by simpa [keep] using hr) with rfl | rfl
      · exact ⟨_, rfl, h27⟩
      · exact ⟨_, rfl, h28⟩) rfl (by native_decide) h.hN slots_le fun w hw' ↦ by
    obtain ⟨hr, hb⟩ := hw w hw'
    exact .inl ⟨hr, by omega, fun a ha ↦ .inl (by have := slots_ge a ha; omega)⟩

theorem keep_call (h : P m0) (hf : TFr m0 m) {N o n : Nat} {bs : List UInt8}
    (hN : 1712 + N ≤ ringTargetStack) (hv : NativeRustcVm.BytesAt m.dmem (atF m0 o) bs)
    (hn : bs.length ≤ n) (ho : o+n ≤ 1712)
    {W : BitVec 64 → Prop} (hs : SameOutside m.dmem m'.dmem fun q ↦ InRange (stackBelow m N) N q ∨ W q)
    (hw : ∀ i < n, ¬ W (atF m0 o + BitVec.ofNat 64 i)) : NativeRustcVm.BytesAt m'.dmem (atF m0 o) bs := by
  refine NativeRustcVm.BytesAt.of_sameOutside hv hs fun i hi hw' ↦ ?_
  rcases hw' with hh | hh
  · have hstack := hf.stackOk h.st (by native_decide) hN
    have hN' := h.hN
    rw [Sym.inRange_iff (noWrap_stackBelow hstack), stackBelow_eq hf.sp (by omega),
      base_toNat (by omega), NativeRustcVm.addr_add_add, h.atF_nat (by omega)] at hh
    omega
  · exact hw i (by omega) hh

theorem apart_frame_range (h : P m0) {a b n k : Nat} (hn : a+n ≤ 1712) (hk : b+k ≤ 1712)
    (hw : a+n ≤ b ∨ b+k ≤ a) : Apart (atF m0 a) n (atF m0 b) k :=
  NativeRustcVm.apart_of_le h.frame.2 hn hk hw

end

end NativeRustcVmArm.Ring.Target
