module

public import NativeRustcVmArm.Ring.Coeff.Model

namespace NativeRustcVmArm.Ring.Coeff

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Ring

public section

variable {m0 m m' : MachineData} {p : Nat}

structure P (m0 : MachineData) : Prop where
  st : StackOk m0 ringCoefficientsStack
  f : Readable m0 (fA m0) 192
  fs : OffStack m0 (fA m0) 192 ringCoefficientsStack
  g : Readable m0 (gA m0) 192
  gs : OffStack m0 (gA m0) 192 ringCoefficientsStack
  o : Readable m0 (oA m0) 1536
  os : OffStack m0 (oA m0) 1536 ringCoefficientsStack
  of : Apart (oA m0) 1536 (fA m0) 192
  og : Apart (oA m0) 1536 (gA m0) 192

theorem P.intro (h : RingCoefficientsPre m0) : P m0 :=
  ⟨h.1, h.2.1.1, h.2.1.2, h.2.2.1.1, h.2.2.1.2, h.2.2.2.1.1, h.2.2.2.1.2, h.2.2.2.2.1, h.2.2.2.2.2⟩

theorem P.hN (h : P m0) : ringCoefficientsStack ≤ m0.regs.SP.toNat := h.st.2.1

theorem P.frame (h : P m0) : Readable m0 (fb m0) 288 :=
  ⟨frame_mapped h.st (by native_decide), base_noWrap (Nat.le_trans (by native_decide) h.hN)⟩

theorem slots_le : ∀ a ∈ slots, a.1 + 8 ≤ 288 := by native_decide

theorem slots_ge : ∀ a ∈ slots, 240 ≤ a.1 := by native_decide

theorem keep_cs : ∀ r ∈ keep, calleeSaved r = true := by native_decide

theorem P.off (h : P m0) {q : BitVec 64} (ho : InRange (oA m0) 1536 q) : ¬InRange (fb m0) 288 q :=
  NativeRustcVm.Apart.not_inRange (apart_frame h.hN (by native_decide) h.os) h.o.2 h.frame.2 ho

theorem P.atF_nat (h : P m0) {lo : Nat} (hl : lo ≤ 288) :
    (atF m0 lo).toNat = m0.regs.SP.toNat - 288 + lo := by
  have hn := h.frame.2
  unfold NoWrap at hn
  have hsp : (fb m0).toNat = m0.regs.SP.toNat - 288 :=
    base_toNat (Nat.le_trans (by decide : 288 ≤ ringCoefficientsStack) h.hN)
  exact (NativeRustcVm.toNat_add_ofNat (by have := m0.regs.SP.toNat_lt; omega)).trans (by rw [hsp])

theorem P.argF (h : P m0) (hf : CFr m0 m) {lo n N : Nat} (hl : lo + n ≤ 288)
    (hle : 288 + N ≤ ringCoefficientsStack) : Readable m (atF m0 lo) n ∧ OffStack m (atF m0 lo) n N := by
  refine ⟨⟨fun i hi ↦ hf.kept _ (NativeRustcVm.Mapped.sub h.frame.1 hl i hi),
    NativeRustcVm.NoWrap.sub h.frame.2 hl⟩, ?_⟩
  unfold OffStack
  apply Or.inr
  have hN := h.hN
  rw [stackBelow_eq hf.sp (by omega), base_toNat (by omega), h.atF_nat (by omega)]
  omega

theorem P.argExt (h : P m0) (hf : CFr m0 m) {a : BitVec 64} {M lo n N : Nat}
    (ha : Readable m0 a M) (hap : OffStack m0 a M ringCoefficientsStack) (hl : lo+n ≤ M) (hn : 0 < n)
    (hle : 288 + N ≤ ringCoefficientsStack) :
    Readable m (a + BitVec.ofNat 64 lo) n ∧ OffStack m (a + BitVec.ofNat 64 lo) n N := by
  refine ⟨⟨fun i hi ↦ hf.kept _ (NativeRustcVm.Mapped.sub ha.1 hl i hi), NativeRustcVm.NoWrap.sub ha.2 hl⟩, ?_⟩
  have hap' := hf.apart h.hN hap hle
  have hn' := ha.2
  unfold OffStack Apart NoWrap at *
  rw [NativeRustcVm.toNat_add_ofNat (by omega : a.toNat + lo < 2 ^ 64)]
  omega

theorem P.atFp (h : P m0) (hf : CFr m0 m) (hp : p < 8) :
    NativeRustcVm.EWAt m.dmem (fP m0 p) (fE m0 p) := by
  refine NativeRustcVm.BytesAt.of_sameOutside
    (NativeRustcVm.ewAt_of_mapped (NativeRustcVm.Mapped.sub h.f.1 (by omega : 24 * p + 24 ≤ 192)))
    hf.same fun i hi hh ↦ ?_
  rw [NativeRustcVm.length_ewBytes] at hi
  rw [NativeRustcVm.addr_add_add] at hh
  rcases hh with hh | hh
  · exact NativeRustcVm.Apart.not_inRange_add h.fs h.f.2 (base_noWrap h.hN) (by omega) hh
  · exact NativeRustcVm.Apart.not_inRange_add h.of.symm h.f.2 h.o.2 (by omega) hh

theorem row_nat (h : P m0) (hp : p < 8) : (rowA m0 p).toNat = (oA m0).toNat + 192 * p :=
  NativeRustcVm.toNat_add_ofNat (by have := h.o.2; unfold NoWrap at this; omega)

theorem body_wf (h : P m0) (b : Body m0 p m) : (envB m0 p m).WF := by
  have hp := b.lt
  have hor := NativeRustcVm.NoWrap.sub h.o.2 (by omega : 192*p+192 ≤ 1536)
  refine Env.wf_of ⟨⟨fun i hi ↦ b.fr.kept _ (h.frame.1 i hi), h.frame.2⟩,
    ⟨fun i hi ↦ b.fr.kept _ (NativeRustcVm.Mapped.sub h.o.1 (by omega) i hi), hor⟩, trivial⟩
    (List.pairwise_pair.mpr ?_)
  have hap := apart_frame h.hN (by decide : 288 ≤ ringCoefficientsStack) h.os
  have hrow := row_nat h hp
  change Apart (fb m0) 288 (rowA m0 p) 192
  change Apart (oA m0) 1536 (fb m0) 288 at hap
  unfold Apart at *
  omega

theorem body_match [Labels] (h : P m0) (b : Body m0 p m) : Match (envB m0 p m) midS m :=
  match_ofMachine ⟨rfl, fun _ ↦ frame_aligned h.st (by decide : 288 ≤ ringCoefficientsStack) (by native_decide),
      rfl, fun he ↦ False.elim (by contradiction), trivial⟩
    (by simpa [Sym.eval] using b.fr.sp)
    ⟨by simpa [Sym.eval] using b.x20, by simpa [Sym.eval] using b.x21, trivial⟩ trivial trivial trivial

/-- The updated element of `G`, the argument scratch, or the written coefficient. -/
@[expose] def window (flo fhi olo ohi : Nat) (w : Write) : Prop :=
  (w.r = 0 ∧ ((flo ≤ w.off ∧ w.off + w.n ≤ fhi) ∨ (216 ≤ w.off ∧ w.off + w.n ≤ 240))) ∨
    (w.r = 1 ∧ olo ≤ w.off ∧ w.off + w.n ≤ ohi)

theorem body_block [Labels] (h : P m0) (b : Body m0 p m) {S : SState}
    (hm : Match (envB m0 p m) S m') (hsp : S.sp = midS.sp)
    (hk : ∀ r ∈ keep, S.reg r = some (.reg r))
    {flo fhi olo ohi : Nat} (hf : fhi ≤ 240) (ho : ohi ≤ 192)
    (hw : ∀ w ∈ S.mem, window flo fhi olo ohi w) : CFr m0 m' := by
  have hp := b.lt
  refine b.fr.ofBlockW (body_match h b) hm (body_wf h b) rfl hsp
    (fun r hr ↦ ⟨.reg r, ?_, hk r hr⟩) rfl (by native_decide) h.hN slots_le fun w hm ↦ ?_
  · simp only [keep, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rcases hw w hm with ⟨hr, hwin⟩ | ⟨hr, hlo, hhi⟩
    · have hhi : w.off + w.n ≤ 240 := by rcases hwin with ⟨_, e⟩ | ⟨_, e⟩ <;> omega
      exact .inl ⟨hr, by omega, fun a ha ↦ .inl (by have := slots_ge a ha; omega)⟩
    · refine .inr ⟨by rw [hr]; native_decide, fun a n ha ↦ ?_⟩
      rw [hr] at ha
      change some (rowA m0 p, 192) = some (a,n) at ha
      cases ha
      refine ⟨by omega, fun i hi ↦ ?_⟩
      rw [NativeRustcVm.addr_add_add]
      exact NativeRustcVm.inRange_add (by omega) (by native_decide)

/-- Concrete writes of a block imply numerical address windows. -/
theorem written_windows (h : P m0) (hp : p < 8) {S : SState} {q : BitVec 64}
    {flo fhi olo ohi : Nat} (hw : ∀ w ∈ S.mem, window flo fhi olo ohi w)
    (hq : Written (envB m0 p m) S q) :
    (m0.regs.SP.toNat - 288 + flo ≤ q.toNat ∧ q.toNat < m0.regs.SP.toNat - 288 + fhi) ∨
    (m0.regs.SP.toNat - 288 + 216 ≤ q.toNat ∧ q.toNat < m0.regs.SP.toNat - 288 + 240) ∨
    ((oA m0).toNat + 192*p + olo ≤ q.toNat ∧ q.toNat < (oA m0).toNat + 192*p + ohi) := by
  obtain ⟨w, hw', a, n, ha, h0, h1⟩ := hq
  rcases hw w hw' with ⟨hr, hwin⟩ | ⟨hr, hlo, hhi⟩
  · rw [hr] at ha
    change some (fb m0, 288) = some (a,n) at ha
    cases ha
    rw [base_toNat (Nat.le_trans (by decide : 288 ≤ ringCoefficientsStack) h.hN)] at h0 h1
    rcases hwin with ⟨hl, hh⟩ | ⟨hl, hh⟩
    · exact .inl ⟨by omega, by omega⟩
    · exact .inr (.inl ⟨by omega, by omega⟩)
  · rw [hr] at ha
    change some (rowA m0 p, 192) = some (a,n) at ha
    cases ha
    rw [row_nat h hp] at h0 h1
    exact .inr (.inr ⟨by omega, by omega⟩)

theorem g_block [Labels] (h : P m0) (b : Body m0 p m) {S : SState}
    (hm : Match (envB m0 p m) S m') {flo fhi olo ohi j : Nat}
    (hw : ∀ w ∈ S.mem, window flo fhi olo ohi w) (ho : ohi ≤ 192)
    (hj : j < 8) (hs : 24*j+24 ≤ flo ∨ fhi ≤ 24*j) {x : EW}
    (hx : NativeRustcVm.EWAt m.dmem (atF m0 (24*j)) x) :
    NativeRustcVm.EWAt m'.dmem (atF m0 (24*j)) x := by
  refine NativeRustcVm.BytesAt.of_sameOutside hx (hm.sameOutside (body_wf h b)) fun i hi hq ↦ ?_
  rw [NativeRustcVm.length_ewBytes] at hi
  have hw' := written_windows h b.lt hw hq
  rw [NativeRustcVm.addr_add_add, h.atF_nat (by omega)] at hw'
  have hap := apart_frame h.hN (by decide : 288 ≤ ringCoefficientsStack) h.os
  change Apart (oA m0) 1536 (fb m0) 288 at hap
  unfold Apart at hap
  rw [base_toNat (Nat.le_trans (by decide : 288 ≤ ringCoefficientsStack) h.hN)] at hap
  have := b.lt
  omega

theorem out_block [Labels] (h : P m0) (b : Body m0 p m) {S : SState}
    (hm : Match (envB m0 p m) S m') {flo fhi olo ohi : Nat}
    (hw : ∀ w ∈ S.mem, window flo fhi olo ohi w) (hf : fhi ≤ 240)
    {L : List EW} (hl : 24*L.length ≤ 192*p+olo) (hl' : 24*L.length ≤ 1536)
    (hx : NativeRustcVm.EWsAt m.dmem (oA m0) L) : NativeRustcVm.EWsAt m'.dmem (oA m0) L := by
  refine NativeRustcVm.BytesAt.of_sameOutside hx (hm.sameOutside (body_wf h b)) fun i hi hq ↦ ?_
  rw [NativeRustcVm.length_ewsBytes] at hi
  have hw' := written_windows h b.lt hw hq
  rw [NativeRustcVm.toNat_add_ofNat (by have := h.o.2; unfold NoWrap at this; omega)] at hw'
  have hap := apart_frame h.hN (by decide : 288 ≤ ringCoefficientsStack) h.os
  change Apart (oA m0) 1536 (fb m0) 288 at hap
  unfold Apart at hap
  rw [base_toNat (Nat.le_trans (by decide : 288 ≤ ringCoefficientsStack) h.hN)] at hap
  omega

theorem out_call (h : P m0) {N lo n : Nat} (hf : CFr m0 m) (hN : 288 + N ≤ ringCoefficientsStack)
    (hs : SameOutside m.dmem m'.dmem fun q ↦ InRange (stackBelow m N) N q ∨ InRange (atF m0 lo) n q)
    (hlo : lo+n ≤ 288) {L : List EW} (hl : 24*L.length ≤ 1536)
    (hx : NativeRustcVm.EWsAt m.dmem (oA m0) L) : NativeRustcVm.EWsAt m'.dmem (oA m0) L := by
  refine NativeRustcVm.BytesAt.of_sameOutside hx hs fun i hi hg ↦ ?_
  rw [NativeRustcVm.length_ewsBytes] at hi
  rcases hg with hg | hg
  · exact NativeRustcVm.Apart.not_inRange_add (hf.apart h.hN h.os hN) h.o.2
      (noWrap_stackBelow (hf.stackOk h.st (by native_decide) hN)) (by omega) hg
  · exact h.off (NativeRustcVm.inRange_add (by omega) (by native_decide))
      (NativeRustcVm.InRange.of_sub hg h.frame.2 hlo)

theorem g_keep (h : P m0) {N lo n : Nat} (hf : CFr m0 m) (hN : 288 + N ≤ ringCoefficientsStack)
    (hs : SameOutside m.dmem m'.dmem fun q ↦ InRange (stackBelow m N) N q ∨ InRange (atF m0 lo) n q)
    (hlo : 192 ≤ lo) (hhi : lo+n ≤ 288) {b : Nat} (hb : b < 8) {x : EW}
    (hx : NativeRustcVm.EWAt m.dmem (atF m0 (24*b)) x) :
    NativeRustcVm.EWAt m'.dmem (atF m0 (24*b)) x := by
  refine NativeRustcVm.BytesAt.of_sameOutside hx hs fun i hi hg ↦ ?_
  rw [NativeRustcVm.length_ewBytes] at hi
  rw [NativeRustcVm.addr_add_add] at hg
  have hn := h.hN
  have hs' := hf.stackOk h.st (by native_decide) hN
  rcases hg with hg | hg
  · rw [Sym.inRange_iff (noWrap_stackBelow hs'), stackBelow_eq hf.sp (by omega),
      base_toNat (by omega), h.atF_nat (by omega)] at hg
    omega
  · rw [Sym.inRange_iff (NativeRustcVm.NoWrap.sub h.frame.2 hhi), h.atF_nat (by omega),
      h.atF_nat (by omega)] at hg
    omega

end

end NativeRustcVmArm.Ring.Coeff
