module

public import NativeRustcVmX64.Ring.Target.Exec
public meta import NativeRustcVmX64.Ring.Target.Exec

namespace NativeRustcVmX64.Ring.Target

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript LeafFrame
open NativeRustcVm.Transcript (off off_add off_off off_zero toNat_off inRange_off_iff inRange_off_self)
open NativeRustcVm (EWAt EWsAt WordAt ewOf ewsOf)
open NativeVm.Model

@[expose] public section

abbrev NoOuter := fun (_ : BitVec 64) ↦ False
abbrev Ctx (m0 : MachineData) := Body m0 F N slots NoOuter
abbrev Area (m0 : MachineData) := CallArea m0 F N L NoOuter
abbrev ImagesAt (m0 m : MachineData) := EWsAt m.dmem (loc m0 128) (images m0).toList
abbrev OutAt (m0 m : MachineData) := WordAt m.dmem (loc m0 120) (UInt64.ofBitVec (outA m0))

end

public section

variable {m0 m m' : MachineData}

lemma F_le : F ≤ N := by native_decide
lemma L_le : L ≤ F := by native_decide
lemma slots_bounds : ∀ p ∈ slots, L ≤ p.1 ∧ p.1 + 8 ≤ F := by native_decide
lemma slots_le : ∀ p ∈ slots, p.1 + 8 ≤ F := fun _ h ↦ (slots_bounds _ h).2
lemma slots_cs : ∀ p ∈ slots, calleeSaved p.2 = true := by native_decide
lemma psi_le : F + ringPsiStack ≤ N := by native_decide
lemma sq_le : F + ewSqIterStack ≤ N := by native_decide
lemma poly_le : F + polyEvalStack ≤ N := by native_decide
lemma mul_le : F + ewMulStack ≤ N := by native_decide

variable (h : RingTargetPre m0)
include h

lemma wf [Labels] {ret : BitVec 64} {vals : Nat → BitVec 64} {rest : List (BitVec 64 × Nat)}
    (hk : Kept m0.dmem m.dmem) (hr : ∀ p ∈ rest, Readable m p.1 p.2)
    (ha : ((fb m0, F + 8) :: rest).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2) :
    (frameEnv m0 m F rest vals ret).WF :=
  frame_wf ⟨fun i hi ↦ hk _ (frame_mapped h.1 F_le i hi), frame_noWrap h.1 F_le⟩ hr ha

lemma wfBare [Labels] {ret : BitVec 64} {vals : Nat → BitVec 64} (hk : Kept m0.dmem m.dmem) :
    (frameEnv m0 m F [] vals ret).WF := wf h hk nofun (List.pairwise_singleton _ _)

lemma nw (o n : Nat) (hl : o + n ≤ F + 8) : NoWrap (loc m0 o) n :=
  NativeRustcVm.NoWrap.sub (frame_noWrap h.1 F_le) hl

lemma localApart {o n o' n' : Nat} (hl : o + n ≤ F) (hl' : o' + n' ≤ F)
    (hd : o + n ≤ o' ∨ o' + n' ≤ o) : Apart (loc m0 o) n (loc m0 o') n' := by
  have hw : (fb m0).toNat + (F + 8) ≤ 2 ^ 64 := frame_noWrap h.1 F_le
  unfold Apart
  rw [toNat_off (by omega), toNat_off (by omega)]
  omega

lemma localArgAt {o n C : Nat} (hC : F + C ≤ N) (hm : Ctx m0 0 m) (ho : 8 ≤ o) (hn : o + n ≤ F) :
    Readable m (loc m0 o) n ∧ OffStack m (loc m0 o) n C := localArg h.1 hC hm.frame ho hn

lemma localAllow {o n : Nat} (hn : o + n ≤ L) : Area m0 (InRange (loc m0 o) n) :=
  localArea h.1 F_le L_le hn

lemma stackAllow {C : Nat} (hc : F + C ≤ N) (hm : Ctx m0 0 m) : Area m0 (StackWrites m C) :=
  calleeArea h.1 hc (hm.frame.sp.trans (off_zero _))

lemma stackOk {C : Nat} (hc : F + C ≤ N) (hm : Ctx m0 0 m) : StackOk m C :=
  stackOk_callee h.1 hm.frame.kept (hm.frame.sp.trans (off_zero _)) hc

lemma localNoByte {o len i : Nat} (hl : o + len ≤ F + 8) (hi : i < F + 8)
    (hd : i < o ∨ o + len ≤ i) : ¬ InRange (loc m0 o) len (loc m0 i) := by
  have hw : (fb m0).toNat + (F + 8) ≤ 2 ^ 64 := frame_noWrap h.1 F_le
  change ¬ NativeRustcVm.InRange (loc m0 o) len (loc m0 i)
  rw [inRange_off_iff (by omega) (by omega)]
  omega

lemma calleeNoByte {C i : Nat} (hc : F + C ≤ N) (hm : Ctx m0 0 m) (hi : i < F + 8) :
    ¬ StackWrites m C (loc m0 i) := by
  intro hq
  have hn := inRange_callee (hm.frame.sp.trans (off_zero _)) h.1.2.1 h.1.1 hc hq
  have hw : (fb m0).toNat + (F + 8) ≤ 2 ^ 64 := frame_noWrap h.1 F_le
  exact hn.2 (inRange_off_self hi (by omega))

omit h in
lemma keepLocal {R : BitVec 64 → Prop} {o : Nat} {bs : List UInt8}
    (hs : SameOutside m.dmem m'.dmem R) (hmiss : ∀ i, o ≤ i → i < o + bs.length → ¬ R (loc m0 i))
    (hb : NativeRustcVm.BytesAt m.dmem (loc m0 o) bs) : NativeRustcVm.BytesAt m'.dmem (loc m0 o) bs := by
  refine NativeRustcVm.BytesAt.of_sameOutside hb hs fun i hi hq ↦ ?_
  rw [off_add] at hq
  exact hmiss _ (by omega) (by omega) hq

omit h in
lemma keepImages {R : BitVec 64 → Prop} (hs : SameOutside m.dmem m'.dmem R)
    (hmiss : ∀ i, 128 ≤ i → i < 1664 → ¬R (loc m0 i)) (hh : ImagesAt m0 m) : ImagesAt m0 m' :=
  keepLocal hs (fun i hl hr ↦ hmiss i hl (by
    rwa [NativeRustcVm.length_ewsBytes, Array.length_toList, images_size] at hr)) hh

lemma blockLow [Labels] {rest vals ret S o o' n} (hm0 : Ctx m0 o m)
    (hwf : (frameEnv m0 m F rest vals ret).WF) (hm : Match (frameEnv m0 m F rest vals ret) S m')
    (hmf : MidOk F o' slots S = true) (hle : n ≤ L) (hw : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ n) :
    Ctx m0 o' m' ∧ SameOutside m.dmem m'.dmem (InRange (fb m0) n) := by
  have hs := lowFrame hwf hm (by have := L_le; omega) hw
  refine ⟨hm0.block hwf hm hmf slots_le (fun q hq ↦ hs q fun hq' ↦ hq ?_), hs⟩
  exact (localAllow h (o := 0) (by omega : 0 + n ≤ L)).own q (by simpa only [loc, off_zero] using hq')

lemma preservesInput {o : Nat} (hm : Ctx m0 o m) {a : BitVec 64} {n i : Nat}
    (hn : NoWrap a n) (ha : OffStack m0 a n N) (hi : i < n) :
    m.dmem.get? (off a i) = m0.dmem.get? (off a i) := by
  apply hm.same
  rintro (hnone | hs)
  · exact hnone.elim
  have hw : a.toNat + n ≤ 2 ^ 64 := hn
  exact NativeRustcVm.Apart.not_inRange ha hn (noWrap_stackBelow h.1)
    (inRange_off_self hi (by omega)) (inRange_mono hs (by omega))

lemma gSame {o : Nat} (hm : Ctx m0 o m) : arr m (gA m0) ringWidth = gs m0 := by
  apply congrArg List.toArray
  refine NativeRustcVm.ewsOf_congr fun j hj ↦ ?_
  exact preservesInput h hm h.2.2.2.1.1.2 h.2.2.2.1.2 hj

lemma fSame {o : Nat} (hm : Ctx m0 o m) (j : Nat) (hj : j < 8) :
    ewOf m.dmem (off (fA m0) (24 * j)) = (fs m0).getD j 0 := by
  rw [coeff_read m0 j hj]
  refine NativeRustcVm.ewOf_congr fun i hi ↦ ?_
  rw [off_add]
  exact preservesInput h hm h.2.2.1.1.2 h.2.2.1.2 (by change 24 * j + i < 192; omega)

lemma sSame {o : Nat} (hm : Ctx m0 o m) (j : Nat) (hj : j < 64) :
    ewOf m.dmem (off (sA m0) (24 * j)) = ewOf m0.dmem (off (sA m0) (24 * j)) := by
  refine NativeRustcVm.ewOf_congr fun i hi ↦ ?_
  rw [off_add]
  exact preservesInput h hm h.2.1.1.2 h.2.1.2 (by change 24 * j + i < 1536; omega)

end
end NativeRustcVmX64.Ring.Target
