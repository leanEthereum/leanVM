module

public import X86.Pilot.FvPHC7d

/-!
# `leanvm_fv_prove`'s guest: what a walk from 274 keeps

`xr_fa`: no frame word is written. `k274`: at a leaf of `w274` (the record stored in the new block, frame bytes below
the frame written), the loop's facts, the pending blocks with the stored `RHint`'s tag and owned vector, the frame's
words, the registry.
-/

namespace X86.Pilot.FvPH

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.DropCoord (bufB szOf capOf ptrOf lenOf mem_buf SameB)
open X86.Pilot.NodeAggModel X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn
open X86.Pilot.FvPG (FW)
open X86.Pilot.FvPHCWalks

@[expose] public section

section
variable [XHost] [AllocModel] {k K Kn : Nat} {M : Ms} {m : MachineData}

/-- **No frame byte** is written from 274. -/
theorem xr_fa (hpre : Pre K Kn M m) {R : BitVec 64} (hR : ∀ i < 40, m.dmem.get? (R + BitVec.ofNat 64 i) = none)
    {lim : List (Nat × Nat × Nat)} (hl : ∀ p ∈ lim, 8 ≤ p.2.1 ∧ p.2.2 ≤ 16) {o : Nat} (ho : o < 19608) :
    ¬XR m R lim (fa m o) := by
  rintro (h | h)
  · exact ByteVecKit.fresh_not hR (frD hpre ho) h
  · refine FvPG.fw_off hpre h (fun p hp => by have := hl p hp; omega) (o := o) (n := 1) (by omega)
      (fun p hp => .inl (by have := hl p hp; omega)) ?_
    unfold InRange
    simp

/-- **What a walk from 274 keeps** (`d` at 274, `d1` at the leaf). -/
structure K274 (m : MachineData) (j : Nat) (hd : List Nat) (ops : List (List Nat)) (l : Nat)
    (hs : List (Nat × List HintV)) (rest : List UInt8) (h : HintV) (rest2 : List UInt8)
    (lim : List (Nat × Nat × Nat))
    (d d1 : MachineData) : Prop where
  so : SameOutside d.dmem d1.dmem (XR m (reg d .rax) lim)
  kp : Kept d.dmem d1.dmem
  lv : ∀ q, live d1.dmem q = live d.dmem q
  hl : HL m j hd ops l hs rest d1.dmem
  rd : RdAt m d1.dmem rest2
  wk : ∀ o n, o + n ≤ 19608 → wordN d1.dmem (fa m o) n = wordN d.dmem (fa m o) n
  wk8 : ∀ o, o + 8 ≤ 19608 → word d1.dmem (fa m o) = word d.dmem (fa m o)
  vec : ∃ cap ptr, HS m d1.dmem (vb d1.dmem cap ptr ++ [(reg d .rax, 40)]) ∧
    Drop4.tg d1.dmem (reg d .rax) = h.w.getD 0 0 ∧ Drop4.rblk d1.dmem (reg d .rax) = vb d1.dmem cap ptr
  dec : RDec d1.dmem (reg d .rax) h

/-- **A leaf of `w274`**: what it keeps. -/
theorem k274 (hpre : Pre K Kn M m) {j : Nat} {hd : List Nat} {ops : List (List Nat)} {l : Nat}
    {hs : List (Nat × List HintV)} {rest : List UInt8} {pc : Nat} {h : HintV} {rest2 : List UInt8}
    {d0 : MachineData} {st : MachineState} (hA : A274 k K m j hd ops l hs rest pc h rest2 d0 st) {ret : BitVec 64}
    (hwf : (E274 m st.data ret).WF) {S : SState} (hr : recW S = true) (hr2 : recW2 S = true)
    (hrg : S.regions = [19680, 40]) {lim : List (Nat × Nat × Nat)}
    (hww : writesWithin S (lim ++ [(1, 0, 40)]) = true) (hl0 : ∀ p ∈ lim, p.1 = 0)
    (hl : ∀ p ∈ lim, 8 ≤ p.2.1 ∧ p.2.2 ≤ 16) {d1 : MachineData} (hm1 : Match (E274 m st.data ret) S d1) :
    K274 m j hd ops l hs rest h rest2 lim st.data d1 := by
  have hk := hA.bd.kept
  obtain ⟨cap, ptr, hvr, hS⟩ := hA.vec
  have hRm : (reg st.data .rax, 40) ∈ vb st.data.dmem cap ptr ++ [(reg st.data .rax, 40)] :=
    List.mem_append_right _ (List.mem_singleton_self _)
  have hR := hS.own _ (List.mem_append_right _ hRm)
  have hl8 : ∀ p ∈ lim, 8 ≤ p.2.1 ∧ p.2.2 ≤ 19624 := fun p hp => ⟨(hl p hp).1, by have := hl p hp; omega⟩
  have hso := xr_of hwf hR.2.2.2.1 hm1 hww hl0
  have hk1 : Kept st.data.dmem d1.dmem := hm1.kept hwf
  have mF : ∀ o, o < 19608 → ¬XR m (reg st.data .rax) lim (fa m o) := fun o ho => xr_fa hpre hR.2.2.2.2.2.2 hl ho
  have wk : ∀ o, o + 8 ≤ 19608 → word d1.dmem (fa m o) = word st.data.dmem (fa m o) := fun o ho =>
    hso.word fun j hj => by rw [FvPNode.fa_add]; exact mF _ (by omega)
  have wkN : ∀ o n, o + n ≤ 19608 → wordN d1.dmem (fa m o) n = wordN st.data.dmem (fa m o) n := fun o n ho =>
    wordN_congr fun j hj => hso _ (by rw [FvPNode.fa_add]; exact mF _ (by omega))
  have hlv : ∀ q, live d1.dmem q = live st.data.dmem q := congrFun (live_congr fun i hi => hso _ (by
    rintro (hq | hq)
    · exact not_inRange_of_apart hR.2.2.2.2.1.symm base_nw hR.2.2.2.1 hi hq
    · exact (FvPG.fw_data hpre hq hl8).2 i hi rfl))
  have hdi := hS.dist
  rw [← List.append_assoc] at hdi
  obtain ⟨-, -, hx⟩ := List.pairwise_append.mp hdi
  have hX : ∀ b ∈ hbl m st.data.dmem ++ vb st.data.dmem cap ptr, ∀ i < b.2,
      ¬XR m (reg st.data .rax) lim (b.1 + BitVec.ofNat 64 i) := fun b hb i hi => by
    have ho := hS.own b (by rw [← List.append_assoc]; exact List.mem_append_left _ hb)
    rintro (hq | hq)
    · exact not_inRange_of_apart (hx b hb _ (List.mem_singleton_self _)).2 ho.2.2.2.1 hR.2.2.2.1 hi hq
    · have := (FvPG.fw_data hpre hq hl8).1
      rw [ho.2.2.2.2.2.2 i hi] at this
      cases this
  obtain ⟨hS1, hh1⟩ := hs_keepR hS hA.hl.hints hso hX hlv hk1 (wk 480 (by decide)) (wk 488 (by decide))
    (wk 6384 (by decide)) (wk 6392 (by decide)) (wk 6400 (by decide))
  have hvb : vb d1.dmem cap ptr = vb st.data.dmem cap ptr :=
    vb_eq fun b hb => hS1.own b (List.mem_append_right _ (List.mem_append_left _ hb))
  obtain ⟨htg, hrb⟩ := rec274 hpre hA hwf hr hrg hm1 hvr fun q => by unfold szOf; rw [hlv]
  obtain ⟨hwd, h112, h104⟩ := hA.hl.hd
  have hd2 : HdAt m d1.dmem hd := by
    refine ⟨hwd.keep hso fun p hp j hj hq => ?_, (wkN 112 4 (by decide)).trans h112,
      (wkN 104 4 (by decide)).trans h104⟩
    have hp1 : p.1 ≤ 264 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl
    exact mF (p.1 + j) (by omega) (by rw [← FvPG.fa_eq]; exact hq)
  have hrd : RdAt m d1.dmem rest2 := by
    refine ⟨hA.rd.ws.keep hso fun p hp j hj hq => ?_, hA.rd.le, hA.rd.sfx⟩
    have hp1 : p.1 ≤ 10616 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl
    exact mF (p.1 + j) (by omega) (by rw [← FvPG.fa_eq]; exact hq)
  have hops := hA.hl.ops
  have hops2 : OpsAt d1.dmem (fa m 480) ops := by
    have hmem : capAt st.data.dmem (fa m 480) ≠ 0 →
        (ptrAt st.data.dmem (fa m 480), capAt st.data.dmem (fa m 480) * 40) ∈
          hbl m st.data.dmem ++ vb st.data.dmem cap ptr := fun h0 => by
      refine List.mem_append_left _ (List.mem_append_right _ ?_)
      rw [bufB480 hops h0]
      exact List.mem_singleton_self _
    exact ops_keepX hops hso (fun i hi hq => mF (480 + i) (by omega) (by rw [← FvPNode.fa_add]; exact hq))
      (fun h0 i hi => hX _ (hmem h0) i hi) fun h0 => hlv _
  exact ⟨hso, hk1, hlv, ⟨hA.hl.run, hA.hl.lt, hd2, hops2, hh1⟩, hrd, wkN, wk,
    ⟨cap, ptr, by rw [hvb]; exact hS1, htg, by rw [hvb]; exact hrb⟩,
    rdec_of hA.rcd (rv_lt m _ _ (Nat.lt_trans hA.t16 (by decide))) (st274 hpre hA hwf hr hr2 hm1)
      (hb_of_vb hvr fun b hb => ⟨fun i hi => hso _ (hX b (List.mem_append_right _ hb) i hi), hlv _⟩)⟩

end

end

end X86.Pilot.FvPH
