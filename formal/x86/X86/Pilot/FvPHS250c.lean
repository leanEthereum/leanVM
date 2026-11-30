module

public import X86.Pilot.FvPHS250b

/-!
# `leanvm_fv_prove`'s guest: the stored `RHint`

After `w250`: the last group's length one more (`len250`), the slot's tag the record's (`tg250`), the slot's owned
vector the one `VR` names (`rblk250`).
-/

namespace X86.Pilot.FvPH

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.DropCoord (bufB szOf capOf ptrOf lenOf mem_buf)
open X86.Pilot.Drop4 (eAt vv rAt)
open X86.Pilot.NodeAggModel X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn
open X86.Pilot.FvPHSWalks
open X86.Pilot.FvPGOpWalks (tr)

@[expose] public section

section
variable [XHost] [AllocModel] {k K Kn : Nat} {M : Ms} {m : MachineData} {j : Nat} {hd : List Nat}
  {ops : List (List Nat)} {l : Nat} {hs : List (Nat × List HintV)} {rest : List UInt8} {pc : Nat} {h : HintV}
  {rest2 : List UInt8} {n' : Nat} {st : MachineState} {F : List (BitVec 64 × Nat)} {st1 : MachineState}

/-- The last group's length after the store. -/
theorem len250 (hpre : Pre K Kn M m) (hA : A250 k K m j hd ops l hs rest pc h rest2 n' st)
    (hS : HS m st.data.dmem F) (hm1 : Match (E250 m st.data n' 0) w250.S0 st1.data) :
    lenOf st1.data.dmem (vv (eAt (ptrAt st.data.dmem (fa m 6384)) n')) =
      lenAt st.data.dmem (lastV m st.data.dmem n') + 1 := by
  have hwf := E250_wf hpre hA.bd.kept hS hA.hl.hints hA.hn hA.room 0
  ok_split f250 with sp rg kp ww l24 t0 t4 t8 t12 t16 t20 q24 t24 t28 t32 t36
  have hw := Sym.Match.word hm1 hwf (r := 1) (by rw [rg]; rfl) rfl (o := 24) (by decide)
  rw [l24] at hw
  have hv : VecAt st.data.dmem (lastV m st.data.dmem n') 40 := (hA.hl.hints.inner n' (by rw [hA.hn]; omega)).1
  have hc := hv.capOk
  have hr := hA.room
  unfold lenOf
  rw [show vv (eAt (ptrAt st.data.dmem (fa m 6384)) n') + BitVec.ofNat 64 16 =
    eAt (ptrAt st.data.dmem (fa m 6384)) n' + BitVec.ofNat 64 24 by unfold vv; rw [← add_ofNat_add], hw]
  show (BinOp.apply .add .W64 (reg st.data .r14) (BitVec.ofNat 64 1)).toNat = _
  rw [hA.r14]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [← BitVec.ofNat_add, BitVec.toNat_ofNat]
  omega

/-- The slot's tag after the store: the record's. -/
theorem tg250 (hpre : Pre K Kn M m) (hA : A250 k K m j hd ops l hs rest pc h rest2 n' st)
    (hS : HS m st.data.dmem F) (hm1 : Match (E250 m st.data n' 0) w250.S0 st1.data) :
    Drop4.tg st1.data.dmem (slotH m st.data.dmem n') = h.w.getD 0 0 := by
  have hwf := E250_wf hpre hA.bd.kept hS hA.hl.hints hA.hn hA.room 0
  ok_split f250 with sp rg kp ww l24 t0 t4 t8 t12 t16 t20 q24 t24 t28 t32 t36
  have h0 := FvPG.wN_r hm1 hwf (r := 2) (b := slotH m st.data.dmem n') rfl (o := 0) (n := 4) (by decide) (by decide)
  rw [BitVec.add_zero, t0] at h0
  unfold Drop4.tg
  rw [h0, tr, FvPG.ev_tr]
  show (reg st.data .rdx).toNat % 2 ^ 32 = _
  rw [hA.rdx, BitVec.toNat_ofNat]
  have := hA.t16
  omega

/-- Two `u32` stores: the word they make. -/
theorem half250 (hpre : Pre K Kn M m) (hA : A250 k K m j hd ops l hs rest pc h rest2 n' st)
    (hS : HS m st.data.dmem F) (hm1 : Match (E250 m st.data n' 0) w250.S0 st1.data) {o : Nat} {r1 r2 : Reg64}
    (ho : o + 8 ≤ 40) (h1 : loadSym w250.S0.mem 2 o 4 = tr .W32 r1)
    (h2 : loadSym w250.S0.mem 2 (o + 4) 4 = tr .W32 r2) :
    (word st1.data.dmem (slotH m st.data.dmem n' + BitVec.ofNat 64 o)).toNat =
      lo32 (reg st.data r1) + 2 ^ 32 * lo32 (reg st.data r2) := by
  have hwf := E250_wf hpre hA.bd.kept hS hA.hl.hints hA.hn hA.room 0
  obtain ⟨a1, b1⟩ := Match.loadSym hm1 hwf (r := 2) (b := slotH m st.data.dmem n') rfl (o := o) (n := 4)
    (by omega) (by decide)
  obtain ⟨a2, b2⟩ := Match.loadSym hm1 hwf (r := 2) (b := slotH m st.data.dmem n') rfl (o := o + 4) (n := 4)
    (by omega) (by decide)
  rw [h1] at a1 b1
  rw [h2] at a2 b2
  rw [add_ofNat_add] at a2
  rw [word_halves a1 a2 b1 b2]
  unfold tr
  rw [FvPG.ev_tr, FvPG.ev_tr]
  rfl

/-- **The slot's owned vector after the store**: the one `VR` names. -/
theorem rblk250 (hpre : Pre K Kn M m) (hA : A250 k K m j hd ops l hs rest pc h rest2 n' st)
    (hS : HS m st.data.dmem F) (hm1 : Match (E250 m st.data n' 0) w250.S0 st1.data) {cap ptr : BitVec 64}
    (hvr : VR st.data (h.w.getD 0 0) cap ptr) (hlv : ∀ q, live st1.data.dmem q = live st.data.dmem q) :
    Drop4.rblk st1.data.dmem (slotH m st.data.dmem n') = vb st.data.dmem cap ptr := by
  have hwf := E250_wf hpre hA.bd.kept hS hA.hl.hints hA.hn hA.room 0
  ok_split f250 with sp rg kp ww l24 t0 t4 t8 t12 t16 t20 q24 t24 t28 t32 t36
  have htg := tg250 hpre hA hS hm1
  have hsz : ∀ p, szOf st1.data.dmem p = szOf st.data.dmem p := fun p => by unfold szOf; rw [hlv]
  have fin : ∀ {s : BitVec 64}, capOf st1.data.dmem s = cap → ptrOf st1.data.dmem s = ptr →
      bufB st1.data.dmem s = vb st.data.dmem cap ptr := fun {s} hc hp => by
    unfold bufB vb; rw [hc, hp, hsz]
  unfold Drop4.rblk
  rw [htg]
  unfold VR at hvr
  by_cases c1 : h.w.getD 0 0 = 4 ∨ h.w.getD 0 0 = 6 ∨ h.w.getD 0 0 = 7
  · have hcl : Drop4.cls (h.w.getD 0 0) = some 16 := by unfold Drop4.cls; rw [ite_eq_left_of_eq_true _ _ (eq_true c1)]
    rw [hcl] at hvr ⊢
    obtain ⟨hc, hp⟩ := hvr
    refine fin ?_ ?_
    · apply BitVec.eq_of_toNat_eq
      unfold capOf
      rw [half250 hpre hA hS hm1 (o := 16) (by decide) t16 t20, hc]
    · show word st1.data.dmem (slotH m st.data.dmem n' + BitVec.ofNat 64 16 + BitVec.ofNat 64 8) = ptr
      rw [← add_ofNat_add, Sym.Match.word hm1 hwf (r := 2) (by rw [rg]; rfl) rfl (o := 24) (by decide), q24, hp]
      rfl
  · by_cases c2 : h.w.getD 0 0 = 15
    · have hcl : Drop4.cls (h.w.getD 0 0) = some 8 := by
        unfold Drop4.cls
        rw [ite_eq_right_of_eq_false _ _ (eq_false c1), ite_eq_left_of_eq_true _ _ (eq_true c2)]
      rw [hcl] at hvr ⊢
      obtain ⟨hc, hp⟩ := hvr
      refine fin ?_ ?_
      · apply BitVec.eq_of_toNat_eq
        unfold capOf
        rw [half250 hpre hA hS hm1 (o := 8) (by decide) t8 t12, hc]
      · apply BitVec.eq_of_toNat_eq
        show (word st1.data.dmem (slotH m st.data.dmem n' + BitVec.ofNat 64 8 + BitVec.ofNat 64 8)).toNat = _
        rw [← add_ofNat_add, half250 hpre hA hS hm1 (o := 16) (by decide) t16 t20, hp]
    · have hcl : Drop4.cls (h.w.getD 0 0) = none := by
        unfold Drop4.cls
        rw [ite_eq_right_of_eq_false _ _ (eq_false c1), ite_eq_right_of_eq_false _ _ (eq_false c2)]
      rw [hcl] at hvr ⊢
      show [] = vb st.data.dmem cap ptr
      unfold vb
      rw [hvr]
      rfl

end

end

end X86.Pilot.FvPH
