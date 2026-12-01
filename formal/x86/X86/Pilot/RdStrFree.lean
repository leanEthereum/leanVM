module

public import X86.Pilot.RdStrHead2

/-!
# `bytes::Reader::string`: the tail call to `free`

A byte at least `0x80` with a block: `out`'s capacity word `-1`, the pops, then `free` of the block (`retFree`), whose
return is the function's: `None`'s postcondition by `postNone`.
-/

namespace X86.Pilot.RdStr

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.PushLoopKit
open X86.Pilot.RdStrWalks X86.Code.F.String_078c388f

@[expose] public section

variable [AllocModel]

/-- A byte of data memory at the entry is not the vector's. -/
theorem blk_not {m : MachineData} {i : Nat} {d : DataMem} (h : SM m i d) {q : BitVec 64}
    (hq : (m.dmem.get? q).isSome) : ¬InRange (ptrAt d (hv m)) (capAt d (hv m) * 1) q := fun hin => by
  obtain ⟨j, hj, rfl⟩ := in_split hin
  rw [h.vr.nb j hj not_in0] at hq
  exact absurd hq (by decide)

variable [XHostV]

/-- **The tail call to `free`**: from the head's leaf, `free`'s contract, then `None`'s return. -/
theorem retFree {k : Nat} (hfree : Spec (Labels.label freeL) FreePre FreePost) {m : MachineData} (hpre : Pre m)
    {i : Nat} {st st1 : MachineState} (hH : H k m i st) (hm1 : Match (EH k m st.data i) wH.S1 st1.data)
    (hpc1 : st1.pc = Labels.label freeL) (hc : capAt st.data.dmem (hv m) ≠ 0) (hb : 128 ≤ (byteAt m i).toNat) :
    Eventually stepX (Ret m) st1 := by
  obtain ⟨hwf, -⟩ := EH_ok hpre hH
  have hM := hH.lp.mem
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  obtain ⟨hBm, hBn⟩ := B_ok hpre hM.kept
  have hBn' := hBn
  unfold NoWrap at hBn'
  ok_split wH_ok with h0o h0pop h0sp h0ww h0rg h1o h1pop h1sp h1di h1ww h1rg h2di h2si h2dx h2cx h2r8 h2sp h2bp
    h2kp h2ret h2ww h2rg h3kp h3bp h3r15 h3sp h3mem
  have hf : SameOutside st.data.dmem st1.data.dmem (InRange (outOf m) 8) := by
    have h := hm1.sameOutside_range hwf h1ww (r := 2) (sz := 24) (lo := 0) (hi := 8) rfl (hpre.oN.mono (by decide))
      (by decide)
    simp only [add_ofNat_zero, Nat.sub_zero] at h
    exact h
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have ho : word st1.data.dmem (outOf m) = BitVec.allOnes 64 := by
    rw [← add_ofNat_zero (outOf m), hm1.word hwf (r := 2) (sz := 24) (by rw [h1rg]; rfl) rfl (by decide), h1o]
    rfl
  have hlv1 := live_out hpre (by decide) hf
  -- The block.
  obtain ⟨o1, o2, o3, o4, o5, -⟩ := hM.vr.vec.own hc
  have o4' := o4
  have o5' := o5
  unfold NoWrap at o4'
  unfold Apart at o5'
  have hpos : 0 < capAt st.data.dmem (hv m) * 1 := by omega
  have hblk : ∀ {q : BitVec 64}, (m.dmem.get? q).isSome →
      ¬InRange (ptrAt st.data.dmem (hv m)) (capAt st.data.dmem (hv m) * 1) q := blk_not hM
  -- `free`'s machine.
  have hrsp : rspOf st1.data = rspOf m := (reg_of hm1 h1sp).trans ((eval_ptr rfl 80).trans (by unfold B; rw [r_add]))
  have hdi : reg st1.data .rdi = ptrAt st.data.dmem (hv m) := by
    refine (reg_of hm1 h1di).trans ((load_eq (r := 0) rfl hBm (by decide)).trans ?_)
    unfold ptrAt hv
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hwin : (win st1.data).toNat = (rspOf m).toNat - stack := by
    unfold win
    rw [hrsp, toNat_below (by omega)]
  have hWB : ∀ q, InRange (win st1.data) (stack + 8) q → InRange (W m) (stack + 288) q := fun q hq => by
    rw [inRange_iff (by rw [hwin]; omega)] at hq
    rw [inRange_iff (by omega)]
    rw [hwin] at hq
    omega
  have hWm : ∀ q, InRange (W m) (stack + 288) q → (m.dmem.get? q).isSome := fun q hq => by
    obtain ⟨j, hj, rfl⟩ := in_split hq
    exact wMap hpre j hj
  have bW : Apart (ptrAt st.data.dmem (hv m)) (capAt st.data.dmem (hv m) * 1) (win st1.data) (stack + 8) :=
    apart_of_out o4 hpos (by omega) fun j hj hin => hblk (hWm _ (hWB _ (by
      rw [inRange_iff (by rw [hwin]; omega), toNat_add_ofNat _ _ (by rw [hwin]; omega)]; omega))) hin
  have hk0 : Kept m.dmem st1.data.dmem := hM.kept.trans hk1
  have hdf1 : st1.data.df = m.df := hm1.df.trans hH.lp.df
  have hl0 : live st1.data.dmem (reg st1.data .rdi) = some (capAt st.data.dmem (hv m) * 1) := by
    rw [hdi, hlv1]; exact o2
  have hpreF : FreePre st1.data := by
    refine ⟨⟨by rw [hrsp]; omega, fun j hj => hk0 _ (hWm _ (hWB _ ?_)), by unfold NoWrap; rw [hwin]; omega,
      ?_, hdf1.trans hpre.stk.df⟩, .inr ⟨capAt st.data.dmem (hv m) * 1, ?_⟩⟩
    · rw [inRange_iff (by rw [hwin]; omega), toNat_add_ofNat _ _ (by rw [hwin]; omega)]
      omega
    · have g := wG hpre
      unfold Apart at g ⊢
      rw [hwin]
      omega
    · rw [hdi]
      exact ⟨by rw [← hdi]; exact hl0, o3.of_kept hk1, o4, o5, bW⟩
  rcases st1 with ⟨d1, pc1⟩
  dsimp only at hpc1
  subst hpc1
  refine Eventually.bind (hfree d1 hpreF) fun st3 ⟨hpc3, hsp3, hq⟩ => .done _ ⟨?_, by rw [hsp3, hrsp], ?_⟩
  · rw [hpc3]
    show Int64.ofBitVec (word d1.dmem (rspOf d1)) = Int64.ofBitVec (word m.dmem (rspOf m))
    have hw80 : word st.data.dmem (B m + BitVec.ofNat 64 80) = word m.dmem (rspOf m) :=
      hH.lp.words (80, word m.dmem (rspOf m)) (by simp [ws])
    unfold B at hw80
    rw [r_add] at hw80
    rw [hrsp, ← hw80]
    refine congrArg _ (hf.word fun j hj hq => ?_)
    have oW := hpre.oW
    have oN := hpre.oN
    unfold Apart at oW
    unfold NoWrap at oN
    rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hq
    omega
  obtain ⟨-, hnone, hoth, hAF, hsv⟩ := hq.2 _ hl0 (by rw [hdi]; exact o1)
  rw [hdi] at hnone hoth hAF hsv
  -- What `free` keeps.
  have hY : ∀ q, (InRange (outOf m) 8 q ∨ InRange (ptrAt st.data.dmem (hv m)) (capAt st.data.dmem (hv m) * 1) q ∨
      InRange base size q ∨ InRange (win d1) stack q) → InRange (outOf m) 24 q ∨ InRange base size q ∨
      InRange (W m) (stack + 280) q ∨ m.dmem.get? q = none := fun q hq => by
    rcases hq with hq | hq | hq | hq
    · exact .inl (hq.mono (by decide))
    · refine .inr (.inr (.inr ?_))
      cases h : m.dmem.get? q with
      | none => rfl
      | some x => exact absurd hq (hblk (by rw [h]; rfl))
    · exact .inr (.inl hq)
    · refine .inr (.inr (.inl ?_))
      rw [inRange_iff (by rw [hwin]; omega_only [h0, w0, hW])] at hq
      rw [inRange_iff (by omega_only [w0])]
      rw [hwin] at hq
      omega_only [hq, hW, h0, w0]
  have hF := hf.trans hAF
  have hself : ∀ o, o + 8 ≤ 16 → word st3.data.dmem (selfOf m + BitVec.ofNat 64 o) =
      word st.data.dmem (selfOf m + BitVec.ofNat 64 o) := fun o ho => hF.word fun j hj hq => by
    have sN := hpre.sN
    have sW := hpre.sW
    have sG := hpre.sG
    have so := hpre.so
    unfold NoWrap at sN
    unfold Apart at sW sG so
    have hs := hpre.sM (o + j) (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hq
    have e : (selfOf m + BitVec.ofNat 64 (o + j)).toNat = (selfOf m).toNat + (o + j) := toNat_add_ofNat _ _ (by omega)
    have oN := hpre.oN
    unfold NoWrap at oN
    have b0 := base_nw (self := ‹AllocModel›)
    unfold NoWrap at b0
    rcases hY _ hq with hq' | hq' | hq' | hq'
    · rw [inRange_iff (by omega_only [oN]), e] at hq'; omega_only [hq', so, hj, ho]
    · rw [inRange_iff b0, e] at hq'; omega_only [hq', sG, hj, ho]
    · rw [inRange_iff (by omega_only [w0]), e] at hq'; omega_only [hq', sW, hj, ho]
    · rw [hq'] at hs; exact absurd hs (by decide)
  have hs0 := hself 0 (by decide)
  rw [add_ofNat_zero] at hs0
  refine postNone hM hH.lp.le (not_okM hH.lp.lt hb) ?_ hs0 (hself 8 (by decide)) (fun q => ?_) hY hF
    (fun r hr => (hsv.1 r hr).trans (popsSaved (R := [(B m, 88), (p0Of m + BitVec.ofNat 64 i, 1), (outOf m, 24)])
      rfl hBm hH.lp.words hm1 h1pop r hr)) (fun q hq => hsv.2.1 q (hblk hq) (hk0 q hq)) (hsv.2.2.trans hdf1)
  · rw [← ho]
    refine hAF.word fun j hj hq => ?_
    have oW := hpre.oW
    have oG := hpre.oG
    have oN := hpre.oN
    unfold Apart at oW oG
    unfold NoWrap at oN
    have e : (outOf m + BitVec.ofNat 64 j).toNat = (outOf m).toNat + j := toNat_add_ofNat _ _ (by omega)
    rcases hq with hq | hq | hq
    · exact hblk (hpre.oM j (by omega)) hq
    · rw [inRange_iff base_nw, e] at hq; omega
    · rw [inRange_iff (by rw [hwin]; omega), e, hwin] at hq; omega
  · by_cases hq : q = ptrAt st.data.dmem (hv m)
    · subst hq
      have := hM.vr.nb 0 hpos not_in0
      rw [BitVec.add_zero] at this
      exact .inr ⟨hnone, this⟩
    · exact .inl ⟨fun _ => hq, (hoth q hq).trans (hlv1 q)⟩

end

end X86.Pilot.RdStr
