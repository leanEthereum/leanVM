module

public import X86.Pilot.PaddingTail

/-!
# `Table::padding`: `KECCAK` through `keccak_f`

`w0`'s second leaf has zeroed the state at `F + 264` and calls `keccak_f`; `K23` is the point after it returns: the
state Keccak-f[1600] of zero (`LanesAt`).
-/

namespace X86.Pilot.Padding

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Model.Keccak X86.Pilot.ExtKit X86.Code.F.Padding_979ccbd7
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl lanesAt)

@[expose] public section

/-- The 25 lanes of Keccak-f[1600] of the zero state from `F + o`. -/
def LanesAt (m : MachineData) (d : DataMem) (o : Nat) : Prop :=
  ∀ j < 25, word d (F m + BitVec.ofNat 64 (o + 8 * j)) = (lane (keccakF1600 zs) j).toBitVec

variable [AllocModel] [XHostV]

/-- Back from `keccak_f`. -/
structure K23 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 23)
  rsp : rspOf st.data = F m + BitVec.ofNat 64 8
  rbx : reg st.data .rbx = outOf m
  rbp : reg st.data .rbp = reg m .rbp
  r14 : reg st.data .r14 = F m + BitVec.ofNat 64 264
  cf : CallFrame m (F m) (ws m) st.data
  lanes : LanesAt m st.data.dmem 264
  fr : SameOutside m.dmem st.data.dmem (InRange (W m) (stack + 1192))

theorem kStep1 {k : Nat} (hkf : Spec (Labels.label keccakL) Permute.Pre Permute.Post) {m : MachineData}
    (hpre : Pre m) {st1 : MachineState} (hm1 : Match (E0 k m) w0.S1 st1.data)
    (hpc1 : Stop.Ok (E0 k m) k st1 (.call keccakL 23)) : Eventually (stepX) (K23 k m) st1 := by
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  have hwf := env0 (k := k) hpre
  ok_split w0_keccak with hbx hdi h14 hbp hsp0 hz hpu hww hrg
  have hFm : Mapped m.dmem (F m) 520 ∧ NoWrap (F m) 520 :=
    part_ok hpre.wMap hpre.wNw (Kept.refl _) (by omega_only [g1, g2, g3]) (by omega_only [g1, g2, g3, g4])
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (F m) 512) :=
    (frR hm1 hwf hww (r := 0) rfl rfl).mono fun q ⟨p, hp, h1, h2⟩ => by
      rw [inRange_iff (hFm.2.mono (by decide))]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> dsimp only at h1 h2 <;> omega
  have hsp1 : rspOf st1.data = F m := by reg_fast [E0] []
  have hdi1 : st1.data.regs.get64 .rdi = F m + BitVec.ofNat 64 264 := by reg_fast [E0] []
  have hw : ∀ o, o + 8 ≤ 520 → word st1.data.dmem (F m + BitVec.ofNat 64 o) =
      (loadSym w0.S1.mem 0 o 8).eval (E0 k m) :=
    fun o ho => hm1.word hwf (r := 0) (sz := 520) (by rw [hrg]; rfl) rfl ho
  have hp' : ∀ o s, (o, s) ∈ pushSyms → loadSym w0.S1.mem 0 o 8 = s :=
    fun o s h => beq_iff_eq.mp (List.all_eq_true.mp hpu (o, s) h)
  have hcf1 : CallFrame m (F m) (ws m) st1.data := by
    refine ⟨fun p hp => ?_, hm1.df, hk1⟩
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hw 472 (by decide)).trans (by rw [hp' 472 (.reg .rbx) (by simp [pushSyms])]; rfl)
    · exact (hw 480 (by decide)).trans (by rw [hp' 480 (.reg .r12) (by simp [pushSyms])]; rfl)
    · exact (hw 488 (by decide)).trans (by rw [hp' 488 (.reg .r13) (by simp [pushSyms])]; rfl)
    · exact (hw 496 (by decide)).trans (by rw [hp' 496 (.reg .r14) (by simp [pushSyms])]; rfl)
    · exact (hw 504 (by decide)).trans (by rw [hp' 504 (.reg .r15) (by simp [pushSyms])]; rfl)
    · refine (hw 512 (by decide)).trans ?_
      rw [hp' 512 (.load 0 512 8) (by simp [pushSyms])]
      show (E0 k m).load 0 512 8 = _
      unfold E0
      rw [load_eq (r := 0) rfl hFm.1 (by decide), f512]
  have e264 : (F m + BitVec.ofNat 64 264).toNat = (F m).toNat + 264 :=
    toNat_add_ofNat _ _ (by omega_only [g1, g2, g3, g4])
  have eG : (rspOf st1.data - BitVec.ofNat 64 288).toNat = (F m).toNat - 288 := by
    rw [hsp1]; exact toNat_below (by omega_only [g2, g3])
  have rcW := hpre.rcW
  have rcN := hpre.rcNw
  unfold Apart at rcW
  unfold NoWrap at rcN
  have ha : KeccakF.a st1.data = F m + BitVec.ofNat 64 264 := hdi1
  have hGd : Permute.G st1.data = rspOf st1.data - BitVec.ofNat 64 288 := rfl
  have hP : Permute.Pre st1.data := by
    refine ⟨by rw [ha]; exact (mapped_sub hFm.1 hFm.2 (by omega_only [e264]) (by omega_only [e264])).of_kept hk1,
      by rw [ha]; unfold NoWrap; omega_only [e264, g1, g2, g3, g4], by rw [hsp1]; omega_only [g2, g3],
      by rw [hGd]; exact (mapped_sub hpre.wMap hpre.wNw (by omega_only [eG, g1, g2, g3])
        (by omega_only [eG, g1, g2, g3])).of_kept hk1,
      by rw [hGd]; unfold NoWrap; omega_only [eG, g1, g2, g3, g4],
      by rw [ha, hGd]; unfold Apart; omega_only [e264, eG, g2, g3],
      hpre.rcAt.of_sameOutside hf1 fun i hi h => ?_, hpre.rcNw,
      by rw [ha]; unfold Apart; omega_only [e264, rcW, g1, g2, g3],
      by rw [hGd]; unfold Apart; omega_only [eG, rcW, g1, g2, g3]⟩
    rw [rcBytes_length] at hi
    revert h
    rw [inRange_iff (hFm.2.mono (by decide)), toNat_add_ofNat _ _ (by omega_only [rcN, hi])]
    omega_only [rcW, hi, g1, g2, g3]
  have hA : KeccakF.A st1.data = zs := by
    unfold KeccakF.A lanesAt zs
    congr 1
    funext j
    rw [ha, BitVec.add_assoc, ← BitVec.ofNat_add, hw _ (by omega),
      beq_iff_eq.mp (List.all_eq_true.mp hz j.val (List.mem_range.mpr j.isLt))]
    rfl
  refine CallFrame.step hcf1 hpc1 hkf hP
    (X := fun p => InRange (KeccakF.a st1.data) 200 p ∨ InRange (Permute.G st1.data) 288 p)
    (fun d' hq => ⟨hq.2.1, hq.2.2⟩) (fun p hp j hj hx => ?_) fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  · have hp1 : 472 ≤ p.1 ∧ p.1 ≤ 512 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, ha, hGd] at hx
    have hq : (F m + BitVec.ofNat 64 (p.1 + j)).toNat = (F m).toNat + (p.1 + j) :=
      toNat_add_ofNat _ _ (by omega_only [g1, g2, g3, g4, hp1, hj])
    rcases hx with hx | hx
    · revert hx
      rw [inRange_iff (show NoWrap (F m + BitVec.ofNat 64 264) 200 by unfold NoWrap; omega_only [e264, g1, g2, g3, g4])]
      omega_only [hq, e264, hp1, hj]
    · revert hx
      rw [inRange_iff (show NoWrap (rspOf st1.data - BitVec.ofNat 64 288) 288 by
        unfold NoWrap; omega_only [eG, g1, g2, g3, g4])]
      omega_only [hq, eG, hp1, hj, g2, g3]
  refine ⟨hpc2, by rw [hsp2, hsp1], ?_, ?_, ?_, hcf2, fun j hj => ?_, (hf1.trans hq.2.1).mono fun q hq' => ?_⟩
  · show st2.data.regs.get64 _ = _
    rw [hcs2 .rbx rfl, reg_of hm1 hbx]; rfl
  · show st2.data.regs.get64 _ = _
    rw [hcs2 .rbp rfl]; reg_fast [E0] []
  · show st2.data.regs.get64 _ = _
    rw [hcs2 .r14 rfl]; reg_fast [E0] []
  · have h := hq.1 j hj
    rw [ha, BitVec.add_assoc, ← BitVec.ofNat_add, hA] at h
    exact h
  · have hWw : NoWrap (W m) (stack + 1192) := by unfold NoWrap; omega_only [g4]
    rw [inRange_iff hWw]
    rcases hq' with hq' | hq' | hq'
    · rw [inRange_iff (hFm.2.mono (by decide))] at hq'
      omega_only [hq', g1, g2, g3]
    · rw [ha, inRange_iff (show NoWrap (F m + BitVec.ofNat 64 264) 200 by
        unfold NoWrap; omega_only [e264, g1, g2, g3, g4])] at hq'
      omega_only [hq', e264, g1, g2, g3]
    · rw [hGd, inRange_iff (show NoWrap (rspOf st1.data - BitVec.ofNat 64 288) 288 by
        unfold NoWrap; omega_only [eG, g1, g2, g3, g4])] at hq'
      omega_only [hq', eG, g1, g2, g3]

end

end X86.Pilot.Padding
