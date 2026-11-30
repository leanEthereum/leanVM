module

public import X86.Pilot.NC10RowKec2
public import X86.Pilot.NC10RowJmp2

/-!
# `New_call_10`'s row: `KECCAK`'s outputs (`w272`, `memcpy`, `w282`)

`v[V_IN..V_IN + 25] = outputs[R]` by `memcpy` (`mc_slots`), to the row's tail with every slot written.
-/

namespace X86.Pilot.NC10RowKec3

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_10 X86.Pilot.NC10Model X86.Pilot.NC10StageModel
open X86.Pilot.NC10Entry X86.Pilot.NC10StageKit X86.Pilot.NC10StageCols X86.Pilot.NC10RowModel X86.Pilot.NC10RowCuts
open X86.Pilot.NC10RowKit X86.Pilot.NC10RowPre X86.Pilot.NC10RowCall X86.Pilot.NC10RowTab X86.Pilot.NC10Stage2Kit
open X86.Pilot.NC10RowTrace X86.Pilot.NC10RowCnt X86.Pilot.NC10RowDWalks X86.Pilot.NC10RowDKit X86.Pilot.NC10RowDisp
open X86.Pilot.NC10RowRd X86.Pilot.NC10RowKec X86.Pilot.NC10RowKec2 X86.Pilot.NC10RowWalks X86.Pilot.NC10RowJmp2

@[expose] public section

variable [AllocModel] [XHost]

/-- The outputs' copy's environment: the frame. -/
abbrev E272 (k : Nat) (d m : MachineData) : Env :=
  Env.ofMachine d [(G m, 392)] (fun _ => 0) (Host.addrOf (k + 282)).toBitVec

/-- **`KECCAK`'s outputs** (272) to the row's tail. -/
theorem k272 {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    {m : MachineData} (hpre : Pre m) (hb : BPc m) (hr : BPr m) (hal : (rspOf m).toNat % 16 = 8) {t j : Nat}
    {c p : BitVec 64} {i : Nat} {st : MachineState} (h : At272 k m t j c p i st) :
    Eventually (stepX) (At393 k rcv m t j c p i) st := by
  have hB := h.b
  have hF := hB.fix
  have hRn := hB.lt
  have h5 := hB.tab
  have ht : InT m t := ⟨hF.lo, hF.hi⟩
  obtain ⟨g1, g2, g3⟩ := geoN hpre
  have hW : widthOf m = 67 := by rw [hr.width, h5]; rfl
  have hk := hB.cf.kept
  have fm : Mapped st.data.dmem (G m) 392 := (frame_ok hpre).1.of_kept hk
  have hwf : (E272 k st.data m).WF := by env_with [⟨fm, (frame_ok hpre).2⟩] [g2]
  have hm : Match (E272 k st.data m) S272 st.data := by match_with using [S272] [hF.rsp] [g2]
  have hr14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (widthOf m) := hB.r14
  have hr8 : st.data.regs.get64 .r8 = BitVec.ofNat 64 (rowOf t j i) := h.r8
  have hout := hr.outLen h5 _ hRn
  have l192 : (E272 k st.data m).load 0 192 8 = BitVec.ofNat 64 (outN m) := by
    rw [load_eq (r := 0) rfl fm (by decide)]
    exact (hB.cf.words (192, cw m 40) (by simp [wsP, wsW, wsJ, wsS, wsT, wsE])).trans
      ((BitVec.ofNat_toNat _ _).trans (BitVec.setWidth_eq _)).symm
  have l184 : (E272 k st.data m).load 0 184 8 = cw m 32 := by
    rw [load_eq (r := 0) rfl fm (by decide)]
    exact hB.cf.words (184, cw m 32) (by simp [wsP, wsW, wsJ, wsS, wsT, wsE])
  have nW : widthOf m < 2 ^ 64 := by omega
  have nO : outN m < 2 ^ 64 := BitVec.isLt _
  have nR : rowOf t j i < 2 ^ 64 := by omega
  ok_split w272_ok with a0 a1 a2 a3 a4 a5 a6 a7
  walk_open hp w272 hwf h.pc hm [hr14, hr8, l192] [hW, nW, hout, nO, nR] as st1 hm1 hc1 hpc1
  have hf0 : SameOutside st.data.dmem st1.data.dmem (InRange (G m) 384) := by
    frame_only [hm1.sameOutside_within hwf a6] [g2]
  have hcf1 := CallFrame.walk1 hB.cf hm1 hwf a6 (r := 0) rfl rfl rfl
  have ha := hr.outs.sub (o := 200 * rowOf t j i) (w := 8 * 25) (by unfold outN at hout ⊢; omega) (by decide)
  refine mc_slots hmc hpre hb hal hF hf0 (hm1.kept hwf) hcf1 (wsP_off m t c p j i) hpc1 (by reg_fast [] [])
    (k0 := 15) (n := 25) (by omega) (by omega) ha ?_ ?_ ?_ fun st3 hpc3 hsp3 hcs3 hcf3 hF3 hf3 hv3 => ?_
  · rw [reg_of hm1 a3]
    show BinOp.apply .add .W64 (st.data.regs.get64 .r13) (BitVec.ofNat 64 120) = _
    rw [show st.data.regs.get64 .r13 = vP m p i from hB.r13]
    simp only [BinOp.apply, low_W64, ext_W64]
  · rw [reg_of hm1 a2]
    show BinOp.apply .add .W64 ((E272 k st.data m).load 0 184 8) (BinOp.apply .mul .W64 (st.data.regs.get64 .r8)
      (BitVec.ofNat 64 200)) = _
    rw [l184, hr8, mulN, Nat.mul_comm (rowOf t j i) 200]
    simp only [BinOp.apply, low_W64, ext_W64]
  · rw [reg_of hm1 a1]
    rfl
  -- after the copy
  have hk3 := hcf3.kept
  have hwf3 : (EG st3.data m).WF := by env_with [⟨(frame_ok hpre).1.of_kept hk3, (frame_ok hpre).2⟩] [g2]
  have hm3 : Match (EG st3.data m) S282 st3.data := by match_with using [S282] [hF3.rsp] [g2]
  have hpc3' : st3.pc = Host.addrOf (k + 282) := hpc3
  ok_split w282_ok with r0 r1 r2 r3 r4
  walk_open hp w282 hwf3 hpc3' hm3 [] [] as st4 hm4 hc4 hpc4
  have hd4 : st4.data.dmem = st3.data.dmem := hm4.dmem_eq hwf3 r3
  have hF4 := hF3.slots hpre hb (k0 := 0) (n := 0) (by omega) (fun _ _ => by rw [hd4])
    (fun q hq => by rw [hd4]; exact hq) (by reg_fast [] [])
  obtain ⟨sf, sout, -, so, cs, cn⟩ := slot_kec
  have hs0 : SlotsW rcv m (rowOf t j i) (vP m p i) (fun k' => k' < 15 ∨ 40 ≤ k') st.data.dmem := fun k' hkw hk' => by
    by_cases h14 : k' = 14
    · subst h14; exact h.s14
    · refine hB.vals k' hkw ?_
      rw [h5, so, cs, cn]
      omega
  have hs0' := SlotsW.keepW hpre hF hb (k0 := 15) (n := 25) (by omega) hf3 (fun k' hk' => hk') hs0
  have hs : SlotsW rcv m (rowOf t j i) (vP m p i) (fun _ => True) st4.data.dmem := fun k' hkw _ => by
    rw [hd4]
    by_cases hk' : k' < 15 ∨ 40 ≤ k'
    · exact hs0' k' hkw hk'
    · obtain ⟨q, rfl⟩ : ∃ q, k' = 15 + q := ⟨k' - 15, by omega⟩
      rw [hv3 q (by omega), rcv_row hRn, h5, sout q (by omega), ← add_ofNat_add]
      rfl
  refine .done _ ⟨hpc4, hF4, (reg_of hm4 r2).trans ?_, ?_, ?_, ?_, ?_,
    cf_wsW (CallFrame.walk1 hcf3 hm4 hwf3 (lim := []) (by simp only [writesWithin, r3, List.all_nil]) (r := 0) rfl rfl
      rfl), staged_next hb ht hF4.stgd hs⟩
  · show (EG st3.data m).load 0 40 8 = _
    rw [load_eq (r := 0) rfl ((frame_ok hpre).1.of_kept hk3) (by decide)]
    exact hcf3.words (40, BitVec.ofNat 64 (sl m t j - i)) (by simp [wsP])
  · exact (kreg hm4 r0 (by simp)).trans ((hcs3 .r13 rfl).trans ((kreg hm1 a0 (by simp)).trans hB.r13))
  · exact (kreg hm4 r0 (by simp)).trans ((hcs3 .r14 rfl).trans ((kreg hm1 a0 (by simp)).trans hB.r14))
  · exact (kreg hm4 r0 (by simp)).trans ((hcs3 .rbx rfl).trans ((kreg hm1 a0 (by simp)).trans hB.rbx))
  · exact (kreg hm4 r0 (by simp)).trans ((hcs3 .rbp rfl).trans ((kreg hm1 a0 (by simp)).trans hB.rbp))

end

end X86.Pilot.NC10RowKec3
