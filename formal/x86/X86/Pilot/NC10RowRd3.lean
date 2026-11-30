module

public import X86.Pilot.NC10RowRd2

/-!
# `New_call_10`'s row: a read's slots to the next read or the row's tail (`w357`)
-/

namespace X86.Pilot.NC10RowRd3

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_10 X86.Pilot.NC10Model X86.Pilot.NC10StageModel
open X86.Pilot.NC10Entry X86.Pilot.NC10StageKit X86.Pilot.NC10StageCols X86.Pilot.NC10RowModel X86.Pilot.NC10RowCuts
open X86.Pilot.NC10RowKit X86.Pilot.NC10RowPre X86.Pilot.NC10RowCall X86.Pilot.NC10RowTab X86.Pilot.NC10Stage2Kit
open X86.Pilot.NC10RowTrace X86.Pilot.NC10RowCnt X86.Pilot.NC10RowDWalks X86.Pilot.NC10RowDKit X86.Pilot.NC10RowDisp
open X86.Pilot.NC10RowRd X86.Pilot.NC10RowRd2

@[expose] public section

variable [AllocModel] [XHost]

/-- **The row complete** after its last read (but `JUMP`'s): every slot written. -/
theorem all_last {m : MachineData} (hr : BPr m) {R e : Nat} {p : BitVec 64} {i : Nat} {d : DataMem}
    (htab : tabOf m < 5 ∧ tabOf m ≠ 2) (h4 : tabOf m ≠ 4) (hl : e + 1 = (readsT (tabOf m)).length)
    (hs : SlotsW rcv m R (vP m p i) (fun k => k < tget opEndT (tabOf m) ∨
      (csOf (tabOf m) ≤ k ∧ k < csOf (tabOf m) + cntN (tabOf m)) ∨ ReadsW (tabOf m) (e + 1) k) d) :
    SlotsW rcv m R (vP m p i) (fun _ => True) d := fun k hkw _ => by
  refine hs k hkw ?_
  rcases slot_all (tab := tabOf m) htab.1 k (by rw [← hr.width]; exact hkw) with h1 | h1 | ⟨-, e', he', h1⟩ | h1
  · exact .inl h1
  · exact .inr (.inl h1)
  · exact .inr (.inr (readsW_of (by omega) he' h1))
  · exact absurd h1.1 h4

section
variable {m : MachineData} (hpre : Pre m) (hb : BPc m) (hr : BPr m) (hbt : BPt m) {k t j : Nat} {c p : BitVec 64}
  {i e : Nat} {st : MachineState} (h : At357 k rcv m t j c p i e st)
include hpre hb hr hbt h

/-- **One read's slots** (357), but `JUMP`'s last: to the next read or the row's tail. -/
theorem s357 (hp : Placed code k) (hj : ¬(tabOf m = 4 ∧ e = 2)) :
    Eventually (stepX) (fun st' => At335 k rcv m t j c p i (e + 1) st' ∨ At393 k rcv m t j c p i st') st := by
  have hB := h.b
  have hF := hB.fix
  have hRn := hB.lt
  have htab := hB.tab
  have he := hB.elt
  have ht : InT m t := ⟨hF.lo, hF.hi⟩
  obtain ⟨g1, g2, g3⟩ := geoN hpre
  obtain ⟨hcw, -, -, -, -⟩ := geo357 hb hr h
  have hwf := wf357 hpre hb hr h
  have hm := m357 hpre h
  have hl3 := (rd_len (tabOf m)).2
  have hlen4 : tabOf m = 4 → (readsT (tabOf m)).length = 3 := fun h4 => by rw [h4]; rfl
  have hbN : bothN (tabOf m) e < 2 := by unfold bothN; split <;> omega
  obtain ⟨x9, h9⟩ := hB.r9
  have hr9 : st.data.regs.get64 .r9 = _ := h9
  have t8 := test8 x9 hbN
  have hrdi : st.data.regs.get64 .rdi = _ := hB.rdi
  have hrdx : st.data.regs.get64 .rdx = _ := hB.rdx
  have te := lab_eq (Labels.label (rdL (tabOf m))).toBitVec he hl3
  have hrcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 (tabOf m) := hB.rcx
  have t4 : CmpOp.apply .eq .W32 (BitVec.ofNat 64 (tabOf m)) (BitVec.ofNat 64 4) = decide (tabOf m = 4) :=
    eq32 (by omega) (by decide)
  have hr14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (widthOf m) := hB.r14
  have hr8 : st.data.regs.get64 .r8 = BitVec.ofNat 64 (ent (tabOf m) e).2.1 := hB.r8
  have wb := hpre.wBig
  have hA : (Labels.label (rdL (tabOf m))).toBitVec.toNat < 2 ^ 32 := by
    rw [rdL_eq]
    refine hr.lab _ ?_
    unfold rdN
    split
    · simp
    · split <;> simp
  ok_split w357_ok with a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 c0 c1 c2 c3 c4 c5 c6 d0 d1 d2 d3 d4 d5 d6
  walk_open hp w357 hwf h.pc hm [hr9, t8, hrdi, hrdx, te, hrcx, t4, hr14, hr8]
    [hcw, wb, hj, hlen4, hbN, he, hA, hl3] as st1 hm1 hc1 hpc1
  · -- one limb, the next read
    have hbo : bothN (tabOf m) e = 0 ∧ e + 1 < (readsT (tabOf m)).length := by
      leaf_only hc1 [hr9, t8, hrdi, hrdx, te, hrcx, t4, hr14, hr8] [hcw, wb, hj, hlen4, hbN, he, hA, hl3]
    have hb0 : (ent (tabOf m) e).2.2 = false := by
      have := hbo.1; unfold bothN at this; split at this <;> simp_all
    obtain ⟨hF1, hcf, hofs, hs⟩ := post357 hpre hb hr h hbt hm1 (nW := 1) (by rw [hb0]; rfl) a4 a5 a3
      (fun h' => absurd h' (by rw [hb0]; decide)) (by reg_fast [] [])
    refine .done _ (.inl ⟨hpc1, hF1, hRn, htab, hbo.2, ?_, (kreg hm1 a0 (by simp)).trans hB.rdx,
      (kreg hm1 a0 (by simp)).trans hB.rsi, (kreg hm1 a0 (by simp)).trans hB.rax,
      (kreg hm1 a0 (by simp)).trans hB.rcx, (kreg hm1 a0 (by simp)).trans hB.rbx,
      (kreg hm1 a0 (by simp)).trans hB.rbp, (kreg hm1 a0 (by simp)).trans hB.r12,
      (kreg hm1 a0 (by simp)).trans hB.r13, (kreg hm1 a0 (by simp)).trans hB.r14, hcf, hofs, hs⟩)
    show st1.data.regs.get64 .rdi = _
    rw [reg_of hm1 a1]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (st.data.regs.get64 .rdi) = _
    rw [hrdi, add24]
  · -- one limb, the last read
    have hbo : bothN (tabOf m) e = 0 ∧ e + 1 = (readsT (tabOf m)).length ∧ tabOf m ≠ 4 := by
      leaf_only hc1 [hr9, t8, hrdi, hrdx, te, hrcx, t4, hr14, hr8] [hcw, wb, hj, hlen4, hbN, he, hA, hl3]
    have hb0 : (ent (tabOf m) e).2.2 = false := by
      have := hbo.1; unfold bothN at this; split at this <;> simp_all
    obtain ⟨hF1, hcf, -, hs⟩ := post357 hpre hb hr h hbt hm1 (nW := 1) (by rw [hb0]; rfl) b4 b5 b3
      (fun h' => absurd h' (by rw [hb0]; decide)) (by reg_fast [] [])
    refine .done _ (.inr ⟨hpc1, hF1, (reg_of hm1 b1).trans ?_, (kreg hm1 b0 (by simp)).trans hB.r13,
      (kreg hm1 b0 (by simp)).trans hB.r14, (kreg hm1 b0 (by simp)).trans hB.rbx,
      (kreg hm1 b0 (by simp)).trans hB.rbp, cf_wsW hcf,
      staged_next hb ht hF1.stgd (all_last hr htab hbo.2.2 hbo.2.1 hs)⟩)
    show (E357 st.data m p i (rowOf t j i) e).load 0 40 8 = _
    rw [load_eq (r := 0) rfl ((frame_ok hpre).1.of_kept hB.cf.kept) (by decide)]
    exact hB.cf.words (40, BitVec.ofNat 64 (sl m t j - i)) (by simp [wsP])
  · -- both limbs, the next read
    have hbo : bothN (tabOf m) e ≠ 0 ∧ e + 1 < (readsT (tabOf m)).length := by
      leaf_only hc1 [hr9, t8, hrdi, hrdx, te, hrcx, t4, hr14, hr8] [hcw, wb, hj, hlen4, hbN, he, hA, hl3]
    have hb1 : (ent (tabOf m) e).2.2 = true := by
      have := hbo.1; unfold bothN at this; split at this <;> simp_all
    obtain ⟨hF1, hcf, hofs, hs⟩ := post357 hpre hb hr h hbt hm1 (nW := 2) (by rw [hb1]; rfl) c5 c6 c3
      (fun _ => c4) (by reg_fast [] [])
    refine .done _ (.inl ⟨hpc1, hF1, hRn, htab, hbo.2, ?_, (kreg hm1 c0 (by simp)).trans hB.rdx,
      (kreg hm1 c0 (by simp)).trans hB.rsi, (kreg hm1 c0 (by simp)).trans hB.rax,
      (kreg hm1 c0 (by simp)).trans hB.rcx, (kreg hm1 c0 (by simp)).trans hB.rbx,
      (kreg hm1 c0 (by simp)).trans hB.rbp, (kreg hm1 c0 (by simp)).trans hB.r12,
      (kreg hm1 c0 (by simp)).trans hB.r13, (kreg hm1 c0 (by simp)).trans hB.r14, hcf, hofs, hs⟩)
    show st1.data.regs.get64 .rdi = _
    rw [reg_of hm1 c1]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (st.data.regs.get64 .rdi) = _
    rw [hrdi, add24]
  · -- both limbs, the last read
    have hbo : bothN (tabOf m) e ≠ 0 ∧ e + 1 = (readsT (tabOf m)).length ∧ tabOf m ≠ 4 := by
      leaf_only hc1 [hr9, t8, hrdi, hrdx, te, hrcx, t4, hr14, hr8] [hcw, wb, hj, hlen4, hbN, he, hA, hl3]
    have hb1 : (ent (tabOf m) e).2.2 = true := by
      have := hbo.1; unfold bothN at this; split at this <;> simp_all
    obtain ⟨hF1, hcf, -, hs⟩ := post357 hpre hb hr h hbt hm1 (nW := 2) (by rw [hb1]; rfl) d5 d6 d3
      (fun _ => d4) (by reg_fast [] [])
    refine .done _ (.inr ⟨hpc1, hF1, (reg_of hm1 d1).trans ?_, (kreg hm1 d0 (by simp)).trans hB.r13,
      (kreg hm1 d0 (by simp)).trans hB.r14, (kreg hm1 d0 (by simp)).trans hB.rbx,
      (kreg hm1 d0 (by simp)).trans hB.rbp, cf_wsW hcf,
      staged_next hb ht hF1.stgd (all_last hr htab hbo.2.2 hbo.2.1 hs)⟩)
    show (E357 st.data m p i (rowOf t j i) e).load 0 40 8 = _
    rw [load_eq (r := 0) rfl ((frame_ok hpre).1.of_kept hB.cf.kept) (by decide)]
    exact hB.cf.words (40, BitVec.ofNat 64 (sl m t j - i)) (by simp [wsP])

end

end

end X86.Pilot.NC10RowRd3
