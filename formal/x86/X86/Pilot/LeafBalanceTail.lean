module

public import X86.Pilot.LeafBalanceTailAS
public import X86.Pilot.LeafBalanceRW
public import X86.Pilot.LeafBalanceW4

/-!
# `prove_balance`: the roots' tail, the two sends (745 to 765 to 769)

`store2`: walk `wF2` stores root 2, its two traps (roots 0 and 1 differing) refuted by the run's check, then
`add_scalar(root 0)`. `send2`: walk `w765`, then `add_scalar(root 2)`.
-/

namespace X86.Pilot.LeafBalanceTail

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer X86.Pilot.LeafBalanceRoot X86.Pilot.LeafBalanceRW
open X86.Pilot.LeafBalanceW4 X86.Code.F.Leaf_prove_balance
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)
open X86.Pilot.StackOpenModel.Mv (sendE)

@[expose] public section

/-- A taken `jne`: the two words differ. -/
theorem ne_of [Labels] {E : Env} {x y : Sym} (h : (SBool.not (SBool.cmp .eq .W64 x y)).eval E = true) :
    x.eval E ≠ y.eval E := by
  simp only [SBool.eval, CmpOp.apply, low_W64, Bool.not_eq_true', beq_eq_false_iff_ne] at h
  exact h

section
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K Kc Kg D : Nat} {m : MachineData}

/-- **The third root stored, root 0 sent.** -/
theorem store2 (hK : 392 ≤ K) (hp : Placed code k) (hc : Calls C Kc Kg D) (hpre : Pre C I K m) {al : List V}
    {be : V} {st : MachineState} (h : R745 C I k K m al be 2 st) : Eventually stepX (T765 C I k K m al be) st := by
  obtain ⟨hrt, hr01⟩ := rt_of_r745 h
  have hbd := h.bd
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨e0, eB⟩ := b0_toNat hpre (by omega_only [hK])
  obtain ⟨fM, fN⟩ := frame_ok hpre (by omega_only [hK]) hbd
  have hal : (b0 m).toNat % 32 = 0 := by rw [e0]; omega_only [g1, eB]
  let E := Env.ofMachine st.data [(b0 m, 2400)] (fun _ => 0) (Host.addrOf (k + 765)).toBitVec
  have hwf : E.WF := by env_with [⟨fM, fN⟩] []
  have lw : ∀ o, o + 8 ≤ 2400 → 32 ≤ o → E.load 0 o 8 = word st.data.dmem (fa m (o - 32)) := fun o h1 h2 => by
    rw [load_eq (r := 0) rfl fM h1, b0_off m h2]
  have hrsp : st.data.regs.get64 .rsp = b0 m + BitVec.ofNat 64 32 := hbd.rsp.trans (b0_add m).symm
  have hrbx : st.data.regs.get64 .rbx = b0 m + BitVec.ofNat 64 448 :=
    h.rbx.trans (b0_off m (o := 448) (by decide)).symm
  have hr13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 2 := h.r13
  have hm : Match E (SF 2) st.data := by
    match_with using [SF] [hrsp, hrbx, hr13] [hal]
    all_goals exact hrbx.trans (eval_ptr (env := E) (r := 0) rfl _).symm
  -- the roots' words
  have r0 := h.roots 0 (by decide)
  have r1 := h.roots 1 (by decide)
  have w672 : word st.data.dmem (fa m 672) = FieldPowers.lo (rootT I al be 0) := by
    rw [← r0, lo_pair]
  have w680 : word st.data.dmem (fa m 680) = FieldPowers.hi (rootT I al be 0) := by
    rw [← r0, hi_pair]
  have w688 : word st.data.dmem (fa m 688) = FieldPowers.lo (rootT I al be 0) := by
    rw [hr01, ← r1, lo_pair]
  have w696 : word st.data.dmem (fa m 696) = FieldPowers.hi (rootT I al be 0) := by
    rw [hr01, ← r1, hi_pair]
  have w48 : word st.data.dmem (fa m 48) = psR m := hbd.ws (48, psR m) (by simp [fixW])
  ok_split wF2_ok with k2 sp2 bx2 r142 si2 dx2 di2 r152 ra2 m736 m744 ww rg
  walk_open hp wF2 hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  · exact absurd (show E.load 0 704 8 = E.load 0 720 8 by
      rw [lw 704 (by decide) (by decide), lw 720 (by decide) (by decide)]; exact w672.trans w688.symm) (ne_of hc1.1)
  · exact absurd (show E.load 0 712 8 = E.load 0 728 8 by
      rw [lw 712 (by decide) (by decide), lw 728 (by decide) (by decide)]; exact w680.trans w696.symm) (ne_of hc1.1)
  · have hk1 := hm1.kept hwf
    have hf1 : SameOutside st.data.dmem st1.data.dmem (FW m [(0, 24, 32), (0, 736, 752)]) :=
      frR hm1 hwf ww (r := 0) rfl rfl
    have hlim : LeafBalanceDrop.limD [(0, 24, 32), (0, 736, 752)] = true := by decide
    have hsp1 : rspOf st1.data = b0 m + BitVec.ofNat 64 24 := by reg_fast [] []
    have hs1 : (rspOf st1.data).toNat = (B m).toNat - 8 := by
      rw [hsp1, X86.Sym.toNat_add_ofNat _ _ (by omega_only [e0, eB, g1, g2, g3]), e0]; omega_only [eB]
    have hdi : reg st1.data .rdi = psR m := by
      show st1.data.regs.get64 .rdi = _
      rw [reg_of hm1 di2]
      exact (lw 80 (by decide) (by decide)).trans w48
    have hP := rtPre hpre hK hrt hlim hf1 hk1 hs1 hdi hm1.df
    refine call_leaf hpc1 hc.as1 hP fun st2 hpc2 hsp2 hq => ?_
    have hrsp2 : rspOf st2.data = B m := by
      rw [hsp2, hsp1, BitVec.add_assoc, ← BitVec.ofNat_add, show 24 + 8 = 32 from rfl, b0_add]
    have hlo : FieldPowers.lo (rootT I al be 0) = AddScalar.c0Of st1.data := by
      show _ = st1.data.regs.get64 .rsi
      rw [reg_of hm1 si2]; exact ((lw 704 (by decide) (by decide)).trans w672).symm
    have hhi : FieldPowers.hi (rootT I al be 0) = AddScalar.c1Of st1.data := by
      show _ = st1.data.regs.get64 .rdx
      rw [reg_of hm1 dx2]; exact ((lw 712 (by decide) (by decide)).trans w680).symm
    obtain ⟨hrt2, hcs⟩ := rtAS hpre hK hrt hlim (by decide) hf1 hk1 hs1 hdi (reg_all hm1 k2 (q := .rbp) (by simp))
      hm1.df hlo hhi hq hrsp2
    refine .done _ ⟨hpc2, hrt2, ?_, ?_, ?_⟩
    · exact (hcs .rbx rfl).trans (by show st1.data.regs.get64 .rbx = _; rw [reg_of hm1 bx2]; exact h.r15)
    · exact (hcs .r14 rfl).trans (by show st1.data.regs.get64 .r14 = _; rw [reg_of hm1 r142]; exact h.r12)
    · exact (hcs .r15 rfl).trans (by
        show st1.data.regs.get64 .r15 = _; rw [reg_of hm1 r152]; exact (lw 80 (by decide) (by decide)).trans w48)

/-- **Root 2 sent.** -/
theorem send2 (hK : 392 ≤ K) (hp : Placed code k) (hc : Calls C Kc Kg D) (hpre : Pre C I K m) {al : List V}
    {be : V} {st : MachineState} (h : T765 C I k K m al be st) : Eventually stepX (T769 C I k K m al be) st := by
  have hbd := h.rt.bd
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨e0, eB⟩ := b0_toNat hpre (by omega_only [hK])
  obtain ⟨fM, fN⟩ := frame_ok hpre (by omega_only [hK]) hbd
  have hal : (b0 m).toNat % 32 = 0 := by rw [e0]; omega_only [g1, eB]
  let E := Env.ofMachine st.data [(b0 m, 2400)] (fun _ => 0) (Host.addrOf (k + 769)).toBitVec
  have hwf : E.WF := by env_with [⟨fM, fN⟩] []
  have hrsp : st.data.regs.get64 .rsp = b0 m + BitVec.ofNat 64 32 := hbd.rsp.trans (b0_add m).symm
  have hm : Match E S765 st.data := by match_with using [S765] [hrsp] [hal]
  ok_split w765_ok with cs0 k0 dx0 si0 di0 sp0 ra0 ww rg
  walk_open hp w765 hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  have hk1 := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (FW m [(0, 24, 32)]) := frR hm1 hwf ww (r := 0) rfl rfl
  have hlim : LeafBalanceDrop.limD [(0, 24, 32)] = true := by decide
  have hsp1 : rspOf st1.data = b0 m + BitVec.ofNat 64 24 := by reg_fast [] []
  have hs1 : (rspOf st1.data).toNat = (B m).toNat - 8 := by
    rw [hsp1, X86.Sym.toNat_add_ofNat _ _ (by omega_only [e0, eB, g1, g2, g3]), e0]; omega_only [eB]
  have hdi : reg st1.data .rdi = psR m := by
    show st1.data.regs.get64 .rdi = _
    rw [reg_of hm1 di0]; exact h.r15
  have hP := rtPre hpre hK h.rt hlim hf1 hk1 hs1 hdi hm1.df
  refine call_leaf hpc1 hc.as1 hP fun st2 hpc2 hsp2 hq => ?_
  have hrsp2 : rspOf st2.data = B m := by
    rw [hsp2, hsp1, BitVec.add_assoc, ← BitVec.ofNat_add, show 24 + 8 = 32 from rfl, b0_add]
  have hlo : FieldPowers.lo (rootT I al be 2) = AddScalar.c0Of st1.data := by
    show _ = st1.data.regs.get64 .rsi
    rw [reg_of hm1 si0]; exact h.rbx.symm
  have hhi : FieldPowers.hi (rootT I al be 2) = AddScalar.c1Of st1.data := by
    show _ = st1.data.regs.get64 .rdx
    rw [reg_of hm1 dx0]; exact h.r14.symm
  obtain ⟨hrt2, -⟩ := rtAS hpre hK h.rt hlim (by decide) hf1 hk1 hs1 hdi (reg_cs hm1 cs0 rfl) hm1.df hlo hhi hq hrsp2
  exact .done _ ⟨hpc2, hrt2⟩

end

end

end X86.Pilot.LeafBalanceTail
