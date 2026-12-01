module

public import X86.Pilot.PWADefs

/-!
# `put_witness`: the match

`step38`: at the stream found, the counter's bound check (`ud2`), the entry's length checks (the misfit path, refuted
by `Fits`), the counter bumped: the `put` loop's head with no value written.
-/

namespace X86.Pilot.PWit.PWA

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.PutModel X86.Pilot.ExecScalarsMemCall
  X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsCuts X86.Pilot.Put X86.Pilot.PBits X86.Pilot.PWit
  X86.Pilot.PWAWalks X86.Code.F.Execute_put_witness_80a08d3f

@[expose] public section

variable [AllocModel] [XHostV]

theorem step38 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (hfi : Fits m i)
    {st : MachineState} (hH : H38 k m i st) : Eventually (stepX) (fun s => H60 k m i s 0) st := by
  have hM := hpre.mem
  obtain ⟨e, -, hlt⟩ := ent_nat hfi (Nat.le_refl i)
  have hw := hfi.wlt
  have mF := frMap hM (d := st.data.dmem) fun q _ hs => hH.sm.kp q hs
  have hA : Rd m (AOf m) 24 := rd_sub hfi.adv (Nat.le_refl _) (by omega)
  have hS := hfi.sl.1
  have hW := ent_rd hfi (Nat.le_refl i)
  have hEn := hfi.en
  have nA := hfi.adv.2.1
  have nW := hfi.wit.2.1
  unfold NoWrap at nA nW
  have a01 := rdFr hM hA
  have a02 := rdFr hM hS
  have a03 := rdFr hM hW
  have a04 := rdFr hM hEn
  have a12 : Apart (AOf m) 24 (slot m i) 8 := (apart_symm hfi.sa).mono (by omega) (Nat.le_refl _)
  have a13 : Apart (AOf m) 24 (ent m i) 48 :=
    (LogBelow.apart_in hfi.aw (by omega) (by omega)).mono (by omega) (Nat.le_refl _)
  have a14 : Apart (AOf m) 24 (ee m i) 24 := hfi.ae.mono (by omega) (Nat.le_refl _)
  have a23 := hfi.sw
  have a24 := hfi.se
  have a34 := hfi.we
  have hEf := hH.sm.fr
  have mA := rd_map hM hA hEf
  have mS := rd_map hM hS hEf
  have mW := rd_map hM hW hEf
  have mE := rd_map hM hEn hEf
  let E := Env.ofMachine st.data [(Fb m, 72), (AOf m, 24), (slot m i, 8), (ent m i, 48), (ee m i, 24)]
    (fun _ => 0) 0
  have hwf : E.WF := by
    refine Env.wf_of ⟨mF, ⟨mA, hA.2.1⟩, ⟨mS, hS.2.1⟩, ⟨mW, hW.2.1⟩, ⟨mE, hEn.2.1⟩, trivial⟩ ?_
    simp +zetaDelta only [Env.ofMachine_regions, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
    exact ⟨⟨a01, a02, a03, a04⟩, ⟨a12, a13, a14⟩, ⟨a23, a24⟩, a34⟩
  have l8 : E.load 1 8 8 = xP m := (load_eq rfl mA (by decide)).trans (rd_word hM hA hEf (by decide))
  have l16 : E.load 1 16 8 = xL m := (load_eq rfl mA (by decide)).trans (rd_word hM hA hEf (by decide))
  have ls : E.load 2 0 8 = cnt m i := by
    rw [load_eq rfl mS (by decide), rd_word hM hS hEf (by decide), BitVec.add_zero]; rfl
  have l32 : E.load 3 32 8 = eP m i := (load_eq rfl mW (by decide)).trans (rd_word hM hW hEf (by decide))
  have l40 : E.load 3 40 8 = eL m i := (load_eq rfl mW (by decide)).trans (rd_word hM hW hEf (by decide))
  have le8 : E.load 4 8 8 = dP m i := (load_eq rfl mE (by decide)).trans (rd_word hM hEn hEf (by decide))
  have le16 : E.load 4 16 8 = dL m i := (load_eq rfl mE (by decide)).trans (rd_word hM hEn hEf (by decide))
  have hi64 : i < 2 ^ 64 := by omega
  have h8 : E.regs .r8 = BitVec.ofNat 64 i := hH.r8
  have hsi : E.regs .rsi = AOf m := hH.sr.rsi
  have hdi : E.regs .rdi = wP m := hH.sr.rdi
  have hm : Match E S38 st.data := by
    match_with using [S38] [hH.fr.rsp] []
    · rw [Env.base_eq (b := AOf m) (n := 24) rfl]
      exact hsi.trans (BitVec.add_zero _).symm
    · rw [Env.base_eq (b := slot m i) (n := 8) rfl]
      simp only [Sym.eval, l8, h8, mul8']
      simp only [BinOp.apply, low_W64, ext_W64]
      exact (BitVec.add_zero _).symm
    · rw [Env.base_eq (b := ent m i) (n := 48) rfl]
      simp only [Sym.eval, hdi, h8, sh48]
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64]
      exact (BitVec.add_zero _).symm
    · rw [Env.base_eq (b := ee m i) (n := 24) rfl]
      simp only [Sym.eval, l32, ls, sh24]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact (BitVec.add_zero _).symm
  ok_split w38_ok with cs0 k0 sp0 mem0 rg0 k1 ax1 sp1 r101 r111 r121 mem1 rg1 k2 ax2 di2 sp2 r102 r112 r122 r152
    mem2 rg2 k3 ax3 cx3 di3 sp3 r103 r113 r123 r153 ls3 ww3 rg3
  have h9 : E.regs .r9 = reg m .r9 := hH.sr.r9
  have hl9 : lOf m = (reg m .r9).toNat % 2 ^ 32 := rfl
  have hxl := hfi.xlt
  have hcl := hfi.clt
  have hdl := hfi.dl
  walk_open hp w38 hwf hH.pc hm [h8, l16, ls, l40, le16, h9, Store.trunc32] [hxl, hi64, hcl, hdl, hl9]
    as st1 hm1 hc1 hpc1
  · exfalso
    have hc := hc1
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, le16, h9, Store.trunc32] at hc
    have h := hc.1
    simp only [Bool.not_eq_true', CmpOp.apply, low_W64, beq_eq_false_iff_ne, ne_eq] at h
    refine h (BitVec.eq_of_toNat_eq ?_)
    rw [hdl, BitVec.toNat_ofNat, hl9]
    omega
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have nS := hS.2.1
  unfold NoWrap at nS
  have hfs : SameOutside st.data.dmem st1.data.dmem (InRange (slot m i) 8) :=
    (frR hm1 hwf ww3 (r := 2) rfl rfl).mono fun q ⟨p, hp, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      rw [X86.Sym.inRange_iff hS.2.1]
      dsimp only at h1 h2
      omega
  have he0 : MemEff m.dmem st.data.dmem (MOf m) (X m i) (memOf m.dmem (MOf m)) :=
    monoX hM (hM.walk hM.refl hEf (fun q h => h) hH.sm.kp) fun q h => .inl h
  have he1 : MemEff m.dmem st1.data.dmem (MOf m) (X m i) (memOf m.dmem (MOf m)) :=
    walkX hM he0 hfs (fun q h => .inr h) (fun q hq hn => by
      obtain ⟨n1, n2, n3, n4, -⟩ := kp_q hM hfi.sl hq
      rcases hn with h | h | h
      · exact n1 h
      · rcases (effOf he0).inMem h with h | h
        · exact n2 h
        · rw [h] at n3; exact absurd n3 (by decide)
      · exact n4 h) hk1
  have aBS := a02
  have nB := mF.2
  unfold NoWrap at nB
  unfold Apart at aBS
  have hws : WordsAt st1.data.dmem (Fb m) (wsf m) := hH.fr.words.keep hfs fun p hp j hj h => by
    have hp1 : p.1 ≤ 64 := by
      simp only [wsf, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [← add_ofNat_add] at h
    exact not_inRange_of_apart (apart_symm (apart_symm a02)) mF.2 hS.2.1 (by omega) h
  have hsw : word st1.data.dmem (slot m i) = cnt m i + 1#64 := by
    have := hm1.word hwf (r := 2) (sz := 8) (o := 0) (by rw [rg3]; rfl) rfl (by decide)
    rw [BitVec.add_zero] at this
    rw [this, ls3]
    simp only [Sym.eval, ls, BinOp.apply, low_W64, ext_W64]
  have hb32 : bOf m < 2 ^ 32 := Nat.mod_lt _ (by decide)
  refine .done _ ⟨hpc1, ⟨by reg_fast [Fb] [], hws, hm1.df.trans hH.fr.df⟩, ?_, ?_, ?_,
    (show st1.data.regs.get64 .r14 = st.data.regs.get64 .r14 by reg_fast [] []).trans hH.sr.r14,
    by show st1.data.regs.get64 _ = _; rw [reg_of hm1 r153]; rfl, Nat.zero_le _, hsw, ⟨_, rfl, he1⟩⟩
  · rw [Nat.add_zero, Nat.mod_eq_of_lt hb32]
    exact (show st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx by reg_fast [] []).trans hH.sr.rbx
  · show st1.data.regs.get64 _ = _
    rw [reg_of hm1 cx3]
    simp only [Sym.eval, le8, vA, Nat.mul_zero]
    exact (BitVec.add_zero _).symm
  · show st1.data.regs.get64 _ = _
    rw [reg_of hm1 r123]
    simp only [Sym.eval, le16, shl4', hdl, Nat.sub_zero]

end

end X86.Pilot.PWit.PWA
