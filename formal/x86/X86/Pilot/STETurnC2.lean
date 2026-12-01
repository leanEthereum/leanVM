module

public import X86.Pilot.STETurnC
public meta import X86.Code.F.Extend_1a6ad599
public meta import X86.Sym

/-!
# `Hints::extend`: the copy

`turn30`: from the copy's setup, `w30` calls `memcpy` (`z`'s `24 k` bytes after `y`'s entries); `P38` after it.
-/

namespace X86.Pilot.STE

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ADCallees
  X86.Model X86.Pilot.STHPush X86.Pilot.STKAt X86.Code.F.Extend_1a6ad599

@[expose] public section

variable [AllocModel] {K : Nat} {o : BitVec 64} {hs os : List Strm}

/-- `self`'s stream `i`'s header still data memory with room. -/
theorem yM_room {m : MachineData} {t i : Nat} {d d1 : DataMem}
    (g : AG (sA d (selfOf m) i) (sA d o t) (kOf os t) d (InRange (W K m) (stack + K)))
    (hko : KeptOut d d1 (InRange (ptrAt d (sA d (selfOf m) i)) (blkAt d (sA d (selfOf m) i) 24))) :
    Mapped d1 (sA d (selfOf m) i) 24 := fun u hu => hko _ (fun h => by
  have h0 : blkAt d (sA d (selfOf m) i) 24 ≠ 0 := by unfold InRange at h; omega
  have hc : capAt d (sA d (selfOf m) i) ≠ 0 := fun h' => h0 (by simp [blkAt, h'])
  obtain ⟨-, -, -, o4, -, o6⟩ := g.yv.own hc
  simp only [blkAt, hc, ↓reduceIte] at h
  exact not_both g.yN o4 o6.symm (inRange_self hu) h) (g.yM u hu)

variable [XHostV]

/-- **The copy.** -/
theorem turn30 (hsz : 0 < size) (hK : 344 ≤ K) {k : Nat} (hp' : Placed code k)
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) {m : MachineData}
    (hp : Pre K o hs os m) {t i : Nat} {d : DataMem} {st : MachineState} (hP : P30 K o hs os k m t i d st) :
    Eventually stepX (P38 K o hs os k m t i d) st := by
  obtain ⟨g1, g2, g3, g4⟩ := geoW hK hp
  have ha := hP.ah
  have g := ag_of hsz hp ha
  have aFY := aFY_of hK hp ha
  have rKo := hP.room.2.2.2.2.2.2.2
  have mF1 := frame_room hK hp ha rKo
  have yM := yM_room g rKo
  let E := Env.ofMachine st.data [(B m, 72), (sA d (selfOf m) i, 24)] (fun _ => 0) (Host.addrOf (k + 38)).toBitVec
  have hwf : E.WF := by env_with [mF1, ⟨yM, g.yN⟩] [aFY]
  have hm : Match E S30 st.data := by match_with using [S30] [hP.rsp, hP.r15] []
  ok_split w30_ok with c0 k0 a0 d0 s0 i0 p0 r0 ww0 rg0
  walk_open hp' w30 hwf hP.pc hm [] [] as st1 hm1 hc1 hpc1
  have hF8 : NoWrap (B m) 8 := mF1.2.mono (by decide)
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B m) 8) :=
    (frR hm1 hwf ww0 (r := 0) rfl rfl).mono fun q ⟨p, hp1, h1, h2⟩ => by
      rw [inRange_iff hF8]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp1
      subst hp1
      dsimp only at h1 h2
      omega
  have hd : SameOutside st.data.dmem st1.data.dmem (InRange (W K m) (stack + K)) := hf1.mono fun q h => by
    rw [inRange_iff hF8] at h
    exact frame_win hK hp (lo := 0) (hi := 8) (by decide) (by omega) (by omega)
  have room1 := room_win g hP.room hd (hm1.kept hwf)
  have yN := g.yN
  unfold NoWrap at yN
  have pY : ptrAt st1.data.dmem (sA d (selfOf m) i) = ptrAt st.data.dmem (sA d (selfOf m) i) :=
    word_congr fun u hu => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      refine hf1 _ fun h => ?_
      rw [inRange_iff hF8, toNat_add_ofNat _ _ (by omega)] at h
      omega
  have hsp1 : rspOf st1.data = B m := by
    rw [show rspOf st1.data = _ from reg_of hm1 p0]
    exact ptr0 rfl
  have hdi : reg st1.data .rdi = ptrAt st1.data.dmem (sA d (selfOf m) i) +
      BitVec.ofNat 64 (24 * lenAt d (sA d (selfOf m) i)) := by
    rw [pY]
    show st1.data.regs.get64 .rdi = _
    rw [reg_of hm1 i0]
    show BinOp.apply .add .W64 (E.load 1 8 8) (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (st.data.regs.get64 .rsi)
      (BinOp.apply .mul .W64 (st.data.regs.get64 .rsi) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 3)) = _
    rw [hP.rsi, load_eq (r := 1) rfl yM (by decide), rdi_eval]
    rfl
  have hsi : reg st1.data .rsi = ptrAt d (sA d o t) := (reg_of hm1 s0).trans hP.r13
  have hdx : (reg st1.data .rdx).toNat = 24 * kOf os t := by
    show (st1.data.regs.get64 .rdx).toNat = _
    rw [reg_of hm1 d0]
    show (BinOp.apply .add .W64 (BinOp.apply .mul .W64 (st.data.regs.get64 .r12) (BitVec.ofNat 64 8))
      (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (st.data.regs.get64 .r12) (BitVec.ofNat 64 8))
        (BitVec.ofNat 64 2))).toNat = _
    rw [hP.r12, rdx_eval, toNat_lt (by have := len_k hp ha; omega)]
  have hw1 := words_keep mF1.2 hP.words hf1 fun q h1 h2 h => by rw [inRange_iff hF8] at h; omega
  have hdf1 : st1.data.df = m.df := hm1.df.trans hP.df
  refine call_leaf hpc1 hmc (mc_pre hK hp ha g room1 hP.pos hdi hsi hdx hsp1 hdf1) fun st2 hpc2 hsp2 hq => .done _ ?_
  have hsv := hq.2.2.2
  exact ⟨hpc2, by rw [hsp2, hsp1], (hsv.1 .rbx rfl).trans ((reg_all hm1 k0 (by simp)).trans hP.rbx),
    (hsv.1 .r14 rfl).trans ((reg_all hm1 k0 (by simp)).trans hP.r14),
    (hsv.1 .rbp rfl).trans ((reg_all hm1 k0 (by simp)).trans hP.rbp),
    (hsv.1 .r12 rfl).trans ((reg_all hm1 k0 (by simp)).trans hP.r12),
    (hsv.1 .r15 rfl).trans ((reg_all hm1 k0 (by simp)).trans hP.r15), words_mc hK hp ha room1 hdi hdx hsp1 hw1 hq,
    hsv.2.2.trans hdf1, ha, ⟨st1.data.dmem, room1, mc_post hK hp g room1 hP.pos hdi hsi hdx hsp1 hq⟩⟩

end

end X86.Pilot.STE
