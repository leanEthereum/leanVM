module

public import X86.Pilot.PBitsBit

/-!
# `put_bits`: the loop's head through `put`

`step14`: from the head with `j` bits written, `w14` returns `Ok` when `j = nbits`, else calls `put` on cell
`base + j` with bit `j`; `A27` is the point after it returns, the model's `put` done.
-/

namespace X86.Pilot.PBits

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.PutModel X86.Pilot.ExecScalarsMemCall
  X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsCuts X86.Pilot.Put X86.Pilot.PBitsWalks
  X86.Code.F.Execute_put_bits_5c09a072

@[expose] public section

variable [AllocModel]

/-- `put`'s window misses the frame above its return slot. -/
theorem notWin {m : MachineData} (hM : MemAt N m (MOf m)) {d1 : MachineData} (hr : rspOf d1 = B m) {t : Nat}
    (h1 : 8 ≤ t) (h2 : t < 72) : ¬Win d1 (B m + BitVec.ofNat 64 t) := by
  obtain ⟨g1, g2, g3, g4⟩ := geo hM
  have hc : cStk = 4096 := rfl
  have hN : N = 4152 := rfl
  have e1 : (W (cStk - 8) d1).toNat = (rspOf m).toNat - 64 - (stack + 4088) := by
    unfold W
    rw [hr, toNat_below (by rw [g2]; omega_only [g3, hc, hN]), g2, hc]
  have e2 : (B m + BitVec.ofNat 64 t).toNat = (rspOf m).toNat - 64 + t :=
    by rw [toNat_add_ofNat _ _ (by omega_only [g1, g2, g3, g4, h2, hN]), g2]
  unfold Win
  rw [X86.Sym.inRange_iff (by rw [e1]; omega_only [g1, g3, g4, hc, hN]), e1, e2]
  omega_only [g3, h1, hc, hN]

variable [XHostV]

/-- Back from `put` with bit `j` written. -/
structure A27 (k : Nat) (m : MachineData) (st : MachineState) (j : Nat) : Prop where
  pc : st.pc = Host.addrOf (k + 27)
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  rax : reg st.data .rax = 0
  rbx : reg st.data .rbx = BitVec.ofNat 64 (j + 1)
  rbp : reg st.data .rbp = BitVec.ofNat 64 (nOf m)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (bOf m)
  r13 : reg st.data .r13 = MOf m
  r14 : reg st.data .r14 = reg m .r8
  r15 : reg st.data .r15 = reg m .rcx
  words : WordsAt st.data.dmem (B m) (ws m)
  df : st.data.df = m.df
  lt : j < nOf m
  eff : ∃ mw, putsF (fOf m) (memOf m.dmem (MOf m)) (j + 1) = some mw ∧
    MemEff m.dmem st.data.dmem (MOf m) (WinN N m) mw

theorem step14 {k : Nat} (hp : Placed code k) (hput : PutSpec) {m : MachineData} (hpre : Pre m)
    {st : MachineState} {j : Nat} (hH : H14 k m st j) :
    Eventually (stepX) (fun s => Ret m s ∨ A27 k m s j) st := by
  have hM := hpre.mem
  obtain ⟨g1, g2, g3, g4⟩ := geo hM
  obtain ⟨mw, hmw, he⟩ := hH.eff
  have mF := fr_map hM he.kept
  have hle := hH.le
  have hn32 : nOf m < 2 ^ 32 := Nat.mod_lt _ (by decide)
  let E := Env.ofMachine st.data [(B m, 72)] (fun _ => 0) (Host.addrOf (k + 27)).toBitVec
  have hwf : E.WF := by env_with [mF] []
  have hm : Match E S14 st.data := by match_with using [S14] [hH.rsp] []
  ok_split w14_ok with k0 ax0 bx0 bp0 sp0 r120 r130 r140 r150 mem0 rg0 k1 ax1 bx1 cx1 si1 di1 sp1 ra1 ww1 rg1
  have dx1 := beq_iff_eq.mp w14_rdx
  have hcx : E.regs .rcx = BitVec.ofNat 64 j := hH.rcx
  have hbp : E.regs .rbp = BitVec.ofNat 64 (nOf m) := hH.rbp
  have h12 : E.regs .r12 = BitVec.ofNat 64 (bOf m) := hH.r12
  walk_open hp w14 hwf hH.pc hm [] [] as st1 hm1 hc1 hpc1
  · have hc := hc1.1
    simp only [SBool.eval, Sym.eval, hcx, hbp, CmpOp.apply, beq_iff_eq] at hc
    have hj := congrArg BitVec.toNat hc
    simp only [low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits] at hj
    have hjn : j = nOf m := by omega
    have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem0
    have hrets := rets_ok
    simp only [Bool.and_eq_true] at hrets
    obtain ⟨e1, e2, e3⟩ := exitR hH.words hH.df mF.1 hm1 sp0 hrets.1 hpc1
    have hax : reg st1.data .rax = 0 := by show st1.data.regs.get64 _ = _; rw [reg_of hm1 ax0]; rfl
    refine .done _ (.inl ⟨e1, e2, fun mw' h => ⟨hax, ?_⟩, e3⟩)
    unfold R0 at h
    rw [← hjn, hmw] at h
    cases h
    rw [hd1]
    exact he
  have hc := hc1.1
  simp only [SBool.eval, Sym.eval, hcx, hbp, CmpOp.apply, beq_eq_false_iff_ne, ne_eq] at hc
  have hlt : j < nOf m := by
    rcases Nat.lt_or_eq_of_le hle with h | h
    · exact h
    · exact absurd (by rw [h]) hc
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hF8 : NoWrap (B m) 8 := mF.2.mono (by decide)
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B m) 8) :=
    (frR hm1 hwf ww1 (r := 0) rfl rfl).mono fun q ⟨p, hp, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      unfold NoWrap at hF8
      rw [X86.Sym.inRange_iff hF8]
      dsimp only at h1 h2
      omega
  have hY1 : ∀ q, InRange (B m) 8 q → WinN N m q := fun q h => by
    obtain ⟨hk', he'⟩ := inRange_eq h
    rw [← he']
    exact fr_win hM (by omega)
  have he1 := hM.walk he hf1 hY1 hk1
  have hsp1 : rspOf st1.data = B m := by reg_fast [] []
  have hsp1' : rspOf st1.data = rspOf m - BitVec.ofNat 64 64 := hsp1
  have hdi1 : reg st1.data .rdi = MOf m := by
    show st1.data.regs.get64 _ = _; rw [reg_of hm1 di1]; exact hH.r13
  have hsi1 : reg st1.data .rsi = BitVec.ofNat 64 ((bOf m + j) % 2 ^ 32) := by
    show st1.data.regs.get64 _ = _
    rw [reg_of hm1 si1]
    simp only [Sym.eval, h12, hcx, Store.trunc32]
    congr 1
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hdx1 : reg st1.data .rdx = BitVec.ofNat 64 (bitOf (reg m .rcx) (reg m .r8) j) := by
    show st1.data.regs.get64 _ = _
    rw [reg_of hm1 dx1]
    exact bit_eval hcx hH.r14 hH.r15 (by omega)
  have hcx1 : reg st1.data .rcx = 0#64 := by show st1.data.regs.get64 _ = _; rw [reg_of hm1 cx1]; rfl
  obtain ⟨m', hput1, hputs⟩ := putsF_succ hmw (putsF_le hpre.fit (by omega : j + 1 ≤ nOf m))
  have hc32 : (bOf m + j) % 2 ^ 32 < 2 ^ 64 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  have hmod : (BitVec.ofNat 64 ((bOf m + j) % 2 ^ 32)).toNat = (bOf m + j) % 2 ^ 32 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc32]
  have hfj : (memOf st1.data.dmem (reg st1.data .rdi), (reg st1.data .rsi).toNat, (reg st1.data .rdx,
      reg st1.data .rcx)) = (mw, (fOf m j).1, (fOf m j).2) := by
    rw [hdi1, hsi1, hdx1, hcx1, he1.dec, hmod]
    rfl
  have hP : PutPre st1.data := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hdi1]
      exact (hM.sub he1 (hm1.df.trans hH.df) hsp1' (by show 64 + (cStk - 8) ≤ cStk + 56; unfold cStk; omega)
        (by decide)).toCall
    · rw [hsi1, hmod]; exact Nat.mod_lt _ (by decide)
    · have e := hfj
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2, e3⟩ := e
      rw [e1, e2, e3, hput1]
      simp
  have hw1 : WordsAt st1.data.dmem (B m) (ws m) := fun p hp => by
    have hp1 : 16 ≤ p.1 ∧ p.1 ≤ 64 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    refine (hf1.word fun i hi h => ?_).trans (hH.words p hp)
    unfold NoWrap at hF8
    rw [X86.Sym.inRange_iff hF8, BitVec.add_assoc, ← BitVec.ofNat_add,
      toNat_add_ofNat _ _ (by omega_only [g1, g2, g3, g4, hp1, hi])] at h
    omega
  refine call_leaf hpc1 hput hP fun st2 hpc2 hsp2 hq => ?_
  have hok : (memOf st1.data.dmem (reg st1.data .rdi)).put (reg st1.data .rsi).toNat
      (reg st1.data .rdx, reg st1.data .rcx) = .ok m' := by
    have e := hfj
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1, e2, e3⟩ := e
    rw [e1, e2, e3]
    exact putE_sound hput1
  obtain ⟨hax2, he12⟩ := hq.1 m' hok
  rw [hdi1] at he12
  have he2 := memEff_trans (Y := Win st1.data) he1 he12 fun q h => hM.winSub hsp1' (n' := cStk - 8)
    (by show 64 + (cStk - 8) ≤ cStk + 56; unfold cStk; omega) (by rw [winN_call]; exact h)
  have hcs := hq.2.1
  have hw2 : WordsAt st2.data.dmem (B m) (ws m) := fun p hp => by
    have hp1 : 16 ≤ p.1 ∧ p.1 ≤ 64 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    refine (word_congr fun i hi => ?_).trans (hw1 p hp)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hM.keep he1 he12 (fr_win hM (by omega)) (notWin hM hsp1 (by omega) (by omega))
  refine .done _ (.inr ⟨hpc2, by rw [hsp2, hsp1], hax2, ?_, ?_, ?_, ?_, ?_, ?_, hw2,
    hq.2.2.trans (hm1.df.trans hH.df), hlt, ⟨m', hputs, he2⟩⟩)
  · show st2.data.regs.get64 _ = _
    rw [hcs .rbx rfl, reg_of hm1 bx1]
    simp only [Sym.eval, hcx, Store.trunc32]
    congr 1
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · show st2.data.regs.get64 _ = _; rw [hcs .rbp rfl]
    exact (show st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp by reg_fast [] []).trans hH.rbp
  · show st2.data.regs.get64 _ = _; rw [hcs .r12 rfl]
    exact (show st1.data.regs.get64 .r12 = st.data.regs.get64 .r12 by reg_fast [] []).trans hH.r12
  · show st2.data.regs.get64 _ = _; rw [hcs .r13 rfl]
    exact (show st1.data.regs.get64 .r13 = st.data.regs.get64 .r13 by reg_fast [] []).trans hH.r13
  · show st2.data.regs.get64 _ = _; rw [hcs .r14 rfl]
    exact (show st1.data.regs.get64 .r14 = st.data.regs.get64 .r14 by reg_fast [] []).trans hH.r14
  · show st2.data.regs.get64 _ = _; rw [hcs .r15 rfl]
    exact (show st1.data.regs.get64 .r15 = st.data.regs.get64 .r15 by reg_fast [] []).trans hH.r15

end

end X86.Pilot.PBits
