module

public import X86.Pilot.PWitPut1

/-!
# `put_witness`: the `put` loop's call

`step65b`: with `j` values written, `j` below `len`, `w65` calls `put` on cell `base + j` with value `j`; `A74` is
the point after it returns, the model's `put` done.
-/

namespace X86.Pilot.PWit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.PutModel X86.Pilot.ExecScalarsMemCall
  X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsCuts X86.Pilot.Put X86.Pilot.PBits X86.Pilot.PWitWalks
  X86.Code.F.Execute_put_witness

@[expose] public section

variable [AllocModel] [XHost]

/-- Back from `put` with value `j` written. -/
structure A74 (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) (j : Nat) : Prop where
  pc : st.pc = Host.addrOf (k + 74)
  fr : Fr m st
  rax : reg st.data .rax = 0
  rbx : reg st.data .rbx = 0#64
  r12 : reg st.data .r12 = BitVec.ofNat 64 ((bOf m + j) % 2 ^ 32)
  r13 : reg st.data .r13 = MOf m
  r14 : reg st.data .r14 = BitVec.ofNat 64 (16 * (lOf m - j))
  r15 : reg st.data .r15 = vA m i (j + 1)
  lt : j < lOf m
  cnt : word st.data.dmem (slot m i) = cnt m i + 1#64
  eff : ∃ mw, putsF (fOf m i) (memOf m.dmem (MOf m)) (j + 1) = some mw ∧
    MemEff m.dmem st.data.dmem (MOf m) (X m i) mw

theorem step65b {k : Nat} (hp : Placed code k) (hput : PutSpec) {m : MachineData} (hpre : Pre m) {i : Nat}
    (hfi : Fits m i) {st : MachineState} {j : Nat} (hH : H65 k m i st j) (hj : j < lOf m) :
    Eventually (stepX) (fun s => A74 k m i s j) st := by
  have hM := hpre.mem
  obtain ⟨g1, g2, g3, g4⟩ := geo hM
  obtain ⟨mw, hmw, he⟩ := hH.eff
  have mF := fr_map hM he.kept
  have hl32 : lOf m < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hV := val_rd hfi hj
  obtain ⟨mV, wV⟩ := val_word hM hfi hj he
  have aBV := rd_fr hM hV
  unfold Apart at aBV
  let E := Env.ofMachine st.data [(B m, 136), (vA m i j, 16)] (fun _ => 0) (Host.addrOf (k + 74)).toBitVec
  have hwf : E.WF := by env_with [mF, ⟨mV, hV.2.1⟩] [aBV]
  have hm : Match E S65 st.data := by
    match_with using [S65] [hH.fr.rsp] []
    rw [Env.base_eq (b := vA m i j) (n := 16) rfl]
    exact hH.rcx.trans (BitVec.add_zero _).symm
  ok_split w65_ok with k0 ax0 bx0 bp0 sp0 r120 r130 r140 r150 mem0 rg0 k1 cx1 dx1 si1 di1 sp1 r151 ra1 ww1 rg1
  have h14 : E.regs .r14 = BitVec.ofNat 64 (16 * (lOf m - j)) := hH.r14
  walk_open hp w65 hwf hH.pc hm [h14] [hj, hl32] as st1 hm1 hc1 hpc1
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
  have hY1 : ∀ q, InRange (B m) 8 q → X m i q := fun q h => by
    obtain ⟨hk', he'⟩ := inRange_eq h
    rw [← he']
    exact .inl (fr_win hM (by omega))
  have hYN : ∀ q, InRange (B m) 8 q → ¬Near st.data.dmem (MOf m) q := fun q h => by
    obtain ⟨hk', he'⟩ := inRange_eq h
    rw [← he']
    exact hM.winNear (effOf he) (fr_win hM (by omega))
  have he1 := walkX hM he hf1 hY1 hYN hk1
  have hsp1 : rspOf st1.data = B m := by reg_fast [] []
  have hsp1' : rspOf st1.data = rspOf m - BitVec.ofNat 64 128 := hsp1
  have hdi1 : reg st1.data .rdi = MOf m := by
    show st1.data.regs.get64 _ = _; rw [reg_of hm1 di1]; exact hH.r13
  have hb32 : (bOf m + j) % 2 ^ 32 < 2 ^ 64 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  have hsi1 : reg st1.data .rsi = BitVec.ofNat 64 ((bOf m + j) % 2 ^ 32) := by
    show st1.data.regs.get64 _ = _
    rw [reg_of hm1 si1]
    simp only [Sym.eval]
    rw [show E.regs .r12 = _ from hH.r12, Store.trunc32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb32, Nat.mod_mod]
  have hdx1 : reg st1.data .rdx = word m.dmem (vA m i j) := by
    show st1.data.regs.get64 _ = _
    rw [reg_of hm1 dx1]
    simp only [Sym.eval]
    rw [load_eq rfl mV (by decide)]
    simpa using wV 0 (by decide)
  have hcx1 : reg st1.data .rcx = word m.dmem (vA m i j + BitVec.ofNat 64 8) := by
    show st1.data.regs.get64 _ = _
    rw [reg_of hm1 cx1]
    simp only [Sym.eval]
    rw [load_eq rfl mV (by decide)]
    exact wV 8 (by decide)
  obtain ⟨m', hput1, hputs⟩ := putsF_succ hmw (putsF_le hfi.ok (by omega : j + 1 ≤ lOf m))
  have hmod : (BitVec.ofNat 64 ((bOf m + j) % 2 ^ 32)).toNat = (bOf m + j) % 2 ^ 32 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb32]
  have hfj : (memOf st1.data.dmem (reg st1.data .rdi), (reg st1.data .rsi).toNat, (reg st1.data .rdx,
      reg st1.data .rcx)) = (mw, (fOf m i j).1, (fOf m i j).2) := by
    rw [hdi1, hsi1, hdx1, hcx1, he1.dec, hmod]
    rfl
  have hP : PutPre st1.data := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hdi1]
      exact (hM.sub he1 (hm1.df.trans hH.fr.df) hsp1' (by show 128 + (cStk - 8) ≤ cStk + 120; unfold cStk; omega)
        (by decide)).toCall
    · rw [hsi1, hmod]; exact Nat.mod_lt _ (by decide)
    · have e := hfj
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2, e3⟩ := e
      rw [e1, e2, e3, hput1]
      simp
  have hw1 : WordsAt st1.data.dmem (B m) (ws m) := hH.fr.words.keep hf1 fun p hp t ht h => by
    have hp1 : 80 ≤ p.1 ∧ p.1 ≤ 128 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    unfold NoWrap at hF8
    rw [X86.Sym.inRange_iff hF8, BitVec.add_assoc, ← BitVec.ofNat_add,
      toNat_add_ofNat _ _ (by omega_only [g1, g2, g3, g4, hp1, ht, nN])] at h
    omega
  have hc1 : word st1.data.dmem (slot m i) = cnt m i + 1#64 := by
    refine (word_congr fun t ht => hf1 _ fun h => ?_).trans hH.cnt
    have aBS := rd_fr hM hfi.sl.1
    exact not_inRange_of_apart ((apart_symm aBS).mono (Nat.le_refl _) (by decide)) hfi.sl.1.2.1 hF8 ht h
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
  have hwin : ∀ q, Win st1.data q → WinN N m q := fun q h => hM.winSub hsp1' (n' := cStk - 8)
    (by show 128 + (cStk - 8) ≤ cStk + 120; unfold cStk; omega) (by rw [winN_call]; exact h)
  have he2 := memEff_trans (Y := Win st1.data) he1 he12 fun q h => .inl (hwin q h)
  have hcs := hq.2.1
  have hw2 : WordsAt st2.data.dmem (B m) (ws m) := fun p hp => by
    have hp1 : 80 ≤ p.1 ∧ p.1 ≤ 128 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    refine (word_congr fun t ht => ?_).trans (hw1 p hp)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hM.keep he1 he12 (fr_win hM (by omega)) (put_notWin hM hsp1 (by omega) (by omega))
  have hc2 : word st2.data.dmem (slot m i) = cnt m i + 1#64 := by
    refine (word_congr fun t ht => ?_).trans hc1
    have nS := hfi.sl.1.2.1
    unfold NoWrap at nS
    refine kp_put hM hfi.sl he1 he12 (by rw [X86.Sym.inRange_iff nS, toNat_add_ofNat _ _ (by omega)]; omega)
      fun h => ?_
    obtain ⟨-, -, -, -, n5⟩ := kp_q hM hfi.sl (q := slot m i + BitVec.ofNat 64 t)
      (by rw [X86.Sym.inRange_iff nS, toNat_add_ofNat _ _ (by omega)]; omega)
    exact n5 (hwin _ h)
  refine .done _ ⟨hpc2, ⟨by rw [hsp2, hsp1], hw2, hq.2.2.trans (hm1.df.trans hH.fr.df)⟩, hax2, ?_, ?_, ?_, ?_,
    ?_, hj, hc2, ⟨m', hputs, he2⟩⟩
  · show st2.data.regs.get64 _ = _; rw [hcs .rbx rfl]
    exact (show st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx by reg_fast [] []).trans hH.rbx
  · show st2.data.regs.get64 _ = _; rw [hcs .r12 rfl]
    exact (show st1.data.regs.get64 .r12 = st.data.regs.get64 .r12 by reg_fast [] []).trans hH.r12
  · show st2.data.regs.get64 _ = _; rw [hcs .r13 rfl]
    exact (show st1.data.regs.get64 .r13 = st.data.regs.get64 .r13 by reg_fast [] []).trans hH.r13
  · show st2.data.regs.get64 _ = _; rw [hcs .r14 rfl]
    exact (show st1.data.regs.get64 .r14 = st.data.regs.get64 .r14 by reg_fast [] []).trans hH.r14
  · show st2.data.regs.get64 _ = _; rw [hcs .r15 rfl, reg_of hm1 r151]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show E.regs .rcx = vA m i j from hH.rcx]
    unfold vA
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]

end

end X86.Pilot.PWit
