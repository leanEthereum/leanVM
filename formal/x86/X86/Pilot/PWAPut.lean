module

public import X86.Pilot.PWADefs

/-!
# `put_witness`: the `put` loop

`step60b`: with `j` values written, `j` below `len`, `w60` calls `put` on cell `base + j` with value `j`; `A69` is
the point after it returns, the model's `put` done. `step69`: back to the head. `step60e`: with every value written,
the return with `Ok`.
-/

namespace X86.Pilot.PWit.PWA

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.PutModel X86.Pilot.ExecScalarsMemCall
  X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsCuts X86.Pilot.Put X86.Pilot.PBits X86.Pilot.PWit
  X86.Pilot.PWAWalks X86.Code.F.Execute_put_witness_80a08d3f

@[expose] public section

variable [AllocModel] [XHostV]

theorem step60b {k : Nat} (hp : Placed code k) (hput : PutSpec) {m : MachineData} (hpre : Pre m) {i : Nat}
    (hfi : Fits m i) {st : MachineState} {j : Nat} (hH : H60 k m i st j) (hj : j < lOf m) :
    Eventually (stepX) (fun s => A69 k m i s j) st := by
  have hM := hpre.mem
  obtain ⟨g1, g2, g3, g4⟩ := geoF hM
  obtain ⟨mw, hmw, he⟩ := hH.eff
  have mF := frMap hM he.kept
  have hl32 : lOf m < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hV := val_rd hfi hj
  obtain ⟨mV, wV⟩ := val_word hM hfi hj he
  have aBV := rdFr hM hV
  unfold Apart at aBV
  let E := Env.ofMachine st.data [(Fb m, 72), (vA m i j, 16)] (fun _ => 0) (Host.addrOf (k + 69)).toBitVec
  have hwf : E.WF := by env_with [mF, ⟨mV, hV.2.1⟩] [aBV]
  have hm : Match E S60 st.data := by
    match_with using [S60] [hH.fr.rsp] []
    rw [Env.base_eq (b := vA m i j) (n := 16) rfl]
    exact hH.rcx.trans (BitVec.add_zero _).symm
  ok_split w60_ok with k0 ax0 bx0 bp0 sp0 r120 r130 r140 r150 mem0 rg0 k1 cx1 dx1 si1 di1 sp1 r131 ra1 ww1 rg1
  have h12 : E.regs .r12 = BitVec.ofNat 64 (16 * (lOf m - j)) := hH.r12
  walk_open hp w60 hwf hH.pc hm [h12] [hj, hl32] as st1 hm1 hc1 hpc1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hF8 : NoWrap (Fb m) 8 := mF.2.mono (by decide)
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (Fb m) 8) :=
    (frR hm1 hwf ww1 (r := 0) rfl rfl).mono fun q ⟨p, hp, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      unfold NoWrap at hF8
      rw [X86.Sym.inRange_iff hF8]
      dsimp only at h1 h2
      omega
  have hY1 : ∀ q, InRange (Fb m) 8 q → X m i q := fun q h => by
    obtain ⟨hk', he'⟩ := inRange_eq h
    rw [← he']
    exact .inl (frWin hM (by omega))
  have hYN : ∀ q, InRange (Fb m) 8 q → ¬Near st.data.dmem (MOf m) q := fun q h => by
    obtain ⟨hk', he'⟩ := inRange_eq h
    rw [← he']
    exact hM.winNear (effOf he) (frWin hM (by omega))
  have he1 := walkX hM he hf1 hY1 hYN hk1
  have hsp1 : rspOf st1.data = Fb m := by reg_fast [] []
  have hsp1' : rspOf st1.data = rspOf m - BitVec.ofNat 64 64 := hsp1
  have hdi1 : reg st1.data .rdi = MOf m := by
    show st1.data.regs.get64 _ = _; rw [reg_of hm1 di1]; exact hH.r14
  have hb32 : (bOf m + j) % 2 ^ 32 < 2 ^ 64 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  have hsi1 : reg st1.data .rsi = BitVec.ofNat 64 ((bOf m + j) % 2 ^ 32) := by
    show st1.data.regs.get64 _ = _
    rw [reg_of hm1 si1]
    simp only [Sym.eval]
    rw [show E.regs .rbx = _ from hH.rbx, Store.trunc32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb32, Nat.mod_mod]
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
      exact (hM.sub he1 (hm1.df.trans hH.fr.df) hsp1' (by show 64 + (cStk - 8) ≤ cStk + 120; unfold cStk; omega)
        (by decide)).toCall
    · rw [hsi1, hmod]; exact Nat.mod_lt _ (by decide)
    · have e := hfj
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2, e3⟩ := e
      rw [e1, e2, e3, hput1]
      simp
  have hw1 : WordsAt st1.data.dmem (Fb m) (wsf m) := hH.fr.words.keep hf1 fun p hp t ht h => by
    have hp1 : 16 ≤ p.1 ∧ p.1 ≤ 64 := by
      simp only [wsf, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    unfold NoWrap at hF8
    rw [X86.Sym.inRange_iff hF8, BitVec.add_assoc, ← BitVec.ofNat_add,
      toNat_add_ofNat _ _ (by omega_only [g1, g2, g3, g4, hp1, ht, nN])] at h
    omega
  have hc1 : word st1.data.dmem (slot m i) = cnt m i + 1#64 := by
    refine (word_congr fun t ht => hf1 _ fun h => ?_).trans hH.cnt
    have aBS := rdFr hM hfi.sl.1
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
    (by show 64 + (cStk - 8) ≤ cStk + 120; unfold cStk; omega) (by rw [winN_call]; exact h)
  have he2 := memEff_trans (Y := Win st1.data) he1 he12 fun q h => .inl (hwin q h)
  have hcs := hq.2.1
  have hw2 : WordsAt st2.data.dmem (Fb m) (wsf m) := fun p hp => by
    have hp1 : 16 ≤ p.1 ∧ p.1 ≤ 64 := by
      simp only [wsf, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    refine (word_congr fun t ht => ?_).trans (hw1 p hp)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hM.keep he1 he12 (frWin hM (by omega)) (putNotWin hM hsp1 (by omega) (by omega))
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
  · show st2.data.regs.get64 _ = _; rw [hcs .r13 rfl, reg_of hm1 r131]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show E.regs .rcx = vA m i j from hH.rcx]
    unfold vA
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]
  · show st2.data.regs.get64 _ = _; rw [hcs .r14 rfl]
    exact (show st1.data.regs.get64 .r14 = st.data.regs.get64 .r14 by reg_fast [] []).trans hH.r14
  · show st2.data.regs.get64 _ = _; rw [hcs .r15 rfl]
    exact (show st1.data.regs.get64 .r15 = st.data.regs.get64 .r15 by reg_fast [] []).trans hH.r15

theorem step69 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat}
    {st : MachineState} {j : Nat} (hA : A69 k m i st j) : Eventually (stepX) (fun s => H60 k m i s (j + 1)) st := by
  have hM := hpre.mem
  obtain ⟨mw, hmw, he⟩ := hA.eff
  have mF := frMap hM he.kept
  have hlt := hA.lt
  have hl32 : lOf m < 2 ^ 32 := Nat.mod_lt _ (by decide)
  let E := Env.ofMachine st.data [(Fb m, 72)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [mF] []
  have hm : Match E S69 st.data := by match_with using [S69] [hA.fr.rsp] []
  ok_split w69_ok with k0 bx0 cx0 sp0 r120 mem0 rg0 k1 bx1 cx1 bp1 sp1 r121 r131 r141 r151 mem1 rg1
  have hax : E.regs .rax = 0 := hA.rax
  walk_open hp w69 hwf hA.pc hm [hax] [] as st1 hm1 hc1 hpc1
  · have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem0
    refine .done _ ⟨hpc1, hA.fr.keep (by reg_fast [Fb] []) hd1 hm1.df, ?_, ?_, ?_,
      (show st1.data.regs.get64 .r14 = st.data.regs.get64 .r14 by reg_fast [] []).trans hA.r14,
      (show st1.data.regs.get64 .r15 = st.data.regs.get64 .r15 by reg_fast [] []).trans hA.r15, hlt,
      by rw [hd1]; exact hA.cnt, ⟨mw, hmw, by rw [hd1]; exact he⟩⟩
    · show st1.data.regs.get64 _ = _
      rw [reg_of hm1 bx0]
      simp only [Sym.eval]
      rw [show E.regs .rbx = _ from hA.rbx, add32' (Nat.mod_lt _ (by decide))]
      congr 1
      omega
    · show st1.data.regs.get64 _ = _
      rw [reg_of hm1 cx0]
      exact hA.r13
    · show st1.data.regs.get64 _ = _
      rw [reg_of hm1 r120]
      simp only [Sym.eval]
      rw [show E.regs .r12 = _ from hA.r12, sub16' (by omega) (by omega)]
      congr 2
  · have hc := hc1.1
    simp only [SBool.eval, Sym.eval, hax, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self] at hc
    exact absurd hc (by decide)

theorem step60e {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (hfi : Fits m i)
    {st : MachineState} {j : Nat} (hH : H60 k m i st j) (hj : j = lOf m) : Eventually (stepX) (Ret m) st := by
  have hM := hpre.mem
  obtain ⟨mw, hmw, he⟩ := hH.eff
  have mF := frMap hM he.kept
  have hl32 : lOf m < 2 ^ 32 := Nat.mod_lt _ (by decide)
  let E := Env.ofMachine st.data [(Fb m, 72)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [mF] []
  have hm : Match E S60e st.data := by match_with using [S60e] [hH.fr.rsp] []
  ok_split w60e_ok with k0 ax0 sp0 mem0
  have h12 : E.regs .r12 = BitVec.ofNat 64 (16 * (lOf m - j)) := hH.r12
  walk_open hp w60e hwf hH.pc hm [h12] [hj, hl32] as st1 hm1 hc1 hpc1
  have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem0
  have hrets := rets_ok
  simp only [Bool.and_eq_true] at hrets
  obtain ⟨e1, e2, e3⟩ := exitF rfl hH.fr.words hH.fr.df mF.1 hm1 sp0 hrets.2 hpc1
  have hax : reg st1.data .rax = 0 := by
    show st1.data.regs.get64 _ = _; rw [reg_of hm1 ax0]; exact hH.r15
  refine .done _ ⟨e1, e2, fun i' hi' mw' h => ?_, e3⟩
  obtain rfl := found_unique hfi.found hi'
  unfold R0 at h
  rw [← hj, hmw] at h
  cases h
  rw [hd1]
  exact ⟨hax, he, hH.cnt⟩

end

end X86.Pilot.PWit.PWA
