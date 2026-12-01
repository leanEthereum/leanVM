module

public import X86.Pilot.PWADefs

/-!
# `put_witness`: the search

`step20`: the outer loop's head compares stream `i'`'s name length (the next stream, or the bytes' head). `step25b`:
one byte of the names (the next byte, or the next stream). `step25e`: every byte equal, the match. The misfit path
(no stream left) is refuted by the stream found.
-/

namespace X86.Pilot.PWit.PWA

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.PutModel X86.Pilot.ExecScalarsMemCall
  X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsCuts X86.Pilot.Put X86.Pilot.PBits X86.Pilot.PWit
  X86.Pilot.PWAWalks X86.Code.F.Execute_put_witness_80a08d3f

@[expose] public section

variable [AllocModel] [XHostV]

theorem step20 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (hfi : Fits m i)
    {st : MachineState} {i' : Nat} (hH : H20 k m i st i') :
    Eventually (stepX) (fun s => H20 k m i s (i' + 1) ∨ H25 k m i s i' 0) st := by
  have hM := hpre.mem
  have hE := ent_rd hfi hH.le
  obtain ⟨e, -, hlt⟩ := ent_nat hfi hH.le
  have hw := hfi.wlt
  have hle := hH.le
  have mF := frMap hM (d := st.data.dmem) fun q _ hs => hH.sm.kp q hs
  have aBE := rdFr hM hE
  have hEm := rd_map hM hE hH.sm.fr
  unfold Apart at aBE
  have hcase : (nameL m i').toNat = (nL m).toNat ∨ i' + 1 ≤ i := by
    rcases Nat.lt_or_ge i' i with h | h
    · exact .inr h
    · have : i' = i := by omega
      subst this
      exact .inl (by rw [hfi.found.2.1.1])
  let E := Env.ofMachine st.data [(Fb m, 72), (ent m i', 24)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [mF, ⟨hEm.mono (by decide), hE.2.1.mono (by decide)⟩] [aBE]
  have hm : Match E S20 st.data := by
    match_with using [S20] [hH.fr.rsp] []
    all_goals (rw [Env.base_eq (b := ent m i') (n := 24) rfl]; exact hH.r11.trans (BitVec.add_zero _).symm)
  ok_split w20_ok with cs0 k0 sp0 r80 r110 mem0 rg0 k1 sp1 r121 r151 mem1 rg1
  have hEm24 : Mapped st.data.dmem (ent m i') 24 := hEm.mono (by decide)
  have l8 : E.load 1 8 8 = nameP m i' :=
    (load_eq rfl hEm24 (by decide)).trans (rd_word hM hE hH.sm.fr (by decide))
  have l16 : E.load 1 16 8 = nameL m i' :=
    (load_eq rfl hEm24 (by decide)).trans (rd_word hM hE hH.sm.fr (by decide))
  have h11 : E.regs .r11 = ent m i' := hH.r11
  have h10 : E.regs .r10 = wP m + BitVec.ofNat 64 (48 * (wL m).toNat) := hH.sr.r10
  have hcx : E.regs .rcx = nL m := hH.sr.rcx
  have h8 : E.regs .r8 = BitVec.ofNat 64 i' := hH.r8
  walk_open hp w20 hwf hH.pc hm [h11, h10, hcx, l16] [e, hw, hlt, hle, hcase] as st1 hm1 hc1 hpc1
  · have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem0
    have hl : i' + 1 ≤ i := by leaf_only hc1 [h11, h10, hcx, l16] [e, hw, hlt, hle, hcase]
    refine .done _ (.inl ⟨hpc1, hH.fr.keep (by reg_fast [Fb] []) hd1 hm1.df, hH.sr.keep (by reg_fast [] [])
      (by reg_fast [] []) (by reg_fast [] []) (by reg_fast [] []) (by reg_fast [] []) (by reg_fast [] [])
      (by reg_fast [] []) (by reg_fast [] []), hH.sm.keep hd1, ?_, ?_, hl⟩)
    · show st1.data.regs.get64 _ = _
      rw [reg_of hm1 r110]
      simp only [Sym.eval, h11, ent_succ']
    · show st1.data.regs.get64 _ = _
      rw [reg_of hm1 r80]
      simp only [Sym.eval, h8, add_one']
  · have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem1
    have hn : (nameL m i').toNat = (nL m).toNat := by leaf_only hc1 [h11, h10, hcx, l16] [e, hw, hlt, hle]
    refine .done _ (.inr ⟨hpc1, hH.fr.keep (by reg_fast [Fb] []) hd1 hm1.df, hH.sr.keep (by reg_fast [] [])
      (by reg_fast [] []) (by reg_fast [] []) (by reg_fast [] []) (by reg_fast [] []) (by reg_fast [] [])
      (by reg_fast [] []) (by reg_fast [] []), hH.sm.keep hd1,
      (show st1.data.regs.get64 .r11 = st.data.regs.get64 .r11 by reg_fast [] []).trans hH.r11,
      (show st1.data.regs.get64 .r8 = st.data.regs.get64 .r8 by reg_fast [] []).trans hH.r8, hle, ?_, ?_,
      Nat.zero_le _, BitVec.eq_of_toNat_eq hn, fun j' hj' => absurd hj' (Nat.not_lt_zero _)⟩)
    · show st1.data.regs.get64 _ = _
      rw [reg_of hm1 r151]
      exact l8
    · show st1.data.regs.get64 _ = _
      rw [reg_of hm1 r121]
      rfl

theorem step25e {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (hfi : Fits m i)
    {st : MachineState} {i' j : Nat} (hH : H25 k m i st i' j) (hj : j = (nL m).toNat) :
    Eventually (stepX) (fun s => H38 k m i s) st := by
  have hM := hpre.mem
  have mF := frMap hM (d := st.data.dmem) fun q _ hs => hH.sm.kp q hs
  have hnl := (nL m).isLt
  let E := Env.ofMachine st.data [(Fb m, 72)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [mF] []
  have hm : Match E S25e st.data := by match_with using [S25e] [hH.fr.rsp] []
  ok_split w25e_ok with k0 sp0 mem0
  have hcx : E.regs .rcx = nL m := hH.sr.rcx
  have h12 : E.regs .r12 = BitVec.ofNat 64 j := hH.r12
  walk_open hp w25e hwf hH.pc hm [hcx, h12] [hj, hnl] as st1 hm1 hc1 hpc1
  have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem0
  have hii : i' = i := by
    rcases Nat.lt_or_ge i' i with h | h
    · exact absurd ⟨hH.len, fun j' hj' => hH.eq j' (by omega)⟩ (hfi.found.2.2 i' h)
    · have := hH.le
      omega
  subst hii
  exact .done _ ⟨hpc1, hH.fr.keep (by reg_fast [Fb] []) hd1 hm1.df, hH.sr.keep (by reg_fast [] [])
    (by reg_fast [] []) (by reg_fast [] []) (by reg_fast [] []) (by reg_fast [] []) (by reg_fast [] [])
    (by reg_fast [] []) (by reg_fast [] []), hH.sm.keep hd1,
    (show st1.data.regs.get64 .r8 = st.data.regs.get64 .r8 by reg_fast [] []).trans hH.r8⟩

theorem step25b {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (hfi : Fits m i)
    {st : MachineState} {i' j : Nat} (hH : H25 k m i st i' j) (hj : j < (nL m).toNat) :
    Eventually (stepX) (fun s => H25 k m i s i' (j + 1) ∨ H20 k m i s (i' + 1)) st := by
  have hM := hpre.mem
  obtain ⟨e, -, hlt⟩ := ent_nat hfi hH.le
  have hw := hfi.wlt
  have hle := hH.le
  have hnl := (nL m).isLt
  have mF := frMap hM (d := st.data.dmem) fun q _ hs => hH.sm.kp q hs
  obtain ⟨hN, aNT⟩ := hfi.names i' hle hH.len (by omega)
  have hT := hfi.tgt (by omega)
  have nN := hN.2.1
  have nT := hT.2.1
  unfold NoWrap at nN nT
  have eN : (nameP m i' + BitVec.ofNat 64 j).toNat = (nameP m i').toNat + j := toNat_add_ofNat _ _ (by omega)
  have eT : (nP m + BitVec.ofNat 64 j).toNat = (nP m).toNat + j := toNat_add_ofNat _ _ (by omega)
  have h1 : Rd m (nameP m i' + BitVec.ofNat 64 j) 1 := rd_sub hN (by omega) (by omega)
  have h2 : Rd m (nP m + BitVec.ofNat 64 j) 1 := rd_sub hT (by omega) (by omega)
  have a1 := rdFr hM h1
  have a2 := rdFr hM h2
  have a12 : Apart (nameP m i' + BitVec.ofNat 64 j) 1 (nP m + BitVec.ofNat 64 j) 1 := by
    unfold Apart at aNT ⊢
    omega
  have m1 := rd_map hM h1 hH.sm.fr
  have m2 := rd_map hM h2 hH.sm.fr
  unfold Apart at a1 a2 a12
  have b1 := wordN1_lt' (h1.1)
  have b2 := wordN1_lt' (h2.1)
  have hcase : (wordN m.dmem (nameP m i' + BitVec.ofNat 64 j) 1).toNat =
      (wordN m.dmem (nP m + BitVec.ofNat 64 j) 1).toNat ∨ i' + 1 ≤ i := by
    rcases Nat.lt_or_ge i' i with h | h
    · exact .inr h
    · have : i' = i := by omega
      subst this
      exact .inl (by rw [hfi.found.2.1.2 j hj])
  let E := Env.ofMachine st.data [(Fb m, 72), (nameP m i' + BitVec.ofNat 64 j, 1), (nP m + BitVec.ofNat 64 j, 1)]
    (fun _ => 0) 0
  have hwf : E.WF := by env_with [mF, ⟨m1, h1.2.1⟩, ⟨m2, h2.2.1⟩] [a1, a2, a12]
  have h15 : E.regs .r15 = nameP m i' := hH.r15
  have h12 : E.regs .r12 = BitVec.ofNat 64 j := hH.r12
  have hdx : E.regs .rdx = nP m := hH.sr.rdx
  have hm : Match E S25 st.data := by
    match_with using [S25] [hH.fr.rsp] []
    · rw [Env.base_eq (b := nameP m i' + BitVec.ofNat 64 j) (n := 1) rfl]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, h15, h12]
      exact (BitVec.add_zero _).symm
    · rw [Env.base_eq (b := nP m + BitVec.ofNat 64 j) (n := 1) rfl]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hdx, h12]
      exact (BitVec.add_zero _).symm
  ok_split w25_ok with cs0 k0 sp0 mem0 rg0 k1 bp1 sp1 r121 mem1 rg1 k2 bp2 sp2 r82 r112 r122 mem2 rg2
  have l1 : E.load 1 0 1 = wordN m.dmem (nameP m i' + BitVec.ofNat 64 j) 1 := by
    rw [load_eqN rfl m1 (by decide), rd_wordN hM h1 hH.sm.fr (by decide)]
    rw [BitVec.add_zero]
  have l2 : E.load 2 0 1 = wordN m.dmem (nP m + BitVec.ofNat 64 j) 1 := by
    rw [load_eqN rfl m2 (by decide), rd_wordN hM h2 hH.sm.fr (by decide)]
    rw [BitVec.add_zero]
  have hbc : CmpOp.apply .eq .W8 (BinOp.apply .merge .W8 (E.regs .rbp) (UnOp.apply .trunc .W8 (E.load 1 0 1)))
      (E.load 2 0 1) = decide (wordN m.dmem (nameP m i' + BitVec.ofNat 64 j) 1 =
        wordN m.dmem (nP m + BitVec.ofNat 64 j) 1) := by
    rw [l1, l2]; exact byte_cmp' _ _ _ b1 b2
  have h11 : E.regs .r11 = ent m i' := hH.r11
  have h10 : E.regs .r10 = wP m + BitVec.ofNat 64 (48 * (wL m).toNat) := hH.sr.r10
  have hcx : E.regs .rcx = nL m := hH.sr.rcx
  have h8 : E.regs .r8 = BitVec.ofNat 64 i' := hH.r8
  walk_open hp w25 hwf hH.pc hm [h11, h10, hcx, h12, hbc] [e, hw, hlt, hle, hcase, hj, hnl, b1, b2]
    as st1 hm1 hc1 hpc1
  · have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem1
    have hb : (wordN m.dmem (nameP m i' + BitVec.ofNat 64 j) 1).toNat =
        (wordN m.dmem (nP m + BitVec.ofNat 64 j) 1).toNat := by
      leaf_only hc1 [h11, h10, hcx, h12, hbc] [e, hw, hlt, hle, hj, hnl, b1, b2]
    refine .done _ (.inl ⟨hpc1, hH.fr.keep (by reg_fast [Fb] []) hd1 hm1.df, hH.sr.keep (by reg_fast [] [])
      (by reg_fast [] []) (by reg_fast [] []) (by reg_fast [] []) (by reg_fast [] []) (by reg_fast [] [])
      (by reg_fast [] []) (by reg_fast [] []), hH.sm.keep hd1,
      (show st1.data.regs.get64 .r11 = st.data.regs.get64 .r11 by reg_fast [] []).trans hH.r11,
      (show st1.data.regs.get64 .r8 = st.data.regs.get64 .r8 by reg_fast [] []).trans hH.r8, hle,
      (show st1.data.regs.get64 .r15 = st.data.regs.get64 .r15 by reg_fast [] []).trans hH.r15, ?_, hj,
      hH.len, fun j' hj' => ?_⟩)
    · show st1.data.regs.get64 _ = _
      rw [reg_of hm1 r121]
      simp only [Sym.eval, h12, add_one']
    · rcases Nat.lt_or_ge j' j with h | h
      · exact hH.eq j' h
      · have : j' = j := by omega
        subst this
        exact BitVec.eq_of_toNat_eq hb
  · have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem2
    have hl : i' + 1 ≤ i := by
      leaf_only hc1 [h11, h10, hcx, h12, hbc] [e, hw, hlt, hle, hcase, hj, hnl, b1, b2]
    refine .done _ (.inr ⟨hpc1, hH.fr.keep (by reg_fast [Fb] []) hd1 hm1.df, hH.sr.keep (by reg_fast [] [])
      (by reg_fast [] []) (by reg_fast [] []) (by reg_fast [] []) (by reg_fast [] []) (by reg_fast [] [])
      (by reg_fast [] []) (by reg_fast [] []), hH.sm.keep hd1, ?_, ?_, hl⟩)
    · show st1.data.regs.get64 _ = _
      rw [reg_of hm1 r112]
      simp only [Sym.eval, h11, ent_succ']
    · show st1.data.regs.get64 _ = _
      rw [reg_of hm1 r82]
      simp only [Sym.eval, h8, add_one']

end

end X86.Pilot.PWit.PWA
