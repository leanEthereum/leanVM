module

public import X86.Pilot.PWitS27

/-!
# `put_witness`: a byte of the name compared

`step27b`: at byte `j` below the name's length, equal bytes go on to `j + 1`, unequal ones to stream `i' + 1` (never
past the end: `i'` is then not the stream found).
-/

namespace X86.Pilot.PWit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.PutModel X86.Pilot.ExecScalarsMemCall
  X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsCuts X86.Pilot.Put X86.Pilot.PBits X86.Pilot.PWitWalks
  X86.Code.F.Execute_put_witness

@[expose] public section

variable [AllocModel] [XHost]

theorem step27b {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (hfi : Fits m i)
    {st : MachineState} {i' j : Nat} (hH : H27 k m i st i' j) (hj : j < (nL m).toNat) :
    Eventually (stepX) (fun s => H27 k m i s i' (j + 1) ∨ H22 k m i s (i' + 1)) st := by
  have hM := hpre.mem
  obtain ⟨e, -, hlt⟩ := ent_nat hfi hH.le
  have hw := hfi.wlt
  have hle := hH.le
  have hnl := (nL m).isLt
  have mF := fr_map hM (d := st.data.dmem) fun q _ hs => hH.sm.kp q hs
  obtain ⟨hN, aNT⟩ := hfi.names i' hle hH.len (by omega)
  have hT := hfi.tgt (by omega)
  have nN := hN.2.1
  have nT := hT.2.1
  unfold NoWrap at nN nT
  have eN : (nameP m i' + BitVec.ofNat 64 j).toNat = (nameP m i').toNat + j := toNat_add_ofNat _ _ (by omega)
  have eT : (nP m + BitVec.ofNat 64 j).toNat = (nP m).toNat + j := toNat_add_ofNat _ _ (by omega)
  have h1 : Rd m (nameP m i' + BitVec.ofNat 64 j) 1 := rd_sub hN (by omega) (by omega)
  have h2 : Rd m (nP m + BitVec.ofNat 64 j) 1 := rd_sub hT (by omega) (by omega)
  have a1 := rd_fr hM h1
  have a2 := rd_fr hM h2
  have a12 : Apart (nameP m i' + BitVec.ofNat 64 j) 1 (nP m + BitVec.ofNat 64 j) 1 := by
    unfold Apart at aNT ⊢
    omega
  have m1 := rd_map hM h1 hH.sm.fr
  have m2 := rd_map hM h2 hH.sm.fr
  unfold Apart at a1 a2 a12
  have b1 := wordN1_lt (h1.1)
  have b2 := wordN1_lt (h2.1)
  have hcase : (wordN m.dmem (nameP m i' + BitVec.ofNat 64 j) 1).toNat =
      (wordN m.dmem (nP m + BitVec.ofNat 64 j) 1).toNat ∨ i' + 1 ≤ i := by
    rcases Nat.lt_or_ge i' i with h | h
    · exact .inr h
    · have : i' = i := by omega
      subst this
      exact .inl (by rw [hfi.found.2.1.2 j hj])
  let E := Env.ofMachine st.data [(B m, 136), (nameP m i' + BitVec.ofNat 64 j, 1), (nP m + BitVec.ofNat 64 j, 1)]
    (fun _ => 0) 0
  have hwf : E.WF := by env_with [mF, ⟨m1, h1.2.1⟩, ⟨m2, h2.2.1⟩] [a1, a2, a12]
  have hdx : E.regs .rdx = nameP m i' := hH.rdx
  have hsi : E.regs .rsi = BitVec.ofNat 64 j := hH.rsi
  have h15 : E.regs .r15 = nP m := hH.sr.r15
  have hm : Match E S27 st.data := by
    match_with using [S27] [hH.fr.rsp] []
    · rw [Env.base_eq (b := nameP m i' + BitVec.ofNat 64 j) (n := 1) rfl]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hdx, hsi]
      exact (BitVec.add_zero _).symm
    · rw [Env.base_eq (b := nP m + BitVec.ofNat 64 j) (n := 1) rfl]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, h15, hsi]
      exact (BitVec.add_zero _).symm
  ok_split w27_ok with cs0 k0 sp0 mem0 rg0 cs1 k1 si1 di1 sp1 mem1 rg1 k2 cx2 si2 di2 bp2 sp2 mem2 rg2 k3 cx3 si3 di3
    bp3 sp3 r113 mem3 rg3
  have l1 : E.load 1 0 1 = wordN m.dmem (nameP m i' + BitVec.ofNat 64 j) 1 := by
    rw [load_eqN rfl m1 (by decide), rd_wordN hM h1 hH.sm.fr (by decide)]
    rw [BitVec.add_zero]
  have l2 : E.load 2 0 1 = wordN m.dmem (nP m + BitVec.ofNat 64 j) 1 := by
    rw [load_eqN rfl m2 (by decide), rd_wordN hM h2 hH.sm.fr (by decide)]
    rw [BitVec.add_zero]
  have hbc : CmpOp.apply .eq .W8 (BinOp.apply .merge .W8 (E.regs .rdi) (UnOp.apply .trunc .W8 (E.load 1 0 1)))
      (E.load 2 0 1) = decide (wordN m.dmem (nameP m i' + BitVec.ofNat 64 j) 1 =
        wordN m.dmem (nP m + BitVec.ofNat 64 j) 1) := by
    rw [l1, l2]; exact byte_cmp _ _ _ b1 b2
  have hcx : E.regs .rcx = ent m i' := hH.rcx
  have hax : E.regs .rax = wP m + BitVec.ofNat 64 (48 * (wL m).toNat) := hH.sr.rax
  have hbx : E.regs .rbx = nL m := hH.sr.rbx
  have hbp : E.regs .rbp = BitVec.ofNat 64 i' := hH.rbp
  walk_open hp w27 hwf hH.pc hm [hcx, hax, hbx, hsi, hbc] [e, hw, hlt, hle, hcase, hj, hnl, b1, b2]
    as st1 hm1 hc1 hpc1
  · have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem1
    have hb : (wordN m.dmem (nameP m i' + BitVec.ofNat 64 j) 1).toNat =
        (wordN m.dmem (nP m + BitVec.ofNat 64 j) 1).toNat := by
      leaf_only hc1 [hcx, hax, hbx, hsi, hbc] [e, hw, hlt, hle, hj, hnl, b1, b2]
    refine .done _ (.inl ⟨hpc1, hH.fr.keep (by reg_fast [B] []) hd1 hm1.df, hH.sr.keep (by reg_fast [] [])
      (by reg_fast [] []) (by reg_fast [] []) (by reg_fast [] []) (by reg_fast [] []) (by reg_fast [] [])
      (by reg_fast [] []) (by reg_fast [] []) (by reg_fast [] []), hH.sm.keep hd1,
      (show st1.data.regs.get64 .rcx = st.data.regs.get64 .rcx by reg_fast [] []).trans hH.rcx,
      (show st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp by reg_fast [] []).trans hH.rbp, hle,
      (show st1.data.regs.get64 .rdx = st.data.regs.get64 .rdx by reg_fast [] []).trans hH.rdx, ?_, hj,
      hH.len, fun j' hj' => ?_⟩)
    · show st1.data.regs.get64 _ = _
      rw [reg_of hm1 si1]
      simp only [Sym.eval, hsi, add_one]
    · rcases Nat.lt_or_ge j' j with h | h
      · exact hH.eq j' h
      · have : j' = j := by omega
        subst this
        exact BitVec.eq_of_toNat_eq hb
  · have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem2
    have hl : i' + 1 ≤ i := by
      leaf_only hc1 [hcx, hax, hbx, hsi, hbc] [e, hw, hlt, hle, hcase, hj, hnl, b1, b2]
    refine .done _ (.inr ⟨hpc1, hH.fr.keep (by reg_fast [B] []) hd1 hm1.df, hH.sr.keep (by reg_fast [] [])
      (by reg_fast [] []) (by reg_fast [] []) (by reg_fast [] []) (by reg_fast [] []) (by reg_fast [] [])
      (by reg_fast [] []) (by reg_fast [] []) (by reg_fast [] []), hH.sm.keep hd1, ?_, ?_, hl⟩)
    · show st1.data.regs.get64 _ = _
      rw [reg_of hm1 cx2]
      simp only [Sym.eval, hcx, ent_succ]
    · show st1.data.regs.get64 _ = _
      rw [reg_of hm1 bp2]
      simp only [Sym.eval, hbp, add_one]

end

end X86.Pilot.PWit
