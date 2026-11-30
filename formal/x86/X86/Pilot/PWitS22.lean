module

public import X86.Pilot.PWitKit2

/-!
# `put_witness`: the outer search's turn

`step22`: at stream `i'`, a name length other than `name`'s goes to stream `i' + 1` (never past the end: `i'` is
then not the stream found), an equal one starts the byte comparison.
-/

namespace X86.Pilot.PWit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.PutModel X86.Pilot.ExecScalarsMemCall
  X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsCuts X86.Pilot.Put X86.Pilot.PBits X86.Pilot.PWitWalks
  X86.Code.F.Execute_put_witness

@[expose] public section

theorem ent_succ (m : MachineData) (i' : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 48) (ent m i') = ent m (i' + 1) := by
  simp only [BinOp.apply, low_W64, ext_W64, ent]
  rw [Nat.mul_succ, BitVec.ofNat_add (48 * i') 48, BitVec.add_comm (BitVec.ofNat 64 48), BitVec.add_assoc]

theorem add_one (i' : Nat) : BinOp.apply .add .W64 (BitVec.ofNat 64 i') (BitVec.ofNat 64 1) =
    BitVec.ofNat 64 (i' + 1) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  exact (BitVec.ofNat_add i' 1).symm

variable [AllocModel] [XHost]

theorem step22 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (hfi : Fits m i)
    {st : MachineState} {i' : Nat} (hH : H22 k m i st i') :
    Eventually (stepX) (fun s => H22 k m i s (i' + 1) ∨ H27 k m i s i' 0) st := by
  have hM := hpre.mem
  have hE := ent_rd hfi hH.le
  obtain ⟨e, -, hlt⟩ := ent_nat hfi hH.le
  have hw := hfi.wlt
  have hle := hH.le
  have mF := fr_map hM (d := st.data.dmem) fun q _ hs => hH.sm.kp q hs
  have aBE := rd_fr hM hE
  have hEm := rd_map hM hE hH.sm.fr
  unfold Apart at aBE
  have hcase : (nameL m i').toNat = (nL m).toNat ∨ i' + 1 ≤ i := by
    rcases Nat.lt_or_ge i' i with h | h
    · exact .inr h
    · have : i' = i := by omega
      subst this
      exact .inl (by rw [hfi.found.2.1.1])
  let E := Env.ofMachine st.data [(B m, 136), (ent m i', 24)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [mF, ⟨hEm.mono (by decide), hE.2.1.mono (by decide)⟩] [aBE]
  have hm : Match E S22 st.data := by
    match_with using [S22] [hH.fr.rsp] []
    all_goals (rw [Env.base_eq (b := ent m i') (n := 24) rfl]; exact hH.rcx.trans (BitVec.add_zero _).symm)
  ok_split w22_ok with k0 cx0 bp0 sp0 mem0 rg0 k1 cx1 bp1 sp1 r111 mem1 rg1 cs2 k2 dx2 si2 sp2 mem2 rg2
  have hEm24 : Mapped st.data.dmem (ent m i') 24 := hEm.mono (by decide)
  have l8 : E.load 1 8 8 = nameP m i' :=
    (load_eq rfl hEm24 (by decide)).trans (rd_word hM hE hH.sm.fr (by decide))
  have l16 : E.load 1 16 8 = nameL m i' :=
    (load_eq rfl hEm24 (by decide)).trans (rd_word hM hE hH.sm.fr (by decide))
  have hcx : E.regs .rcx = ent m i' := hH.rcx
  have hax : E.regs .rax = wP m + BitVec.ofNat 64 (48 * (wL m).toNat) := hH.sr.rax
  have hbx : E.regs .rbx = nL m := hH.sr.rbx
  have hbp : E.regs .rbp = BitVec.ofNat 64 i' := hH.rbp
  walk_open hp w22 hwf hH.pc hm [hcx, hax, hbx, l16] [e, hw, hlt, hle, hcase] as st1 hm1 hc1 hpc1
  · have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem0
    have hl : i' + 1 ≤ i := by leaf_only hc1 [hcx, hax, hbx, l16] [e, hw, hlt, hle, hcase]
    refine .done _ (.inl ⟨hpc1, hH.fr.keep (by reg_fast [B] []) hd1 hm1.df, hH.sr.keep (by reg_fast [] [])
      (by reg_fast [] []) (by reg_fast [] []) (by reg_fast [] []) (by reg_fast [] []) (by reg_fast [] [])
      (by reg_fast [] []) (by reg_fast [] []) (by reg_fast [] []), hH.sm.keep hd1, ?_, ?_, hl⟩)
    · show st1.data.regs.get64 _ = _
      rw [reg_of hm1 cx0]
      simp only [Sym.eval, hcx, ent_succ]
    · show st1.data.regs.get64 _ = _
      rw [reg_of hm1 bp0]
      simp only [Sym.eval, hbp, add_one]
  · have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem2
    have hn : (nameL m i').toNat = (nL m).toNat := by leaf_only hc1 [hcx, hax, hbx, l16] [e, hw, hlt, hle]
    refine .done _ (.inr ⟨hpc1, hH.fr.keep (by reg_fast [B] []) hd1 hm1.df, hH.sr.keep (by reg_fast [] [])
      (by reg_fast [] []) (by reg_fast [] []) (by reg_fast [] []) (by reg_fast [] []) (by reg_fast [] [])
      (by reg_fast [] []) (by reg_fast [] []) (by reg_fast [] []), hH.sm.keep hd1,
      (show st1.data.regs.get64 .rcx = st.data.regs.get64 .rcx by reg_fast [] []).trans hH.rcx,
      (show st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp by reg_fast [] []).trans hH.rbp, hle, ?_, ?_,
      Nat.zero_le _, BitVec.eq_of_toNat_eq hn, fun j' hj' => absurd hj' (Nat.not_lt_zero _)⟩)
    · show st1.data.regs.get64 _ = _
      rw [reg_of hm1 dx2]
      exact l8
    · show st1.data.regs.get64 _ = _
      rw [reg_of hm1 si2]
      rfl

end

end X86.Pilot.PWit
