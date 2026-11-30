module

public import X86.Pilot.PWitS22

/-!
# `put_witness`: the name comparison's turn

`step27e`: all of the name's bytes equal, the stream is the one found (`w27e`, no byte read). `step27b`: byte `j`
equal goes on to `j + 1`; unequal goes to stream `i' + 1` (never past the end: `i'` is then not the stream found).
-/

namespace X86.Pilot.PWit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.PutModel X86.Pilot.ExecScalarsMemCall
  X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsCuts X86.Pilot.Put X86.Pilot.PBits X86.Pilot.PWitWalks
  X86.Code.F.Execute_put_witness

@[expose] public section

theorem wordN1_lt {d : DataMem} {a : BitVec 64} (hm : Mapped d a 1) : (wordN d a 1).toNat < 256 := by
  have h := loadInt_of_get? d a 1 (fun _ => (d.get? (a + BitVec.ofNat 64 0)).getD 0) fun i hi => by
    obtain rfl : i = 0 := by omega
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hm 0 (by decide))
    rw [hb]
    rfl
  unfold wordN
  rw [h, show List.range 1 = [0] from rfl]
  have l0 := ((d.get? (a + BitVec.ofNat 64 0)).getD 0).toNat_lt
  simp only [List.map_cons, List.map_nil, ofBytes_natCast, Option.getD_some, BitVec.ofInt_natCast, Nat.ofBytes,
    List.foldr_cons, List.foldr_nil, BitVec.toNat_ofNat]
  omega

/-- The byte comparison. -/
theorem byte_cmp (x y z : BitVec 64) (hy : y.toNat < 256) (hz : z.toNat < 256) :
    CmpOp.apply .eq .W8 (BinOp.apply .merge .W8 x (UnOp.apply .trunc .W8 y)) z = decide (y = z) := by
  simp only [CmpOp.apply, BinOp.apply, UnOp.apply, X86.Sym.Gf2.low8_replaceLow]
  have e1 : (low .W8 (ext .W8 (low .W8 y))).toNat = y.toNat := by
    simp only [low, ext, BitVec.toNat_setWidth, Width.bits, Nat.reducePow]
    omega
  have e2 : (low .W8 z).toNat = z.toNat := by
    simp only [low, BitVec.toNat_setWidth, Width.bits, Nat.reducePow]
    omega
  by_cases h : y = z
  · subst h
    have : low .W8 (ext .W8 (low .W8 y)) = low .W8 y := BitVec.eq_of_toNat_eq (by rw [e1, e2])
    simp [this]
  · have e3 : (low .W8 y).toNat = y.toNat := by
      simp only [low, BitVec.toNat_setWidth, Width.bits, Nat.reducePow]
      omega
    have : low .W8 y ≠ low .W8 z := fun h' => h (BitVec.eq_of_toNat_eq (by
      have := congrArg BitVec.toNat h'
      rw [e3, e2] at this
      exact this))
    simp [this, h]

variable [AllocModel] [XHost]

theorem step27e {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (hfi : Fits m i)
    {st : MachineState} {i' j : Nat} (hH : H27 k m i st i' j) (hj : j = (nL m).toNat) :
    Eventually (stepX) (fun s => H42 k m i s) st := by
  have hM := hpre.mem
  have mF := fr_map hM (d := st.data.dmem) fun q _ hs => hH.sm.kp q hs
  have hnl := (nL m).isLt
  let E := Env.ofMachine st.data [(B m, 136)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [mF] []
  have hm : Match E S27e st.data := by match_with using [S27e] [hH.fr.rsp] []
  ok_split w27e_ok with k0 sp0 mem0
  have hbx : E.regs .rbx = nL m := hH.sr.rbx
  have hsi : E.regs .rsi = BitVec.ofNat 64 j := hH.rsi
  walk_open hp w27e hwf hH.pc hm [hbx, hsi] [hj, hnl] as st1 hm1 hc1 hpc1
  have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem0
  have hii : i' = i := by
    rcases Nat.lt_or_ge i' i with h | h
    · exact absurd ⟨hH.len, fun j' hj' => hH.eq j' (by omega)⟩ (hfi.found.2.2 i' h)
    · have := hH.le
      omega
  subst hii
  exact .done _ ⟨hpc1, hH.fr.keep (by reg_fast [B] []) hd1 hm1.df, hH.sr.keep (by reg_fast [] [])
    (by reg_fast [] []) (by reg_fast [] []) (by reg_fast [] []) (by reg_fast [] []) (by reg_fast [] [])
    (by reg_fast [] []) (by reg_fast [] []) (by reg_fast [] []), hH.sm.keep hd1,
    (show st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp by reg_fast [] []).trans hH.rbp⟩

end

end X86.Pilot.PWit
