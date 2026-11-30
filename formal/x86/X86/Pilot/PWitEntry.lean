module

public import X86.Pilot.PWitKit

/-!
# `put_witness`: the entry

`w0` pushes the callee-saved registers, keeps the arguments in them and reads `witness`; an empty `witness` (the
misfit path) is refuted by the stream found: the outer search's head at stream 0.
-/

namespace X86.Pilot.PWit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.PutModel X86.Pilot.ExecScalarsMemCall
  X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsCuts X86.Pilot.Put X86.Pilot.PBits X86.Pilot.PWitWalks
  X86.Code.F.Execute_put_witness

@[expose] public section

variable [AllocModel] [XHost]

theorem entry {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (hfi : Fits m i) :
    Eventually (stepX) (fun st => H22 k m i st 0) ⟨m, Host.addrOf k⟩ := by
  have hM := hpre.mem
  obtain ⟨g1, g2, g3, g4⟩ := geo hM
  have mF := fr_map hM (d := m.dmem) fun _ _ hs => hs
  have hA := hfi.adv
  have aBA := rd_fr hM hA
  have hpos : 0 < (wL m).toNat := Nat.lt_of_le_of_lt (Nat.zero_le _) hfi.found.1
  unfold Apart at aBA
  let E := Env.ofMachine m [(B m, 136), (AOf m, 40)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [mF, ⟨hA.1, hA.2.1⟩] [aBA]
  have hm : Match E S0 m := by
    match_with using [S0] [B, r_add 128 m] [g2, g3]
    rw [Env.base_eq (b := AOf m) (n := 40) rfl]
    exact (BitVec.add_zero (AOf m)).symm
  ok_split w0_ok with k0 bx0 sp0 r80 r100 r110 r120 r140 r150 a80 a88 a96 a104 a112 a120 ww0 rg0 k1 ax1 bx1 cx1
    bp1 sp1 r81 r101 r121 r131 r141 r151 l80 l88 l96 l104 l112 l120 ww1 rg1
  have l24 : E.load 1 24 8 = wP m := load_eq rfl hA.1 (by decide)
  have l32 : E.load 1 32 8 = wL m := load_eq rfl hA.1 (by decide)
  walk_open hp w0 hwf rfl hm [l32] [hpos] as st1 hm1 hc1 hpc1
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside m.dmem st1.data.dmem (fun q => ∃ t < 128, q = B m + BitVec.ofNat 64 t) :=
    (frR hm1 hwf ww1 (r := 0) rfl rfl).mono fun q ⟨p, hp, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      dsimp only at h1 h2
      refine ⟨(q - B m).toNat, ?_, ?_⟩
      · rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))]
        omega
      · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  have hfw : SameOutside m.dmem st1.data.dmem (WinN N m) :=
    hf1.mono fun q ⟨t, ht, he⟩ => by rw [he]; exact fr_win hM (by omega)
  have hw1 : ∀ o, o + 8 ≤ 136 → word st1.data.dmem (B m + BitVec.ofNat 64 o) =
      (loadSym w0.S1.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 136) (by rw [rg1]; rfl) rfl ho
  refine .done _ ⟨hpc1, ⟨by reg_fast [B] [], fun p hp => ?_, hm1.df⟩, ⟨?_,
    by show st1.data.regs.get64 _ = _; reg_fast [nL] [],
    by show st1.data.regs.get64 _ = _; rw [reg_of hm1 r81]; exact l24,
    by show st1.data.regs.get64 _ = _; reg_fast [] [],
    by show st1.data.regs.get64 _ = _; rw [reg_of hm1 r101]; exact l32, ?_,
    by show st1.data.regs.get64 _ = _; reg_fast [MOf] [], by show st1.data.regs.get64 _ = _; reg_fast [AOf] [],
    by show st1.data.regs.get64 _ = _; reg_fast [nP] []⟩, ⟨hfw, hk1⟩, ?_, ?_, Nat.zero_le _⟩
  · simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hw1 80 (by decide)).trans (by rw [l80]; rfl)
    · exact (hw1 88 (by decide)).trans (by rw [l88]; rfl)
    · exact (hw1 96 (by decide)).trans (by rw [l96]; rfl)
    · exact (hw1 104 (by decide)).trans (by rw [l104]; rfl)
    · exact (hw1 112 (by decide)).trans (by rw [l112]; rfl)
    · exact (hw1 120 (by decide)).trans (by rw [l120]; rfl)
    · dsimp only
      rw [hf1.word fun i hi ⟨t, ht, he⟩ => by
        have e1 : (B m + BitVec.ofNat 64 (128 + i)).toNat = (B m).toNat + (128 + i) :=
          toNat_add_ofNat _ _ (by omega_only [g1, g2, g3, g4, hi, nN])
        have e2 : (B m + BitVec.ofNat 64 t).toNat = (B m).toNat + t :=
          toNat_add_ofNat _ _ (by omega_only [g1, g2, g3, g4, ht, nN])
        rw [BitVec.add_assoc, ← BitVec.ofNat_add] at he
        have := congrArg BitVec.toNat he
        rw [e1, e2] at this
        omega, show B m + BitVec.ofNat 64 128 = rspOf m from r_add 128 m]
  · show st1.data.regs.get64 _ = _
    rw [reg_of hm1 ax1]
    simp only [Sym.eval, l24, l32]
    rw [sh48]
    simp only [BinOp.apply, low_W64, ext_W64]
  · show st1.data.regs.get64 _ = _
    rw [reg_of hm1 r121]
    simp only [Sym.eval]
    rw [Store.trunc32]
    rfl
  · show st1.data.regs.get64 _ = _
    rw [reg_of hm1 cx1]
    simp only [Sym.eval, l24, ent, Nat.mul_zero, BitVec.add_zero]
  · show st1.data.regs.get64 _ = _
    rw [reg_of hm1 bp1]
    rfl

end

end X86.Pilot.PWit
