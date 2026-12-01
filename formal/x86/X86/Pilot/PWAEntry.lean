module

public import X86.Pilot.PWADefs

/-!
# `put_witness`: the entry

`w0` pushes the callee-saved registers, keeps the arguments and reads `witness`; an empty `witness` (the misfit path)
is refuted by the stream found: the outer search's head at stream 0.
-/

namespace X86.Pilot.PWit.PWA

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.PutModel X86.Pilot.ExecScalarsMemCall
  X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsCuts X86.Pilot.Put X86.Pilot.PBits X86.Pilot.PWit
  X86.Pilot.PWAWalks X86.Code.F.Execute_put_witness_80a08d3f

@[expose] public section

variable [AllocModel] [XHostV]

theorem entry {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (hfi : Fits m i) :
    Eventually (stepX) (fun st => H20 k m i st 0) ⟨m, Host.addrOf k⟩ := by
  have hM := hpre.mem
  obtain ⟨g1, g2, g3, g4⟩ := geoF hM
  have mF := frMap hM (d := m.dmem) fun _ _ hs => hs
  have hA := hfi.adv
  have aBA := rdFr hM hA
  have hpos : 0 < (wL m).toNat := Nat.lt_of_le_of_lt (Nat.zero_le _) hfi.found.1
  unfold Apart at aBA
  let E := Env.ofMachine m [(Fb m, 72), (AOf m, 40)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [mF, ⟨hA.1, hA.2.1⟩] [aBA]
  have hm : Match E S0 m := by
    match_with using [S0] [Fb, r_add 64 m] [g2, g3]
    rw [Env.base_eq (b := AOf m) (n := 40) rfl]
    exact (BitVec.add_zero (AOf m)).symm
  ok_split w0_ok with cs0 k0 ax0 sp0 a8 a16 a24 a32 a40 a48 a56 ww0 rg0 k1 ax1 bx1 di1 sp1 r81 r101 r111 r141 p8
    p16 p24 p32 p40 p48 p56 ww1 rg1
  have lw24 : E.load 1 24 8 = wP m := load_eq rfl hA.1 (by decide)
  have lw32 : E.load 1 32 8 = wL m := load_eq rfl hA.1 (by decide)
  walk_open hp w0 hwf rfl hm [lw32] [hpos] as st1 hm1 hc1 hpc1
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside m.dmem st1.data.dmem (fun q => ∃ t < 64, q = Fb m + BitVec.ofNat 64 t) :=
    (frR hm1 hwf ww1 (r := 0) rfl rfl).mono fun q ⟨p, hp, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      dsimp only at h1 h2
      refine ⟨(q - Fb m).toNat, ?_, ?_⟩
      · rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))]
        omega
      · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  have hfw : SameOutside m.dmem st1.data.dmem (WinN N m) :=
    hf1.mono fun q ⟨t, ht, he⟩ => by rw [he]; exact frWin hM (by omega)
  have hw1 : ∀ o, o + 8 ≤ 72 → word st1.data.dmem (Fb m + BitVec.ofNat 64 o) =
      (loadSym w0.S1.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 72) (by rw [rg1]; rfl) rfl ho
  refine .done _ ⟨hpc1, ⟨by reg_fast [Fb] [], fun p hp => ?_, hm1.df⟩, ⟨?_, by
      show st1.data.regs.get64 _ = _; reg_fast [nL] [], by show st1.data.regs.get64 _ = _; reg_fast [nP] [],
    by show st1.data.regs.get64 _ = _; reg_fast [AOf] [],
    by show st1.data.regs.get64 _ = _; rw [reg_of hm1 di1]; exact lw24,
    by show st1.data.regs.get64 _ = _; reg_fast [] [], ?_,
    by show st1.data.regs.get64 _ = _; reg_fast [MOf] []⟩, ⟨hfw, hk1⟩, ?_, ?_, Nat.zero_le _⟩
  · simp only [wsf, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hw1 16 (by decide)).trans (by rw [p16]; rfl)
    · exact (hw1 24 (by decide)).trans (by rw [p24]; rfl)
    · exact (hw1 32 (by decide)).trans (by rw [p32]; rfl)
    · exact (hw1 40 (by decide)).trans (by rw [p40]; rfl)
    · exact (hw1 48 (by decide)).trans (by rw [p48]; rfl)
    · exact (hw1 56 (by decide)).trans (by rw [p56]; rfl)
    · dsimp only
      rw [hf1.word fun i hi ⟨t, ht, he⟩ => by
        have e1 : (Fb m + BitVec.ofNat 64 (64 + i)).toNat = (Fb m).toNat + (64 + i) :=
          toNat_add_ofNat _ _ (by omega_only [g1, g2, g3, g4, hi, nN])
        have e2 : (Fb m + BitVec.ofNat 64 t).toNat = (Fb m).toNat + t :=
          toNat_add_ofNat _ _ (by omega_only [g1, g2, g3, g4, ht, nN])
        rw [BitVec.add_assoc, ← BitVec.ofNat_add] at he
        have := congrArg BitVec.toNat he
        rw [e1, e2] at this
        omega, show Fb m + BitVec.ofNat 64 64 = rspOf m from r_add 64 m]
  · show st1.data.regs.get64 _ = _
    rw [reg_of hm1 bx1]
    simp only [Sym.eval]
    rw [Store.trunc32]
    rfl
  · show st1.data.regs.get64 _ = _
    rw [reg_of hm1 r101]
    simp only [Sym.eval, lw24, lw32]
    rw [sh48]
    simp only [BinOp.apply, low_W64, ext_W64]
  · show st1.data.regs.get64 _ = _
    rw [reg_of hm1 r111]
    simp only [Sym.eval, lw24, ent, Nat.mul_zero, BitVec.add_zero]
  · show st1.data.regs.get64 _ = _
    rw [reg_of hm1 r81]
    rfl

end

end X86.Pilot.PWit.PWA
