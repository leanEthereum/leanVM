module

public import X86.Pilot.PBitsDefs

/-!
# `put_bits`: the entry

`w0` pushes the callee-saved registers and keeps the arguments in them: the loop's head with no bit written.
-/

namespace X86.Pilot.PBits

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.PutModel X86.Pilot.ExecScalarsMemCall
  X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsCuts X86.Pilot.Put X86.Pilot.PBitsWalks
  X86.Code.F.Execute_put_bits_5c09a072

@[expose] public section

variable [AllocModel] [XHostV]

theorem entry {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (stepX) (fun st => H14 k m st 0) ⟨m, Host.addrOf k⟩ := by
  have hM := hpre.mem
  obtain ⟨g1, g2, g3, g4⟩ := geo hM
  have mF := fr_map hM (d := m.dmem) fun _ _ hs => hs
  let E := Env.ofMachine m [(B m, 72)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [mF] []
  have hm : Match E S0 m := by match_with using [S0] [B, r_add 64 m] [g2, g3]
  ok_split w0_ok with hk0 hcx hbp hsp h12 h13 h14 h15 l8 l16 l24 l32 l40 l48 l56 hww hrg
  walk_open hp w0 hwf rfl hm [] [] as st1 hm1 hc1 hpc1
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside m.dmem st1.data.dmem (fun q => ∃ t < 64, q = B m + BitVec.ofNat 64 t) :=
    (frR hm1 hwf hww (r := 0) rfl rfl).mono fun q ⟨p, hp, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      dsimp only at h1 h2
      refine ⟨(q - B m).toNat, ?_, ?_⟩
      · rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))]
        omega
      · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  have hY : ∀ q, (∃ t < 64, q = B m + BitVec.ofNat 64 t) → WinN N m q := fun q ⟨t, ht, he⟩ => by
    rw [he]; exact fr_win hM (by omega)
  have he1 := hM.walk hM.refl hf1 hY hk1
  have hw1 : ∀ o, o + 8 ≤ 72 → word st1.data.dmem (B m + BitVec.ofNat 64 o) =
      (loadSym w0.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 72) (by rw [hrg]; rfl) rfl ho
  refine .done _ ⟨hpc1, by reg_fast [B] [], by show st1.data.regs.get64 _ = _; reg_fast [] [], ?_, ?_,
    by show st1.data.regs.get64 _ = _; reg_fast [MOf] [], by show st1.data.regs.get64 _ = _; reg_fast [] [],
    by show st1.data.regs.get64 _ = _; reg_fast [] [], fun p hp => ?_, hm1.df, Nat.zero_le _,
    ⟨_, rfl, he1⟩⟩
  · show st1.data.regs.get64 _ = _
    rw [reg_of hm1 hbp]
    exact Store.trunc32 (m.regs.get64 .rdx)
  · show st1.data.regs.get64 _ = _
    rw [reg_of hm1 h12]
    exact Store.trunc32 (m.regs.get64 .rsi)
  · simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hw1 16 (by decide)).trans (by rw [l16]; rfl)
    · exact (hw1 24 (by decide)).trans (by rw [l24]; rfl)
    · exact (hw1 32 (by decide)).trans (by rw [l32]; rfl)
    · exact (hw1 40 (by decide)).trans (by rw [l40]; rfl)
    · exact (hw1 48 (by decide)).trans (by rw [l48]; rfl)
    · exact (hw1 56 (by decide)).trans (by rw [l56]; rfl)
    · dsimp only
      rw [hf1.word fun i hi ⟨t, ht, he⟩ => by
        have e1 : (B m + BitVec.ofNat 64 (64 + i)).toNat = (B m).toNat + (64 + i) :=
          toNat_add_ofNat _ _ (by omega_only [g1, g2, g3, g4, hi])
        have e2 : (B m + BitVec.ofNat 64 t).toNat = (B m).toNat + t :=
          toNat_add_ofNat _ _ (by omega_only [g1, g2, g3, g4, ht])
        rw [BitVec.add_assoc, ← BitVec.ofNat_add] at he
        have := congrArg BitVec.toNat he
        rw [e1, e2] at this
        omega, show B m + BitVec.ofNat 64 64 = rspOf m from r_add 64 m]

end

end X86.Pilot.PBits
