module

public import NativeRustcArm.TreeFold.B1

/-!
# `tree_fold`: the hash of a level

`hash_stage`: the three `Hasher::update` calls (`b2`, `b3`, `b4`) absorb `PK.seed`, the address and
the children. `fin_stage`: `b5` calls `Hasher::finalize`, which leaves the hash of what the hasher
absorbed at the frame's byte 144.
-/

namespace NativeRustcArm.TreeFold

open NativeRustc NativeRustc.Keccak NativeRustcArm.Sym NativeRustcArm NativeRustcArm.Hasher
  NativeRustcArm.Sphincs.TreeFold

set_option linter.unusedSectionVars false

@[expose] public section

section
variable [Host] {k : Nat}

theorem hb2 (hp : Placed code k) : b2.IsInfixAt Host.prog (k + b2Offset) :=
  b2_in_code.trans hp.1 (by simp [b2])
theorem hb3 (hp : Placed code k) : b3.IsInfixAt Host.prog (k + b3Offset) :=
  b3_in_code.trans hp.1 (by simp [b3])
theorem hb4 (hp : Placed code k) : b4.IsInfixAt Host.prog (k + b4Offset) :=
  b4_in_code.trans hp.1 (by simp [b4])
theorem hb5 (hp : Placed code k) : b5.IsInfixAt Host.prog (k + b5Offset) :=
  b5_in_code.trans hp.1 (by simp [b5])
theorem hb6 (hp : Placed code k) : b6.IsInfixAt Host.prog (k + b6Offset) :=
  b6_in_code.trans hp.1 (by simp [b6])
theorem hb7 (hp : Placed code k) : b7.IsInfixAt Host.prog (k + b7Offset) :=
  b7_in_code.trans hp.1 (by simp [b7])

/-- The three `Hasher::update` calls of a level. -/
theorem hash_stage {m0 : MachineData} {x21 x23 : BitVec 64} {kids adrsB : List UInt8}
    (hp : Placed code k)
    (hupd : Spec (Kraken.Labels.label! NativeRustcArm.Common.Update.entryLabel) UpdatePre UpdatePost)
    (hg : Geo m0) (hpre : TreeFoldPre m0) {st : MachineState}
    (hmid : Mid m0 kids adrsB x21 x23 [] st.data) (hpc : st.pc = Host.addrOf (k + b2Offset)) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = Host.addrOf (k + b5Offset) ∧
      Mid m0 kids adrsB x21 x23
        (bytesOf m0.dmem m0.regs.X1.toBitVec 20 ++ adrsB ++ kids) st'.data) st := by
  obtain ⟨-, -, hst, hrc, -, -, hms, -, -⟩ := hpre
  have hf := fAt_toNat hg
  have hs0 := hg.s
  have hlt := sp0_lt m0
  obtain ⟨st0, pc0⟩ := st
  simp only at hpc hmid ⊢
  subst hpc
  -- the seed
  refine Eventually.bind (update_stage (A := []) (d := m0.regs.X1.toBitVec) (len := 20) hupd rfl hg hst
    hrc hmid (hb2 hp) run_b2 rfl rfl rfl rfl (by decide +kernel) hmid.ctx.x22 (by omega) hg.sw
    (fun i hi => hmid.ctx.fr.kept _ (hms i hi)) (Or.inl hg.so) rfl rfl) fun st1 ⟨hpc1, hmid1⟩ => ?_
  rw [Nat.add_assoc, b2_next] at hpc1
  obtain ⟨d1, pc1⟩ := st1
  simp only at hpc1 hmid1
  subst hpc1
  -- the address
  have hbF1 := base_frame d1 [] (fAt m0)
  refine Eventually.bind (update_stage (d := fAt m0 + BitVec.ofNat 64 120) (len := 22) hupd rfl hg hst
    hrc hmid1 (hb3 hp) run_b3 rfl rfl rfl rfl (by decide +kernel)
    (by simp only [Sym.eval, hbF1]; rfl) (by omega)
    (by rw [fAt_add hg (by omega)]; omega)
    (hmid1.ctx.fr.mapped hst (by rw [fAt_add hg (by omega)]; omega)
      (by rw [fAt_add hg (by omega)]; omega))
    (Or.inr ⟨by rw [fAt_add hg (by omega)]; omega, by rw [fAt_add hg (by omega)]; omega⟩) rfl rfl)
    fun st2 ⟨hpc2, hmid2⟩ => ?_
  rw [Nat.add_assoc, b3_next] at hpc2
  obtain ⟨d2, pc2⟩ := st2
  simp only at hpc2 hmid2
  subst hpc2
  -- the children
  have hbF2 := base_frame d2 [] (fAt m0)
  refine Eventually.bind (update_stage (d := fAt m0 + BitVec.ofNat 64 80) (len := 40) hupd rfl hg hst
    hrc hmid2 (hb4 hp) run_b4 rfl rfl rfl rfl (by decide +kernel)
    (by simp only [Sym.eval, hbF2]; rfl) (by omega)
    (by rw [fAt_add hg (by omega)]; omega)
    (hmid2.ctx.fr.mapped hst (by rw [fAt_add hg (by omega)]; omega)
      (by rw [fAt_add hg (by omega)]; omega))
    (Or.inr ⟨by rw [fAt_add hg (by omega)]; omega, by rw [fAt_add hg (by omega)]; omega⟩) rfl rfl)
    fun st3 ⟨hpc3, hmid3⟩ => ?_
  rw [Nat.add_assoc, b4_next] at hpc3
  refine Eventually.done _ ⟨hpc3, ?_⟩
  have h1 : bytesOf st0.dmem m0.regs.X1.toBitVec 20 = bytesOf m0.dmem m0.regs.X1.toBitVec 20 :=
    hmid.ctx.fr.bytesOf hg.so hg.sw
  have h2 : bytesOf d1.dmem (fAt m0 + BitVec.ofNat 64 120) 22 = adrsB := by
    have := bytesOf_of_bytesAt hmid1.adrsAt
    rwa [hmid1.adrsLen] at this
  have h3 : bytesOf d2.dmem (fAt m0 + BitVec.ofNat 64 80) 40 = kids := by
    have := bytesOf_of_bytesAt hmid2.kidsAt
    rwa [hmid2.kidsLen] at this
  rw [h1, h2, h3, List.nil_append] at hmid3
  exact hmid3

end

end

end NativeRustcArm.TreeFold
