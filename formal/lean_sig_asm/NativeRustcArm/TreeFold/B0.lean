module

public import NativeRustcArm.TreeFold.Iter
public import NativeRustc.Digest

/-!
# `tree_fold`: the prologue

`b0` saves the callee-saved registers, opens the frame, copies the leaf to the frame's byte 16 and
loads the key's fields.
-/

namespace NativeRustcArm.TreeFold

open NativeRustc NativeRustc.Keccak NativeRustcArm.Sym NativeRustcArm NativeRustcArm.Hasher
  NativeRustcArm.Sphincs.TreeFold

set_option linter.unusedSectionVars false

@[expose] public section

/-- The environment of the prologue: the frame, the leaf and the key. -/
abbrev env0 (m0 : MachineData) : Env :=
  Env.ofMachine m0 [(fAt m0, 624), (m0.regs.X3.toBitVec, 18), (m0.regs.X2.toBitVec, 24)]

section
variable [Host] {k : Nat}

theorem hb0 (hp : Placed code k) : b0.IsInfixAt Host.prog (k + b0Offset) :=
  b0_in_code.trans hp.1 (by simp [b0])

theorem leNat_lt_two32 (bs : List UInt8) (h : bs.length = 4) : leNat bs < 2 ^ 32 := by
  have := NativeRustc.leNat_lt bs
  rw [h] at this
  simpa using this

theorem b0_stage {m0 : MachineData} (hp : Placed code k) (hg : Geo m0) (hpre : TreeFoldPre m0)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b0Offset)) (hdat : st.data = m0) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = Host.addrOf (k + b1Offset) ∧
      Ctx m0 st'.data (m0.regs.X4.toBitVec + BitVec.ofNat 64 (18 * 0)) (BitVec.ofNat 64 0) ∧
      BytesAt st'.data.dmem (fAt m0 + BitVec.ofNat 64 16) (bytesOf m0.dmem m0.regs.X3.toBitVec 18))
      st := by
  obtain ⟨-, -, hst, -, -, -, -, -, hmk, -, hml, -, -⟩ := hpre
  have hf := fAt_toNat hg
  have hs0 := hg.s
  have hlt := sp0_lt m0
  have hlo := hg.lo
  have hko := hg.ko
  have hlk := hg.lk
  have hal := hg.al
  unfold OutStack at hlo hko
  unfold Apart at hlk
  have hmapF : Mapped m0.dmem (fAt m0) 624 := mapped_stack hst (by rw [hf]; omega) (by rw [hf]; omega)
  have hwf : (env0 m0).WF :=
    Env.wf_of ⟨⟨hmapF, by show _ + 624 ≤ _; rw [hf]; omega⟩, ⟨hml, hg.lw⟩, ⟨hmk, hg.kw⟩, trivial⟩
      (pairwise3 (R := fun e e' : BitVec 64 × Nat => Apart e.1 e.2 e'.1 e'.2)
        (by show Apart (fAt m0) 624 m0.regs.X3.toBitVec 18; unfold Apart; rw [hf]; omega)
        (by show Apart (fAt m0) 624 m0.regs.X2.toBitVec 24; unfold Apart; rw [hf]; omega) hlk)
  have hbF : (env0 m0).base 0 = fAt m0 := Env.base_ofMachine _ _ _ rfl
  have hbL : (env0 m0).base 1 = m0.regs.X3.toBitVec := Env.base_ofMachine _ _ _ rfl
  have hbK : (env0 m0).base 2 = m0.regs.X2.toBitVec := Env.base_ofMachine _ _ _ rfl
  have hm : Match (env0 m0) entryS m0 :=
    match_ofMachine ⟨rfl, fun _ => by rw [hf]; omega, rfl, by simp, rfl, by simp, trivial⟩
      (by
        simp only [Sym.eval, hbF]
        show m0.regs.SP.toBitVec = m0.regs.SP.toBitVec - 624#64 + BitVec.ofInt 64 624
        exact (BitVec.sub_add_cancel _ _).symm)
      ⟨by
        show (m0.regs.getXReg .X3).toBitVec = _
        simp only [Sym.eval, hbL]; simp; rfl, by
        show (m0.regs.getXReg .X2).toBitVec = _
        simp only [Sym.eval, hbK]; simp; rfl, trivial⟩ trivial trivial trivial
  obtain ⟨st0, pc0⟩ := st
  simp only at hpc hdat
  subst hpc
  have hdat' : m0 = st0 := hdat.symm
  subst hdat'
  refine exec_at (hb0 hp) run_b0 hwf rfl hm fun st1 hm1 hpc1 => ?_
  have hS := b0_mem
  rw [after_eq run_b0] at hS
  have hb0r : (env0 m0).regions[0]? = some (fAt m0, 624) := rfl
  have hld : ∀ off n, off + n ≤ 24 → (env0 m0).load 2 off n =
      BitVec.ofNat 64 (leNat (bytesOf m0.dmem (m0.regs.X2.toBitVec + BitVec.ofNat 64 off) n)) :=
    fun off n h => by
      rw [Env.load_of_bytesAt (bs := bytesOf m0.dmem (m0.regs.X2.toBitVec + BitVec.ofNat 64 off) n)
        (length_bytesOf ..) (by rw [hbK]; exact bytesAt_bytesOf (Mapped.sub hmk h))]
      exact ofBytes_eq_leNat _
  have hlay : (env0 m0).load 2 0 1 = BitVec.ofNat 64 (keyOf m0).layer := by
    simpa [keyOf, keyOfMem] using hld 0 1 (by omega)
  have hleaf : (env0 m0).load 2 16 4 = BitVec.ofNat 64 (keyOf m0).leaf.toNat := by
    have h := hld 16 4 (by omega)
    rw [h]
    congr 1
    show _ = (UInt32.ofNat _).toNat
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (leNat_lt_two32 _ (length_bytesOf ..))]
    rfl
  have htree : (env0 m0).load 2 8 8 = (keyOf m0).tree.toBitVec := hld 8 8 (by omega)
  have hc : Ctx m0 st1.data (m0.regs.X4.toBitVec + BitVec.ofNat 64 (18 * 0)) (BitVec.ofNat 64 0) :=
    { fr := ⟨fun p hp => hm1.get?_mem0 hwf fun hw => hp (by
          have := written_frame hS hw
          unfold Chg
          rw [hf] at this
          omega), hm1.kept hwf⟩
      sp := by rw [hm1.sp]; simp only [Sym.eval, hbF]; simp
      x19 := by rw [hm1.regs .X19 _ rfl]; simp only [Sym.eval, hbF]; rfl
      x20 := hm1.regs .X20 _ rfl
      x21 := by rw [hm1.regs .X21 _ rfl]; simp [Sym.eval]; rfl
      x22 := hm1.regs .X22 _ rfl
      x23 := by rw [hm1.regs .X23 _ rfl]; rfl
      x24 := by rw [hm1.regs .X24 _ rfl]; exact hleaf
      x25 := by rw [hm1.regs .X25 _ rfl]; simp only [Sym.eval, hbF]; rfl
      x26 := by rw [hm1.regs .X26 _ rfl]; exact hlay
      x27 := by rw [hm1.regs .X27 _ rfl]; simp only [Sym.eval]; rw [htree]
      x28 := by rw [hm1.regs .X28 _ rfl]; rfl
      x29 := by rw [hm1.regs .X29 _ rfl]; simp only [Sym.eval, hbF]; rfl
      out := hm1.bytesAt_write (o := 8) (n := 8) (v := .reg .X0) hb0r (by omega) (by have := b0_out; rwa [after_eq run_b0] at this)
      slots p hpm := hm1.bytesAt_write (o := p.1) (n := 8) (v := .reg p.2) hb0r (by have := slot_range p hpm; omega)
        (by have := b0_slots; rw [after_eq run_b0] at this; exact this p hpm) }
  refine Eventually.done _ ⟨by rw [hpc1, Nat.add_assoc, b0_next], hc, ?_⟩
  -- the leaf
  obtain ⟨f1, f2, f3⟩ := b0_cur
  rw [after_eq run_b0] at f1 f2 f3
  have p1 := hm1.bytesAt_write hb0r (by omega) f1
  have p2 := hm1.bytesAt_write hb0r (by omega) f2
  have p3 := hm1.bytesAt_write hb0r (by omega) f3
  simp only [Sym.eval] at p1 p2 p3
  have hll := length_bytesOf m0.dmem m0.regs.X3.toBitVec 18
  obtain ⟨l0, l8, l16⟩ := bytesAt_parts hll (bytesAt_bytesOf hml)
  have e0 : (List.range 8).map (byteOf ((env0 m0).load 1 0 8)) =
      (bytesOf m0.dmem m0.regs.X3.toBitVec 18).take 8 :=
    bytes_load (by omega) (by simp; omega) (by rw [hbL]; simpa using l0)
  have e8 : (List.range 8).map (byteOf ((env0 m0).load 1 8 8)) =
      ((bytesOf m0.dmem m0.regs.X3.toBitVec 18).drop 8).take 8 :=
    bytes_load (by omega) (by simp; omega) (by rw [hbL]; exact l8)
  have e16 : (List.range 2).map (byteOf ((env0 m0).load 1 16 2)) =
      (bytesOf m0.dmem m0.regs.X3.toBitVec 18).drop 16 :=
    bytes_load (by omega) (by simp; omega) (by rw [hbL]; exact l16)
  rw [e0] at p1
  rw [e8] at p2
  rw [e16] at p3
  exact bytesAt_join hll p1 (by rw [addr_add_addr]; exact p2) (by rw [addr_add_addr]; exact p3)

end

end

end NativeRustcArm.TreeFold
