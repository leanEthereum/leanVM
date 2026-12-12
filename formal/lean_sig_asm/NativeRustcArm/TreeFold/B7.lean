module

public import NativeRustcArm.TreeFold.B0

/-!
# `tree_fold`: the epilogue

`b7` copies the root from the frame's byte 16 to the output, restores the callee-saved registers
and returns.
-/

namespace NativeRustcArm.TreeFold

open NativeRustc NativeRustc.Keccak NativeRustcArm.Sym NativeRustcArm NativeRustcArm.Hasher
  NativeRustcArm.Sphincs.TreeFold

set_option linter.unusedSectionVars false

@[expose] public section

/-- The environment of the epilogue: the frame and the output. -/
abbrev env7 (m0 m : MachineData) : Env :=
  Env.ofMachine m [(fAt m0, 624), (m0.regs.X0.toBitVec, 18)]

section
variable [Host] {k : Nat}

theorem b7_stage {m0 m : MachineData} {x21 x23 : BitVec 64} {fin : List UInt8}
    (hp : Placed code k) (hg : Geo m0) (hpre : TreeFoldPre m0)
    (hctx : Ctx m0 m x21 x23) (hfin : BytesAt m.dmem (fAt m0 + BitVec.ofNat 64 16) fin)
    (hfl : fin.length = 18) {st : MachineState} (hpc : st.pc = Host.addrOf (k + b7Offset))
    (hdat : st.data = m) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = retOf m0 ∧
      BytesAt st'.data.dmem m0.regs.X0.toBitVec fin ∧
      SameOutside m0.dmem st'.data.dmem (fun p => InRange m0.regs.X0.toBitVec 18 p ∨
        InRange (stackBelow m0 treeFoldStack) treeFoldStack p) ∧ Saved m0 st'.data) st := by
  obtain ⟨-, -, hst, -, hmo, -⟩ := hpre
  have hf := fAt_toNat hg
  have hs0 := hg.s
  have hlt := sp0_lt m0
  have hal := hg.al
  have hT : treeFoldStack = 1200 := rfl
  have hsp0 : sp0 m0 = m0.regs.SP.toBitVec.toNat := rfl
  have hoo := hg.oo
  unfold OutStack at hoo
  have hmapF : Mapped m.dmem (fAt m0) 624 :=
    hctx.fr.mapped hst (by rw [hf]; omega) (by rw [hf]; omega)
  have hmapO : Mapped m.dmem m0.regs.X0.toBitVec 18 := fun i hi => hctx.fr.kept _ (hmo i hi)
  have hwf : (env7 m0 m).WF :=
    Env.wf_of ⟨⟨hmapF, by show _ + 624 ≤ _; rw [hf]; omega⟩, ⟨hmapO, hg.ow⟩, trivial⟩
      (List.pairwise_pair.mpr (by
        show Apart (fAt m0) 624 m0.regs.X0.toBitVec 18
        unfold Apart; rw [hf]; omega))
  have hbF : (env7 m0 m).base 0 = fAt m0 := Env.base_ofMachine _ _ _ rfl
  have hbO : (env7 m0 m).base 1 = m0.regs.X0.toBitVec := Env.base_ofMachine _ _ _ rfl
  have hb1r : (env7 m0 m).regions[1]? = some (m0.regs.X0.toBitVec, 18) := rfl
  have hldo : (env7 m0 m).load 0 8 8 = m0.regs.X0.toBitVec := by
    rw [Env.load_of_bytesAt (bs := regBytes m0.regs.X0.toBitVec) (length_regBytes _)
      (by rw [hbF]; exact hctx.out)]
    exact ofBytes_regBytes _
  have hm : Match (env7 m0 m) exitS m :=
    match_ofMachine ⟨rfl, fun _ => by rw [hf]; omega, rfl, by simp, trivial⟩
      (by rw [hctx.sp]; simp only [Sym.eval, hbF]; simp)
      ⟨by
        show (m.regs.getXReg .X29).toBitVec = _
        rw [hctx.x29]; simp only [Sym.eval, hbF]; rfl, trivial⟩ trivial trivial
      ⟨by simp only [Sym.eval, hbO]; rw [hldo]; simp, trivial⟩
  obtain ⟨st0, pc0⟩ := st
  simp only at hpc hdat
  subst hpc
  have hdat' : m = st0 := hdat.symm
  subst hdat'
  refine exec_at (hb7 hp) run_b7 hwf rfl hm fun st1 hm1 hpc1 => ?_
  have hS := b7_mem
  rw [after_eq run_b7] at hS
  have hsl := b7_slots
  rw [after_eq run_b7] at hsl
  have hslot : ∀ p ∈ slotList, (env7 m0 m).load 0 p.1 8 = (m0.regs.getXReg p.2).toBitVec := by
    intro p hpm
    rw [Env.load_of_bytesAt (bs := regBytes (m0.regs.getXReg p.2).toBitVec) (length_regBytes _)
      (by rw [hbF]; exact hctx.slots p hpm)]
    exact ofBytes_regBytes _
  have hreg : ∀ p ∈ slotList, st1.data.regs.getXReg p.2 = m0.regs.getXReg p.2 := by
    intro p hpm
    apply UInt64.toBitVec_inj.mp
    rw [hm1.regs p.2 _ (hsl p hpm), Sym.eval, hslot p hpm]
  have hX30 : retOf st1.data = retOf m0 := by
    unfold retOf
    rw [show st1.data.regs.X30 = m0.regs.X30 from hreg (536, .X30) (by simp [slotList])]
  have hsp : st1.data.regs.SP = m0.regs.SP := by
    apply UInt64.toBitVec_inj.mp
    have hsp7 := b7_sp
    rw [after_eq run_b7] at hsp7
    rw [hm1.sp, hsp7]
    simp only [Sym.eval, hbF]
    show fAt m0 + BitVec.ofInt 64 624 = _
    show m0.regs.SP.toBitVec - BitVec.ofNat 64 624 + BitVec.ofInt 64 624 = _
    exact BitVec.sub_add_cancel _ _
  -- the output
  obtain ⟨f1, f2, f3⟩ := b7_out
  rw [after_eq run_b7] at f1 f2 f3
  have p1 := hm1.bytesAt_write hb1r (by omega) f1
  have p2 := hm1.bytesAt_write hb1r (by omega) f2
  have p3 := hm1.bytesAt_write hb1r (by omega) f3
  simp only [Sym.eval] at p1 p2 p3
  obtain ⟨c0, c8, c16⟩ := bytesAt_parts hfl hfin
  have e0 : (List.range 8).map (byteOf ((env7 m0 m).load 0 16 8)) = fin.take 8 :=
    bytes_load (by omega) (by simp; omega) (by rw [hbF]; exact c0)
  have e8 : (List.range 8).map (byteOf ((env7 m0 m).load 0 24 8)) = (fin.drop 8).take 8 :=
    bytes_load (by omega) (by simp; omega)
      (by rw [hbF]; have := c8; rw [addr_add_addr] at this; exact this)
  have e16 : (List.range 2).map (byteOf ((env7 m0 m).load 0 32 2)) = fin.drop 16 :=
    bytes_load (by omega) (by simp; omega)
      (by rw [hbF]; have := c16; rw [addr_add_addr] at this; exact this)
  rw [e0] at p1
  rw [e8] at p2
  rw [e16] at p3
  have hout : BytesAt st1.data.dmem m0.regs.X0.toBitVec fin := by
    have := bytesAt_join (a := m0.regs.X0.toBitVec + BitVec.ofNat 64 0) hfl p1
      (by rw [addr_add_addr]; exact p2) (by rw [addr_add_addr]; exact p3)
    simpa using this
  have hmem' : ∀ p, ¬(m0.regs.X0.toBitVec.toNat ≤ p.toNat ∧ p.toNat < m0.regs.X0.toBitVec.toNat + 18) →
      st1.data.dmem.get? p = m.dmem.get? p := fun p hp =>
    hm1.get?_mem0 hwf fun hw => hp (by
      obtain ⟨w, hw, b, sz, hb, h1, h2⟩ := hw
      obtain ⟨hr, hoff⟩ := hS w hw
      rw [hr] at hb
      simp only [Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      omega)
  refine Eventually.done _ ⟨by rw [hpc1]; exact hX30, hout, ?_, ?_⟩
  · intro p hp
    have hp' : ¬(InRange m0.regs.X0.toBitVec 18 p ∨ InRange (stackBelow m0 treeFoldStack) treeFoldStack p) := hp
    have hsb : (stackBelow m0 treeFoldStack).toNat = sp0 m0 - 1200 := by
      unfold stackBelow
      rw [toNat_sub_ofNat'' (by show 1200 ≤ _; omega)]
      show _ = sp0 m0 - 1200
      rfl
    rw [inRange_iff hg.ow, inRange_iff (by rw [hsb]; show _ + 1200 ≤ _; omega), hsb] at hp'
    rw [hmem' p (by omega)]
    exact hctx.fr.same p (by unfold Chg; show ¬(_ ∧ _); omega)
  · refine ⟨fun r hr => ?_, hsp, fun p hp => hm1.kept hwf p (hctx.fr.kept p hp)⟩
    cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
    · exact hreg (616, .X19) (by simp [slotList])
    · exact hreg (608, .X20) (by simp [slotList])
    · exact hreg (600, .X21) (by simp [slotList])
    · exact hreg (592, .X22) (by simp [slotList])
    · exact hreg (584, .X23) (by simp [slotList])
    · exact hreg (576, .X24) (by simp [slotList])
    · exact hreg (568, .X25) (by simp [slotList])
    · exact hreg (560, .X26) (by simp [slotList])
    · exact hreg (552, .X27) (by simp [slotList])
    · exact hreg (544, .X28) (by simp [slotList])
    · exact hreg (528, .X29) (by simp [slotList])

end

end

end NativeRustcArm.TreeFold
