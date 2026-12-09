module

public import NativeRustcArm.Code.Common.Hash.Names
public import NativeRustcArm.Code.Common.KeccakF.Names
public import NativeRustcArm.Code.Common.Memcpy.Names
public import NativeRustcArm.Code.Common.Memset.Names

public import NativeRustc.Keccak.Buffer
public import NativeRustcArm.Hasher.HashB

/-!
# `keccak256::hash` on AArch64

**`hash_spec`**: rustc's `keccak256::hash`, as LTO specialized it to inputs shorter than a block
and placed anywhere in the program, meets its contract (`HashPre`, `HashPost`) given the
contracts of `memset`, `memcpy` and `keccak_f`: the input copied into a zeroed block
(`stageA_spec`), the padding (`stageB_spec`), the block absorbed into the zero state and the
permutation (`stageC_spec`), then `b3` copies the state's first 32 bytes to the output
(`Keccak.hashBytes_short`) and restores the callee-saved registers.
-/

namespace NativeRustcArm.Hasher.Hash

open NativeRustc NativeRustc.Keccak NativeRustcArm.Sym NativeRustcArm.Common.Hash NativeRustcArm

public section

variable [Host] {k : Nat}

/-- **`keccak256::hash` meets its contract.** -/
theorem hash_spec (hp : Placed code k)
    (hmemset : Spec (Labels.label NativeRustcArm.Common.Memset.entryLabel) MemsetPre MemsetPost)
    (hmemcpy : Spec (Labels.label NativeRustcArm.Common.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hkf : Spec (Labels.label NativeRustcArm.Common.KeccakF.entryLabel) KeccakFPre KeccakFPost) :
    Spec (Labels.label NativeRustcArm.Common.Hash.entryLabel) HashPre HashPost := by
  intro m0 hpre
  have g := geo_of hpre
  have hf := frAt_toNat g
  have hs := g.s
  have hFnw := frAt_noWrap g
  rw [lbl_entry hp]
  refine Eventually.bind (stageA_spec hp hmemset hmemcpy hpre) fun st ⟨hpc, m1, hpro, hA⟩ => ?_
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  refine Eventually.bind (stageB_spec hp hpre hA) fun st ⟨hpc, hB⟩ => ?_
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  refine Eventually.bind (stageC_spec hp hkf hpre hpro hB) fun st ⟨hpc, hC⟩ => ?_
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  -- The epilogue.
  have hfr := hC.fr
  have hmapF : Mapped d.dmem (frAt m0) 400 := fun i hi => hfr.kept _ (mapped_frame hpre i hi)
  have hmapO : Mapped d.dmem (oAt m0) 32 := fun i hi => hfr.kept _ (hpre.2.2.2.2.2.1 i hi)
  have hwf : (Env.ofMachine d [(frAt m0, 400), (oAt m0, 32)]).WF :=
    Env.wf_of ⟨⟨hmapF, hFnw⟩, ⟨hmapO, g.o⟩, trivial⟩
      (List.pairwise_pair.mpr (by
        show (frAt m0).toNat + 400 ≤ (oAt m0).toNat ∨ (oAt m0).toNat + 32 ≤ (frAt m0).toNat
        rw [hf]; have := g.os; omega))
  have hbF : (Env.ofMachine d [(frAt m0, 400), (oAt m0, 32)]).base 0 = frAt m0 :=
    Env.base_ofMachine d _ _ rfl
  have hbO : (Env.ofMachine d [(frAt m0, 400), (oAt m0, 32)]).base 1 = oAt m0 :=
    Env.base_ofMachine d _ _ rfl
  have hm : Match (Env.ofMachine d [(frAt m0, 400), (oAt m0, 32)]) outS d :=
    match_ofMachine ⟨rfl, fun _ => by rw [hf]; have := g.al; omega, rfl, by simp, trivial⟩
      (by rw [hfr.sp]; simp only [Sym.eval, hbF]; simp)
      ⟨by
        show (d.regs.getXReg .X19).toBitVec = _
        rw [hfr.x19]; simp only [Sym.eval, hbO]; simp, trivial⟩ trivial trivial trivial
  -- The slots hold the registers at the entry.
  have hslotM : ∀ i < 400, 336 ≤ i → d.dmem.get? (frAt m0 + BitVec.ofNat 64 i) =
      m1.dmem.get? (frAt m0 + BitVec.ofNat 64 i) := fun i hi h336 =>
    hfr.same _ (by
      rw [chgF_iff g, frAddr_toNat g (by omega), hf]
      omega)
  have hslot : ∀ p ∈ slots, (Env.ofMachine d [(frAt m0, 400), (oAt m0, 32)]).load 0 p.1 8 =
      (m0.regs.getXReg p.2).toBitVec := by
    intro p hpm
    have hle : 336 ≤ p.1 ∧ p.1 + 8 ≤ 400 := by
      simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with h | h | h | h | h | h | h <;> rw [h] <;> decide
    rw [Env.load_of_bytesAt (bs := (List.range 8).map (byteOf (m0.regs.getXReg p.2).toBitVec))
      (by simp) ?_, ofInt_ofBytes_byteOf]
    intro i hi
    simp only [List.length_map, List.length_range] at hi
    rw [hbF, add_ofNat_add, Env.ofMachine_mem0, hslotM _ (by omega) (by omega), ← add_ofNat_add,
      hpro.slots p hpm i (by simp [hi])]
  refine exec_then (hb3 hp) run_b3 hwf hm fun st hm' hpc' => ?_
  have hl := b3_mem
  rw [after_eq run_b3] at hl
  have hlo := b3_out
  rw [after_eq run_b3] at hlo
  have hreg : ∀ p ∈ slots, st.data.regs.getXReg p.2 = m0.regs.getXReg p.2 := by
    intro p hpm
    apply UInt64.toBitVec_inj.mp
    simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hpm
    rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hm'.regs .X19 _ rfl]; exact hslot (392, .X19) (by simp [slots])
    · rw [hm'.regs .X20 _ rfl]; exact hslot (384, .X20) (by simp [slots])
    · rw [hm'.regs .X21 _ rfl]; exact hslot (376, .X21) (by simp [slots])
    · rw [hm'.regs .X22 _ rfl]; exact hslot (368, .X22) (by simp [slots])
    · rw [hm'.regs .X28 _ rfl]; exact hslot (352, .X28) (by simp [slots])
    · rw [hm'.regs .X30 _ rfl]; exact hslot (344, .X30) (by simp [slots])
    · rw [hm'.regs .X29 _ rfl]; exact hslot (336, .X29) (by simp [slots])
  have hmem' : ∀ p, ¬((oAt m0).toNat ≤ p.toNat ∧ p.toNat < (oAt m0).toNat + 32) →
      st.data.dmem.get? p = d.dmem.get? p := fun p hp =>
    hm'.get?_mem0 hwf fun hw => hp (written_in (r := 1) rfl hl hw)
  have hX30 : retOf st.data = retOf m0 := by
    unfold retOf
    rw [show st.data.regs.X30 = m0.regs.X30 from hreg (344, .X30) (by simp [slots])]
  have hsb := stackBelow_toNat (m0 := m0) hs
  refine Eventually.done _ ⟨by simpa [PcOk, hX30] using hpc', ?_, ?_, ?_⟩
  · -- The digest.
    intro j hj
    have hshort : hashBytes (dataOf m0) =
        (keccakF (NativeRustc.Keccak.xorBlock (List.replicate 200 0)
          (finalBlock (dataOf m0)))).take 32 :=
      hashBytes_short (by rw [length_dataOf]; have := g.n; omega)
    have hlen : (hashBytes (dataOf m0)).length = 32 := by
      rw [hshort, List.length_take, keccakF, length_stateBytes]
      rfl
    change j < (hashBytes (dataOf m0)).length at hj
    show st.data.dmem.get? (oAt m0 + BitVec.ofNat 64 j) = some (hashBytes (dataOf m0))[j]
    rw [getElem_eq_getD _ hj]
    have hj32 : j < 32 := hlen ▸ hj
    rw [hm'.mem 1 (oAt m0) 32 rfl j hj32]
    unfold memByte
    rw [hlo j hj32]
    simp only [Sym.eval]
    rw [byteOf_load (by omega) (by omega), hbF, Env.ofMachine_mem0,
      show 8 * (j / 8) + j % 8 = j by omega]
    have hget := congrArg (·.getD j 0) hC.state
    simp only at hget
    rw [getD_bytesOf _ _ (by omega)] at hget
    rw [hget, hshort, Native.Keccak.Proof.getD_take, ite_pos' hj32]
  · -- Memory outside the output and the stack.
    intro p hp
    have hu : hashStack = 592 := rfl
    change ¬(InRange (oAt m0) 32 p ∨ InRange (stackBelow m0 hashStack) hashStack p) at hp
    rw [hu] at hp
    have ho := inRange_iff (a := p) g.o
    have hst := inRange_iff (a := p) (x := stackBelow m0 hashStack) (n := 592)
      (by rw [hsb]; have := (spAt m0).isLt; omega)
    rw [hsb] at hst
    rw [hmem' p fun h => hp (Or.inl (ho.mpr h)), outside_same g hpro hfr fun h => hp (Or.inr
      (hst.mpr (by omega)))]
  · -- The registers kept.
    refine ⟨fun r hr => ?_, ?_, fun p hp => ?_⟩
    · cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
      · exact hreg (392, .X19) (by simp [slots])
      · exact hreg (384, .X20) (by simp [slots])
      · exact hreg (376, .X21) (by simp [slots])
      · exact hreg (368, .X22) (by simp [slots])
      · exact (Match.reg_atom hm' rfl).trans (hfr.saved .X23 (by simp))
      · exact (Match.reg_atom hm' rfl).trans (hfr.saved .X24 (by simp))
      · exact (Match.reg_atom hm' rfl).trans (hfr.saved .X25 (by simp))
      · exact (Match.reg_atom hm' rfl).trans (hfr.saved .X26 (by simp))
      · exact (Match.reg_atom hm' rfl).trans (hfr.saved .X27 (by simp))
      · exact hreg (352, .X28) (by simp [slots])
      · exact hreg (336, .X29) (by simp [slots])
    · apply UInt64.toBitVec_inj.mp
      rw [hm'.sp]
      simp only [Sym.eval, hbF]
      exact BitVec.sub_add_cancel _ _
    · by_cases hpo : (oAt m0).toNat ≤ p.toNat ∧ p.toNat < (oAt m0).toNat + 32
      · exact hm'.kept hwf p (hfr.kept p hp)
      · rw [hmem' p hpo]
        exact hfr.kept p hp

end

end NativeRustcArm.Hasher.Hash
