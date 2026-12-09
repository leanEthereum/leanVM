module

public import NativeRustcArm.WotsLeaf.Frame
public import NativeRustcArm.WotsLeaf.EpiExec
public import NativeRustcArm.WotsLeaf.Places
public import NativeRustcArm.WotsLeaf.Sum
public import NativeRustcArm.WotsLeaf.Leaf5

/-!
# The exits

`epilogue` (`b35`): the callee-saved registers and the return address are loaded from the frame's
slots and the function returns. `exit_none` (`b34`): the tag `0` is written at the output.
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustc NativeRustcArm.Sym NativeRustcArm.Hasher NativeRustcArm.Sphincs.WotsLeaf

public section

theorem slot_of (r : XReg) (hr : calleeSaved r = true) : ∃ p ∈ slotList, p.2 = r := by
  cases r <;> first | exact absurd hr (by decide) | decide

variable [Host] {k : Nat}

/-- **The epilogue**: returns to the caller with its callee-saved registers and SP, memory
unchanged. -/
theorem epilogue (hp : Placed code k) {m0 m : MachineData} (hpre : WotsLeafPre m0)
    (hsp : m.regs.SP.toBitVec = frA m0)
    (hsl : ∀ p ∈ slotList, BytesAt m.dmem (frA m0 + BitVec.ofNat 64 p.1)
      (wordB (m0.regs.getXReg p.2).toBitVec))
    (hk : Kept m0.dmem m.dmem) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = retOf m0 ∧ st.data.dmem = m.dmem ∧ Saved m0 st.data)
      ⟨m, Host.addrOf (k + b35Offset)⟩ := by
  have g := geo_of hpre
  have hf := frA_toNat g
  have hs := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  have hwf := wfF hpre hk
  have hm : Match (Env.ofMachine m (regsF m0)) s35 m := by
    refine match_ofMachine ⟨rfl, fun _ ↦ ?_, trivial⟩ ?_ trivial trivial trivial trivial
    · show (frA m0).toNat % 16 = 0
      have := g.al
      omega
    · show m.regs.SP.toBitVec = (Env.ofMachine m (regsF m0)).base 0 + BitVec.ofInt 64 0
      rw [baseF, hsp]; simp
  refine exec_then (hb35 hp) run_b35 hwf hm fun st hm' hpc ↦ ?_
  have hr := b35_regs
  have hmem := b35_mem
  rw [after_eq run_b35] at hr hmem
  have hreg : ∀ p ∈ slotList, (st.data.regs.getXReg p.2).toBitVec = (m0.regs.getXReg p.2).toBitVec := by
    intro p hp'
    rw [hm'.regs p.2 _ (hr.1 p hp')]
    show (Env.ofMachine m (regsF m0)).load 0 p.1 8 = _
    exact load_wordB (baseF m m0) (hsl p hp')
  have hdm := hm'.dmem_eq hwf hmem
  refine .done _ ⟨?_, hdm, ?_, ?_, ?_⟩
  · simp only [Sym.PcOk] at hpc
    rw [hpc]
    have := hreg (3560, .X30) (by simp [slotList])
    show Int64.ofInt (st.data.regs.getXReg .X30).toBitVec.toInt = Int64.ofInt (m0.regs.getXReg .X30).toBitVec.toInt
    rw [this]
  · intro r hr'
    have h := slot_of r hr'
    obtain ⟨p, hp', rfl⟩ := h
    exact UInt64.toBitVec_inj.mp (hreg p hp')
  · apply UInt64.toBitVec_inj.mp
    rw [hm'.sp, hr.2]
    show (Env.ofMachine m (regsF m0)).base 0 + BitVec.ofInt 64 3648 = _
    rw [baseF, frA, sp0]
    show _ - 3648#64 + 3648#64 = _
    exact BitVec.sub_add_cancel _ _
  · rw [hdm]; exact hk

omit [Host] in
theorem written_out [Labels] {m m0 : MachineData} {S : SState} {a : BitVec 64}
    (hS : S.mem = [⟨1, 0, 1, .lit 0⟩]) (h : Written (Env.ofMachine m (regsO m0)) S a) :
    a = outA m0 := by
  obtain ⟨w, hw, b, sz, hb, h1, h2⟩ := h
  rw [hS] at hw
  simp only [List.mem_singleton] at hw
  subst hw
  have hb1 : (Env.ofMachine m (regsO m0)).regions[1]? = some (outA m0, 91) := rfl
  have := Option.some.inj (hb.symm.trans hb1)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
  dsimp only at h1 h2
  apply BitVec.eq_of_toNat_eq
  omega

/-- **The `None` exit**: the tag `0` at the output, then the epilogue. -/
theorem exit_none (hp : Placed code k) {m0 m : MachineData} (hpre : WotsLeafPre m0) (hE : Ep m0 m) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = retOf m0 ∧ BytesAt st.data.dmem (outA m0) [0] ∧
        SameOutside m0.dmem st.data.dmem (ChgW m0) ∧ Saved m0 st.data)
      ⟨m, Host.addrOf (k + b34Offset)⟩ := by
  have g := geo_of hpre
  have hf := frA_toNat g
  have hs := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  have hwf := wfO hpre hE.kept
  have hm : Match (Env.ofMachine m (regsO m0)) s34 m := by
    refine match_ofMachine ⟨rfl, fun _ ↦ ?_, rfl, fun h ↦ Bool.noConfusion h, trivial⟩ ?_ trivial
      trivial trivial ⟨?_, trivial⟩
    · show (frA m0).toNat % 16 = 0
      have := g.al
      omega
    · show m.regs.SP.toBitVec = (Env.ofMachine m (regsO m0)).base 0 + BitVec.ofInt 64 0
      rw [baseO0, hE.sp]; simp
    · show (Env.ofMachine m (regsO m0)).load 0 384 8 =
        (Env.ofMachine m (regsO m0)).base 1 + BitVec.ofInt 64 0
      rw [load_wordB (baseO0 m m0) hE.c384, baseO1]; simp
  refine exec_then (hb34 hp) run_b34 hwf hm fun st hm1 hpc ↦ ?_
  have hmem := b34_mem
  have hsp := b34_sp
  rw [after_eq run_b34] at hmem hsp
  have hcov := b34_cov
  rw [after_eq run_b34] at hcov
  have hb1 : (Env.ofMachine m (regsO m0)).regions[1]? = some (outA m0, 91) := rfl
  have hwo : ∀ {a : BitVec 64}, Written (Env.ofMachine m (regsO m0)) _ a → a = outA m0 :=
    fun h ↦ written_out hmem h
  have hfo : ∀ i, i < 3648 → frA m0 + BitVec.ofNat 64 i ≠ outA m0 := by
    intro i hi h
    have := congrArg BitVec.toNat h
    rw [toNat_add_ofNat' (by omega), hf] at this
    have hos := g.os
    have e0 : (outA m0).toNat = m0.regs.X0.toBitVec.toNat := rfl
    omega
  have hsl' : ∀ p ∈ slotList, BytesAt st.data.dmem (frA m0 + BitVec.ofNat 64 p.1)
      (wordB (m0.regs.getXReg p.2).toBitVec) := by
    intro p hp' i hi
    have h1 := slot_ge p hp'
    have hl8 : (wordB (m0.regs.getXReg p.2).toBitVec).length = 8 := by simp [wordB]
    rw [hl8] at hi
    have := hE.slots p hp' i (by rw [hl8]; exact hi)
    rw [addr_add_add] at this ⊢
    rw [hm1.get?_mem0 hwf (fun h ↦ hfo (p.1 + i) (by omega) (hwo h))]
    exact this
  have hout : BytesAt st.data.dmem (outA m0) [0] := by
    have := bytesAt_write_val hm1 hb1 (by decide) hcov
    simp only [List.range_one, List.map_cons, List.map_nil] at this
    rw [show outA m0 + BitVec.ofNat 64 0 = outA m0 by simp] at this
    exact (show byteOf (Sym.eval (Env.ofMachine m (regsO m0)) (.lit 0)) 0 = 0 by
      show byteOf (BitVec.ofNat 64 0) 0 = 0
      decide) ▸ this
  have hs2 : SameOutside m.dmem st.data.dmem (InRange (outA m0) 91) := fun q hq ↦
    hm1.get?_mem0 hwf fun hw ↦ hq (by
      have := hwo hw
      subst this
      unfold InRange
      rw [BitVec.sub_self]
      decide)
  have hk1 : Kept m0.dmem st.data.dmem := fun q hq ↦ hm1.kept hwf q (hE.kept q hq)
  have hsame : SameOutside m0.dmem st.data.dmem (ChgW m0) :=
    same_chg hE.same hs2 (fun p hp' ↦ Or.inl hp')
  obtain ⟨d1, pc1⟩ := st
  subst hpc
  rw [show k + b34Offset + b34.length = k + b35Offset by rw [Nat.add_assoc, b34_next]]
  refine Eventually.mono (epilogue hp hpre (by rw [hm1.sp, hsp]; show (Env.ofMachine m (regsO m0)).base 0 + BitVec.ofInt 64 0 = _; rw [baseO0]; simp)
    hsl' hk1) fun st' ⟨hpc', hdm, hS⟩ ↦ ⟨hpc', ?_, ?_, hS⟩
  · rw [hdm]; exact hout
  · rw [hdm]; exact hsame

omit [Host] in
/-- The postcondition when there is no codeword. -/
theorem post_none {m0 m' : MachineData} (hcw : Sphincs.codeword (encOf m0) = none)
    (hb : BytesAt m'.dmem (outA m0) [0]) (hs : SameOutside m0.dmem m'.dmem (ChgW m0))
    (hS : Saved m0 m') : WotsLeafPost m0 m' := by
  have hw : Sphincs.wotsLeaf (bytesOf m0.dmem m0.regs.X1.toBitVec 18) (keyOfMem m0.dmem m0.regs.X2.toBitVec)
      (bytesOf m0.dmem m0.regs.X3.toBitVec 18) (UInt32.ofNat m0.regs.X4.toNat)
      (digestsOfMem m0.dmem m0.regs.X5.toBitVec 72) = none := by
    simp only [encOf, seedA, keyA, msgA] at hcw
    simp only [Sphincs.wotsLeaf, Sphincs.encode, hcw, Option.map_none]
  unfold WotsLeafPost
  rw [hw]
  exact ⟨hb, hs, hS⟩

omit [Host] in
/-- The postcondition with a leaf. -/
theorem post_some {m0 m' : MachineData} {x leaf : List UInt8}
    (hw : Sphincs.wotsLeaf (bytesOf m0.dmem m0.regs.X1.toBitVec 18) (keyOfMem m0.dmem m0.regs.X2.toBitVec)
      (bytesOf m0.dmem m0.regs.X3.toBitVec 18) (UInt32.ofNat m0.regs.X4.toNat)
      (digestsOfMem m0.dmem m0.regs.X5.toBitVec 72) = some (x, leaf))
    (hb : BytesAt m'.dmem (outA m0) (1 :: (x ++ leaf))) (hs : SameOutside m0.dmem m'.dmem (ChgW m0))
    (hS : Saved m0 m') : WotsLeafPost m0 m' := by
  unfold WotsLeafPost
  rw [hw]
  exact ⟨hb, hs, hS⟩

end

end NativeRustcArm.WotsLeaf
