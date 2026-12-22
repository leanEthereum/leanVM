module

public import NativeRustcArm.WotsLeaf.Frame
public import NativeRustcArm.WotsLeaf.EpiExec
public import NativeRustcArm.WotsLeaf.Places
public import NativeRustcArm.WotsLeaf.Sum

/-!
# The exits

`epilogue` (`b33`): the callee-saved registers and the return address are loaded from the frame's
slots and the function returns. `exit_none` (`b32`): the tag `0` is written at the output.
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustc NativeRustcArm.Sym NativeRustcArm.Hasher NativeRustcArm.Sphincs.WotsLeaf

@[expose] public section

/-- The environment's regions of the exits and of the output's writes: the frame and the output. -/
def regsO (m0 : MachineData) : List (BitVec 64 × Nat) := [(frA m0, 2336), (outA m0, 61)]

end

public section

variable [Labels]

omit [Labels] in
theorem baseO0 (m m0 : MachineData) : (Env.ofMachine m (regsO m0)).base 0 = frA m0 :=
  Env.base_ofMachine m _ _ rfl
omit [Labels] in
theorem baseO1 (m m0 : MachineData) : (Env.ofMachine m (regsO m0)).base 1 = outA m0 :=
  Env.base_ofMachine m _ _ rfl

theorem wfO {m0 m : MachineData} (hpre : WotsLeafPre m0) (hk : Kept m0.dmem m.dmem) :
    (Env.ofMachine m (regsO m0)).WF := by
  have g := geo_of hpre
  have hf := frA_toNat g
  have hs := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  have hom : Mapped m0.dmem m0.regs.X0.toBitVec 61 := hpre.2.2.1
  have hon : NoWrap m0.regs.X0.toBitVec 61 := hpre.2.2.2.1
  have hos := g.os
  refine Env.wf_of ⟨⟨fun i hi ↦ hk _ (mapped_frame0 hpre i hi), ?_⟩,
    ⟨fun i hi ↦ hk _ (hom i hi), hon⟩, trivial⟩ ?_
  · show (frA m0).toNat + 2336 ≤ 2 ^ 64
    omega
  · simp only [Env.ofMachine_regions, regsO, List.pairwise_cons, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq, List.Pairwise.nil, and_true]
    refine ⟨?_, fun _ h ↦ h.elim⟩
    unfold Apart
    dsimp only [outA]
    omega

end

public section

theorem slot_of (r : XReg) (hr : calleeSaved r = true) : ∃ p ∈ slotList, p.2 = r := by
  cases r <;> first | exact absurd hr (by native_decide) | native_decide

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
      ⟨m, Host.addrOf (k + b33Offset)⟩ := by
  have g := geo_of hpre
  have hf := frA_toNat g
  have hs := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  have hwf := wfF hpre hk
  have hm : Match (Env.ofMachine m (regsF m0)) s33 m := by
    refine match_ofMachine ⟨rfl, fun _ ↦ ?_, trivial⟩ ?_ trivial trivial trivial trivial
    · show (frA m0).toNat % 16 = 0
      have := g.al
      omega
    · show m.regs.SP.toBitVec = (Env.ofMachine m (regsF m0)).base 0 + BitVec.ofInt 64 0
      rw [baseF, hsp]; simp
  refine exec_then (hb33 hp) run_b33 hwf hm fun st hm' hpc ↦ ?_
  have hr := b33_regs
  have hmem := b33_mem
  rw [after_eq run_b33] at hr hmem
  have hreg : ∀ p ∈ slotList, (st.data.regs.getXReg p.2).toBitVec = (m0.regs.getXReg p.2).toBitVec := by
    intro p hp'
    rw [hm'.regs p.2 _ (hr.1 p hp')]
    show (Env.ofMachine m (regsF m0)).load 0 p.1 8 = _
    exact load_wordB (baseF m m0) (hsl p hp')
  have hdm := hm'.dmem_eq hwf hmem
  refine .done _ ⟨?_, hdm, ?_, ?_, ?_⟩
  · simp only [Sym.PcOk] at hpc
    rw [hpc]
    have := hreg (2248, .X30) (by simp [slotList])
    show Int64.ofInt (st.data.regs.getXReg .X30).toBitVec.toInt = Int64.ofInt (m0.regs.getXReg .X30).toBitVec.toInt
    rw [this]
  · intro r hr'
    have h := slot_of r hr'
    obtain ⟨p, hp', rfl⟩ := h
    exact UInt64.toBitVec_inj.mp (hreg p hp')
  · apply UInt64.toBitVec_inj.mp
    rw [hm'.sp, hr.2]
    show (Env.ofMachine m (regsF m0)).base 0 + BitVec.ofInt 64 2336 = _
    rw [baseF, frA, sp0]
    show _ - 2336#64 + 2336#64 = _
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
  have hb1 : (Env.ofMachine m (regsO m0)).regions[1]? = some (outA m0, 61) := rfl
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
      ⟨m, Host.addrOf (k + b32Offset)⟩ := by
  have g := geo_of hpre
  have hf := frA_toNat g
  have hs := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  have hwf := wfO hpre hE.kept
  have hm : Match (Env.ofMachine m (regsO m0)) s32 m := by
    refine match_ofMachine ⟨rfl, fun _ ↦ ?_, rfl, fun h ↦ Bool.noConfusion h, trivial⟩ ?_ trivial
      trivial trivial ⟨?_, trivial⟩
    · show (frA m0).toNat % 16 = 0
      have := g.al
      omega
    · show m.regs.SP.toBitVec = (Env.ofMachine m (regsO m0)).base 0 + BitVec.ofInt 64 0
      rw [baseO0, hE.sp]; simp
    · show (Env.ofMachine m (regsO m0)).load 0 96 8 =
        (Env.ofMachine m (regsO m0)).base 1 + BitVec.ofInt 64 0
      rw [load_wordB (baseO0 m m0) hE.c96, baseO1]; simp
  refine exec_then (hb32 hp) run_b32 hwf hm fun st hm1 hpc ↦ ?_
  have hmem := b32_mem
  have hsp := b32_sp
  rw [after_eq run_b32] at hmem hsp
  have hcov := b32_cov
  rw [after_eq run_b32] at hcov
  have hb1 : (Env.ofMachine m (regsO m0)).regions[1]? = some (outA m0, 61) := rfl
  have hwo : ∀ {a : BitVec 64}, Written (Env.ofMachine m (regsO m0)) _ a → a = outA m0 :=
    fun h ↦ written_out hmem h
  have hfo : ∀ i, i < 2336 → frA m0 + BitVec.ofNat 64 i ≠ outA m0 := by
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
    have := bytesAt_write_val hm1 hb1 (by native_decide) hcov
    simp only [List.range_one, List.map_cons, List.map_nil] at this
    rw [show outA m0 + BitVec.ofNat 64 0 = outA m0 by simp] at this
    exact (show byteOf (Sym.eval (Env.ofMachine m (regsO m0)) (.lit 0)) 0 = 0 by
      show byteOf (BitVec.ofNat 64 0) 0 = 0
      native_decide) ▸ this
  have hs2 : SameOutside m.dmem st.data.dmem (InRange (outA m0) 61) := fun q hq ↦
    hm1.get?_mem0 hwf fun hw ↦ hq (by
      have := hwo hw
      subst this
      unfold InRange
      rw [BitVec.sub_self]
      native_decide)
  have hk1 : Kept m0.dmem st.data.dmem := fun q hq ↦ hm1.kept hwf q (hE.kept q hq)
  have hsame : SameOutside m0.dmem st.data.dmem (ChgW m0) :=
    same_chg hE.same hs2 (fun p hp' ↦ Or.inl hp')
  obtain ⟨d1, pc1⟩ := st
  subst hpc
  rw [show k + b32Offset + b32.length = k + b33Offset by rw [Nat.add_assoc, b32_next]]
  refine Eventually.mono (epilogue hp hpre (by rw [hm1.sp, hsp]; show (Env.ofMachine m (regsO m0)).base 0 + BitVec.ofInt 64 0 = _; rw [baseO0]; simp)
    hsl' hk1) fun st' ⟨hpc', hdm, hS⟩ ↦ ⟨hpc', ?_, ?_, hS⟩
  · rw [hdm]; exact hout
  · rw [hdm]; exact hsame

omit [Host] in
/-- The postcondition when there is no codeword. -/
theorem post_none {m0 m' : MachineData} (hcw : Sphincs.codeword (encOf m0) = none)
    (hb : BytesAt m'.dmem (outA m0) [0]) (hs : SameOutside m0.dmem m'.dmem (ChgW m0))
    (hS : Saved m0 m') : WotsLeafPost m0 m' := by
  have hw : Sphincs.wotsLeaf (bytesOf m0.dmem m0.regs.X1.toBitVec 20) (keyOfMem m0.dmem m0.regs.X2.toBitVec)
      (bytesOf m0.dmem m0.regs.X3.toBitVec 20) (UInt32.ofNat m0.regs.X4.toNat)
      (digestsOfMem m0.dmem m0.regs.X5.toBitVec 40) = none := by
    simp only [encOf, seedA, keyA, msgA] at hcw
    simp only [Sphincs.wotsLeaf, Sphincs.encode, hcw, Option.map_none]
  unfold WotsLeafPost
  rw [hw]
  exact ⟨hb, hs, hS⟩

omit [Host] in
/-- The postcondition with a leaf. -/
theorem post_some {m0 m' : MachineData} {x leaf : List UInt8}
    (hw : Sphincs.wotsLeaf (bytesOf m0.dmem m0.regs.X1.toBitVec 20) (keyOfMem m0.dmem m0.regs.X2.toBitVec)
      (bytesOf m0.dmem m0.regs.X3.toBitVec 20) (UInt32.ofNat m0.regs.X4.toNat)
      (digestsOfMem m0.dmem m0.regs.X5.toBitVec 40) = some (x, leaf))
    (hb : BytesAt m'.dmem (outA m0) (1 :: (x ++ leaf))) (hs : SameOutside m0.dmem m'.dmem (ChgW m0))
    (hS : Saved m0 m') : WotsLeafPost m0 m' := by
  unfold WotsLeafPost
  rw [hw]
  exact ⟨hb, hs, hS⟩

end

end NativeRustcArm.WotsLeaf
