module

public import NativeRustcArm.WotsLeaf.ChainStep3
public import NativeRustcArm.WotsLeaf.ChainStepExec4

/-!
# The hash step: the final block (AArch64)

`b27` and `b28` zero the 136-byte block at `F + 1792` and copy the buffer's 58 bytes into it
through `memcpy` (`seg5`).
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustc NativeRustcArm.Sym NativeRustcArm.Hasher NativeRustcArm.Sphincs.WotsLeaf

@[expose] public section

/-- Before the final absorb: the state copy of zeros at `F + 1592`, the block at `F + 1792`. -/
structure HF (m0 mc m : MachineData) (j : Nat) (buf : List UInt8) : Prop where
  g : SG m0 mc m j
  st : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 1592) (List.replicate 200 0)
  kb : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 1792) (buf ++ List.replicate 78 0)

end

public section

variable [Host] {k : Nat}

theorem seg5 (hp : Placed code k) (hc : Callees) {m0 mc m : MachineData} {j : Nat} {buf : List UInt8}
    (hpre : WotsLeafPre m0) (hH : HK m0 mc m j buf) (hbl : buf.length = 58)
    (hx24 : (m.regs.getXReg .X24).toBitVec = BitVec.ofNat 64 58) {R : MachineState → Prop}
    (cont : ∀ m', HF m0 mc m' j buf → (m'.regs.getXReg .X24).toBitVec = BitVec.ofNat 64 58 →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k + b29Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b27Offset)⟩ := by
  have g := geo_of hpre
  have hf := frA_toNat g
  have hs := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  have hFn : (frA m0).toNat + 2032 ≤ 2 ^ 64 := by omega
  have hG := hH.g
  have hwf := wfStep hpre hG.kept
  have hf' : ∀ n : Nat, (Env.ofMachine m (regsStep m0)).base 0 + BitVec.ofInt 64 (n : Int) =
      frA m0 + BitVec.ofNat 64 n := fun n ↦ by rw [baseStep0, BitVec.ofInt_natCast]
  have hb : (Env.ofMachine m (regsStep m0)).regions[0]? = some (frA m0, 2032) := rfl
  have hm : Match (Env.ofMachine m (regsStep m0)) s27 m :=
    matchS hpre hG (extra := [(.X24, .lit 58)]) ⟨hx24, trivial⟩
  refine exec_then (hb27 hp) run_b27 hwf hm fun st1 hm1 hpc1 ↦ ?_
  have hm1' : Match (Env.ofMachine m (regsStep m0)) (after b27 s27) st1.data := by
    rw [after_eq run_b27]; exact hm1
  have hpc1' : st1.pc = Host.addrOf (k + b28Offset) := by
    simp only [PcOk, SBool.eval, Bool.false_eq_true, ↓reduceIte] at hpc1
    rw [hpc1, Nat.add_assoc, b27_next]
  refine exec_at (hb28 hp) run_b28 hwf hpc1' hm1' fun st2 hm2 hpc2 ↦ ?_
  have hm2' : Match (Env.ofMachine m (regsStep m0)) s28 st2.data := by
    show Match _ (after b28 _) _
    rw [after_eq run_b28]; exact hm2
  obtain ⟨r0, r1, r2, r24⟩ := b28_regs
  have hx0 : st2.data.regs.X0.toBitVec = frA m0 + BitVec.ofNat 64 1792 := by
    show (st2.data.regs.getXReg .X0).toBitVec = _
    rw [hm2'.regs .X0 _ r0]; exact hf' 1792
  have hx1 : st2.data.regs.X1.toBitVec = frA m0 + BitVec.ofNat 64 384 := by
    show (st2.data.regs.getXReg .X1).toBitVec = _
    rw [hm2'.regs .X1 _ r1]; exact hf' 384
  have hx2 : st2.data.regs.X2.toNat = 58 := by
    have := congrArg BitVec.toNat (hm2'.regs .X2 _ r2)
    exact this
  have hr24 : (st2.data.regs.getXReg .X24).toBitVec = BitVec.ofNat 64 58 := by
    rw [hm2'.regs .X24 _ r24]; rfl
  have hkst : Kept m0.dmem st2.data.dmem := fun p hp ↦ hm2.kept hwf p (hG.kept p hp)
  have hsm : SameOutside m.dmem st2.data.dmem (ChgS m0) := same_mono (hm2'.sameOutside hwf)
    (fun p hp hw ↦ hp (writtenS hpre (fun w hw ↦ by
      have := b28_mem w hw
      omega) hw))
  have hsm' : SameOutside m.dmem st2.data.dmem (InRange (frA m0 + BitVec.ofNat 64 1792) 136) :=
    same_mono (hm2'.sameOutside hwf) (fun p hp hw ↦ hp (writtenR hpre (o := 1792) (n := 136)
      (by omega) (fun w hw ↦ by
        have := b28_mem w hw
        omega) hw))
  have hc136 : BytesAt st2.data.dmem (frA m0 + BitVec.ofNat 64 136) (wordB (seedA m0)) :=
    keepS g (by simp [wordB]) (Or.inl (by simp [wordB])) (Or.inl (by simp [wordB])) hsm hG.c136
  have hSG : SG m0 mc st2.data j :=
    sg_of_match hm2' b28_keeps (by rw [hm2'.regs .X19 _ rfl]; exact hG.x19) hc136 (same_trans hG.same hsm fun _ h ↦ h) hkst
      (fun p hp ↦ hm2'.kept hwf p (hG.keptc p hp))
  have hzK := bytesAt_zeros hm2' hb (by decide) b28_zeros
  have hbuf2 := keepF hFn (o := 1792) (n := 136) (by omega) (by omega) (by omega) hsm' hH.buf
  have hst2 := keepF hFn (o := 1792) (n := 136) (by omega) (by rw [List.length_replicate]; omega)
    (by rw [List.length_replicate]; omega) hsm' hH.st
  have hpre2 := memcpyPre_frame hpre hkst hx0 hx1 hx2 (d := 1792) (s := 384) (n := 58) (by omega) (by omega)
    (by omega)
  refine call_then hpc2 hc.1 hpre2 fun st3 hpc3 hpost ↦ ?_
  obtain ⟨hcp, hsame3, hsaved⟩ := memcpy_post_frame hx0 hx1 hx2 hpost
  obtain ⟨d3, pc3⟩ := st3
  have hpc3' : pc3 = Host.addrOf (k + b29Offset) := by
    have h : pc3 = Host.addrOf (k + b28Offset + b28.length) := hpc3
    rw [h, Nat.add_assoc, b28_next]
  subst hpc3'
  have hTb : bytesOf st2.data.dmem (frA m0 + BitVec.ofNat 64 384) 58 = buf := by
    have := bytesOf_of_bytesAt hbuf2
    rwa [hbl] at this
  rw [hTb] at hcp
  have hz78 : BytesAt st2.data.dmem (frA m0 + BitVec.ofNat 64 1850) (List.replicate 78 0) := by
    have := BytesAt.sliceF hzK 58 78
    rwa [show ((List.replicate 136 (0 : UInt8)).drop 58).take 78 = List.replicate 78 0 by
      simp] at this
  refine cont d3 ⟨hSG.call g hsame3 (fun p hr ↦ Or.inr (Or.inl
    (inRange_sub hFn (o := 1512) (n := 416) (by omega) ⟨by omega, by omega⟩ hr))) hsaved, ?_, ?_⟩ ?_
  · exact keepF hFn (by omega) (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; omega) hsame3 hst2
  · refine BytesAt.cat' hcp (keepF hFn (by omega) (by rw [List.length_replicate]; omega)
      (by rw [List.length_replicate]; omega) hsame3 hz78) (by omega)
  · rw [hsaved.1 .X24 rfl]; exact hr24

end

end NativeRustcArm.WotsLeaf
