module

public import NativeRustcArm.WotsLeaf.ChainStep3
public import NativeRustcArm.WotsLeaf.ChainStepExec4

/-!
# The hash step: the final block (AArch64)

`b29` and `b30` zero the 136-byte block at `F + 3408` and copy the buffer's 58 bytes into it
through `memcpy` (`seg5`).
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustc NativeRustcArm.Sym NativeRustcArm.Hasher NativeRustcArm.Sphincs.WotsLeaf

@[expose] public section

/-- Before the final absorb: the state copy of zeros at `F + 3208`, the block at `F + 3408`. -/
structure HF (m0 mc m : MachineData) (j : Nat) (buf : List UInt8) : Prop where
  g : SG m0 mc m j
  st : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 3208) (List.replicate 200 0)
  kb : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 3408) (buf ++ List.replicate 78 0)

end

public section

variable [Host] {k : Nat}

theorem seg5 (hp : Placed code k) (hc : Callees) {m0 mc m : MachineData} {j : Nat} {buf : List UInt8}
    (hpre : WotsLeafPre m0) (hH : HK m0 mc m j buf) (hbl : buf.length = 58)
    (hx25 : (m.regs.getXReg .X25).toBitVec = BitVec.ofNat 64 58) {R : MachineState → Prop}
    (cont : ∀ m', HF m0 mc m' j buf → (m'.regs.getXReg .X25).toBitVec = BitVec.ofNat 64 58 →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k + b31Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b29Offset)⟩ := by
  have g := geo_of hpre
  have hf := frA_toNat g
  have hs := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  have hFn : (frA m0).toNat + 3648 ≤ 2 ^ 64 := by omega
  have hG := hH.g
  have hwf := wfStep hpre hG.kept
  have hf' : ∀ n : Nat, (Env.ofMachine m (regsStep m0)).base 0 + BitVec.ofInt 64 (n : Int) =
      frA m0 + BitVec.ofNat 64 n := fun n ↦ by rw [baseStep0, BitVec.ofInt_natCast]
  have hb : (Env.ofMachine m (regsStep m0)).regions[0]? = some (frA m0, 3648) := rfl
  have hm : Match (Env.ofMachine m (regsStep m0)) s29 m :=
    matchS hpre hG (extra := [(.X25, .lit 58)]) ⟨hx25, trivial⟩
  refine exec_then (hb29 hp) run_b29 hwf hm fun st1 hm1 hpc1 ↦ ?_
  have hm1' : Match (Env.ofMachine m (regsStep m0)) (after b29 s29) st1.data := by
    rw [after_eq run_b29]; exact hm1
  have hpc1' : st1.pc = Host.addrOf (k + b30Offset) := by
    simp only [PcOk, SBool.eval, Bool.false_eq_true, ↓reduceIte] at hpc1
    rw [hpc1, Nat.add_assoc, b29_next]
  refine exec_at (hb30 hp) run_b30 hwf hpc1' hm1' fun st2 hm2 hpc2 ↦ ?_
  have hm2' : Match (Env.ofMachine m (regsStep m0)) s30 st2.data := by
    show Match _ (after b30 _) _
    rw [after_eq run_b30]; exact hm2
  obtain ⟨r0, r1, r2, r25⟩ := b30_regs
  have hx0 : st2.data.regs.X0.toBitVec = frA m0 + BitVec.ofNat 64 3408 := by
    show (st2.data.regs.getXReg .X0).toBitVec = _
    rw [hm2'.regs .X0 _ r0]; exact hf' 3408
  have hx1 : st2.data.regs.X1.toBitVec = frA m0 + BitVec.ofNat 64 704 := by
    show (st2.data.regs.getXReg .X1).toBitVec = _
    rw [hm2'.regs .X1 _ r1]; exact hf' 704
  have hx2 : st2.data.regs.X2.toNat = 58 := by
    have := congrArg BitVec.toNat (hm2'.regs .X2 _ r2)
    exact this
  have hr25 : (st2.data.regs.getXReg .X25).toBitVec = BitVec.ofNat 64 58 := by
    rw [hm2'.regs .X25 _ r25]; rfl
  have hkst : Kept m0.dmem st2.data.dmem := fun p hp ↦ hm2.kept hwf p (hG.kept p hp)
  have hsm : SameOutside m.dmem st2.data.dmem (ChgS m0) := same_mono (hm2'.sameOutside hwf)
    (fun p hp hw ↦ hp (writtenS hpre (fun w hw ↦ by
      have := b30_mem w hw
      omega) hw))
  have hsm' : SameOutside m.dmem st2.data.dmem (InRange (frA m0 + BitVec.ofNat 64 3408) 136) :=
    same_mono (hm2'.sameOutside hwf) (fun p hp hw ↦ hp (writtenR hpre (o := 3408) (n := 136)
      (by omega) (fun w hw ↦ by
        have := b30_mem w hw
        omega) hw))
  have hSG : SG m0 mc st2.data j :=
    sg_of_match hm2' b30_keeps (by rw [hm2'.regs .X28 _ rfl]; exact hG.x28) hG.x19 (same_trans hG.same hsm fun _ h ↦ h) hkst
      (fun p hp ↦ hm2'.kept hwf p (hG.keptc p hp))
  have hzK := bytesAt_zeros hm2' hb (by decide) b30_zeros
  have hbuf2 := keepF hFn (o := 3408) (n := 136) (by omega) (by omega) (by omega) hsm' hH.buf
  have hst2 := keepF hFn (o := 3408) (n := 136) (by omega) (by rw [List.length_replicate]; omega)
    (by rw [List.length_replicate]; omega) hsm' hH.st
  have hpre2 := memcpyPre_frame hpre hkst hx0 hx1 hx2 (d := 3408) (s := 704) (n := 58) (by omega) (by omega)
    (by omega)
  refine call_then hpc2 hc.1 hpre2 fun st3 hpc3 hpost ↦ ?_
  obtain ⟨hcp, hsame3, hsaved⟩ := memcpy_post_frame hx0 hx1 hx2 hpost
  obtain ⟨d3, pc3⟩ := st3
  have hpc3' : pc3 = Host.addrOf (k + b31Offset) := by
    have h : pc3 = Host.addrOf (k + b30Offset + b30.length) := hpc3
    rw [h, Nat.add_assoc, b30_next]
  subst hpc3'
  have hTb : bytesOf st2.data.dmem (frA m0 + BitVec.ofNat 64 704) 58 = buf := by
    have := bytesOf_of_bytesAt hbuf2
    rwa [hbl] at this
  rw [hTb] at hcp
  have hz78 : BytesAt st2.data.dmem (frA m0 + BitVec.ofNat 64 3466) (List.replicate 78 0) := by
    have := BytesAt.sliceF hzK 58 78
    rwa [show ((List.replicate 136 (0 : UInt8)).drop 58).take 78 = List.replicate 78 0 by
      simp] at this
  refine cont d3 ⟨hSG.call hsame3 (fun p hr ↦ Or.inr (Or.inl
    (inRange_sub hFn (o := 3128) (n := 424) (by omega) ⟨by omega, by omega⟩ hr))) hsaved, ?_, ?_⟩ ?_
  · exact keepF hFn (by omega) (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; omega) hsame3 hst2
  · refine BytesAt.cat' hcp (keepF hFn (by omega) (by rw [List.length_replicate]; omega)
      (by rw [List.length_replicate]; omega) hsame3 hz78) (by omega)
  · rw [hsaved.1 .X25 rfl]; exact hr25

end

end NativeRustcArm.WotsLeaf
