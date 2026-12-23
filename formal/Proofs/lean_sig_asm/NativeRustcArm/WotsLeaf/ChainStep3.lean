module

public import NativeRustcArm.WotsLeaf.ChainStep2
public import NativeRustcArm.WotsLeaf.ChainStepExec3

/-!
# The hash step: the value into the buffer, the state copy (AArch64)

`b15` to `b22` append the value to the buffer through `memcpy` and set the length cell to 42
(`seg3`); `b23`, `b19` and `b26` set it to 62 and call `memcpy` that copies the zero state to
`F + 1896` (`seg4`).
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustc NativeRustcArm.Sym NativeRustcArm.Hasher NativeRustcArm.Sphincs.WotsLeaf

public section

variable [Host] {k : Nat}

theorem seg3 (hp : Placed code k) (hc : Callees) {m0 mc m : MachineData} {j : Nat} {v buf : List UInt8}
    (hpre : WotsLeafPre m0) (hH : HS m0 mc m j v 20 buf) (hvl : v.length = 20) (hbl : buf.length = 42)
    (hx21 : (m.regs.getXReg .X21).toBitVec = BitVec.ofNat 64 22)
    (hx23 : (m.regs.getXReg .X23).toBitVec = frA m0 + BitVec.ofNat 64 1872)
    (hx24 : (m.regs.getXReg .X24).toBitVec = BitVec.ofNat 64 22)
    (hx25 : (m.regs.getXReg .X25).toBitVec = BitVec.ofNat 64 20) {R : MachineState → Prop}
    (cont : ∀ m', HS m0 mc m' j v 42 (buf ++ v) →
      (m'.regs.getXReg .X21).toBitVec = BitVec.ofNat 64 20 →
      (m'.regs.getXReg .X23).toBitVec = frA m0 + BitVec.ofNat 64 1840 →
      (m'.regs.getXReg .X24).toBitVec = BitVec.ofNat 64 20 →
      (m'.regs.getXReg .X25).toBitVec = BitVec.ofNat 64 42 →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k + b23Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b15Offset)⟩ := by
  have g := geo_of hpre
  have hf := frA_toNat g
  have hs := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  have hFn : (frA m0).toNat + 2336 ≤ 2 ^ 64 := by omega
  have hG := hH.g
  have hwf := wfStep hpre hG.kept
  have hf' : ∀ n : Nat, (Env.ofMachine m (regsStep m0)).base 0 + BitVec.ofInt 64 (n : Int) =
      frA m0 + BitVec.ofNat 64 n := fun n ↦ by rw [baseStep0, BitVec.ofInt_natCast]
  have hb : (Env.ofMachine m (regsStep m0)).regions[0]? = some (frA m0, 2336) := rfl
  have hm : Match (Env.ofMachine m (regsStep m0)) s15 m :=
    matchL hpre hG (extra := [(.X21, .lit 22), (.X23, .ptr 0 1872), (.X24, .lit 22), (.X25, .lit 20)])
      ⟨hx21, by show _ = (Env.ofMachine m (regsStep m0)).base 0 + BitVec.ofInt 64 1872; rw [baseStep0]; exact hx23,
        hx24, hx25, trivial⟩ hH.len
  refine exec_then (hb15 hp) run_b15 hwf hm fun st1 hm1 hpc1 ↦ ?_
  have hm1' : Match (Env.ofMachine m (regsStep m0)) (after b15 s15) st1.data := by
    rw [after_eq run_b15]; exact hm1
  have hpc1' : st1.pc = Host.addrOf (k + b11Offset) := by
    simp only [PcOk, SBool.eval] at hpc1
    rw [hpc1, ← b15_label.1]; exact hp.label label_8_at
  refine exec_at (hb11 hp) run_b11 hwf hpc1' hm1' fun st2 hm2 hpc2 ↦ ?_
  have hm2' : Match (Env.ofMachine m (regsStep m0)) (after b11 (after b15 s15)) st2.data := by
    rw [after_eq run_b11]; exact hm2
  have hpc2' : st2.pc = Host.addrOf (k + b18Offset) := by
    simp only [PcOk, SBool.eval] at hpc2
    rw [hpc2, ← b15_label.2.1]; exact hp.label label_13_at
  refine exec_at (hb18 hp) run_b18 hwf hpc2' hm2' fun st3 hm3 hpc3 ↦ ?_
  have hm3' : Match (Env.ofMachine m (regsStep m0)) (after b18 (after b11 (after b15 s15))) st3.data := by
    rw [after_eq run_b18]; exact hm3
  have hpc3' : st3.pc = Host.addrOf (k + b20Offset) := by
    simp only [PcOk] at hpc3
    rw [hpc3, ← b15_label.2.2.1]; exact hp.label label_15_at
  refine exec_at (hb20 hp) run_b20 hwf hpc3' hm3' fun st4 hm4 hpc4 ↦ ?_
  have hm4' : Match (Env.ofMachine m (regsStep m0)) (after b20 (after b18 (after b11 (after b15 s15)))) st4.data := by
    rw [after_eq run_b20]; exact hm4
  have hpc4' : st4.pc = Host.addrOf (k + b21Offset) := by
    simp only [PcOk, SBool.eval, Bool.false_eq_true, ↓reduceIte] at hpc4
    rw [hpc4, Nat.add_assoc, b20_next]
  refine exec_at (hb21 hp) run_b21 hwf hpc4' hm4' fun st5 hm5 hpc5 ↦ ?_
  have hm5' : Match (Env.ofMachine m (regsStep m0)) (after b21 (after b20 (after b18 (after b11 (after b15 s15))))) st5.data := by
    rw [after_eq run_b21]; exact hm5
  have hpc5' : st5.pc = Host.addrOf (k + b22Offset) := by
    simp only [PcOk, SBool.eval, Bool.false_eq_true, ↓reduceIte] at hpc5
    rw [hpc5, Nat.add_assoc, b21_next]
  refine exec_at (hb22 hp) run_b22 hwf hpc5' hm5' fun st6 hm6 hpc6 ↦ ?_
  have hm6' : Match (Env.ofMachine m (regsStep m0)) s22 st6.data := by
    show Match _ (after b22 _) _
    rw [after_eq run_b22]; exact hm6
  obtain ⟨r0, r1, r2, r21, r23, r24, r25⟩ := b22_regs
  have hx0 : st6.data.regs.X0.toBitVec = frA m0 + BitVec.ofNat 64 426 := by
    show (st6.data.regs.getXReg .X0).toBitVec = _
    rw [hm6'.regs .X0 _ r0]; exact hf' 426
  have hx1 : st6.data.regs.X1.toBitVec = frA m0 + BitVec.ofNat 64 1840 := by
    show (st6.data.regs.getXReg .X1).toBitVec = _
    rw [hm6'.regs .X1 _ r1]; exact hf' 1840
  have hx2 : st6.data.regs.X2.toNat = 20 := by
    have := congrArg BitVec.toNat (hm6'.regs .X2 _ r2)
    exact this
  have hr21 : (st6.data.regs.getXReg .X21).toBitVec = BitVec.ofNat 64 20 := by
    rw [hm6'.regs .X21 _ r21]; rfl
  have hr23 : (st6.data.regs.getXReg .X23).toBitVec = frA m0 + BitVec.ofNat 64 1840 := by
    rw [hm6'.regs .X23 _ r23]; exact hf' 1840
  have hr24 : (st6.data.regs.getXReg .X24).toBitVec = BitVec.ofNat 64 20 := by
    rw [hm6'.regs .X24 _ r24]; rfl
  have hr25 : (st6.data.regs.getXReg .X25).toBitVec = BitVec.ofNat 64 42 := by
    rw [hm6'.regs .X25 _ r25]; rfl
  have hkst : Kept m0.dmem st6.data.dmem := fun p hp ↦ hm6.kept hwf p (hG.kept p hp)
  have hsm : SameOutside m.dmem st6.data.dmem (ChgS m0) := same_mono (hm6'.sameOutside hwf)
    (fun p hp hw ↦ hp (writtenS hpre (fun w hw ↦ by
      have := b22_mem w hw
      omega) hw))
  have hsm' : SameOutside m.dmem st6.data.dmem (InRange (frA m0 + BitVec.ofNat 64 520) 8) :=
    same_mono (hm6'.sameOutside hwf) (fun p hp hw ↦ hp (writtenR hpre (o := 520) (n := 8)
      (by omega) (fun w hw ↦ by
        have := b22_mem w hw
        omega) hw))
  have hSG : SG m0 mc st6.data j :=
    sg_of_match hm6' b22_keeps (by rw [hm6'.regs .X28 _ rfl]; exact hG.x28)
      (by rw [hm6'.regs .X19 _ rfl]; exact hG.x19) (same_trans hG.same hsm fun _ h ↦ h) hkst
      (fun p hp ↦ hm6'.kept hwf p (hG.keptc p hp))
  have hlen42 : BytesAt st6.data.dmem (frA m0 + BitVec.ofNat 64 520) (lenBytes 42) :=
    bytesAt_write_lit hm6' hb (by native_decide) b22_cov
  have hz6 := keepF hFn (o := 520) (n := 8) (by omega) (by rw [List.length_replicate]; omega)
    (by rw [List.length_replicate]; omega) hsm' hH.z
  have hvc6 := keepF hFn (o := 520) (n := 8) (by omega) (by omega) (by omega) hsm' hH.vc
  have hbuf6 := keepF hFn (o := 520) (n := 8) (by omega) (by omega) (by omega) hsm' hH.buf
  have hpre6 := memcpyPre_frame hpre hkst hx0 hx1 hx2 (d := 426) (s := 1840) (n := 20) (by omega) (by omega)
    (by omega)
  refine call_then hpc6 hc.1 hpre6 fun st7 hpc7 hpost ↦ ?_
  obtain ⟨hcp, hsame7, hsaved⟩ := memcpy_post_frame hx0 hx1 hx2 hpost
  obtain ⟨d7, pc7⟩ := st7
  have hpc7' : pc7 = Host.addrOf (k + b23Offset) := by
    have h : pc7 = Host.addrOf (k + b22Offset + b22.length) := hpc7
    rw [h, Nat.add_assoc, b22_next]
  subst hpc7'
  have hVb : bytesOf st6.data.dmem (frA m0 + BitVec.ofNat 64 1840) 20 = v := by
    have := bytesOf_of_bytesAt hvc6
    rwa [hvl] at this
  rw [hVb] at hcp
  refine cont d7 ⟨hSG.call hsame7 (fun p hr ↦ Or.inl
    (inRange_sub hFn (o := 184) (n := 344) (by omega) ⟨by omega, by omega⟩ hr)) hsaved, ?_, ?_, ?_, ?_⟩
    ?_ ?_ ?_ ?_
  · exact keepF hFn (by omega) (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; omega) hsame7 hz6
  · exact keepF hFn (by omega) (by omega) (by omega) hsame7 hvc6
  · exact BytesAt.cat' (keepF hFn (by omega) (by omega) (by omega) hsame7 hbuf6) hcp (by omega)
  · exact keepF hFn (by omega) (by simp [lenBytes]) (by simp [lenBytes]) hsame7 hlen42
  · rw [hsaved.1 .X21 rfl]; exact hr21
  · rw [hsaved.1 .X23 rfl]; exact hr23
  · rw [hsaved.1 .X24 rfl]; exact hr24
  · rw [hsaved.1 .X25 rfl]; exact hr25

theorem seg4 (hp : Placed code k) (hc : Callees) {m0 mc m : MachineData} {j : Nat} {v buf : List UInt8}
    (hpre : WotsLeafPre m0) (hH : HS m0 mc m j v 42 buf) (hbl : buf.length = 62)
    (hx21 : (m.regs.getXReg .X21).toBitVec = BitVec.ofNat 64 20)
    (hx23 : (m.regs.getXReg .X23).toBitVec = frA m0 + BitVec.ofNat 64 1840)
    (hx24 : (m.regs.getXReg .X24).toBitVec = BitVec.ofNat 64 20)
    (hx25 : (m.regs.getXReg .X25).toBitVec = BitVec.ofNat 64 42) {R : MachineState → Prop}
    (cont : ∀ m', HK m0 mc m' j buf →
      (m'.regs.getXReg .X25).toBitVec = BitVec.ofNat 64 62 →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k + b27Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b23Offset)⟩ := by
  have g := geo_of hpre
  have hf := frA_toNat g
  have hs := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  have hFn : (frA m0).toNat + 2336 ≤ 2 ^ 64 := by omega
  have hG := hH.g
  have hwf := wfStep hpre hG.kept
  have hf' : ∀ n : Nat, (Env.ofMachine m (regsStep m0)).base 0 + BitVec.ofInt 64 (n : Int) =
      frA m0 + BitVec.ofNat 64 n := fun n ↦ by rw [baseStep0, BitVec.ofInt_natCast]
  have hb : (Env.ofMachine m (regsStep m0)).regions[0]? = some (frA m0, 2336) := rfl
  have hm : Match (Env.ofMachine m (regsStep m0)) s23 m :=
    matchL hpre hG (extra := [(.X21, .lit 20), (.X23, .ptr 0 1840), (.X24, .lit 20), (.X25, .lit 42)])
      ⟨hx21, by show _ = (Env.ofMachine m (regsStep m0)).base 0 + BitVec.ofInt 64 1840; rw [baseStep0]; exact hx23,
        hx24, hx25, trivial⟩ hH.len
  refine exec_then (hb23 hp) run_b23 hwf hm fun st1 hm1 hpc1 ↦ ?_
  have hm1' : Match (Env.ofMachine m (regsStep m0)) (after b23 s23) st1.data := by
    rw [after_eq run_b23]; exact hm1
  have hpc1' : st1.pc = Host.addrOf (k + b19Offset) := by
    simp only [PcOk, SBool.eval] at hpc1
    rw [hpc1, ← b15_label.2.2.2.1]; exact hp.label label_14_at
  refine exec_at (hb19 hp) run_b19 hwf hpc1' hm1' fun st2 hm2 hpc2 ↦ ?_
  have hm2' : Match (Env.ofMachine m (regsStep m0)) (after b19 (after b23 s23)) st2.data := by
    rw [after_eq run_b19]; exact hm2
  have hpc2' : st2.pc = Host.addrOf (k + b26Offset) := by
    simp only [PcOk, SBool.eval] at hpc2
    rw [hpc2, ← b15_label.2.2.2.2]; exact hp.label label_19_at
  refine exec_at (hb26 hp) run_b26 hwf hpc2' hm2' fun st3 hm3 hpc3 ↦ ?_
  have hm3' : Match (Env.ofMachine m (regsStep m0)) s26 st3.data := by
    show Match _ (after b26 _) _
    rw [after_eq run_b26]; exact hm3
  obtain ⟨r0, r1, r2, r21, r25, r24⟩ := b26_regs
  have hx0 : st3.data.regs.X0.toBitVec = frA m0 + BitVec.ofNat 64 1896 := by
    show (st3.data.regs.getXReg .X0).toBitVec = _
    rw [hm3'.regs .X0 _ r0]; exact hf' 1896
  have hx1 : st3.data.regs.X1.toBitVec = frA m0 + BitVec.ofNat 64 184 := by
    show (st3.data.regs.getXReg .X1).toBitVec = _
    rw [hm3'.regs .X1 _ r1]; exact hf' 184
  have hx2 : st3.data.regs.X2.toNat = 200 := by
    have := congrArg BitVec.toNat (hm3'.regs .X2 _ r2)
    exact this
  have hr25 : (st3.data.regs.getXReg .X25).toBitVec = BitVec.ofNat 64 62 := by
    rw [hm3'.regs .X25 _ r25]; rfl
  have hkst : Kept m0.dmem st3.data.dmem := fun p hp ↦ hm3.kept hwf p (hG.kept p hp)
  have hsm : SameOutside m.dmem st3.data.dmem (ChgS m0) := same_mono (hm3'.sameOutside hwf)
    (fun p hp hw ↦ hp (writtenS hpre (fun w hw ↦ by
      have := b26_mem w hw
      omega) hw))
  have hsm' : SameOutside m.dmem st3.data.dmem (InRange (frA m0 + BitVec.ofNat 64 520) 8) :=
    same_mono (hm3'.sameOutside hwf) (fun p hp hw ↦ hp (writtenR hpre (o := 520) (n := 8)
      (by omega) (fun w hw ↦ by
        have := b26_mem w hw
        omega) hw))
  have hSG : SG m0 mc st3.data j :=
    sg_of_match hm3' b26_keeps (by rw [hm3'.regs .X28 _ rfl]; exact hG.x28)
      (by rw [hm3'.regs .X19 _ rfl]; exact hG.x19) (same_trans hG.same hsm fun _ h ↦ h) hkst
      (fun p hp ↦ hm3'.kept hwf p (hG.keptc p hp))
  have hz3 := keepF hFn (o := 520) (n := 8) (by omega) (by rw [List.length_replicate]; omega)
    (by rw [List.length_replicate]; omega) hsm' hH.z
  have hbuf3 := keepF hFn (o := 520) (n := 8) (by omega) (by omega) (by omega) hsm' hH.buf
  have hpre3 := memcpyPre_frame hpre hkst hx0 hx1 hx2 (d := 1896) (s := 184) (n := 200) (by omega) (by omega)
    (by omega)
  refine call_then hpc3 hc.1 hpre3 fun st4 hpc4 hpost ↦ ?_
  obtain ⟨hcp, hsame4, hsaved⟩ := memcpy_post_frame hx0 hx1 hx2 hpost
  obtain ⟨d4, pc4⟩ := st4
  have hpc4' : pc4 = Host.addrOf (k + b27Offset) := by
    have h : pc4 = Host.addrOf (k + b26Offset + b26.length) := hpc4
    rw [h, Nat.add_assoc, b26_next]
  subst hpc4'
  have hZb : bytesOf st3.data.dmem (frA m0 + BitVec.ofNat 64 184) 200 = List.replicate 200 0 := by
    have := bytesOf_of_bytesAt hz3
    rwa [List.length_replicate] at this
  rw [hZb] at hcp
  refine cont d4 ⟨hSG.call hsame4 (fun p hr ↦ Or.inr (Or.inl
    (inRange_sub hFn (o := 1816) (n := 416) (by omega) ⟨by omega, by omega⟩ hr))) hsaved, ?_, hcp⟩ ?_
  · exact keepF hFn (by omega) (by omega) (by omega) hsame4 hbuf3
  · rw [hsaved.1 .X25 rfl]; exact hr25

end

end NativeRustcArm.WotsLeaf
