module

public import NativeRustcArm.WotsLeaf.ChainStep5

/-!
# The hash step: the digest back to the value cell (AArch64)

`b30` copies the first 20 bytes of the permuted state to `F + 1816` and tests the position:
`b6` for the next one, `b31` then `b3` after the last (`seg7`).
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustc NativeRustcArm.Sym NativeRustcArm.Hasher NativeRustcArm.Sphincs.WotsLeaf

public section

variable [Host] {k : Nat}

/-- What the digest copy leaves, from the state `S` the block (and `b33`) end in. -/
theorem post7 {m0 mc m m' : MachineData} {j : Nat} {S : SState} {K : List UInt8}
    (hpre : WotsLeafPre m0) (hG : SG m0 mc m j) (hwf : (Env.ofMachine m (regsStep m0)).WF)
    (hm : Match (Env.ofMachine m (regsStep m0)) S m') (hK : KeepsS S)
    (hx19 : S.reg .X19 = some (.reg .X19)) (hx28 : S.reg .X28 = some (.reg .X28))
    (hmem : ∀ w ∈ S.mem, w.r = 0 ∧ 1816 ≤ w.off ∧ w.off + w.n ≤ 2232)
    (hcov : covers S.mem 0 1816 8 (.load 0 1896 8) = true ∧
      covers S.mem 0 1824 8 (.load 0 1904 8) = true ∧
      covers S.mem 0 1832 4 (.load 0 1912 8) = true)
    (hK20 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 1896) K) (hKl : K.length = 20) :
    SG m0 mc m' j ∧ BytesAt m'.dmem (frA m0 + BitVec.ofNat 64 1816) K := by
  have g := geo_of hpre
  obtain ⟨c0, c1, c2⟩ := hcov
  have hb : (Env.ofMachine m (regsStep m0)).regions[0]? = some (frA m0, 2336) := rfl
  have hkst : Kept m0.dmem m'.dmem := fun p hp ↦ hm.kept hwf p (hG.kept p hp)
  have hsm : SameOutside m.dmem m'.dmem (ChgS m0) := same_mono (hm.sameOutside hwf)
    (fun p hp hw ↦ hp (writtenS hpre (fun w hw ↦ by
      have := hmem w hw
      omega) hw))
  refine ⟨sg_of_match hm hK (by rw [hm.regs .X28 _ hx28]; exact hG.x28)
    (by rw [hm.regs .X19 _ hx19]; exact hG.x19)
    (same_trans hG.same hsm fun _ h ↦ h) hkst (fun p hp ↦ hm.kept hwf p (hG.keptc p hp)), ?_⟩
  have w0 := bytesAt_write_load hm hb (by native_decide) c0 (bs := (K.drop 0).take 8)
    (by simp [hKl]) (by native_decide) (by rw [baseStep0]; exact BytesAt.sliceF hK20 0 8)
  have w1 := bytesAt_write_load hm hb (by native_decide) c1 (bs := (K.drop 8).take 8)
    (by simp [hKl]) (by native_decide) (by rw [baseStep0]; exact BytesAt.sliceF hK20 8 8)
  have w2 := bytesAt_write_val hm hb (by native_decide) c2
  have e2 : (List.range 4).map (byteOf (Sym.eval (Env.ofMachine m (regsStep m0))
      (.load 0 1912 8))) = (K.drop 16).take 4 := by
    apply List.ext_getElem (by simp [hKl])
    intro t h1 h2
    simp only [List.length_map, List.length_range] at h1
    rw [List.getElem_map, List.getElem_range]
    show byteOf ((Env.ofMachine m (regsStep m0)).load 0 1912 8) t = _
    rw [byteOf_load (by omega) (by native_decide), baseStep0]
    have := hK20 (16 + t) (by omega)
    rw [addr_add_add] at this
    show ((m.dmem.get? (frA m0 + BitVec.ofNat 64 (1912 + t))).getD 0) = _
    rw [show 1912 + t = 1896 + (16 + t) by omega, this]
    simp
  rw [e2] at w2
  have := BytesAt.cat' w0 (BytesAt.cat' w1 w2 (by simp [hKl])) (by simp [hKl])
  rwa [show ((K.drop 8).take 8 ++ (K.drop 16).take 4) = ((K.drop 8).take 8 ++ (K.drop (8 + 8)).take 4) from rfl,
    split3 K (a := 8) (b := 8) (c := 4) (by omega)] at this

theorem seg7 (hp : Placed code k) {m0 mc m : MachineData} {j : Nat} {K : List UInt8}
    (hpre : WotsLeafPre m0) (hj : j < 15) (hG : SG m0 mc m (j + 1)) (hKl : K.length = 200)
    (hK : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 1896) K) {R : MachineState → Prop}
    (cont : ∀ (m' : MachineData), SG m0 mc m' (j + 1) →
      BytesAt m'.dmem (frA m0 + BitVec.ofNat 64 1816) (K.take 20) →
      Eventually (step1 Host.exe) R
        ⟨m', if j + 1 = 15 then Host.addrOf (k + b3Offset) else Host.addrOf (k + b6Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b30Offset)⟩ := by
  have hwf := wfStep hpre hG.kept
  have hm : Match (Env.ofMachine m (regsStep m0)) s30 m := matchS hpre hG (extra := []) trivial
  have hK20 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 1896) (K.take 20) := by
    have : K = K.take 20 ++ K.drop 20 := (List.take_append_drop 20 K).symm
    rw [this] at hK
    exact BytesAt.left hK
  have hKl20 : (K.take 20).length = 20 := by simp [hKl]
  refine exec_then (hb30 hp) run_b30 hwf hm fun st1 hm1 hpc1 ↦ ?_
  have hm1' : Match (Env.ofMachine m (regsStep m0)) (after b30 s30) st1.data := by
    rw [after_eq run_b30]; exact hm1
  have e19 : Sym.eval (Env.ofMachine m (regsStep m0)) (.reg .X28) = BitVec.ofNat 64 (j + 1) := hG.x28
  have e15 : Sym.eval (Env.ofMachine m (regsStep m0)) (.lit 15) = BitVec.ofNat 64 15 := rfl
  by_cases h15 : j + 1 = 15
  · have hpc1' : st1.pc = Host.addrOf (k + b31Offset) := by
      simp only [PcOk, SBool.eval, CmpOp.apply, low_W64, e19, e15, h15] at hpc1
      simp at hpc1
      rw [hpc1, Nat.add_assoc, b30_next]
    refine exec_at (hb31 hp) run_b31s hwf hpc1' hm1' fun st2 hm2 hpc2 ↦ ?_
    have hm2' : Match (Env.ofMachine m (regsStep m0)) (after b31 (after b30 s30)) st2.data := by
      rw [after_eq run_b31s]; exact hm2
    obtain ⟨hSG, hv⟩ := post7 hpre hG hwf hm2' b31_keeps b30_x19.2.1 b30_x19.2.2.2 b31_mem b31_cov hK20
      hKl20
    simp only [PcOk] at hpc2
    have hpc2' : st2.pc = Host.addrOf (k + b3Offset) := by
      rw [hpc2, ← b27_label.2.2]; exact hp.label label_2_at
    obtain ⟨d2, pc2⟩ := st2
    have : pc2 = Host.addrOf (k + b3Offset) := hpc2'
    subst this
    simpa [h15] using cont d2 hSG hv
  · obtain ⟨hSG, hv⟩ := post7 hpre hG hwf hm1' b30_keeps b30_x19.1 b30_x19.2.2.1 b30_mem b30_cov hK20
      hKl20
    have hne : (BitVec.ofNat 64 (j + 1) == BitVec.ofNat 64 15) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      omega
    have hpc1' : st1.pc = Host.addrOf (k + b6Offset) := by
      simp only [PcOk, SBool.eval, CmpOp.apply, low_W64, e19, e15, hne] at hpc1
      simp at hpc1
      rw [hpc1, ← b27_label.2.1]; exact hp.label label_5_at
    obtain ⟨d2, pc2⟩ := st1
    have : pc2 = Host.addrOf (k + b6Offset) := hpc1'
    subst this
    simpa [h15] using cont d2 hSG hv

end

end NativeRustcArm.WotsLeaf
