module

public import NativeRustcArm.WotsLeaf.ChainStep5

/-!
# The hash step: the digest back to the value cell (AArch64)

`b32` copies the first 18 bytes of the permuted state to `F + 3128` and tests the position:
`b8` for the next one, `b33` then `b5` after the last (`seg7`).
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustc NativeRustcArm.Sym NativeRustcArm.Hasher NativeRustcArm.Sphincs.WotsLeaf

public section

variable [Host] {k : Nat}

/-- What the digest copy leaves, from the state `S` the block (and `b33`) end in. -/
theorem post7 {m0 mc m m' : MachineData} {j : Nat} {S : SState} {K : List UInt8}
    (hpre : WotsLeafPre m0) (hG : SG m0 mc m j) (hwf : (Env.ofMachine m (regsStep m0)).WF)
    (hm : Match (Env.ofMachine m (regsStep m0)) S m') (hK : KeepsS S)
    (hx28 : S.reg .X28 = some (.reg .X28))
    (hmem : ∀ w ∈ S.mem, w.r = 0 ∧ 3128 ≤ w.off ∧ w.off + w.n ≤ 3552)
    (hcov : covers S.mem 0 3128 8 (.load 0 3208 8) = true ∧
      covers S.mem 0 3136 8 (.load 0 3216 8) = true ∧
      covers S.mem 0 3144 2 (.bin .and .W64 (.load 0 3224 8) (.lit 65535)) = true)
    (hK18 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 3208) K) (hKl : K.length = 18) :
    SG m0 mc m' j ∧ BytesAt m'.dmem (frA m0 + BitVec.ofNat 64 3128) K := by
  obtain ⟨c0, c1, c2⟩ := hcov
  have hb : (Env.ofMachine m (regsStep m0)).regions[0]? = some (frA m0, 3648) := rfl
  have hkst : Kept m0.dmem m'.dmem := fun p hp ↦ hm.kept hwf p (hG.kept p hp)
  have hsm : SameOutside m.dmem m'.dmem (ChgS m0) := same_mono (hm.sameOutside hwf)
    (fun p hp hw ↦ hp (writtenS hpre (fun w hw ↦ by
      have := hmem w hw
      omega) hw))
  refine ⟨sg_of_match hm hK (by rw [hm.regs .X28 _ hx28]; exact hG.x28) hG.x19
    (same_trans hG.same hsm fun _ h ↦ h) hkst (fun p hp ↦ hm.kept hwf p (hG.keptc p hp)), ?_⟩
  have w0 := bytesAt_write_load hm hb (by decide) c0 (bs := (K.drop 0).take 8)
    (by simp [hKl]) (by decide) (by rw [baseStep0]; exact BytesAt.sliceF hK18 0 8)
  have w1 := bytesAt_write_load hm hb (by decide) c1 (bs := (K.drop 8).take 8)
    (by simp [hKl]) (by decide) (by rw [baseStep0]; exact BytesAt.sliceF hK18 8 8)
  have w2 := bytesAt_write_val hm hb (by decide) c2
  have e2 : (List.range 2).map (byteOf (Sym.eval (Env.ofMachine m (regsStep m0))
      (.bin .and .W64 (.load 0 3224 8) (.lit 65535)))) = (K.drop 16).take 2 := by
    apply List.ext_getElem (by simp [hKl])
    intro t h1 h2
    simp only [List.length_map, List.length_range] at h1
    rw [List.getElem_map, List.getElem_range]
    show byteOf (BinOp.apply .and .W64 ((Env.ofMachine m (regsStep m0)).load 0 3224 8)
      (BitVec.ofNat 64 65535)) t = _
    rw [byteOf_mask16 _ h1, byteOf_load (by omega) (by decide), baseStep0]
    have := hK18 (16 + t) (by omega)
    rw [addr_add_add] at this
    show ((m.dmem.get? (frA m0 + BitVec.ofNat 64 (3224 + t))).getD 0) = _
    rw [show 3224 + t = 3208 + (16 + t) by omega, this]
    simp
  rw [e2] at w2
  have := BytesAt.cat' w0 (BytesAt.cat' w1 w2 (by simp [hKl])) (by simp [hKl])
  rwa [show ((K.drop 8).take 8 ++ (K.drop 16).take 2) = ((K.drop 8).take 8 ++ (K.drop (8 + 8)).take 2) from rfl,
    split3 K (a := 8) (b := 8) (c := 2) (by omega)] at this

theorem seg7 (hp : Placed code k) {m0 mc m : MachineData} {j : Nat} {K : List UInt8}
    (hpre : WotsLeafPre m0) (hj : j < 3) (hG : SG m0 mc m (j + 1)) (hKl : K.length = 200)
    (hK : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 3208) K) {R : MachineState → Prop}
    (cont : ∀ (m' : MachineData), SG m0 mc m' (j + 1) →
      BytesAt m'.dmem (frA m0 + BitVec.ofNat 64 3128) (K.take 18) →
      Eventually (step1 Host.exe) R
        ⟨m', if j + 1 = 3 then Host.addrOf (k + b5Offset) else Host.addrOf (k + b8Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b32Offset)⟩ := by
  have hwf := wfStep hpre hG.kept
  have hm : Match (Env.ofMachine m (regsStep m0)) s32 m := matchS hpre hG (extra := []) trivial
  have hK18 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 3208) (K.take 18) := by
    have : K = K.take 18 ++ K.drop 18 := (List.take_append_drop 18 K).symm
    rw [this] at hK
    exact BytesAt.left hK
  have hKl18 : (K.take 18).length = 18 := by simp [hKl]
  refine exec_then (hb32 hp) run_b32 hwf hm fun st1 hm1 hpc1 ↦ ?_
  have hm1' : Match (Env.ofMachine m (regsStep m0)) (after b32 s32) st1.data := by
    rw [after_eq run_b32]; exact hm1
  have e28 : Sym.eval (Env.ofMachine m (regsStep m0)) (.reg .X28) = BitVec.ofNat 64 (j + 1) := hG.x28
  have e3 : Sym.eval (Env.ofMachine m (regsStep m0)) (.lit 3) = BitVec.ofNat 64 3 := rfl
  by_cases h3 : j + 1 = 3
  · have hpc1' : st1.pc = Host.addrOf (k + b33Offset) := by
      simp only [PcOk, SBool.eval, CmpOp.apply, low_W64, e28, e3, h3] at hpc1
      simp at hpc1
      rw [hpc1, Nat.add_assoc, b32_next]
    refine exec_at (hb33 hp) run_b33 hwf hpc1' hm1' fun st2 hm2 hpc2 ↦ ?_
    have hm2' : Match (Env.ofMachine m (regsStep m0)) (after b33 (after b32 s32)) st2.data := by
      rw [after_eq run_b33]; exact hm2
    obtain ⟨hSG, hv⟩ := post7 hpre hG hwf hm2' b33_keeps.1 b33_keeps.2 b33_mem b33_cov hK18 hKl18
    simp only [PcOk] at hpc2
    have hpc2' : st2.pc = Host.addrOf (k + b5Offset) := by
      rw [hpc2, ← b30_label.1]; exact hp.label label_4_at
    obtain ⟨d2, pc2⟩ := st2
    have : pc2 = Host.addrOf (k + b5Offset) := hpc2'
    subst this
    simpa [h3] using cont d2 hSG hv
  · obtain ⟨hSG, hv⟩ := post7 hpre hG hwf hm1' b32_keeps.1 b32_keeps.2 b32_mem b32_cov hK18 hKl18
    have hne : (BitVec.ofNat 64 (j + 1) == BitVec.ofNat 64 3) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      omega
    have hpc1' : st1.pc = Host.addrOf (k + b8Offset) := by
      simp only [PcOk, SBool.eval, CmpOp.apply, low_W64, e28, e3, hne] at hpc1
      simp at hpc1
      rw [hpc1, ← b30_label.2]; exact hp.label label_7_at
    obtain ⟨d2, pc2⟩ := st1
    have : pc2 = Host.addrOf (k + b8Offset) := hpc1'
    subst this
    simpa [h3] using cont d2 hSG hv

end

end NativeRustcArm.WotsLeaf
