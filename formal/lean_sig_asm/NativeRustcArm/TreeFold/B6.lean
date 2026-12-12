module

public import NativeRustcArm.TreeFold.Fin

/-!
# `tree_fold`: `b6`

`b6` copies the first 18 bytes of the hash to the frame's byte 16, advances the path pointer and
branches back to the loop head unless the path is used up.
-/

namespace NativeRustcArm.TreeFold

open NativeRustc NativeRustc.Keccak NativeRustcArm.Sym NativeRustcArm NativeRustcArm.Hasher
  NativeRustcArm.Sphincs.TreeFold

set_option linter.unusedSectionVars false

@[expose] public section

section
variable [Host] {k : Nat}

theorem beq_ofNat_iff (n z : Nat) (hz : z < 2 ^ 64) (x : BitVec 64)
    (hx : x.toNat = n) : (x == BitVec.ofNat 64 z) = decide (n = z) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hz] at this
    omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hz]
    omega

theorem b6_stage {m0 m : MachineData} {x21 : BitVec 64} {z : Nat} {dg : List UInt8}
    (hp : Placed code k) (hg : Geo m0) (hst : StackOk m0 treeFoldStack)
    (hctx : Ctx m0 m x21 (BitVec.ofNat 64 (z + 1)))
    (hdg : BytesAt m.dmem (fAt m0 + BitVec.ofNat 64 144) dg) (hdl : 18 ≤ dg.length)
    (hz : z + 1 ≤ m0.regs.X5.toNat) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b6Offset)) (hdat : st.data = m) :
    Eventually (step1 Host.exe) (fun st' =>
      st'.pc = (if m0.regs.X5.toNat = z + 1 then Host.addrOf (k + b7Offset)
        else Host.addrOf (k + b1Offset)) ∧
      Ctx m0 st'.data (x21 + BitVec.ofNat 64 18) (BitVec.ofNat 64 (z + 1)) ∧
      BytesAt st'.data.dmem (fAt m0 + BitVec.ofNat 64 16) (dg.take 18)) st := by
  have hbF := base_frame m [] (fAt m0)
  have hf := fAt_toNat hg
  have hs0 := hg.s
  have hlt := sp0_lt m0
  have hn := hg.nLe
  have hwf := frame_wf hg hst hctx
  have hm := match_call hg hctx
  subst hdat
  refine exec_at (hb6 hp) run_b6 hwf hpc hm fun st1 hm1 hpc1 => ?_
  have hS := b6_mem
  rw [after_eq run_b6] at hS
  have hx : BytesAt st.data.dmem (fAt m0 + BitVec.ofNat 64 144) (dg.take 18) := by
    have h : BytesAt st.data.dmem (fAt m0 + BitVec.ofNat 64 144) (dg.take 18 ++ dg.drop 18) := by
      rw [List.take_append_drop]; exact hdg
    exact BytesAt.left h
  have hxl : (dg.take 18).length = 18 := by simp; omega
  obtain ⟨hx0, hx8, hx16⟩ := bytesAt_parts hxl hx
  have hb0r : (Env.ofMachine st.data [(fAt m0, 624)]).regions[0]? = some (fAt m0, 624) := rfl
  obtain ⟨f1, f2, f3⟩ := b6_find
  rw [after_eq run_b6] at f1 f2 f3
  have p1 := hm1.bytesAt_write hb0r (by omega) f1
  have p2 := hm1.bytesAt_write hb0r (by omega) f2
  have p3 := hm1.bytesAt_write hb0r (by omega) f3
  simp only [Sym.eval] at p1 p2 p3
  have l0 : (List.range 8).map (byteOf ((Env.ofMachine st.data [(fAt m0, 624)]).load 0 144 8)) =
      (dg.take 18).take 8 :=
    bytes_load (by omega) (by simp; omega) (by rw [hbF]; exact hx0)
  have l8 : (List.range 8).map (byteOf ((Env.ofMachine st.data [(fAt m0, 624)]).load 0 152 8)) =
      ((dg.take 18).drop 8).take 8 :=
    bytes_load (by omega) (by simp; omega)
      (by rw [hbF]; have := hx8; rw [addr_add_addr] at this; exact this)
  have l16 : (List.range 2).map (byteOf ((Env.ofMachine st.data [(fAt m0, 624)]).load 0 160 2)) =
      (dg.take 18).drop 16 :=
    bytes_load (by omega) (by simp; omega)
      (by rw [hbF]; have := hx16; rw [addr_add_addr] at this; exact this)
  rw [l0] at p1
  rw [l8] at p2
  rw [l16] at p3
  have hmx : BytesAt st1.data.dmem (fAt m0 + BitVec.ofNat 64 16) (dg.take 18) :=
    bytesAt_join hxl p1 (by rw [addr_add_addr]; exact p2) (by rw [addr_add_addr]; exact p3)
  have hc1 : Ctx m0 st1.data (x21 + BitVec.ofNat 64 18) (BitVec.ofNat 64 (z + 1)) :=
    Ctx.blk hg hctx (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact Match.reg_eq hm hm1 rfl rfl)
      (by
        rw [hm1.regs .X21 _ rfl]
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
        rw [show (st.data.regs.getXReg .X21).toBitVec = x21 from hctx.x21])
      (by rw [show st1.data.regs.getXReg .X23 = st.data.regs.getXReg .X23 from Match.reg_eq hm hm1 rfl rfl]
          exact hctx.x23)
      (Match.sp_eq hm hm1 rfl)
      (R := fun p => (fAt m0).toNat + 16 ≤ p.toNat ∧ p.toNat < (fAt m0).toNat + 34)
      (fun p hp => hm1.get?_mem0 hwf fun hw => hp (written_frame hS hw))
      (fun p hp => by
        unfold Chg Prot
        rw [hf] at hp
        omega)
      (hm1.kept hwf)
  refine Eventually.done _ ⟨?_, hc1, hmx⟩
  have hpc1' := hpc1
  simp only [PcOk] at hpc1'
  have hc : (SBool.not (SBool.cmp CmpOp.eq RegWidth.W64 (Sym.reg XReg.X20) (Sym.reg XReg.X23))).eval
      (Env.ofMachine st.data [(fAt m0, 624)]) = !decide (m0.regs.X5.toNat = z + 1) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, Env.ofMachine_regs]
    rw [show (st.data.regs.getXReg .X20).toBitVec = m0.regs.X5.toBitVec from hctx.x20,
      show (st.data.regs.getXReg .X23).toBitVec = BitVec.ofNat 64 (z + 1) from hctx.x23,
      beq_ofNat_iff m0.regs.X5.toNat (z + 1) (by omega) _ rfl]
  rw [hc] at hpc1'
  by_cases hnz : m0.regs.X5.toNat = z + 1
  · rw [ite_pos' hnz, hpc1']
    simp only [hnz, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [Nat.add_assoc, b6_next]
  · rw [ite_neg' hnz, hpc1']
    simp only [hnz, decide_false, Bool.not_false, ↓reduceIte]
    exact hp.label label_1_at

end

end

end NativeRustcArm.TreeFold
