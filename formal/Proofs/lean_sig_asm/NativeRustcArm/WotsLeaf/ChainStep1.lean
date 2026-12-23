module

public import NativeRustcArm.WotsLeaf.ChainStepMatch
public import NativeRustcArm.WotsLeaf.ChainStepCall

/-!
# The hash step: the head and `memset` (AArch64)

`b6` copies the value to `F + 1840`, builds the address at `F + 1872` and clears the hasher's 344
bytes with `memset` (`seg1`).
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustc NativeRustcArm.Sym NativeRustcArm.Hasher NativeRustcArm.Sphincs.WotsLeaf

public section

variable [Host] {k : Nat}

theorem seg1 (hp : Placed code k) (hc : Callees) {m0 m : MachineData} {i j : Nat} {v : List UInt8}
    (hpre : WotsLeafPre m0) (hj : j < 15) (hvl : v.length = 20) (hcs : CS m0 m i j v) {R : MachineState → Prop}
    (cont : ∀ m', SG m0 m m' j → BytesAt m'.dmem (frA m0 + BitVec.ofNat 64 184) (List.replicate 344 0) →
      BytesAt m'.dmem (frA m0 + BitVec.ofNat 64 1840) v →
      BytesAt m'.dmem (frA m0 + BitVec.ofNat 64 1872) (adrsOf m0 i j) →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k + b7Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b6Offset)⟩ := by
  have g := geo_of hpre
  have hf := frA_toNat g
  have hs := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  have hFn : (frA m0).toNat + 2336 ≤ 2 ^ 64 := by omega
  have hwf := wfStep hpre hcs.kept
  have hG : SG m0 m m j := ⟨hcs.sp, hcs.x20, hcs.x22, hcs.x26, hcs.x27, hcs.x29, hcs.x28, rfl,
    fun _ _ ↦ rfl, hcs.kept, fun _ h ↦ h⟩
  have hm : Match (Env.ofMachine m (regsStep m0)) s6 m := matchS hpre hG trivial
  refine exec_then (hb6 hp) run_b6 hwf hm fun st hm1 hpc ↦ ?_
  have hm1' : Match (Env.ofMachine m (regsStep m0)) (after b6 s6) st.data := by
    rw [after_eq run_b6]; exact hm1
  obtain ⟨r0, r1, r2, r19, r28⟩ := b6_regs
  have hb : (Env.ofMachine m (regsStep m0)).regions[0]? = some (frA m0, 2336) := rfl
  have hf' : ∀ n : Nat, (Env.ofMachine m (regsStep m0)).base 0 + BitVec.ofInt 64 (n : Int) =
      frA m0 + BitVec.ofNat 64 n := fun n ↦ by rw [baseStep0, BitVec.ofInt_natCast]
  have hx0 : st.data.regs.X0.toBitVec = frA m0 + BitVec.ofNat 64 184 := by
    show (st.data.regs.getXReg .X0).toBitVec = _
    rw [hm1'.regs .X0 _ r0]; exact hf' 184
  have hx1 : st.data.regs.X1.toBitVec = 0#64 := by
    show (st.data.regs.getXReg .X1).toBitVec = _
    rw [hm1'.regs .X1 _ r1]; rfl
  have hx2 : st.data.regs.X2.toNat = 344 := by
    have := congrArg BitVec.toNat (hm1'.regs .X2 _ r2)
    exact this
  have hkst : Kept m0.dmem st.data.dmem := fun p hp ↦ hm1.kept hwf p (hcs.kept p hp)
  have hsm : SameOutside m.dmem st.data.dmem (ChgS m0) := same_mono (hm1'.sameOutside hwf)
    (fun p hp hw ↦ hp (writtenS hpre (fun w hw ↦ by
      have := b6_mem w hw
      omega) hw))
  have hv := hcs.cur
  have hvc : BytesAt st.data.dmem (frA m0 + BitVec.ofNat 64 1840) v := by
    obtain ⟨c0, c1, c2, -⟩ := b6_cov
    have s0 := bytesAt_write_load hm1' hb (by native_decide) c0 (bs := (v.drop 0).take 8)
      (by simp [hvl]) (by native_decide) (by rw [baseStep0]; exact BytesAt.sliceF hv 0 8)
    have s1 := bytesAt_write_load hm1' hb (by native_decide) c1 (bs := (v.drop 8).take 8)
      (by simp [hvl]) (by native_decide) (by rw [baseStep0]; exact BytesAt.sliceF hv 8 8)
    have s2 := bytesAt_write_load hm1' hb (by native_decide) c2 (bs := (v.drop 16).take 4)
      (by simp [hvl]) (by native_decide) (by rw [baseStep0]; exact BytesAt.sliceF hv 16 4)
    have := BytesAt.cat' s0 (BytesAt.cat' s1 s2 (by simp [hvl])) (by simp [hvl])
    rwa [show (v.drop 8).take 8 ++ (v.drop 16).take 4 = (v.drop 8).take 8 ++ (v.drop (8 + 8)).take 4 from rfl,
      split3 v (a := 8) (b := 8) (c := 4) (by rw [hvl])] at this
  have hadrs : BytesAt st.data.dmem (frA m0 + BitVec.ofNat 64 1872) (adrsOf m0 i j) := by
    obtain ⟨-, -, -, c0, c1, c2, c3, c4, c5⟩ := b6_cov
    have ev : ∀ r o n, Sym.eval (Env.ofMachine m (regsStep m0)) (.load r o n) =
        (Env.ofMachine m (regsStep m0)).load r o n := fun _ _ _ ↦ rfl
    have a0 := bytesAt_write_val hm1' hb (by native_decide) c0
    have a1 := bytesAt_write_load hm1' hb (by native_decide) c1 (bs := Sphincs.be64 (keyOfMem m0.dmem (keyA m0)).tree)
      (by simp [Sphincs.be64]) (by native_decide) (by rw [baseStep0]; exact hcs.c120)
    have a2 := bytesAt_write_lit hm1' hb (by native_decide) c2
    have a3 := bytesAt_write_load hm1' hb (by native_decide) c3 (bs := Sphincs.be32 (keyOfMem m0.dmem (keyA m0)).leaf)
      (by simp [Sphincs.be32]) (by native_decide) (by rw [baseStep0]; exact hcs.c116)
    have a4 := bytesAt_write_load hm1' hb (by native_decide) c4 (bs := Sphincs.be32 i.toUInt32)
      (by simp [Sphincs.be32]) (by native_decide) (by rw [baseStep0]; exact hcs.c136)
    have a5 := bytesAt_write_val hm1' hb (by native_decide) c5
    have l0 : (List.range 1).map (byteOf (Sym.eval (Env.ofMachine m (regsStep m0)) (.load 0 132 4))) =
        [(keyOfMem m0.dmem (keyA m0)).layer.toUInt8] := by
      rw [ev]
      show [byteOf ((Env.ofMachine m (regsStep m0)).load 0 132 4) 0] = _
      rw [byteOf_load (by native_decide) (by native_decide), baseStep0, Nat.add_zero]
      have := hcs.c132 0 (by simp [layerW])
      rw [addr_add_add] at this
      show [((m.dmem.get? (frA m0 + BitVec.ofNat 64 (132 + 0))).getD 0)] = _
      rw [this]
      simp [layerW, byteOf_ofNat_zero]
    have l2 : (List.range 1).map (byteOf (BitVec.ofNat 64 0)) = [(0 : UInt8)] := by native_decide
    have l5 : (List.range 4).map (byteOf (Sym.eval (Env.ofMachine m (regsStep m0)) (.un .rev .W32 (.reg .X28)))) =
        Sphincs.be32 j.toUInt32 := by
      show (List.range 4).map (byteOf (UnOp.apply .rev .W32 (m.regs.getXReg .X28).toBitVec)) = _
      rw [bytes_rev32, hcs.x28, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [l0] at a0
    rw [l2] at a2
    rw [l5] at a5
    show BytesAt st.data.dmem _ ([_] ++ (Sphincs.be64 _ ++ ([0] ++ (Sphincs.be32 _ ++ (Sphincs.be32 _ ++ Sphincs.be32 _)))))
    refine BytesAt.cat' a0 (BytesAt.cat' a1 (BytesAt.cat' a2 (BytesAt.cat' a3 (BytesAt.cat' a4 a5 ?_) ?_) ?_) ?_) ?_ <;>
      simp [Sphincs.be64, Sphincs.be32]
  have hr28 : (st.data.regs.getXReg .X28).toBitVec = BitVec.ofNat 64 j := by
    rw [hm1'.regs .X28 _ r28]; exact hcs.x28
  have hr19 : (st.data.regs.getXReg .X19).toBitVec = (m.regs.getXReg .X19).toBitVec := by
    rw [hm1'.regs .X19 _ r19]; rfl
  have hmapped : Mapped st.data.dmem st.data.regs.X0.toBitVec st.data.regs.X2.toNat := by
    intro n hn
    rw [hx2] at hn
    rw [hx0, addr_add_add]
    exact hkst _ (mapped_frame0 hpre (184 + n) (by omega))
  have hnw : NoWrap st.data.regs.X0.toBitVec st.data.regs.X2.toNat := by
    show st.data.regs.X0.toBitVec.toNat + st.data.regs.X2.toNat ≤ 2 ^ 64
    rw [hx0, toNat_add_ofNat' (by omega), hx2]
    omega
  refine call_then hpc hc.2.1 ⟨hmapped, hnw⟩ fun st2 hpc2 hpost ↦ ?_
  obtain ⟨-, hz, hsame2, hsaved⟩ := hpost
  have hX1 : st.data.regs.X1.toUInt8 = 0 := by
    have : st.data.regs.X1 = 0 := UInt64.toBitVec_inj.mp (by rw [show st.data.regs.X1.toBitVec = _ from hx1]; rfl)
    rw [this]; rfl
  rw [hx0, hx2, hX1] at hz
  rw [hx0, hx2] at hsame2
  obtain ⟨d2, pc2⟩ := st2
  have hpc2' : pc2 = Host.addrOf (k + b7Offset) := by
    have h : pc2 = Host.addrOf (k + b6Offset + b6.length) := hpc2
    rw [h, Nat.add_assoc, b6_next]
  subst hpc2'
  have hSG : SG m0 m st.data j := sg_of_match hm1' b6_keeps hr28 hr19 hsm hkst
    (fun p hp ↦ hm1.kept hwf p hp)
  refine cont d2 (hSG.call hsame2 (fun p hr ↦ Or.inl hr) hsaved) hz ?_ ?_
  · exact keepF hFn (by omega) (by simp [hvl]) (by simp [hvl]) hsame2 hvc
  · exact keepF hFn (by omega) (by simp [adrsOf, Sphincs.OtsKey.adrs, Sphincs.adrs, Sphincs.be64, Sphincs.be32]) (by simp [adrsOf, Sphincs.OtsKey.adrs, Sphincs.adrs, Sphincs.be64, Sphincs.be32]) hsame2 hadrs

end

end NativeRustcArm.WotsLeaf
