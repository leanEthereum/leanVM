module

public import NativeRustcArm.WotsLeaf.Leaf1

/-!
# The leaf's address and hasher (`b38`)

`b38` writes the address of type 1 at `F + 3208` (`b38_adrs`) and zeroes the hasher at `F + 1800`
with `memset` (`stage38`): the hasher holds nothing, X21 is one.
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustc NativeRustcArm.Sym NativeRustcArm.Hasher NativeRustcArm.Sphincs.WotsLeaf

public section

theorem byteOf_ofNat0 (l : Nat) : byteOf (BitVec.ofNat 64 l) 0 = l.toUInt8 := by
  apply UInt8.toNat.inj
  simp only [byteOf, BitVec.toNat_ofNat, UInt8.toNat_ofNat', Nat.toUInt8, Nat.mul_zero, Nat.pow_zero,
    Nat.div_one]
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide))

section
variable [Labels]

omit [Labels] in
theorem load_bytes {m0 m : MachineData} [Labels] {o n : Nat} {bs : List UInt8} (hn : n ≤ 8)
    (h : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 o) bs) (hl : bs.length = n) :
    (List.range n).map (byteOf ((Env.ofMachine m (regsF m0)).load 0 o n)) = bs := by
  rw [bytes_load hn]
  show bytesOf m.dmem ((Env.ofMachine m (regsF m0)).base 0 + BitVec.ofNat 64 o) n = bs
  rw [baseF]
  exact bytesOf_eq' h hl

/-- The address `b38` writes. -/
theorem b38_adrs {m0 m m' : MachineData} (hL : LF m0 m)
    (hm : Match (Env.ofMachine m (regsF m0)) (after b38 sFr) m') :
    BytesAt m'.dmem (frA m0 + BitVec.ofNat 64 3208) ((keyOfMem m0.dmem (keyA m0)).adrs 1 0 0) := by
  obtain ⟨cl, ct, cz, cy, cx⟩ := b38_cov
  have hb : (Env.ofMachine m (regsF m0)).regions[0]? = some (frA m0, 3648) := rfl
  have a1 := bytesAt_write_val hm hb (by decide) cl
  have a2 := bytesAt_write_val hm hb (by decide) ct
  have a3 := bytesAt_write_val hm hb (by decide) cz
  have a4 := bytesAt_write_val hm hb (by decide) cy
  have a5 := bytesAt_write_val hm hb (by decide) cx
  rw [show Sym.eval (Env.ofMachine m (regsF m0)) (.load 0 12 4) = (Env.ofMachine m (regsF m0)).load 0 12 4
    from rfl, load_bytes (by decide) hL.c12 (by simp [Sphincs.be32])] at a1
  rw [show Sym.eval (Env.ofMachine m (regsF m0)) (.load 0 16 8) = (Env.ofMachine m (regsF m0)).load 0 16 8
    from rfl, load_bytes (by decide) hL.c16 (by simp [Sphincs.be64])] at a2
  have h0 : (List.range 8).map (byteOf (BitVec.ofNat 64 0)) = Sphincs.be32 0 ++ Sphincs.be32 0 := by
    decide
  have h1 : (List.range 1).map (byteOf (BitVec.ofNat 64 1)) = [1] := by decide
  rw [show Sym.eval (Env.ofMachine m (regsF m0)) (.lit 0) = BitVec.ofNat 64 0 from rfl, h0] at a3
  rw [show Sym.eval (Env.ofMachine m (regsF m0)) (.lit 1) = BitVec.ofNat 64 1 from rfl, h1] at a5
  have a4' : BytesAt m'.dmem (frA m0 + BitVec.ofNat 64 3208)
      [(keyOfMem m0.dmem (keyA m0)).layer.toUInt8] := by
    have e : (List.range 1).map (byteOf (Sym.eval (Env.ofMachine m (regsF m0)) (.load 0 28 4))) =
        [(keyOfMem m0.dmem (keyA m0)).layer.toUInt8] := by
      have := load_bytes (m0 := m0) (m := m) (o := 28) (n := 4) (by decide) hL.c28 (by simp [layerW])
      have e2 : (List.range 1).map (byteOf ((Env.ofMachine m (regsF m0)).load 0 28 4)) =
          ((List.range 4).map (byteOf ((Env.ofMachine m (regsF m0)).load 0 28 4))).take 1 := rfl
      show (List.range 1).map (byteOf ((Env.ofMachine m (regsF m0)).load 0 28 4)) = _
      rw [e2, this]
      show [byteOf (BitVec.ofNat 64 (keyOfMem m0.dmem (keyA m0)).layer) 0] = _
      rw [byteOf_ofNat0]
    rw [e] at a4
    exact a4
  show BytesAt m'.dmem _ ([(keyOfMem m0.dmem (keyA m0)).layer.toUInt8] ++
    (Sphincs.be64 (keyOfMem m0.dmem (keyA m0)).tree ++ ([1] ++
    (Sphincs.be32 (keyOfMem m0.dmem (keyA m0)).leaf ++ (Sphincs.be32 0 ++ Sphincs.be32 0)))))
  refine BytesAt.cat' a4' (BytesAt.cat' a2 (BytesAt.cat' a5 (BytesAt.cat' a1 a3 ?_) ?_) ?_) ?_ <;>
    simp [Sphincs.be64, Sphincs.be32]

end

section
variable [Host] {k : Nat}

/-- **`b38`**: the address at `F + 3208`, the hasher zeroed at `F + 1800`, X21 one. -/
theorem stage38 (hp : Placed code k) (hc : Callees) {m0 m : MachineData} {E : List UInt8}
    (hpre : WotsLeafPre m0) (hL : LF m0 m) (hEl : E.length = 1296)
    (hE : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 504) E) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + b39Offset) ∧ LF m0 st.data ∧
      (st.data.regs.getXReg .X21).toBitVec = BitVec.ofNat 64 1 ∧
      BytesAt st.data.dmem (frA m0 + BitVec.ofNat 64 3208) ((keyOfMem m0.dmem (keyA m0)).adrs 1 0 0) ∧
      BytesAt st.data.dmem (frA m0 + BitVec.ofNat 64 504) E ∧
      Keccak.HasherHolds (bytesOf st.data.dmem (frA m0 + BitVec.ofNat 64 1800) 344) [])
      ⟨m, Host.addrOf (k + b38Offset)⟩ := by
  have g := geo_of hpre
  have hwf := wfF hpre hL.kept
  refine exec_then (hb38 hp) run_b38 hwf (matchF hpre hL.sp hL.x26) fun st1 hm1 hpc => ?_
  have hm1' : Match (Env.ofMachine m (regsF m0)) (after b38 sFr) st1.data := by
    rw [after_eq run_b38]; exact hm1
  obtain ⟨r0, r1, r2, r21, -⟩ := b38_regs
  have hx0 : st1.data.regs.X0.toBitVec = frA m0 + BitVec.ofNat 64 1800 := evPtr hm1' r0
  have hx1 : st1.data.regs.X1.toBitVec = BitVec.ofNat 64 0 := evLit hm1' r1
  have hx2 : st1.data.regs.X2.toNat = 344 := by
    have := congrArg BitVec.toNat (evLit hm1' r2)
    rw [BitVec.toNat_ofNat] at this
    exact this
  have hx21 : (st1.data.regs.getXReg .X21).toBitVec = BitVec.ofNat 64 1 := evLit hm1' r21
  have hL1 : LF m0 st1.data := LF.of_block hpre hL hm1' regsOk_all.2.1 b38_mem
  have hadrs := b38_adrs hL hm1'
  refine call_then hpc hc.2.1 ?_ fun st2 hpc2 hpost => ?_
  · refine ⟨?_, ?_⟩
    · show Mapped st1.data.dmem st1.data.regs.X0.toBitVec st1.data.regs.X2.toNat
      rw [hx0, hx2]; exact fr_mapped hpre hL1.kept (by omega)
    · show NoWrap st1.data.regs.X0.toBitVec st1.data.regs.X2.toNat
      rw [hx0, hx2]; exact fr_nw hpre (by omega)
  · obtain ⟨-, hbytes, hsame, hsaved⟩ := hpost
    have hso : SameOutside st1.data.dmem st2.data.dmem (fun p ↦
        InRange (frA m0 + BitVec.ofNat 64 1800) 344 p ∨ InRange (frA m0 - BitVec.ofNat 64 0) 0 p) := by
      intro p hp
      apply hsame
      rw [hx0, hx2]
      exact fun h ↦ hp (Or.inl h)
    have hz : st1.data.regs.X1.toUInt8 = 0 := by
      have h : st1.data.regs.X1 = 0 := UInt64.toBitVec_inj.mp (by rw [hx1]; rfl)
      rw [h]; rfl
    have hF : (frA m0).toNat + 3648 ≤ 2 ^ 64 := by
      have := frA_toNat g
      have := g.s
      have hl := m0.regs.SP.toBitVec.isLt
      have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
      omega
    have hs1 : SameOutside m.dmem st1.data.dmem (InRange (frA m0 + BitVec.ofNat 64 3208) 22) :=
      fun q hq ↦ hm1'.get?_mem0 hwf fun hw ↦ hq (writtenF hpre (o := 3208) (n := 22) (by omega) b38_mem2 hw)
    have hF1 : (frA m0).toNat + 3648 ≤ 2 ^ 64 := hF
    have hE1 : BytesAt st1.data.dmem (frA m0 + BitVec.ofNat 64 504) E :=
      keep_frame hF1 (k := 0) (o := 3208) (n := 22) (by omega) (by omega) (by omega)
        (Or.inl (by omega)) (fun p hp ↦ hs1 p (fun h ↦ hp (Or.inl h))) hE
    refine .done _ ⟨?_, LF.of_call hpre hL1 hsaved (by omega) (by omega) (by omega) hso, ?_, ?_, ?_, ?_⟩
    · rw [hpc2, Nat.add_assoc, b38_next]
    · rw [hsaved.1 .X21 rfl]; exact hx21
    · exact keep_frame hF (k := 0) (o := 1800) (n := 344) (by omega) (by omega) (by simp [Sphincs.OtsKey.adrs, Sphincs.adrs, Sphincs.be64, Sphincs.be32]) (by simp [Sphincs.OtsKey.adrs, Sphincs.adrs, Sphincs.be64, Sphincs.be32]) (by
        intro p hp; exact hso p (by simpa using hp)) hadrs
    · exact keep_frame hF (k := 0) (o := 1800) (n := 344) (by omega) (by omega) (by omega)
        (Or.inl (by omega)) (fun p hp ↦ hso p (by simpa using hp)) hE1
    · have h := hbytes
      rw [hx0, hx2, hz] at h
      rw [bytesOf_eq' h (List.length_replicate ..)]
      exact Keccak.holds_new
end

end

end NativeRustcArm.WotsLeaf
