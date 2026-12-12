module

public import NativeRustcArm.WotsLeaf.Leaf3

/-!
# The leaf's digest (`b40`)

`Hasher::finalize(F + 1480, F + 832)`: the digest of what the hasher absorbed at `F + 1480`
(`stage40`).
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustc NativeRustcArm.Sym NativeRustcArm.Hasher NativeRustcArm.Sphincs.WotsLeaf

public section

variable [Host] {k : Nat}

/-- **`b40`**: the digest of the absorbed bytes at `F + 1480`. -/
theorem stage40 (hp : Placed code k) (hc : Callees) {m0 m : MachineData} {E a : List UInt8}
    (hpre : WotsLeafPre m0) (hH : LH m0 m E a) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + b41Offset) ∧ LF m0 st.data ∧
      (st.data.regs.getXReg .X19).toBitVec = BitVec.ofNat 64 1 ∧
      BytesAt st.data.dmem (frA m0 + BitVec.ofNat 64 1480) (Keccak.hashBytes a))
      ⟨m, Host.addrOf (k + b40Offset)⟩ := by
  have g := geo_of hpre
  have hL := hH.lf
  have hwf := wfF hpre hL.kept
  have e := after_eq run_b40
  obtain ⟨r0, r1, hmem, -⟩ := b40_regs
  have hS := regsOk_all.2.2.2.2.2
  have h19 := x19_all.2.2.2.2
  rw [e] at r0 r1 hmem hS h19
  refine exec_then (hb40 hp) run_b40 hwf (matchF hpre hL.sp hL.x26 hL.x28) fun st1 hm1 hpc => ?_
  have hd : st1.data.dmem = m.dmem := hm1.dmem_eq hwf hmem
  have hx0 : st1.data.regs.X0.toBitVec = frA m0 + BitVec.ofNat 64 1480 := evPtr hm1 r0
  have hx1 : st1.data.regs.X1.toBitVec = frA m0 + BitVec.ofNat 64 832 := evPtr hm1 r1
  have hL1 : LF m0 st1.data := LF.of_block hpre hL hm1 hS (by rw [hmem]; intro w hw; cases hw)
  have hx19 : (st1.data.regs.getXReg .X19).toBitVec = BitVec.ofNat 64 1 :=
    (hm1.regs .X19 _ h19).trans hH.x19
  have hN : finalizeStack ≤ 592 := by decide
  have hsb : stackBelow st1.data finalizeStack = stackBelow m finalizeStack := by
    rw [stackBelow, stackBelow, hL1.sp, hL.sp]
  have hf := frA_toNat g
  have hs := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e1 : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  have h832 := fr_toNat g (c := 832) (by omega)
  have h1480 := fr_toNat g (c := 1480) (by omega)
  have hholds : Keccak.HasherHolds (bytesOf st1.data.dmem (frA m0 + BitVec.ofNat 64 832) 344) a := by
    rw [hd]; exact hH.holds
  refine call_then hpc hc.2.2.2.1 ?_ fun st2 hpc2 hpost => ?_
  · refine ⟨stackOk_lf hpre hL1 hN, rcAt_lf hpre hL1 hN, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show ∃ a, Keccak.HasherHolds (bytesOf st1.data.dmem st1.data.regs.X1.toBitVec 344) a
      rw [hx1]; exact ⟨a, hholds⟩
    · show Mapped st1.data.dmem st1.data.regs.X1.toBitVec 344
      rw [hx1]; exact fr_mapped hpre hL1.kept (by omega)
    · show NoWrap st1.data.regs.X1.toBitVec 344
      rw [hx1]; exact fr_nw hpre (by omega)
    · show Mapped st1.data.dmem st1.data.regs.X0.toBitVec 32
      rw [hx0]; exact fr_mapped hpre hL1.kept (by omega)
    · show NoWrap st1.data.regs.X0.toBitVec 32
      rw [hx0]; exact fr_nw hpre (by omega)
    · show Apart st1.data.regs.X0.toBitVec 32 st1.data.regs.X1.toBitVec 344
      rw [hx0, hx1]; unfold Apart; rw [h832, h1480]; omega
    · show Apart st1.data.regs.X1.toBitVec 344 (stackBelow st1.data finalizeStack) finalizeStack
      rw [hx1]; exact fr_below hpre hL1.sp (by omega) hN
    · show Apart st1.data.regs.X0.toBitVec 32 (stackBelow st1.data finalizeStack) finalizeStack
      rw [hx0]; exact fr_below hpre hL1.sp (by omega) hN
    · show Apart st1.data.regs.X0.toBitVec 32 rcAddr 192
      rw [hx0]; exact fr_rc hpre (by omega)
  · obtain ⟨hbytes, hsame, hsaved⟩ := hpost
    have hso : SameOutside st1.data.dmem st2.data.dmem (fun p ↦
        InRange (frA m0 + BitVec.ofNat 64 1480) 32 p ∨ InRange (frA m0 - BitVec.ofNat 64 576) 576 p) := by
      have := hsame
      have hsb' : stackBelow st1.data finalizeStack = frA m0 - BitVec.ofNat 64 576 := by
        rw [stackBelow, hL1.sp]; rfl
      rw [hx0, hsb'] at this
      exact this
    refine .done _ ⟨?_, LF.of_call hpre hL1 hsaved (by omega) (by omega) (by omega) hso, ?_, ?_⟩
    · rw [hpc2, Nat.add_assoc, b40_next]
    · rw [hsaved.1 .X19 rfl]; exact hx19
    · have h := hbytes
      rw [hx0, hx1, Keccak.finalize_eq hholds] at h
      exact h

end

end NativeRustcArm.WotsLeaf
