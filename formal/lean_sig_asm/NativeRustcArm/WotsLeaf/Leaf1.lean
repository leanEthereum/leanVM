module

public import NativeRustcArm.WotsLeaf.LeafGlue
public import NativeRustcArm.Callees

/-!
# The leaf: the copy of the ends (`b35`)

`stage35`: `memcpy(F + 184, F + 832, 648)`.
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustc NativeRustcArm.Sym NativeRustcArm.Hasher NativeRustcArm.Sphincs.WotsLeaf

public section

variable [Host] {k : Nat}

/-- **`b35`**: the ends copied to `F + 184`. -/
theorem stage35 (hp : Placed code k) (hc : Callees) {m0 m : MachineData} {E : List UInt8}
    (hpre : WotsLeafPre m0) (hL : LF m0 m) (hEl : E.length = 648)
    (hE : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 832) E) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + b36Offset) ∧ LF m0 st.data ∧
      BytesAt st.data.dmem (frA m0 + BitVec.ofNat 64 184) E)
      ⟨m, Host.addrOf (k + b35Offset)⟩ := by
  have g := geo_of hpre
  have hwf := wfF hpre hL.kept
  refine exec_then (hb35 hp) run_b35 hwf (matchF hpre hL.sp hL.x26 hL.x28) fun st1 hm1 hpc => ?_
  have hm1' : Match (Env.ofMachine m (regsF m0)) (after b35 sFr) st1.data := by
    rw [after_eq run_b35]; exact hm1
  obtain ⟨r0, r1, r2, hmem, -⟩ := b35_regs
  have hd : st1.data.dmem = m.dmem := hm1'.dmem_eq hwf hmem
  have hx0 : st1.data.regs.X0.toBitVec = frA m0 + BitVec.ofNat 64 184 := evPtr hm1' r0
  have hx1 : st1.data.regs.X1.toBitVec = frA m0 + BitVec.ofNat 64 832 := evPtr hm1' r1
  have hx2 : st1.data.regs.X2.toNat = 648 := by
    have := congrArg BitVec.toNat (evLit hm1' r2)
    rw [BitVec.toNat_ofNat] at this
    exact this
  have hL1 : LF m0 st1.data := LF.of_block hpre hL hm1' regsOk_all.1 (by
    rw [after_eq run_b35] at *; intro w hw; rw [hmem] at hw; cases hw)
  have hf0 := fr_toNat g (c := 184) (by omega)
  have hf1 := fr_toNat g (c := 832) (by omega)
  refine call_then hpc hc.1 ?_ fun st2 hpc2 hpost => ?_
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show Mapped st1.data.dmem st1.data.regs.X0.toBitVec st1.data.regs.X2.toNat
      rw [hx0, hx2]; exact fr_mapped hpre hL1.kept (by omega)
    · show Mapped st1.data.dmem st1.data.regs.X1.toBitVec st1.data.regs.X2.toNat
      rw [hx1, hx2]; exact fr_mapped hpre hL1.kept (by omega)
    · show NoWrap st1.data.regs.X0.toBitVec st1.data.regs.X2.toNat
      rw [hx0, hx2]; exact fr_nw hpre (by omega)
    · show NoWrap st1.data.regs.X1.toBitVec st1.data.regs.X2.toNat
      rw [hx1, hx2]; exact fr_nw hpre (by omega)
    · show Apart st1.data.regs.X0.toBitVec st1.data.regs.X2.toNat st1.data.regs.X1.toBitVec st1.data.regs.X2.toNat
      rw [hx0, hx1, hx2]
      unfold Apart
      rw [hf0, hf1]
      omega
  · obtain ⟨-, hbytes, hsame, hsaved⟩ := hpost
    have hso : SameOutside st1.data.dmem st2.data.dmem (fun p ↦
        InRange (frA m0 + BitVec.ofNat 64 184) 648 p ∨ InRange (frA m0 - BitVec.ofNat 64 0) 0 p) := by
      intro p hp
      apply hsame
      rw [hx0, hx2]
      exact fun h ↦ hp (Or.inl h)
    refine .done _ ⟨?_, LF.of_call hpre hL1 hsaved (by omega) (by omega) (by omega) hso, ?_⟩
    · rw [hpc2, Nat.add_assoc, b35_next]
    · have h := hbytes
      rw [hx0, hx1, hx2] at h
      rw [hd, bytesOf_eq' hE hEl] at h
      exact h

end

end NativeRustcArm.WotsLeaf
