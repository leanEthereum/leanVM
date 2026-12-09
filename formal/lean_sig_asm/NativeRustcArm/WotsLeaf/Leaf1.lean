module

public import NativeRustcArm.WotsLeaf.LeafGlue
public import NativeRustcArm.Callees

/-!
# The leaf: the copy of the ends (`b37`), the address and the hasher (`b38`)

`stage37`: `memcpy(F + 504, F + 1800, 1296)`. `stage38`: the address of type 1 at `F + 3208`, then
`memset(F + 1800, 0, 344)`, a hasher holding nothing, X21 one.
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustc NativeRustcArm.Sym NativeRustcArm.Hasher NativeRustcArm.Sphincs.WotsLeaf

public section

variable [Host] {k : Nat}

/-- **`b37`**: the ends copied to `F + 504`. -/
theorem stage37 (hp : Placed code k) (hc : Callees) {m0 m : MachineData} {E : List UInt8}
    (hpre : WotsLeafPre m0) (hL : LF m0 m) (hEl : E.length = 1296)
    (hE : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 1800) E) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + b38Offset) ∧ LF m0 st.data ∧
      BytesAt st.data.dmem (frA m0 + BitVec.ofNat 64 504) E)
      ⟨m, Host.addrOf (k + b37Offset)⟩ := by
  have g := geo_of hpre
  have hwf := wfF hpre hL.kept
  refine exec_then (hb37 hp) run_b37 hwf (matchF hpre hL.sp hL.x26) fun st1 hm1 hpc => ?_
  have hm1' : Match (Env.ofMachine m (regsF m0)) (after b37 sFr) st1.data := by
    rw [after_eq run_b37]; exact hm1
  obtain ⟨r0, r1, r2, hmem, -⟩ := b37_regs
  have hd : st1.data.dmem = m.dmem := hm1'.dmem_eq hwf hmem
  have hx0 : st1.data.regs.X0.toBitVec = frA m0 + BitVec.ofNat 64 504 := evPtr hm1' r0
  have hx1 : st1.data.regs.X1.toBitVec = frA m0 + BitVec.ofNat 64 1800 := evPtr hm1' r1
  have hx2 : st1.data.regs.X2.toNat = 1296 := by
    have := congrArg BitVec.toNat (evLit hm1' r2)
    rw [BitVec.toNat_ofNat] at this
    exact this
  have hL1 : LF m0 st1.data := LF.of_block hpre hL hm1' regsOk_all.1 (by
    rw [after_eq run_b37] at *; intro w hw; rw [hmem] at hw; cases hw)
  have hf0 := fr_toNat g (c := 504) (by omega)
  have hf1 := fr_toNat g (c := 1800) (by omega)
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
        InRange (frA m0 + BitVec.ofNat 64 504) 1296 p ∨ InRange (frA m0 - BitVec.ofNat 64 0) 0 p) := by
      intro p hp
      apply hsame
      rw [hx0, hx2]
      exact fun h ↦ hp (Or.inl h)
    refine .done _ ⟨?_, LF.of_call hpre hL1 hsaved (by omega) (by omega) (by omega) hso, ?_⟩
    · rw [hpc2, Nat.add_assoc, b37_next]
    · have h := hbytes
      rw [hx0, hx1, hx2] at h
      rw [hd, bytesOf_eq' hE hEl] at h
      exact h

end

end NativeRustcArm.WotsLeaf
