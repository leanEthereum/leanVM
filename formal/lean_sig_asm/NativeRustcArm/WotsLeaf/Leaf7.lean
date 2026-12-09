module

public import NativeRustcArm.WotsLeaf.Leaf6

/-!
# The leaf's copy to the output (`b43`)

`stage43`: from the digest at `F + 3096` and the digits at `F + 432`, the output holds the tag, the
digits and the first 18 bytes of the digest, and the machine is at the epilogue.
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustc NativeRustcArm.Sym NativeRustcArm.Hasher NativeRustcArm.Sphincs.WotsLeaf

public section

variable [Host] {k : Nat}

/-- **`b43`**: the tag, the digits and the leaf at the output. -/
theorem stage43 (hp : Placed code k) {m0 m : MachineData} {D : List UInt8} (hpre : WotsLeafPre m0)
    (hL : LF m0 m) (hx21 : (m.regs.getXReg .X21).toBitVec = BitVec.ofNat 64 1)
    (hD : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 3096) D) (hDl : D.length = 32) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + b35Offset) ∧ Ep m0 st.data ∧
      BytesAt st.data.dmem (outA m0) (1 :: (digOf m0 ++ D.take 18)))
      ⟨m, Host.addrOf (k + b43Offset)⟩ := by
  have g := geo_of hpre
  have hwf := wfO hpre hL.kept
  refine exec_then (hb43 hp) run_b43 hwf (match43 hpre hL.sp hx21 hL.c384) fun st hm1 hpc => ?_
  have hm1' : Match (Env.ofMachine m (regsO m0)) (after b43 s43) st.data := by
    rw [after_eq run_b43]; exact hm1
  have hsp := b43_sp
  rw [after_eq run_b43] at hsp
  have hmem := b43_mem
  rw [after_eq run_b43] at hmem
  obtain ⟨cd, c73, c81, c89, c0⟩ := b43_cov
  have hb1 : (Env.ofMachine m (regsO m0)).regions[1]? = some (outA m0, 91) := rfl
  have hso : SameOutside m.dmem st.data.dmem (fun p ↦ InRange (outA m0) 91 p ∨
      InRange (frA m0 + BitVec.ofNat 64 1800) 90 p) :=
    fun q hq ↦ hm1'.get?_mem0 hwf fun hw ↦ hq (writtenO hpre hmem hw)
  have hD72 : (digOf m0).length = 72 := by simp [digOf, Sphincs.digits]
  -- the digits
  have hdig : BytesAt st.data.dmem (outA m0 + BitVec.ofNat 64 1) (digOf m0) := by
    apply chunks_bytes
    intro j hj
    rw [addr_add_add]
    have w := bytesAt_write_val hm1' hb1 (o := 1 + 8 * j) (n := 8) (by omega) (cd j (by omega))
    rw [show Sym.eval (Env.ofMachine m (regsO m0)) (.load 0 (432 + 8 * j) 8) =
      (Env.ofMachine m (regsO m0)).load 0 (432 + 8 * j) 8 from rfl,
      ld_chunk (c0 := 432) (o := 8 * j) (n := 8) (by decide) hL.digits (by omega)] at w
    exact w
  -- the leaf
  have hleaf : BytesAt st.data.dmem (outA m0 + BitVec.ofNat 64 73) (D.take 18) := by
    apply chunks_bytes
    intro j hj
    have hl18 : (D.take 18).length = 18 := by simp [hDl]
    rw [hl18] at hj
    rw [addr_add_add]
    have hj3 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj3 with rfl | rfl | rfl
    · have w := bytesAt_write_val hm1' hb1 (o := 73) (n := 8) (by omega) c73
      rw [show Sym.eval (Env.ofMachine m (regsO m0)) (.load 0 3096 8) =
        (Env.ofMachine m (regsO m0)).load 0 (3096 + 0) 8 from rfl,
        ld_chunk (c0 := 3096) (o := 0) (n := 8) (by decide) hD (by omega)] at w
      simpa [List.drop_take, List.take_take] using w
    · have w := bytesAt_write_val hm1' hb1 (o := 81) (n := 8) (by omega) c81
      rw [show Sym.eval (Env.ofMachine m (regsO m0)) (.load 0 3104 8) =
        (Env.ofMachine m (regsO m0)).load 0 (3096 + 8) 8 from rfl,
        ld_chunk (c0 := 3096) (o := 8) (n := 8) (by decide) hD (by omega)] at w
      simpa [List.drop_take, List.take_take] using w
    · have w := bytesAt_write_val hm1' hb1 (o := 89) (n := 2) (by omega) c89
      rw [show Sym.eval (Env.ofMachine m (regsO m0)) (.load 0 3112 2) =
        (Env.ofMachine m (regsO m0)).load 0 (3096 + 16) 2 from rfl,
        ld_chunk (c0 := 3096) (o := 16) (n := 2) (by decide) hD (by omega)] at w
      simpa [List.drop_take, List.take_take] using w
  have htag := bytesAt_write_val hm1' hb1 (o := 0) (n := 1) (by omega) c0
  rw [show Sym.eval (Env.ofMachine m (regsO m0)) (.lit 1) = BitVec.ofNat 64 1 from rfl,
    show (List.range 1).map (byteOf (BitVec.ofNat 64 1)) = [1] by decide] at htag
  have hD18 : (D.take 18).length = 18 := by simp [hDl]
  refine .done _ ⟨?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [Sym.PcOk] at hpc
    rw [hpc]
    exact hp.label label_24_at
  · rw [hm1.sp, hsp]
    show (Env.ofMachine m (regsO m0)).base 0 + BitVec.ofInt 64 0 = _
    rw [baseO0]; simp
  · exact keep_fo hpre (by simp [wordB]) (by simp [wordB]) hso hL.c384
  · intro q hq
    have h1 : 3552 ≤ q.1 ∧ q.1 + 8 ≤ 3648 := by
      simp only [slotList, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact keep_fo hpre (by simp [wordB]; omega) (by simp [wordB]; omega) hso (hL.slots q hq)
  · exact same_chg hL.same hso (fun p hp ↦ hp.elim (fun h ↦ Or.inl h) (fun h ↦ chg_sub g (by omega) h))
  · exact fun q hq ↦ hm1'.kept hwf q (hL.kept q hq)
  · have := BytesAt.cat' htag (BytesAt.cat' hdig hleaf (by rw [hD72])) (by simp)
    simpa using this

end

end NativeRustcArm.WotsLeaf
