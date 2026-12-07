module

public import NativeRustcArm.XmssVerify.Epilogue
public import NativeRustcArm.XmssVerify.Fold.Hash

/-!
# The fold's loop test and its exit

At `b61` with the node at `2704` (`AtNode`): the node loaded into X9 and X8, X25 to the next path
node, the level tested. Below level 31 the loop goes back to `b55` at the next level (`next`);
at level 31 `b62` compares the node with the key's root at `16` and returns the result through the
epilogue (`last`).
-/

namespace NativeRustcArm.XmssVerifyProof.Fold

open NativeRustc NativeRustc.Keccak NativeRustc.Xmss NativeRustcArm.Sym LeanVM.Protocol.KeccakHash
open NativeRustcArm.Xmss.XmssVerify

public section

/-! ## Words and their bytes -/

/-- Two loads of 8 bytes are equal when the bytes are. -/
theorem ofBytes_beq {a b : List UInt8} (ha : a.length = 8) (hb : b.length = 8) :
    (BitVec.ofInt 64 (Int.ofBytes a) == BitVec.ofInt 64 (Int.ofBytes b)) = (a == b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor
  · intro h
    rw [← wordBytes_ofBytes ha, ← wordBytes_ofBytes hb, h]
  · rintro rfl
    rfl

/-- Lists of 16 bytes are equal when their halves are. -/
theorem beq_halves (a b : List UInt8) :
    (a == b) = (a.take 8 == b.take 8 && a.drop 8 == b.drop 8) := by
  rw [Bool.eq_iff_iff, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq]
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    rw [← List.take_append_drop 8 a, ← List.take_append_drop 8 b, h1, h2]

section
variable {r : Run}

/-- **A word of the frame loaded**: the 8 bytes there. -/
theorem load_frame {m : MachineData} {o : Nat} {bs : List UInt8} (h : BytesAt m.dmem (r.off o) bs)
    (hl : bs.length = 8) : (r.env m).load 0 o 8 = BitVec.ofInt 64 (Int.ofBytes bs) :=
  Env.load_of_bytesAt hl h

/-- The first 8 of 16 bytes in the frame. -/
theorem bytesAt_lo {m : MachineData} {o : Nat} {v : List UInt8} (h : BytesAt m.dmem (r.off o) v) :
    BytesAt m.dmem (r.off o) (v.take 8) := by
  rw [← List.take_append_drop 8 v] at h
  exact BytesAt.left h

/-- The last 8 of 16 bytes in the frame. -/
theorem bytesAt_hi {m : MachineData} {o : Nat} {v : List UInt8} (h : BytesAt m.dmem (r.off o) v)
    (hl : v.length = 16) : BytesAt m.dmem (r.off (o + 8)) (v.drop 8) := by
  have := BytesAt.slice h 8 8
  rwa [r.off_add, List.take_of_length_le (by simp [hl])] at this

/-- The key's root: its first 16 bytes, at `16`. -/
theorem root_bytes {m : MachineData} (h : r.Inputs m) :
    BytesAt m.dmem (r.off 16) r.pk.merkleRoot := by
  have := h.1
  rw [← List.take_append_drop 16 r.pkB] at this
  exact BytesAt.left this

theorem length_root : r.pk.merkleRoot.length = 16 := by
  simp [Run.pk, PublicKey.fromBytes, length_pkB]

theorem eval_next_path [Labels] {m : MachineData} {z : Nat}
    (h25 : Run.RegIs m .X25 (r.off (1084 + 16 * z))) :
    (Sym.bin .add .W64 (.reg .X25) (.lit 16)).eval (r.env m) = r.off (1084 + 16 * (z + 1)) := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
  rw [h25, show 1084 + 16 * (z + 1) = 1084 + 16 * z + 16 by omega, ← r.off_add (1084 + 16 * z) 16]

end

/-! ## The loop test -/

variable [NativeRustcArm.Host] {r : Run}

/-- The frame's state for a block after a call. -/
theorem post_match (hpre : r.Pre) {z : Nat} {m : MachineData} (hK : Keep r z m) :
    Match (r.env m) postS m :=
  r.match_frame hpre hK.1 ⟨known_ptr hK.2.2.2.2.2.2.2.2.2, known_ptr hK.1.2.1, trivial⟩
    trivial trivial trivial

/-- **The next level**: from `b61` below level 31, back at `b55` at level `z + 1` with the node. -/
theorem next (hp : Placed code r.k) (hpre : r.Pre) {z : Nat} {v : List UInt8}
    (hv : v.length = 16) {m : MachineData} (h : AtNode r z v m) (hz : z + 1 < 32) :
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun st ↦ st.pc = r.pc b55Offset ∧ r.AtFold (z + 1) v st.data) ⟨m, r.pc b61Offset⟩ := by
  obtain ⟨-, hK, hV⟩ := h
  have hwf := r.frame_wf hpre hK.1 (fun _ ↦ 0)
  refine blk r hp b61_in_code (List.cons_ne_nil _ _) run_b61 hwf (post_match hpre hK)
    fun st hm hpc ↦ .done _ ⟨?_, ?_⟩
  · obtain ⟨-, -, -, -, -, -, h23, -⟩ := hK
    rw [pc_cond hpc, labelAt r hp b55_in_code rfl]
    have : (SBool.cmp .eq .W64 (.reg .X23) (.lit 32)).not.eval (r.env m) = true := by
      simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, Env.ofMachine_regs]
      rw [h23]
      simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
      intro he
      have := congrArg BitVec.toNat he
      simp only [BitVec.toNat_ofNat] at this
      omega
    rw [this]
    rfl
  · have hd := hm.dmem_eq hwf rfl
    obtain ⟨hF, ⟨hpk, hsig⟩, h19, h20, h21, h22, h23, h24, h25, h26⟩ := hK
    have e9 : st.data.regs.getXReg .X9 =
        UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (v.take 8))) :=
      UInt64.toBitVec_inj.mp ((hm.regs .X9 _ rfl).trans (load_frame (bytesAt_lo hV)
        (by simp [hv])))
    have e8 : st.data.regs.getXReg .X8 =
        UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (v.drop 8))) :=
      UInt64.toBitVec_inj.mp ((hm.regs .X8 _ rfl).trans (load_frame (bytesAt_hi hV hv)
        (by simp [hv])))
    refine ⟨hz, Run.Frame.of_match r hpre hF hm hwf rfl rfl (by decide), ⟨?_, ?_⟩, ?_,
      regIs_reg hm rfl h23, regIs_reg hm rfl h24, (hm.regs .X25 _ rfl).trans (eval_next_path h25),
      regIs_reg hm rfl h20, regIs_reg hm rfl h22, regIs_reg hm rfl h19, regIs_reg hm rfl h21,
      regIs_ptr hm rfl⟩
    · rw [hd]; exact hpk
    · rw [hd]; exact hsig
    · rw [e9, e8, wordBytes_ofBytes (by simp [hv]), wordBytes_ofBytes (by simp [hv]),
        List.take_append_drop]

/-- **The last level**: from `b61` at level 31, the comparison of the node with the key's root
returned. -/
theorem last (hp : Placed code r.k) (hpre : r.Pre) {v : List UInt8} (hv : v.length = 16)
    {m : MachineData} (h : AtNode r 31 v m) :
    Eventually (step1 NativeRustcArm.Host.exe) (r.Done (v == r.pk.merkleRoot))
      ⟨m, r.pc b61Offset⟩ := by
  obtain ⟨-, hK, hV⟩ := h
  have hwf := r.frame_wf hpre hK.1 (fun _ ↦ 0)
  refine blk r hp b61_in_code (List.cons_ne_nil _ _) run_b61 hwf (post_match hpre hK)
    fun st hm hpc ↦ ?_
  obtain ⟨hF, hI, -, -, -, -, h23, -⟩ := hK
  have hpc' : st.pc = r.pc b62Offset := by
    rw [pc_cond hpc]
    have : (SBool.cmp .eq .W64 (.reg .X23) (.lit 32)).not.eval (r.env m) = false := by
      simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, Env.ofMachine_regs]
      rw [h23]
      rfl
    rw [this]
    rfl
  refine pc_at hpc' (blk r hp b62_in_code (List.cons_ne_nil _ _) (exec_after run_b61 run_b62)
    hwf hm fun st₂ hm₂ hpc₂ ↦ pc_at ((show st₂.pc = _ from hpc₂).trans (labelAt r hp b45_in_code rfl))
      (done_of_epilogue r hp hpre st₂.data (Run.Frame.of_match r hpre hF hm₂ hwf rfl rfl
        (by decide)) ?_))
  have hR := root_bytes hI
  have hl9 := load_frame (bytesAt_lo hV) (by simp [hv])
  have hl8 := load_frame (o := 2712) (bytesAt_hi hV hv) (by simp [hv])
  have hr0 := load_frame (bytesAt_lo hR) (by simp [length_root])
  have hr1 := load_frame (o := 24) (bytesAt_hi hR length_root) (by simp [length_root])
  apply UInt64.toBitVec_inj.mp
  rw [← getXReg_X0, hm₂.regs .X0 _ rfl]
  simp only [Sym.eval, SBool.eval, CmpOp.apply, low_W64]
  rw [hl9, hl8, hr0, hr1, ofBytes_beq (by simp [hv]) (by simp [length_root]),
    ofBytes_beq (by simp [hv]) (by simp [length_root]), beq_halves v r.pk.merkleRoot]
  cases v.take 8 == r.pk.merkleRoot.take 8 <;> cases v.drop 8 == r.pk.merkleRoot.drop 8 <;> rfl

end

end NativeRustcArm.XmssVerifyProof.Fold
