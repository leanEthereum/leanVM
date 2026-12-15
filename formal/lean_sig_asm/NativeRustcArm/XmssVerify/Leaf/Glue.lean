module

public import NativeRustcArm.XmssVerify.Leaf.Exec
public import NativeRustcArm.XmssVerify.Epilogue
public import NativeRustc.Xmss.Model

/-!
# The leaf's glue

What every state of the leaf keeps (`Base`: the frame, the inputs, the leaf index at `12` and
big-endian at `468`, X24 and X27) after a block (`Base.of_match`) and after a call
(`Base.of_call`); a 4-byte word loaded (`load_word32`), bytes loaded one a register
(`regs_of_loads`), the leaf's address (`adrs_leaf`).
-/

namespace NativeRustcArm.XmssVerifyProof.Leaf

open NativeRustc NativeRustc.Xmss NativeRustcArm.Sym LeanVM.Protocol.KeccakHash

public section

variable {r : Run}

/-- What every state of the leaf keeps: the frame, the inputs, the leaf index at `12` and big-endian
at `468`, X24 `base + 6144`, X27 `base + 2856`. -/
@[expose] def Base (r : Run) (m : MachineData) : Prop :=
  r.Frame m ∧ r.Inputs m ∧ r.Word32At m 12 r.e ∧ BytesAt m.dmem (r.off 468) (be32 r.e) ∧
    Run.RegIs m .X24 (r.off 6144) ∧ Run.RegIs m .X27 (r.off 2856)

/-- The leaf's address: nine zero bytes, the type `1`, `e` big-endian, eight zero bytes. -/
theorem adrs_leaf (e : UInt32) :
    adrs 1 e 0 0 = List.replicate 9 0 ++ ([1] ++ (be32 e ++ List.replicate 8 0)) := by
  simp only [adrs, List.append_assoc]
  rfl

variable [Labels]

/-- **`Base` but for X27 after a block** writing nowhere below `6168`, keeping SP, X24 and X29. -/
theorem Base.of_match' (hpre : r.Pre) {m m' : MachineData} (hB : Base r m)
    {vars : Nat → BitVec 64} {S : SState} (hm : Match (r.env m vars) S m')
    (hwf : (r.env m vars).WF) (hsp : S.sp = .ptr 0 0) (hx29 : S.reg .X29 = some (.ptr 0 6512))
    (hx24 : S.reg .X24 = some (.ptr 0 6144)) (hw : Run.frameWrites S = true)
    (hn : Run.noWriteIn S 0 6168 = true) :
    r.Frame m' ∧ r.Inputs m' ∧ r.Word32At m' 12 r.e ∧ BytesAt m'.dmem (r.off 468) (be32 r.e) ∧
      Run.RegIs m' .X24 (r.off 6144) := by
  obtain ⟨hF, ⟨hpk, hsig⟩, h8, h468, -, -⟩ := hB
  refine ⟨Run.Frame.of_match r hpre hF hm hwf hsp hx29 hw, ⟨?_, ?_⟩, ?_, ?_, regIs_ptr hm hx24⟩
  · exact r.bytesAt_kept hpre hm hwf (by have := length_pkB r; omega) hpk
      (noWriteIn_mono hn (by omega) (by have := length_pkB r; omega))
  · exact r.bytesAt_kept hpre hm hwf (by have := length_sigMem' r; omega) hsig
      (noWriteIn_mono hn (by omega) (by have := length_sigMem' r; omega))
  · exact r.bytesAt_kept hpre hm hwf (by simp [length_u32Bytes]) h8
      (noWriteIn_mono hn (by omega) (by simp only [length_u32Bytes]; omega))
  · exact r.bytesAt_kept hpre hm hwf (by simp [length_be32]) h468
      (noWriteIn_mono hn (by omega) (by simp only [length_be32]; omega))

/-- **`Base` after a block** writing nowhere below `6168`, keeping SP, X24, X27 and X29. -/
theorem Base.of_match (hpre : r.Pre) {m m' : MachineData} (hB : Base r m) {vars : Nat → BitVec 64}
    {S : SState} (hm : Match (r.env m vars) S m') (hwf : (r.env m vars).WF)
    (hsp : S.sp = .ptr 0 0) (hx29 : S.reg .X29 = some (.ptr 0 6512))
    (hx24 : S.reg .X24 = some (.ptr 0 6144)) (hx27 : S.reg .X27 = some (.ptr 0 2856))
    (hw : Run.frameWrites S = true) (hn : Run.noWriteIn S 0 6168 = true) : Base r m' :=
  let ⟨h1, h2, h3, h4, h5⟩ := Base.of_match' hpre hB hm hwf hsp hx29 hx24 hw hn
  ⟨h1, h2, h3, h4, h5, regIs_ptr hm hx27⟩

/-- **`Base` after a call** changing the frame's bytes `a .. a + n`, at or above `2776`. -/
theorem Base.of_call (hpre : r.Pre) {m m' : MachineData} (hB : Base r m) (hS : Saved m m')
    {a n N : Nat} (ha : 2776 ≤ a) (han : a + n ≤ 6512) (hN : N ≤ hashStack)
    (hout : SameOutside m.dmem m'.dmem (r.CallOut m a n N)) : Base r m' := by
  obtain ⟨hF, ⟨hpk, hsig⟩, h8, h468, h24, h27⟩ := hB
  refine ⟨r.frame_of_call hpre hF hS han hN hout, ⟨?_, ?_⟩, ?_, ?_, RegIs.of_saved hS rfl h24,
    RegIs.of_saved hS rfl h27⟩
  · exact r.bytesAt_of_call hpre hF (by omega) hN hout (by have := length_pkB r; omega)
      (by have := length_pkB r; omega) hpk
  · exact r.bytesAt_of_call hpre hF (by omega) hN hout (by have := length_sigMem' r; omega)
      (by have := length_sigMem' r; omega) hsig
  · exact r.bytesAt_of_call hpre hF (by omega) hN hout (by simp [length_u32Bytes])
      (by simp only [length_u32Bytes]; omega) h8
  · exact r.bytesAt_of_call hpre hF (by omega) hN hout (by simp [length_be32])
      (by simp only [length_be32]; omega) h468

omit [Labels] in
/-- **A 4-byte word loaded** from the frame's 4 bytes holding it. -/
theorem load_word32 {m : MachineData} {vars : Nat → BitVec 64} {o : Nat} {e : UInt32}
    (h : r.Word32At m o e) : (r.env m vars).load 0 o 4 = e.toUInt64.toBitVec := by
  rw [Env.load_of_bytesAt (length_u32Bytes e) (by exact h), ← u32Bytes_byteOf]
  have hb := ofBytes_byteOf e.toUInt64.toBitVec 0 4
  simp only [Nat.zero_add] at hb
  rw [hb, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  have := e.toNat_lt
  simp only [BitVec.toNat_ofNat, UInt64.toNat_toBitVec, UInt32.toNat_toUInt64]
  omega

/-- **Bytes loaded one a register**: where a block loads the frame's byte `o + i` into register
`i` of `ys`, the registers hold the bytes at `o`. -/
theorem regs_of_loads {m m' : MachineData} {S : SState} (hm : Match (r.env m) S m')
    {ys : List XReg} {o : Nat}
    (hS : (List.range ys.length).all (fun i ↦ S.reg (ys.getD i .X0) == some (.load 0 (o + i) 1)) =
      true)
    {bs : List UInt8} (hl : bs.length = ys.length) (hb : BytesAt m.dmem (r.off o) bs) :
    ys.map m'.regs.getXReg = bs.map UInt8.toUInt64 := by
  apply List.ext_getElem (by simp [hl])
  intro i h1 h2
  simp only [List.length_map] at h1 h2
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hS
  have hy := hS i h1
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at hy
  rw [List.getElem_map, List.getElem_map]
  apply UInt64.toBitVec_inj.mp
  rw [hm.regs _ _ hy]
  have hbi : BytesAt (r.env m).mem0 ((r.env m).base 0 + BitVec.ofNat 64 (o + i)) [bs[i]] := by
    intro t ht
    simp only [List.length_singleton, Nat.lt_one_iff] at ht
    subst ht
    have := hb i h2
    rw [r.off_add] at this
    rw [BitVec.add_zero]
    exact this
  show (r.env m).load 0 (o + i) 1 = _
  rw [Env.load_of_bytesAt (n := 1) rfl hbi]
  show BitVec.ofInt 64 (0 * 256 + (bs[i].toNat : Int)) = _
  apply BitVec.eq_of_toNat_eq
  simp

end

end NativeRustcArm.XmssVerifyProof.Leaf
