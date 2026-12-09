module

public import NativeRustcArm.XmssVerify.Leaf.Exec
public import NativeRustcArm.XmssVerify.Epilogue
public import NativeRustc.Xmss.Model

/-!
# The leaf's glue

What every state of the leaf keeps (`Base`: the frame, the inputs, the leaf index at `8` and
big-endian at `28`, X23 and X28) after a block (`Base.of_match`) and after a call (`Base.of_call`);
a word loaded (`load_word`), bytes loaded one a register (`regs_of_loads`), the leaf's address
(`adrs_leaf`).
-/

namespace NativeRustcArm.XmssVerifyProof.Leaf

open NativeRustc NativeRustc.Xmss NativeRustcArm.Sym LeanVM.Protocol.KeccakHash

public section

variable {r : Run}

/-- What every state of the leaf keeps: the frame, the inputs, the leaf index at `8` and big-endian
at `28`, X23 a chain step's address `base + 4720`, X28 the digits `base + 3264`. -/
@[expose] def Base (r : Run) (m : MachineData) : Prop :=
  r.Frame m ∧ r.Inputs m ∧ r.WordAt m 8 r.e.toUInt64 ∧ BytesAt m.dmem (r.off 28) (be32 r.e) ∧
    Run.RegIs m .X23 (r.off 4720) ∧ Run.RegIs m .X28 (r.off 3264)

/-- The leaf's address: nine zero bytes, the type `1`, `e` big-endian, eight zero bytes. -/
theorem adrs_leaf (e : UInt32) :
    adrs 1 e 0 0 = List.replicate 9 0 ++ ([1] ++ (be32 e ++ List.replicate 8 0)) := by
  simp only [adrs, List.append_assoc]
  rfl

variable [Labels]

/-- **`Base` after a block** writing nowhere below `1968`, keeping SP, X23, X28 and X29. -/
theorem Base.of_match (hpre : r.Pre) {m m' : MachineData} (hB : Base r m) {vars : Nat → BitVec 64}
    {S : SState} (hm : Match (r.env m vars) S m') (hwf : (r.env m vars).WF)
    (hsp : S.sp = .ptr 0 0) (hx29 : S.reg .X29 = some (.ptr 0 5088))
    (hx23 : S.reg .X23 = some (.ptr 0 4720)) (hx28 : S.reg .X28 = some (.ptr 0 3264))
    (hw : Run.frameWrites S = true) (hn : Run.noWriteIn S 0 1968 = true) : Base r m' := by
  obtain ⟨hF, ⟨hpk, hsig⟩, h8, h28, -, -⟩ := hB
  refine ⟨Run.Frame.of_match r hpre hF hm hwf hsp hx29 hw, ⟨?_, ?_⟩, ?_, ?_, regIs_ptr hm hx23,
    regIs_ptr hm hx28⟩
  · exact r.bytesAt_kept hpre hm hwf (by have := length_pkB r; omega) hpk
      (noWriteIn_mono hn (by omega) (by have := length_pkB r; omega))
  · exact r.bytesAt_kept hpre hm hwf (by have := length_sigMem' r; omega) hsig
      (noWriteIn_mono hn (by omega) (by have := length_sigMem' r; omega))
  · exact r.bytesAt_kept hpre hm hwf (by simp [length_wordBytes]) h8
      (noWriteIn_mono hn (by omega) (by simp only [length_wordBytes]; omega))
  · exact r.bytesAt_kept hpre hm hwf (by simp [length_be32]) h28
      (noWriteIn_mono hn (by omega) (by simp only [length_be32]; omega))

/-- **`Base` after a call** changing the frame's bytes `a .. a + n`, at or above `1968`. -/
theorem Base.of_call (hpre : r.Pre) {m m' : MachineData} (hB : Base r m) (hS : Saved m m')
    {a n N : Nat} (ha : 1968 ≤ a) (han : a + n ≤ 5088) (hN : N ≤ hashStack)
    (hout : SameOutside m.dmem m'.dmem (r.CallOut m a n N)) : Base r m' := by
  obtain ⟨hF, ⟨hpk, hsig⟩, h8, h28, h23, h28'⟩ := hB
  refine ⟨r.frame_of_call hpre hF hS han hN hout, ⟨?_, ?_⟩, ?_, ?_, RegIs.of_saved hS rfl h23,
    RegIs.of_saved hS rfl h28'⟩
  · exact r.bytesAt_of_call hpre hF (by omega) hN hout (by have := length_pkB r; omega)
      (by have := length_pkB r; omega) hpk
  · exact r.bytesAt_of_call hpre hF (by omega) hN hout (by have := length_sigMem' r; omega)
      (by have := length_sigMem' r; omega) hsig
  · exact r.bytesAt_of_call hpre hF (by omega) hN hout (by simp [length_wordBytes])
      (by simp only [length_wordBytes]; omega) h8
  · exact r.bytesAt_of_call hpre hF (by omega) hN hout (by simp [length_be32])
      (by simp only [length_be32]; omega) h28

omit [Labels] in
/-- **A word loaded** from the frame's 8 bytes holding it. -/
theorem load_word {m : MachineData} {vars : Nat → BitVec 64} {o : Nat} {w : UInt64}
    (h : r.WordAt m o w) : (r.env m vars).load 0 o 8 = w.toBitVec := by
  rw [Env.load_of_bytesAt (length_wordBytes w) (by exact h), ofInt_ofBytes_wordBytes]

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
