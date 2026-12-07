module

public import NativeRustcArm.XmssVerify.Leaf.Exec
public import NativeRustcArm.XmssVerify.Epilogue
public import NativeRustc.Xmss.Model

/-!
# The leaf's glue

What every state of the leaf keeps (`Base`: the frame, the inputs, the path's address at `0`, X26
the key) after a block (`Base.of_match`) and after a call (`Base.of_call`); the bytes of a load
(`bytes_load`), the parameter `P` at `32` (`pp_bytes`), the leaf's address (`address_leaf`,
`u32Bytes_byteOf`), the hash's length (`length_hashBytes`).
-/

namespace NativeRustcArm.XmssVerifyProof.Leaf

open NativeRustc NativeRustc.Xmss NativeRustcArm.Sym LeanVM.Protocol.KeccakHash

public section

variable {r : Run}

/-- What every state of the leaf keeps: the frame, the inputs, the path's address at `0`, X26 the
key. -/
@[expose] def Base (r : Run) (m : MachineData) : Prop :=
  r.Frame m ∧ r.Inputs m ∧ r.WordAt m 0 (r.addr 1084) ∧ Run.RegIs m .X26 (r.off 16)

theorem length_pkB : r.pkB.length = 32 := r.hpk

theorem length_sigMem' : (sigMem r.sig).length = 1556 := SigMemBytes.length_sigMem r.sigB r.hsig

/-- The leaf's address: `e`, then `0, 0, 0, 2` and 8 zero bytes. -/
theorem address_leaf (e : UInt32) :
    address (tweak 2 0 e) = u32Bytes e ++ ([0, 0, 0, 2] ++ List.replicate 8 0) := by
  simp only [address, tweak, List.append_assoc]
  rfl

/-- `e`'s four bytes, those of its word. -/
theorem u32Bytes_byteOf (e : UInt32) :
    (List.range 4).map (byteOf e.toUInt64.toBitVec) = u32Bytes e := by
  simp only [u32Bytes, leBytes]
  refine List.map_congr_left fun i _ ↦ ?_
  simp only [byteOf, UInt64.toNat_toBitVec, UInt32.toNat_toUInt64, Nat.pow_mul]

theorem length_hashBytes (a : List UInt8) : (Keccak.hashBytes a).length = 32 := by
  simp [Keccak.hashBytes, digestBytes, length_wordBytes]

variable [Labels]

/-- **`Base` after a block** writing nowhere below `1616`, keeping SP, X29 and X26. -/
theorem Base.of_match (hpre : r.Pre) {m m' : MachineData} (hB : Base r m) {vars : Nat → BitVec 64}
    {S : SState} (hm : Match (r.env m vars) S m') (hwf : (r.env m vars).WF)
    (hsp : S.sp = .ptr 0 0) (hx29 : S.reg .X29 = some (.ptr 0 4688))
    (hx26 : S.reg .X26 = some (.ptr 0 16)) (hw : Run.frameWrites S = true)
    (hn : Run.noWriteIn S 0 1616 = true) : Base r m' := by
  obtain ⟨hF, ⟨hpk, hsig⟩, h0, -⟩ := hB
  refine ⟨Run.Frame.of_match r hpre hF hm hwf hsp hx29 hw, ⟨?_, ?_⟩, ?_, regIs_ptr hm hx26⟩
  · exact r.bytesAt_kept hpre hm hwf (by have := @length_pkB r; omega) hpk
      (noWriteIn_mono hn (by omega) (by have := @length_pkB r; omega))
  · exact r.bytesAt_kept hpre hm hwf (by have := @length_sigMem' r; omega) hsig
      (noWriteIn_mono hn (by omega) (by have := @length_sigMem' r; omega))
  · exact r.bytesAt_kept hpre hm hwf (by simp [length_wordBytes]) h0
      (noWriteIn_mono hn (by omega) (by simp only [length_wordBytes]; omega))

/-- **`Base` after a call** changing the frame's bytes `a .. a + n`, at or above `1616`. -/
theorem Base.of_call (hpre : r.Pre) {m m' : MachineData} (hB : Base r m) (hS : Saved m m')
    {a n N : Nat} (ha : 1616 ≤ a) (han : a + n ≤ 4688) (hN : N ≤ finalizeStack)
    (hout : SameOutside m.dmem m'.dmem (r.CallOut m a n N)) : Base r m' := by
  obtain ⟨hF, ⟨hpk, hsig⟩, h0, h26⟩ := hB
  refine ⟨r.frame_of_call hpre hF hS han hN hout, ⟨?_, ?_⟩, ?_, RegIs.of_saved hS rfl h26⟩
  · exact r.bytesAt_of_call hpre hF (by omega) hN hout (by have := @length_pkB r; omega)
      (by have := @length_pkB r; omega) hpk
  · exact r.bytesAt_of_call hpre hF (by omega) hN hout (by have := @length_sigMem' r; omega)
      (by have := @length_sigMem' r; omega) hsig
  · exact r.bytesAt_of_call hpre hF (by omega) hN hout (by simp [length_wordBytes])
      (by simp only [length_wordBytes]; omega) h0

omit [Labels] in
/-- **The bytes of a load** of the frame's `n ≤ 8` bytes `bs` at `o`. -/
theorem bytes_load {m : MachineData} {vars : Nat → BitVec 64} {o n : Nat} {bs : List UInt8}
    (h : BytesAt m.dmem (r.off o) bs) (hl : bs.length = n) (hn : n ≤ 8) :
    (List.range n).map (byteOf ((r.env m vars).load 0 o n)) = bs := by
  subst hl
  apply List.ext_getElem (by simp)
  intro t h1 h2
  rw [List.getElem_map, List.getElem_range, byteOf_load h2 hn]
  show (m.dmem.get? (r.base + BitVec.ofNat 64 (o + t))).getD 0 = _
  rw [show r.base + BitVec.ofNat 64 (o + t) = r.off o + BitVec.ofNat 64 t by
    rw [Run.off_add]; rfl, h t h2]
  rfl

omit [Labels] in
/-- **A word loaded** from the frame's 8 bytes holding it. -/
theorem load_word {m : MachineData} {vars : Nat → BitVec 64} {o : Nat} {w : UInt64}
    (h : r.WordAt m o w) : (r.env m vars).load 0 o 8 = w.toBitVec := by
  rw [Env.load_of_bytesAt (length_wordBytes w) (by exact h), ofInt_ofBytes_wordBytes]

omit [Labels] in
/-- `P`: the key's last 16 bytes, at `32`. -/
theorem pp_bytes {m : MachineData} (h : r.Inputs m) : bytesOf m.dmem (r.off 32) 16 = r.pp := by
  have hs := BytesAt.slice h.1 16 16
  rw [r.off_add, List.take_of_length_le (by rw [List.length_drop, length_pkB])] at hs
  have := bytesOf_of_bytesAt hs
  rwa [List.length_drop, length_pkB] at this


end

end NativeRustcArm.XmssVerifyProof.Leaf
