module

public import NativeRustcArm.XmssVerify.Leaf.Exec
public import NativeRustcArm.XmssVerify.Epilogue
public import NativeRustc.Xmss.Model

/-!
# The leaf's glue

What every state of the leaf keeps (`Base`: the frame, the inputs, the path's address at `0`, X26
the key) after a block (`Base.of_match`) and after a call (`Base.of_call`); a word loaded
(`load_word`), the leaf's address (`address_leaf`).
-/

namespace NativeRustcArm.XmssVerifyProof.Leaf

open NativeRustc NativeRustc.Xmss NativeRustcArm.Sym LeanVM.Protocol.KeccakHash

public section

variable {r : Run}

/-- What every state of the leaf keeps: the frame, the inputs, the path's address at `0`, X26 the
key. -/
@[expose] def Base (r : Run) (m : MachineData) : Prop :=
  r.Frame m ∧ r.Inputs m ∧ r.WordAt m 0 (r.addr 1084) ∧ Run.RegIs m .X26 (r.off 16)

/-- The leaf's address: `e`, then `0, 0, 0, 2` and 8 zero bytes. -/
theorem address_leaf (e : UInt32) :
    address (tweak 2 0 e) = u32Bytes e ++ ([0, 0, 0, 2] ++ List.replicate 8 0) := by
  simp only [address, tweak, List.append_assoc]
  rfl

variable [Labels]

/-- **`Base` after a block** writing nowhere below `1616`, keeping SP, X29 and X26. -/
theorem Base.of_match (hpre : r.Pre) {m m' : MachineData} (hB : Base r m) {vars : Nat → BitVec 64}
    {S : SState} (hm : Match (r.env m vars) S m') (hwf : (r.env m vars).WF)
    (hsp : S.sp = .ptr 0 0) (hx29 : S.reg .X29 = some (.ptr 0 4688))
    (hx26 : S.reg .X26 = some (.ptr 0 16)) (hw : Run.frameWrites S = true)
    (hn : Run.noWriteIn S 0 1616 = true) : Base r m' := by
  obtain ⟨hF, ⟨hpk, hsig⟩, h0, -⟩ := hB
  refine ⟨Run.Frame.of_match r hpre hF hm hwf hsp hx29 hw, ⟨?_, ?_⟩, ?_, regIs_ptr hm hx26⟩
  · exact r.bytesAt_kept hpre hm hwf (by have := length_pkB r; omega) hpk
      (noWriteIn_mono hn (by omega) (by have := length_pkB r; omega))
  · exact r.bytesAt_kept hpre hm hwf (by have := length_sigMem' r; omega) hsig
      (noWriteIn_mono hn (by omega) (by have := length_sigMem' r; omega))
  · exact r.bytesAt_kept hpre hm hwf (by simp [length_wordBytes]) h0
      (noWriteIn_mono hn (by omega) (by simp only [length_wordBytes]; omega))

/-- **`Base` after a call** changing the frame's bytes `a .. a + n`, at or above `1616`. -/
theorem Base.of_call (hpre : r.Pre) {m m' : MachineData} (hB : Base r m) (hS : Saved m m')
    {a n N : Nat} (ha : 1616 ≤ a) (han : a + n ≤ 4688) (hN : N ≤ finalizeStack)
    (hout : SameOutside m.dmem m'.dmem (r.CallOut m a n N)) : Base r m' := by
  obtain ⟨hF, ⟨hpk, hsig⟩, h0, h26⟩ := hB
  refine ⟨r.frame_of_call hpre hF hS han hN hout, ⟨?_, ?_⟩, ?_, RegIs.of_saved hS rfl h26⟩
  · exact r.bytesAt_of_call hpre hF (by omega) hN hout (by have := length_pkB r; omega)
      (by have := length_pkB r; omega) hpk
  · exact r.bytesAt_of_call hpre hF (by omega) hN hout (by have := length_sigMem' r; omega)
      (by have := length_sigMem' r; omega) hsig
  · exact r.bytesAt_of_call hpre hF (by omega) hN hout (by simp [length_wordBytes])
      (by simp only [length_wordBytes]; omega) h0

omit [Labels] in
/-- **A word loaded** from the frame's 8 bytes holding it. -/
theorem load_word {m : MachineData} {vars : Nat → BitVec 64} {o : Nat} {w : UInt64}
    (h : r.WordAt m o w) : (r.env m vars).load 0 o 8 = w.toBitVec := by
  rw [Env.load_of_bytesAt (length_wordBytes w) (by exact h), ofInt_ofBytes_wordBytes]


end

end NativeRustcArm.XmssVerifyProof.Leaf
