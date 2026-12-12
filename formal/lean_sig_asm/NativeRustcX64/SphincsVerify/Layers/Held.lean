module

public import NativeRustcX64.SphincsVerify.Layers.Calls

/-!
# What the layers keep

`Held`: the key and the parsed signature (`Run.Inputs`) and the index's words (`Run.Spills`), none
of which a block of the layers or a callee writes. `LI`: the frame's invariant and `Held`. `Held`
after a block (`Held.of_block`, the writes of the block's literal state checked by `liKeep`) and
after a call (`Held.of_call`).
-/

namespace NativeRustcX64.SphincsVerifyProof.Layers

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym LeanVM.Protocol.KeccakHash

@[expose] public section

/-- **What the layers keep**: the key and the parsed signature, the index's words. -/
def Held (r : Run) (m : MachineData) : Prop := r.Inputs m ∧ r.Spills m

/-- **The layers' invariant**: the frame's, and `Held`. -/
def LI (r : Run) [Labels] (m : MachineData) : Prop := r.Frame m ∧ Held r m

/-- No write of the state touches what `Held` covers. -/
def liKeep (S : SState) : Bool :=
  Run.noWriteIn S 40 36 && Run.noWriteIn S 8696 5646 && Run.noWriteIn S 792 8 && Run.noWriteIn S 800 8 &&
    Run.noWriteIn S 808 8

end

public section

variable (r : Run) [Labels]

omit [Labels] in
theorem length_sigImage : (sigImage r.sig).length = 5646 := SigMemBytes.length_sigMem (sb := r.sigB) r.hsig

omit [Labels] in
/-- `Held` depends on the data memory only. -/
theorem Held.of_dmem {m m' : MachineData} (hd : m'.dmem = m.dmem) (h : Held r m) : Held r m' := by
  unfold Held Run.Inputs Run.Spills Run.WordAt at *
  rw [hd]
  exact h

/-- **`Held` after a block** that writes none of it. -/
theorem Held.of_block (hpre : r.Pre) {m m' : MachineData} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {S : SState} (h : Held r m) (hm : Match (r.env m vars ret) S m')
    (hwf : (r.env m vars ret).WF) (hk : liKeep S = true) : Held r m' := by
  obtain ⟨⟨hpk, hsig⟩, h808, h800, h792⟩ := h
  simp only [liKeep, Bool.and_eq_true] at hk
  obtain ⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩ := hk
  have w : ∀ {o : Nat} {v : UInt64}, o + 8 ≤ 14392 → BytesAt m.dmem (r.off o) (wordBytes v) →
      Run.noWriteIn S o 8 = true → BytesAt m'.dmem (r.off o) (wordBytes v) := fun ho h hn ↦
    r.bytesAt_kept hpre hm hwf (by rw [length_wordBytes]; exact ho) h (by rw [length_wordBytes]; exact hn)
  exact ⟨⟨r.bytesAt_kept hpre hm hwf (by rw [r.hpk]; omega) hpk (by rw [r.hpk]; exact k1),
    r.bytesAt_kept hpre hm hwf (by rw [length_sigImage]; omega) hsig
      (by rw [length_sigImage]; exact k2)⟩,
    w (by omega) h808 k5, w (by omega) h800 k4, w (by omega) h792 k3⟩

/-- **`Held` after a call** that changed the frame's bytes `a .. a + n` and the callee's stack. -/
theorem Held.of_call (hpre : r.Pre) {m m' : MachineData} (hc : r.AtCall m) {a n N : Nat}
    (ha : a + n ≤ 14392) (hN : N ≤ wotsLeafStack)
    (hout : SameOutside m.dmem m'.dmem (r.CallOut m a n N))
    (hd1 : 76 ≤ a ∨ a + n ≤ 40) (hd2 : 816 ≤ a ∨ a + n ≤ 792) (hd3 : 14342 ≤ a ∨ a + n ≤ 8696)
    (h : Held r m) : Held r m' := by
  obtain ⟨⟨hpk, hsig⟩, h808, h800, h792⟩ := h
  have w : ∀ {o : Nat} {v : UInt64}, o + 8 ≤ 14392 → (816 ≤ a ∨ a + n ≤ 792) →
      (o + 8 ≤ a ∨ a + n ≤ o) → BytesAt m.dmem (r.off o) (wordBytes v) →
      BytesAt m'.dmem (r.off o) (wordBytes v) := fun ho _ hd h ↦
    r.bytesAt_of_call hpre hc ha hN hout (by rw [length_wordBytes]; exact ho)
      (by rw [length_wordBytes]; exact hd) h
  exact ⟨⟨r.bytesAt_of_call hpre hc ha hN hout (by rw [r.hpk]; omega) (by rw [r.hpk]; omega) hpk,
    r.bytesAt_of_call hpre hc ha hN hout (by rw [length_sigImage]; omega)
      (by rw [length_sigImage]; omega) hsig⟩,
    w (by omega) hd2 (by omega) h808, w (by omega) hd2 (by omega) h800,
    w (by omega) hd2 (by omega) h792⟩

end

end NativeRustcX64.SphincsVerifyProof.Layers
