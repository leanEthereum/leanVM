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
def LI (r : Run) [Kraken.Labels] (m : MachineData) : Prop := r.Frame m ∧ Held r m

/-- No write of the state touches what `Held` covers. -/
def liKeep (S : SState) : Bool :=
  Run.noWriteIn S 40 40 && Run.noWriteIn S 1568 6772 && Run.noWriteIn S 108 4 &&
    Run.noWriteIn S 112 8 && Run.noWriteIn S 120 8

end

public section

theorem length_take4 (w : UInt64) : ((wordBytes w).take 4).length = 4 := by
  simp [length_wordBytes]

variable (r : Run) [Kraken.Labels]

omit [Kraken.Labels] in
theorem length_sigImage : (sigImage r.sig).length = 6772 := SigMemBytes.length_sigMem (sb := r.sigB) r.hsig

omit [Kraken.Labels] in
/-- `Held` depends on the data memory only. -/
theorem Held.of_dmem {m m' : MachineData} (hd : m'.dmem = m.dmem) (h : Held r m) : Held r m' := by
  unfold Held Run.Inputs Run.Spills Run.WordAt at *
  rw [hd]
  exact h

/-- **`Held` after a block** that writes none of it. -/
theorem Held.of_block (hpre : r.Pre) {m m' : MachineData} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {S : SState} (h : Held r m) (hm : Match (r.env m vars ret) S m')
    (hwf : (r.env m vars ret).WF) (hk : liKeep S = true) : Held r m' := by
  obtain ⟨⟨hpk, hsig⟩, h144, h152, h128⟩ := h
  simp only [liKeep, Bool.and_eq_true] at hk
  obtain ⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩ := hk
  have w : ∀ {o : Nat} {v : UInt64}, o + 8 ≤ 16936 → BytesAt m.dmem (r.off o) (wordBytes v) →
      Run.noWriteIn S o 8 = true → BytesAt m'.dmem (r.off o) (wordBytes v) := fun ho h hn ↦
    r.bytesAt_kept hpre hm hwf (by rw [length_wordBytes]; exact ho) h (by rw [length_wordBytes]; exact hn)
  exact ⟨⟨r.bytesAt_kept hpre hm hwf (by rw [r.hpk]; omega) hpk (by rw [r.hpk]; exact k1),
    r.bytesAt_kept hpre hm hwf (by rw [length_sigImage]; omega) hsig
      (by rw [length_sigImage]; exact k2)⟩,
    w (by omega) h144 k4, w (by omega) h152 k5,
    r.bytesAt_kept hpre hm hwf (by rw [length_take4]; omega) h128 (by rw [length_take4]; exact k3)⟩

/-- **`Held` after a call** that changed the frame's bytes `a .. a + n` and the callee's stack. -/
theorem Held.of_call (hpre : r.Pre) {m m' : MachineData} (hc : r.AtCall m) {a n N : Nat}
    (ha : a + n ≤ 16936) (hN : N ≤ wotsLeafStack)
    (hout : SameOutside m.dmem m'.dmem (r.CallOut m a n N))
    (hd1 : 80 ≤ a ∨ a + n ≤ 40) (hd2 : 128 ≤ a ∨ a + n ≤ 108) (hd3 : 8340 ≤ a ∨ a + n ≤ 1568)
    (h : Held r m) : Held r m' := by
  obtain ⟨⟨hpk, hsig⟩, h144, h152, h128⟩ := h
  have w : ∀ {o : Nat} {v : UInt64}, o + 8 ≤ 16936 → (o + 8 ≤ a ∨ a + n ≤ o) →
      BytesAt m.dmem (r.off o) (wordBytes v) → BytesAt m'.dmem (r.off o) (wordBytes v) :=
    fun ho hd h ↦ r.bytesAt_of_call hpre hc ha hN hout (by rw [length_wordBytes]; exact ho)
      (by rw [length_wordBytes]; exact hd) h
  exact ⟨⟨r.bytesAt_of_call hpre hc ha hN hout (by rw [r.hpk]; omega) (by rw [r.hpk]; omega) hpk,
    r.bytesAt_of_call hpre hc ha hN hout (by rw [length_sigImage]; omega)
      (by rw [length_sigImage]; omega) hsig⟩,
    w (by omega) (by omega) h144, w (by omega) (by omega) h152,
    r.bytesAt_of_call hpre hc ha hN hout (by rw [length_take4]; omega) (by rw [length_take4]; omega)
      h128⟩

end

end NativeRustcX64.SphincsVerifyProof.Layers
