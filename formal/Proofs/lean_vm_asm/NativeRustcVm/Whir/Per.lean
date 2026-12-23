module

public import NativeRustcVm.Rodata
public import NativeRustcVm.MemLemmas
public meta import NativeRustcVm.Rodata

/-!
# `PER_CHALLENGE`'s bytes

Byte `d` of `PER_CHALLENGE` (`d ≤ 192`) is `192 / d` (`0` at `0`, as Lean's division).
-/

namespace NativeRustcVm.Whir

open NativeRustcVm.Data

@[expose] public section

theorem perChallenge_length : Item.perChallenge.bytes.length = 193 := by native_decide

theorem perChallenge_getElem? :
    ∀ d : Fin 193, Item.perChallenge.bytes[d.val]? = some (UInt8.ofNat (192 / d.val)) := by
  native_decide

/-- **Byte `d`** of `PER_CHALLENGE` at its address. -/
theorem perChallenge_byte {m : Mem 64} {a : BitVec 64} (h : BytesAt m a Item.perChallenge.bytes)
    {d : Nat} (hd : d < 193) : BytesAt m (a + BitVec.ofNat 64 d) [UInt8.ofNat (192 / d)] := by
  have := h.slice d 1
  have e : (Item.perChallenge.bytes.drop d).take 1 = [UInt8.ofNat (192 / d)] := by
    rw [List.take_one, List.head?_drop, perChallenge_getElem? ⟨d, hd⟩]
    rfl
  rwa [e] at this

end

end NativeRustcVm.Whir
