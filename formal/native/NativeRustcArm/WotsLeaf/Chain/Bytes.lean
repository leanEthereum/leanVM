module

public import NativeRustcArm.WotsLeaf.Chain.Basic

/-!
# A step's address and payload, as `b15` writes them

`b15` builds the step's address at `3096` from the frame's `e` (32), `hi` (36) and `hi >> 16`
(28), the type and step byte `1 | pos << 5` and eight zeros (`addr_bytes`), and the payload at
`2344` from the chain's value at `2328`, the chain's index X28 and eight zeros
(`payload_bytes`), given what its literal post-state writes there.
-/

namespace NativeRustcArm.WotsLeafProof

open NativeRustc NativeRustc.Xmss NativeRustcArm.Sym LeanVM.Protocol.KeccakHash

public section

variable {r : Run} [Labels]

/-- **The step's address** at `3096`. -/
theorem addr_bytes {x E : List UInt8} {m m' : MachineData} {S : SState}
    (hm : Match (r.env m) S m') (hK : r.CK x E m) {pos : Nat} (hpos : pos ≤ 2)
    (h21 : Run.RegIs m .X21 (BitVec.ofNat 64 pos))
    (w1 : covers S.mem 0 3096 4 (.load 0 32 4) = true)
    (w2 : covers S.mem 0 3100 2 (.load 0 36 4) = true)
    (w3 : covers S.mem 0 3102 1 (.load 0 28 4) = true)
    (w4 : covers S.mem 0 3103 1 (.bin .orr .W32 (.lit 1) (.un (.shift .LSL 5) .W32 (.reg .X21))) =
      true)
    (w5 : covers S.mem 0 3104 8 (.lit 0) = true) :
    BytesAt m'.dmem (r.off 3096) (r.addr 1 pos) := by
  have a1 : BytesAt m'.dmem (r.off 3096) (u32Bytes r.e) :=
    frame_write_load hm (o := 3096) (o' := 32) (n := 4) (by decide) w1 (length_u32Bytes _)
      (by decide) (CK.slot32 hK)
  have a2 : BytesAt m'.dmem (r.off 3100) ((u32Bytes r.hi).take 2) :=
    bytesAt_write_loadTake hm (r := 0) (o := 3100) (n := 2) (b := r.base) (sz := 3344) rfl
      (by decide) (r' := 0) (o' := 36) (k := 4) w2 (bs := u32Bytes r.hi) (length_u32Bytes _)
      (by decide) (by decide) (CK.slot36 hK)
  have a3 : BytesAt m'.dmem (r.off 3102) ((u32Bytes (r.hi >>> 16)).take 1) :=
    bytesAt_write_loadTake hm (r := 0) (o := 3102) (n := 1) (b := r.base) (sz := 3344) rfl
      (by decide) (r' := 0) (o' := 28) (k := 4) w3 (bs := u32Bytes (r.hi >>> 16))
      (length_u32Bytes _) (by decide) (by decide) (CK.slot28 hK)
  rw [take_hi16] at a3
  have a4 : BytesAt m'.dmem (r.off 3103) [(1 : UInt8) ||| pos.toUInt8 <<< 5] := by
    have := bytesAt_write_val hm (b := r.base) (sz := 3344) rfl (o := 3103) (n := 1) (by decide) w4
    have e21 : (r.env m).regs .X21 = BitVec.ofNat 64 pos := h21
    rw [← byte_tstep hpos, ← e21]
    exact this
  have a5 : BytesAt m'.dmem (r.off 3104) (List.replicate 8 0) := by
    have := bytesAt_write_val hm (b := r.base) (sz := 3344) rfl (o := 3104) (n := 8) (by decide) w5
    rw [← bytes_zero]
    exact this
  rw [Run.addr_eq]
  refine BytesAt.cat a1 (BytesAt.cat a2 (BytesAt.cat a3 (BytesAt.cat a4 a5 rfl) ?_) ?_) ?_
  · rw [List.length_take, List.length_drop, length_u32Bytes]; decide
  · rw [List.length_take, length_u32Bytes]; decide
  · rw [length_u32Bytes]

/-- **The step's payload** at `2344`: the chain's value and the chain's index as a `u128`. -/
theorem payload_bytes {m m' : MachineData} {S : SState} (hm : Match (r.env m) S m') {i : Nat}
    (h28 : Run.RegIs m .X28 (BitVec.ofNat 64 i)) {v : List UInt8} (hv : v.length = 16)
    (hval : BytesAt m.dmem (r.off 2328) v)
    (w1 : covers S.mem 0 2344 8 (.load 0 2328 8) = true)
    (w2 : covers S.mem 0 2352 8 (.load 0 2336 8) = true)
    (w3 : covers S.mem 0 2360 8 (.reg .X28) = true) (w4 : covers S.mem 0 2368 8 (.lit 0) = true) :
    BytesAt m'.dmem (r.off 2344) (v ++ u128Bytes i) := by
  have p1 := frame_copy16 hm (o := 2344) (o' := 2328) (by decide) w1 w2 hv hval
  have p2 : BytesAt m'.dmem (r.off 2360) (wordBytes i.toUInt64) := by
    have := bytesAt_write_val hm (b := r.base) (sz := 3344) rfl (o := 2360) (n := 8) (by decide) w3
    have e28 : (r.env m).regs .X28 = BitVec.ofNat 64 i := h28
    rw [← bytes_word, ← e28]
    exact this
  have p3 : BytesAt m'.dmem (r.off 2368) (List.replicate 8 0) := by
    have := bytesAt_write_val hm (b := r.base) (sz := 3344) rfl (o := 2368) (n := 8) (by decide) w4
    rw [← bytes_zero]
    exact this
  exact BytesAt.cat p1 (BytesAt.cat p2 p3 (by rw [length_wordBytes])) (by rw [hv])

end

end NativeRustcArm.WotsLeafProof
