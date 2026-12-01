module

public import X86.Pilot.IsaFromKH
public import X86.Pilot.IsaFromArmKit

/-!
# `Program::from`: the end

From `AtE`: `w235` (the capacity nonzero), `free(ptr)` of `fiat_shamir_iv`'s vector, `w239`: `compiled` and `stacked`'s
header into `out`, the `OnceLock`'s state, the pops and the return (`ivEnd`, `Ret`).
-/

namespace X86.Pilot.IsaFrom

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Pilot.MallocKit
open X86.Model.Keccak
open X86.Code.F.From_3aa22174

@[expose] public section

theorem ws2_72 (m : MachineData) (P : BitVec 64) : (72, outOf m) ∈ ws2 m P :=
  List.mem_append_left _ (List.mem_append_right _ (.tail _ (.head _)))
theorem ws2_120 (m : MachineData) (P : BitVec 64) : (120, compOf m) ∈ ws2 m P :=
  List.mem_append_left _ (List.mem_append_right _ (.tail _ (.tail _ (.head _))))
theorem ws2_256 (m : MachineData) (P : BitVec 64) : (256, BitVec.ofNat 64 (16 * nOf m)) ∈ ws2 m P :=
  List.mem_append_right _ (.head _)
theorem ws2_264 (m : MachineData) (P : BitVec 64) : (264, P) ∈ ws2 m P :=
  List.mem_append_right _ (.tail _ (.head _))
theorem ws2_272 (m : MachineData) (P : BitVec 64) : (272, BitVec.ofNat 64 (16 * nOf m)) ∈ ws2 m P :=
  List.mem_append_right _ (.tail _ (.tail _ (.head _)))
theorem ws2_push {m : MachineData} {P : BitVec 64} {w : Nat × BitVec 64} (h : w ∈ pushW m) : w ∈ ws2 m P :=
  List.mem_append_left _ (List.mem_append_left _ h)

section
variable [AllocModel] [XHostV]

/-- **Back from `free`** (239): `fiat_shamir_iv`'s vector freed; the IV at `out + 128`, `stacked` complete. -/
structure AtL (k : Nat) (m : MachineData) (P : BitVec 64) (d2 : MachineData) (st : MachineState) : Prop where
  ip : st.pc = Host.addrOf (k + 239)
  rsp : rspOf st.data = B G m + BitVec.ofNat 64 16
  cf : CallFrame m (B G m) (ws2 m P) st.data
  full : M1 m P (curF m (nOf m) 0) d2
  fr : SameOutside m.dmem st.data.dmem (fun q => InRange (outOf m + BitVec.ofNat 64 128) 32 q ∨ Xk m q)
  ivw : ∀ j < 4, _root_.X86.word st.data.dmem (outOf m + BitVec.ofNat 64 (128 + 8 * j)) = (lane (iv m) j).toBitVec
  cont : ∀ i < 16 * nOf m, _root_.X86.word st.data.dmem (P + BitVec.ofNat 64 (8 * i)) = (stk m).getD i 0
  pPM : Mapped st.data.dmem P (128 * nOf m)
  lvP : live st.data.dmem P = some (128 * nOf m)
  lv : ∀ q, (m.dmem.get? q).isSome → live st.data.dmem q = live m.dmem q

end

end

end X86.Pilot.IsaFrom
