/-
  Rv64mc.Proof.Hash.KeccakHashP.Tail2

  `keccak_hash`'s last block padded (instructions 100 to 114) in the partial proof: the buffer at `sp + 0xc8` holds
  the tail and zeros; `0x01` is XORed into the byte after the tail and `0x80` into the last byte, giving
  `Model.padBlockRust` of the tail, to `Tail3K`.

  ## Main definitions

  * `Tail2K`

  ## Main results

  * `BytesAt.setByte_set`, `tail2_ok`
-/

import Rv64mc.Proof.Hash.KeccakHashP.Defs

namespace Rv64mc.Proof.Hash.KeccakHashP

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Hash


variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {needC : Nat} {G : State rvIsa → Prop}
  {bud : Nat} {Q : State rvIsa → Prop} {bs : List (BitVec 8)} {ret top : Word} {rest : List Frame}
  {regs : Reg → Word} {m : MachineState}

/-- **A byte store into a byte string**: element `i` replaced. -/
theorem BytesAt.setByte_set {M : MachineState} {a : Word} {B : List (BitVec 8)} (h : BytesAt M a B) {i : Nat}
    (hi : i < B.length) (c : BitVec 8) : BytesAt (M.setByte (a + BitVec.ofNat 64 i) c) a (B.set i c) := by
  have h1 := h.1
  refine ⟨by simpa using h1, fun k hk => ?_⟩
  rw [List.length_set] at hk
  by_cases hki : k = i
  · subst hki; rw [getByte_setByte_eq, List.getElem_set_self]
  · rw [getByte_setByte_ne fun he => hki ?_, List.getElem_set_ne (Ne.symm hki)]
    · exact h.2 k hk
    · have := congrArg BitVec.toNat he
      rw [toNat_add_lt (by omega), toNat_add_lt (by omega)] at this
      omega

theorem truncate_xor (x : BitVec 8) (y : Word) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 x ^^^ y) = x ^^^ BitVec.truncate 8 y := by
  simp [BitVec.truncate_eq_setWidth, BitVec.setWidth_xor]

theorem length_padBlockRust {tl : List (BitVec 8)} (h : tl.length < 136) : (Model.padBlockRust tl).length = 136 := by
  simp only [Model.padBlockRust, List.length_set, List.length_append, List.length_drop, List.length_replicate]
  omega
