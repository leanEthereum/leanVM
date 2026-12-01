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

import Rv64mc.Proof.Hash.KeccakHashP.Tail3

namespace Rv64mc.Proof.Hash.KeccakHashP

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Hash
open Rv64mc.Proof.Hash.KeccakHashT (saves Rest)
open Rv64mc.Gen.Verifier.Hash.KeccakHash (Link tmpl)

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needC : Nat} {G : State rvIsa → Prop}
  {bud : Nat} {Q : State rvIsa → Prop} {bs : List (BitVec 8)} {ret top : Word} {rest : List Frame}
  {regs : Reg → Word} {m : MachineState}

/-- Before the padding (instruction 100): the buffer's base in `s3`, the tail's length in `s1`, the state `s` at
    the stack pointer, the tail `tl` and zeros in the buffer. -/
def Tail2K (env : Env) (s : List Word) (tl : List (BitVec 8)) (ret top : Word) (regs : Reg → Word)
    (m : MachineState) (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = top + 0xfffffffffffffe80#64 ∧ r .x8 = regs .x10 ∧ r .x19 = top + 0xffffffffffffff48#64 ∧
    r .x9 = BitVec.ofNat 64 tl.length ∧ Rest regs r ∧ MemInvK env ret top regs m M ∧ s.length = 25 ∧
    WordsAt M (top + 0xfffffffffffffe80#64) s ∧ tl.length < 136 ∧
    BytesAt M (top + 0xffffffffffffff48#64) (tl ++ (List.replicate 136 0).drop tl.length)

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

set_option rv_sym.heap true in
/-- The last block's padding. -/
theorem tail2_ok (C : CtxK env p i L needC G bud Q bs ret top rest regs m) {s : List Word} {tl : List (BitVec 8)}
    (hws : Model.keccakHashRust bs = (List.range 4).flatMap fun i =>
      Model.toLeBytes ((Model.keccakFRust (Model.xorBlockRust s (Model.padBlockRust tl))).getD i 0))
    {r : Reg → Word} {M : MachineState} (hT : Tail2K env s tl ret top regs m r M) :
    rvIsa.SafeN p sp1Ctx G bud Q ⟨⟨i, 100, ret, top⟩ :: rest, r, M⟩ := by
  obtain ⟨h2, h8, h19, h9, hr, hM, hl, hw, htl, hb⟩ := hT
  have hp := C.hp; have F := C.F
  have hroom := F.room; have h16 := F.al; have hly := env.layout
  have hR := And.intro h2 (And.intro h8 (And.intro h19 (And.intro h9 hr)))
  rv_intro hR
  rv_sym hp stop [114]
  have hbl := hb.1
  simp only [List.length_append, List.length_drop, List.length_replicate] at hbl
  have hbn : (top + 18446744073709551432#64).toNat = top.toNat - 184 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  generalize hB : tl ++ (List.replicate 136 0).drop tl.length = B at hb
  have hBl : B.length = 136 := by
    rw [← hB]; simp only [List.length_append, List.length_drop, List.length_replicate]; omega
  have v1 : BitVec.truncate 8 (BitVec.zeroExtend 64 (M.getByte (top + 18446744073709551432#64 +
      BitVec.ofNat 64 tl.length)) ^^^ 1#64) = B.getD tl.length 0 ^^^ 0x01#8 := by
    rw [truncate_xor, hb.2 _ (by omega), List.getD_eq_getElem _ _ (by omega)]; rfl
  rw [v1]
  have hb1 := BytesAt.setByte_set hb (i := tl.length) (by omega) (B.getD tl.length 0 ^^^ 0x01#8)
  have eB : top + 18446744073709551567#64 = top + 18446744073709551432#64 + BitVec.ofNat 64 135 := by
    rw [BitVec.add_assoc]; rfl
  have v2 : BitVec.truncate 8 (BitVec.zeroExtend 64 ((M.setByte (top + 18446744073709551432#64 +
      BitVec.ofNat 64 tl.length) (B.getD tl.length 0 ^^^ 0x01#8)).getByte (top + 18446744073709551567#64)) ^^^
      128#64) = (B.set tl.length (B.getD tl.length 0 ^^^ 0x01#8)).getD 135 0 ^^^ 0x80#8 := by
    rw [truncate_xor, eB, hb1.2 _ (by simp; omega),
      List.getD_eq_getElem (B.set tl.length (B.getD tl.length 0 ^^^ 0x01#8)) 0 (by simp; omega)]; rfl
  rw [v2, eB]
  have hb2 := BytesAt.setByte_set hb1 (i := 135) (by simp; omega)
    ((B.set tl.length (B.getD tl.length 0 ^^^ 0x01#8)).getD 135 0 ^^^ 0x80#8)
  have hpad : Model.padBlockRust tl = (B.set tl.length (B.getD tl.length 0 ^^^ 0x01#8)).set 135
      ((B.set tl.length (B.getD tl.length 0 ^^^ 0x01#8)).getD 135 0 ^^^ 0x80#8) := by
    rw [← hB]; rfl
  have hA : (top + 18446744073709551432#64 + BitVec.ofNat 64 tl.length).toNat = top.toNat - 184 + tl.length := by
    rw [toNat_add_lt (by omega), hbn]
  have hA' : (top + 18446744073709551432#64 + BitVec.ofNat 64 135).toNat = top.toNat - 184 + 135 := by
    rw [toNat_add_lt (by omega), hbn]
  refine tail3_ok C hws ⟨?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?mem, hl, ?words, length_padBlockRust htl,
    hpad ▸ hb2⟩
  case mem =>
    refine (hM.byte (by omega) ?_ ?_).byte (by omega) ?_ ?_ <;> (try rw [hA]) <;> (try rw [hA']) <;> omega
  case words =>
    refine hw.keep fun b hb' => ?_
    have hsp : (top + 18446744073709551232#64).toNat = top.toNat - 384 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    unfold InRange at hb'
    rw [hsp, hl] at hb'
    rw [getMem_setByte_ne fun he => ?_, getMem_setByte_ne fun he => ?_]
    · have := congrArg BitVec.toNat he; rw [toNat_alignToDword, hA] at this; omega
    · have := congrArg BitVec.toNat he; rw [toNat_alignToDword, hA'] at this; omega
  all_goals rv_close
