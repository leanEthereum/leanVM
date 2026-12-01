module

public import X86.Pilot.SdExit
public meta import X86.Code.F.Statement_statement_digest_33f03de4
public meta import X86.Sym

/-!
# `statement_digest`: the digest

From `E91`: `w91` then `hash_from_state(&[0; 25], bytes)` into `Z + 72` (the bytes `msgL`, the vector's), `w100` then
`hash_to_scalars(out, Z + 72)`: `out` the digest (`E103`). `TopOk`: no live block ends at the top of the address
space, so the vector's bytes are a slice `hash_from_state` takes.
-/

namespace X86.Pilot.Sd

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Statement_statement_digest_33f03de4 X86.Pilot.SdWalks
open X86.Model.Keccak X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Pilot.PushKit
open X86.Pilot.HasherModel (keccak256L)
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl)

@[expose] public section

/-- `defer.cells()`'s words. -/
theorem cellW_eq (m : MachineData) : cellW m.dmem (dfOf m) = (cellsL m).flatten := by
  simp [cellW, cellsL, cP, nC, List.flatten_append]

/-- The bytes after the last turn: the message. -/
theorem bsP_last (m : MachineData) (dw : Nat → BitVec 64) :
    bsP m dw (8 + (nC m + 1)) = msgL m.dmem (gOf m) (lsOf m) (dfOf m) dw := by
  unfold bsP msgL
  rw [List.take_of_length_le (by rw [allW_length]; omega), allW, cellW_eq]

section
variable [AllocModel]

/-- No live block ends at the top of the address space (a Rust slice's end is an address). -/
def TopOk : Prop := ∀ d p n, live d p = some n → p.toNat + n < 2 ^ 64

variable [XHostV]

/-- Back from `out`'s copy at directive 103. -/
structure E103 (k : Nat) (m : MachineData) (dw : Nat → BitVec 64) (p0 cv : BitVec 64) (st : MachineState) : Prop
    where
  pc : st.pc = Host.addrOf (k + 103)
  rsp : rspOf st.data = Z m + BitVec.ofNat 64 16
  rbx : st.data.regs.get64 .rbx = Z m + BitVec.ofNat 64 72
  rbp : st.data.regs.get64 .rbp = Z m + BitVec.ofNat 64 48
  r14 : st.data.regs.get64 .r14 = p0
  r15 : st.data.regs.get64 .r15 = cv
  cf : CallFrame m (Z m) (ws m) st.data
  dok : DaOk m.dmem (daOf m) dw
  out : ∀ j < 4, word st.data.dmem (outOf m + BitVec.ofNat 64 (8 * j)) =
    (lane (keccak256L (msgL m.dmem (gOf m) (lsOf m) (dfOf m) dw)) j).toBitVec
  c0 : cv.toNat ≠ 0
  p0nz : p0 ≠ 0
  lv : live st.data.dmem p0 = some cv.toNat
  bM : Mapped st.data.dmem p0 cv.toNat
  bN : NoWrap p0 cv.toNat
  bG : Apart p0 cv.toNat base size
  bnone : ∀ i < cv.toNat, m.dmem.get? (p0 + BitVec.ofNat 64 i) = none
  reg : ∀ q, q ≠ p0 → live st.data.dmem q = live m.dmem q ∨ live st.data.dmem q = none
  fr : SameOutside m.dmem st.data.dmem (fun q => InRange (outOf m) 32 q ∨ Fr m q)

end

end

end X86.Pilot.Sd
