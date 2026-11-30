module

public import X86.Pilot.ToBytesInsKit
public import X86.Pilot.GrowNNOne
public import X86.Pilot.Memmove
public meta import X86.Code.F.To_bytes
public meta import X86.Sym

/-!
# `write_phase`: the insertion's room

`A170`: the insertion of path `i` at `pos` with room for one more distinct path. `room`: from `A161`, `w161` calls
`grow_one` (`GrowOne.PreNN 8 8`, `growPre`) when `distinct` is full, its block moved (`growBuf`), and `w168` reloads
the pointer; otherwise straight to 170.
-/

namespace X86.Pilot.ToBytes

open X86.Sym X86.Code.F.To_bytes X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Cfg
open X86.Pilot.ToBytesWalksA X86.Pilot.ToBytesSort X86.Pilot.GrowKit

@[expose] public section

/-- `ws131` without `distinct`'s capacity and pointer. -/
def ws131o (m : MachineData) (p len : Nat) : List (Nat × BitVec 64) :=
  ws102 m ++ [(184, phA m (p + 1)), (96, hW m p), (200, lW m p), (160, BitVec.ofNat 64 len),
    (104, BitVec.ofNat 64 (phN m p)), (24, pA m p (phN m p))]

theorem ws131o_sub (m : MachineData) (p : Nat) (c q : BitVec 64) (len : Nat) :
    ∀ x ∈ ws131o m p len, x ∈ ws131 m p c q len := by
  intro x hx
  simp only [ws131o, ws131, wsQ, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
  rcases hx with hx | hx | hx | hx | hx | hx | hx <;> simp [hx]

theorem ws131o_off (m : MachineData) (p len : Nat) :
    ∀ x ∈ ws131o m p len, 16 ≤ x.1 ∧ x.1 + 8 ≤ 288 ∧ (x.1 + 8 ≤ 144 ∨ 160 ≤ x.1) := by
  intro x hx
  simp only [ws131o, ws102, wsB, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with ((hx | hx | hx | hx | hx | hx | hx | hx) | hx) | hx | hx | hx | hx | hx | hx <;> subst hx <;> simp

section
variable [AllocModel] [XHost]

/-- **The insertion with room** (170): path `i` new, at `pos`; `distinct` with room for one more. -/
structure A170 (k : Nat) (m : MachineData) (p i : Nat) (c q : BitVec 64) (pos : Nat) (st : MachineState) : Prop where
  ip : st.pc = Host.addrOf (k + 170)
  lt : p < phasesN m
  hi : i < phN m p
  new : ∀ x ∈ dlI m p i, pkey m p x ≠ pkey m p i
  ins : pos = ((dlI m p i).takeWhile fun x => decide (pkey m p x < pkey m p i)).length
  rsp : rspOf st.data = fa m 16
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 pos
  rbp : st.data.regs.get64 .rbp = pA m p i
  r9 : st.data.regs.get64 .r9 = BitVec.ofNat 64 (dlI m p i).length
  r10 : st.data.regs.get64 .r10 = q
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (56 * phN m p)
  rbx : st.data.regs.get64 .rbx = phP m p
  r14 : st.data.regs.get64 .r14 = fa m 36
  mid : Mid G (ws131 m p c q (dlI m p i).length) m (bs0 m p) st.data
  dv : DV m p c q (dlI m p i) st.data.dmem
  room : (dlI m p i).length < c.toNat

end

end

end X86.Pilot.ToBytes
