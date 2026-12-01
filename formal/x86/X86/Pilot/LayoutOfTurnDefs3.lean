module

public import X86.Pilot.LayoutOfTurnDefs2

/-!
# `cpu::layout::layout_of`: the pull loop's cut

At the pull loop's head (107, `.L44`) at entry `j < 2` of flush `i` (`PL`): the flush's two pull entries copied to
frame 160 (64 bytes), and the 16 slots at frame 504 holding the push `C`s with the first `j` entries applied: slot `k`
the bytes of the `C` at `srcP m t i j k`, the flush's push `C` or the last entry before `j` pulled at `k`.
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit

@[expose] public section

section
variable [Labels]

/-- Where slot `k`'s `C` comes from after the first `j` pull entries of flush `i`. -/
noncomputable def srcP (m : MachineData) (t i : Nat) : Nat → Nat → BitVec 64
  | 0, k => flA t i + BitVec.ofNat 64 (24 * k)
  | j + 1, k => if ((flOf m t i).pull.getD j (0, .K 0)).1 = k then flA t i + BitVec.ofNat 64 (392 + 32 * j)
      else srcP m t i j k

end

section
variable [AllocModel] [XHostV]

/-- **The pull loop's head** (107) at entry `j` of flush `i`: RCX and AL `j`, the entries at 160, the slots. -/
structure PL (k : Nat) (m : MachineData) (t : Nat) (d0 : DataMem) (i j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 107)
  ilt : i < nFl t
  jlt : j < 2
  fs : FS m t d0 i i st
  rbp : reg st.data .rbp = BitVec.ofNat 64 i
  rbx : reg st.data .rbx = ptrAt st.data.dmem (F m + 104#64)
  r12 : reg st.data .r12 = flA t i
  r14 : reg st.data .r14 = flA t (i + 1)
  r15 : reg st.data .r15 = flA t (nFl t)
  rcx : reg st.data .rcx = BitVec.ofNat 64 j
  rax : reg st.data .rax = BitVec.ofNat 64 j
  pe : ∀ b < 64, st.data.dmem.get? (F m + BitVec.ofNat 64 (160 + b)) = m.dmem.get? (flA t i + BitVec.ofNat 64 (384 + b))
  sl : ∀ s < 16, ∀ b < 24, st.data.dmem.get? (F m + BitVec.ofNat 64 (504 + 24 * s + b)) =
    m.dmem.get? (srcP m t i j s + BitVec.ofNat 64 b)

/-- Flush `i`'s push side's coordinates. -/
noncomputable def pushC (m : MachineData) (t i : Nat) : List Coord :=
  C.coordL (baseT t) ((flOf m t i).push.take (flOf m t i).len)

/-- **Back from the push side's `from_iter`** (141) at flush `i`: its `Vec<Coord>` at frame 80, the slots with both
entries applied. -/
structure R1 (k : Nat) (m : MachineData) (t : Nat) (d0 : DataMem) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 141)
  ilt : i < nFl t
  fs : FS m t d0 i i st
  rbp : reg st.data .rbp = BitVec.ofNat 64 i
  rbx : reg st.data .rbx = ptrAt st.data.dmem (F m + 104#64)
  r12 : reg st.data .r12 = flA t i
  r14 : reg st.data .r14 = flA t (i + 1)
  r15 : reg st.data .r15 = flA t (nFl t)
  el : VCAt m d0 st.data.dmem (hs0 m) (F m + 80#64) (pushC m t i)
  sl : ∀ s < 16, ∀ b < 24, st.data.dmem.get? (F m + BitVec.ofNat 64 (504 + 24 * s + b)) =
    m.dmem.get? (srcP m t i 2 s + BitVec.ofNat 64 b)

end

end

end X86.Pilot.LayoutOf
