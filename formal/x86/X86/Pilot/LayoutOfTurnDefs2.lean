module

public import X86.Pilot.LayoutOfTurnDefs

/-!
# `cpu::layout::layout_of`: the flushes' cuts

The two `Vec<Vec<Coord>>`s the flushes fill (`VVAt`, push side at frame 104, pulled side at 32): their buffers fresh
at the turn's base `d0`, live; each element a `Vec<Coord>` (`VCAt`) whose coordinates' bytes are new since `d0`, data
memory, off the registry, the padding row and the two buffers (`Yn`). The flush loop's shared state (`FS`, `ip`
pushes and `iq` pulled done), its head (`HD`, 94) and back from `memcpy` (`MC`, 101).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit

@[expose] public section

/-- The flushes' count, `nF`. -/
def nFl (t : Nat) : Nat := flN.getD t 0

/-- The two `Vec<Vec<Coord>>` headers before the swap: push side, pulled side. -/
def hs0 (m : MachineData) : List (BitVec 64) := [F m + 104#64, F m + 32#64]

/-- The turn's words from the first flush's head: the base (16, 136), the table (24, 64). -/
def twS (t : Nat) : List (Nat × BitVec 64) :=
  [(16, baseT t), (136, baseT t), (24, BitVec.ofNat 64 t), (64, BitVec.ofNat 64 t)]

section
variable [AllocModel]

/-- A byte of the turn's coordinates: new since `d0`, data memory, off the registry, the padding row and the buffers
of the headers `hs`. -/
def Yn (m : MachineData) (d0 d : DataMem) (hs : List (BitVec 64)) (a : BitVec 64) : Prop :=
  d0.get? a = none ∧ (d.get? a).isSome ∧ ¬InRange base size a ∧ ¬InRange (rowP m d) (rowC m d * 8) a ∧
    ∀ h ∈ hs, capAt d h ≠ 0 → ¬InRange (ptrAt d h) (capAt d h * 24) a

/-- A `Vec<Coord>` at `e` holding `cs`: capacity and length `cs.length`, its coordinates' bytes in `Yn`. -/
structure VCAt (m : MachineData) (d0 d : DataMem) (hs : List (BitVec 64)) (e : BitVec 64) (cs : List Coord) :
    Prop where
  cap : word d e = BitVec.ofNat 64 cs.length
  len : word d (e + 16#64) = BitVec.ofNat 64 cs.length
  dg : cs.length = 0 → word d (e + 8#64) = 8#64
  l63 : 32 * cs.length < 2 ^ 63
  nw : NoWrap (word d (e + 8#64)) (32 * cs.length)
  y : ∀ j < 32 * cs.length, Yn m d0 d hs (word d (e + 8#64) + BitVec.ofNat 64 j)
  c : ∀ j (h : j < cs.length), CoordAt d (Yn m d0 d hs) (word d (e + 8#64) + BitVec.ofNat 64 (32 * j)) cs[j]

/-- A `Vec<Vec<Coord>>` at `h` holding `css`: its buffer dangling or fresh at `d0` and live, its elements `VCAt`. -/
structure VVAt (m : MachineData) (d0 d : DataMem) (hs : List (BitVec 64)) (h : BitVec 64) (css : List (List Coord)) :
    Prop where
  len : lenAt d h = css.length
  le : css.length ≤ capAt d h
  c63 : capAt d h * 24 < 2 ^ 63
  dg : capAt d h = 0 → ptrAt d h = 8#64
  own : capAt d h ≠ 0 → ptrAt d h ≠ 0 ∧ live d (ptrAt d h) = some (capAt d h * 24) ∧
    Mapped d (ptrAt d h) (capAt d h * 24) ∧ NoWrap (ptrAt d h) (capAt d h * 24) ∧
    Apart (ptrAt d h) (capAt d h * 24) base size ∧ ∀ i < capAt d h * 24, d0.get? (ptrAt d h + BitVec.ofNat 64 i) = none
  el : ∀ i (hi : i < css.length), VCAt m d0 d hs (ptrAt d h + BitVec.ofNat 64 (24 * i)) css[i]

variable [XHostV]

/-- The push side's coordinates of the first `i` flushes, and the pulled side's. -/
noncomputable def pushCs (m : MachineData) (t i : Nat) : List (List Coord) :=
  (List.range i).map fun j => C.coordL (baseT t) ((flOf m t j).push.take (flOf m t j).len)
noncomputable def pullCs (m : MachineData) (t i : Nat) : List (List Coord) :=
  (List.range i).map fun j => C.coordL (baseT t) ((flOf m t j).pulled.take (flOf m t j).len)

/-- **The flush loop's state**, `ip` pushes and `iq` pulled done: the frame, the row, the turn's words, the two
`Vec<Vec<Coord>>`s, their buffers apart from each other and from the row. -/
structure FS (m : MachineData) (t : Nat) (d0 : DataMem) (ip iq : Nat) (st : MachineState) : Prop where
  t6 : t < 6
  rsp : rspOf st.data = F m
  fx : TFix m t d0 st
  row : RowAt m t d0 st.data.dmem
  r13 : reg st.data .r13 = F m + 160#64
  tw : WordsAt st.data.dmem (F m) (twS t)
  push : VVAt m d0 st.data.dmem (hs0 m) (F m + 104#64) (pushCs m t ip)
  pull : VVAt m d0 st.data.dmem (hs0 m) (F m + 32#64) (pullCs m t iq)
  ap : capAt st.data.dmem (F m + 104#64) ≠ 0 → capAt st.data.dmem (F m + 32#64) ≠ 0 →
    Apart (ptrAt st.data.dmem (F m + 104#64)) (capAt st.data.dmem (F m + 104#64) * 24)
      (ptrAt st.data.dmem (F m + 32#64)) (capAt st.data.dmem (F m + 32#64) * 24)
  rp : ∀ h ∈ hs0 m, capAt st.data.dmem h ≠ 0 →
    Apart (ptrAt st.data.dmem h) (capAt st.data.dmem h * 24) (rowP m st.data.dmem) (rowC m st.data.dmem * 8)

/-- **A flush's head** (94, `.L43`) at flush `i`: R14 the flush, R15 the flushes' end, RBP `i`, RBX the push side's
buffer. -/
structure HD (k : Nat) (m : MachineData) (t : Nat) (d0 : DataMem) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 94)
  ilt : i < nFl t
  fs : FS m t d0 i i st
  rbp : reg st.data .rbp = BitVec.ofNat 64 i
  rbx : reg st.data .rbx = ptrAt st.data.dmem (F m + 104#64)
  r14 : reg st.data .r14 = flA t i
  r15 : reg st.data .r15 = flA t (nFl t)

/-- **Back from `memcpy`** (101) at flush `i`: R12 the flush, R14 the next, its 16 `C`s' bytes at frame 504. -/
structure MC (k : Nat) (m : MachineData) (t : Nat) (d0 : DataMem) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 101)
  ilt : i < nFl t
  fs : FS m t d0 i i st
  rbp : reg st.data .rbp = BitVec.ofNat 64 i
  rbx : reg st.data .rbx = ptrAt st.data.dmem (F m + 104#64)
  r12 : reg st.data .r12 = flA t i
  r14 : reg st.data .r14 = flA t (i + 1)
  r15 : reg st.data .r15 = flA t (nFl t)
  cp : ∀ b < 384, st.data.dmem.get? (F m + BitVec.ofNat 64 (504 + b)) = m.dmem.get? (flA t i + BitVec.ofNat 64 b)

end

end

end X86.Pilot.LayoutOf
