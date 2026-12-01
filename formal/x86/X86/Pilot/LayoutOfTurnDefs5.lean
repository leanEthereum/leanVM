module

public import X86.Pilot.LayoutOfTurnDefs4
public import X86.Pilot.LayoutOfTurnS107c
public import X86.Pilot.LayoutOfTurnPulled2
public import X86.Pilot.LayoutOfTurnWalks4

/-!
# `cpu::layout::layout_of`: the count columns' cuts

After the swap the push side's `Vec<Vec<Coord>>` is at frame 32, the pulled side's at 80 (`hs1`); with the count
columns' at 504 (`hs3`). The flushes' state from then on (`FSC`, the headers `hs` its coordinates' bytes miss), the
count columns' buffer (`CB`), at its `__rust_alloc` (`AC`, back at 227), a column's head (`CL`, 242), at its
`malloc(32)` (`CM`, back at 245).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfTurnWalks (nCc ccE ccS)

@[expose] public section

/-- The two `Vec<Vec<Coord>>` headers after the swap: push side, pulled side; with the count columns'. -/
def hs1 (m : MachineData) : List (BitVec 64) := [F m + 32#64, F m + 80#64]
def hs3 (m : MachineData) : List (BitVec 64) := [F m + 32#64, F m + 80#64, F m + 504#64]

/-- The turn's words after the swap, but the base at 16. -/
def twW (t : Nat) : List (Nat × BitVec 64) := [(136, baseT t), (24, BitVec.ofNat 64 t), (64, BitVec.ofNat 64 t)]

/-- Count column `c`'s coordinate. -/
def colC (t c : Nat) : Coord := .col (baseT t + BitVec.ofNat 64 (ccS t + c))

section
variable [AllocModel]

/-- **The count columns' buffer** at `p`, `n` elements: nonnull, not wrapping, fresh at `d0`, data memory, off the
registry, live. -/
structure CB (d0 d : DataMem) (p : BitVec 64) (n : Nat) : Prop where
  ne : p ≠ 0
  nw : NoWrap p (24 * n)
  f0 : ∀ i < 24 * n, d0.get? (p + BitVec.ofNat 64 i) = none
  map : Mapped d p (24 * n)
  rg : Apart p (24 * n) base size
  lv : live d p = some (24 * n)

variable [XHostV]

/-- **The flushes' state after the swap**, the coordinates' bytes off the buffers of `hs`. -/
structure FSC (m : MachineData) (t : Nat) (d0 : DataMem) (hs : List (BitVec 64)) (st : MachineState) : Prop where
  t6 : t < 6
  fx : TFix m t d0 st
  row : RowAt m t d0 st.data.dmem
  r13 : reg st.data .r13 = F m + 160#64
  tw : WordsAt st.data.dmem (F m) (twW t)
  push : VVAt m d0 st.data.dmem hs (F m + 32#64) (pushCs m t (nFl t))
  pull : VVAt m d0 st.data.dmem hs (F m + 80#64) (pullCs m t (nFl t))
  ap : capAt st.data.dmem (F m + 32#64) ≠ 0 → capAt st.data.dmem (F m + 80#64) ≠ 0 →
    Apart (ptrAt st.data.dmem (F m + 32#64)) (capAt st.data.dmem (F m + 32#64) * 24)
      (ptrAt st.data.dmem (F m + 80#64)) (capAt st.data.dmem (F m + 80#64) * 24)
  rp : ∀ h ∈ hs1 m, capAt st.data.dmem h ≠ 0 →
    Apart (ptrAt st.data.dmem h) (capAt st.data.dmem h * 24) (rowP m st.data.dmem) (rowC m st.data.dmem * 8)

/-- The count buffer at `p` apart from the two `Vec<Vec<Coord>>`s' buffers and the row. -/
def CBap (m : MachineData) (d : DataMem) (p : BitVec 64) (n : Nat) : Prop :=
  (∀ h ∈ hs1 m, capAt d h ≠ 0 → Apart (ptrAt d h) (capAt d h * 24) p (24 * n)) ∧
    Apart p (24 * n) (rowP m d) (rowC m d * 8)

/-- **At the count columns' `__rust_alloc(24 n, 8)`**, back at 227: RBX and RBP the count, R12 the end, R15 the
start; the base at 16. -/
structure AC (k : Nat) (m : MachineData) (t : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  ok : ∃ env, Stop.Ok env k st (.call LayoutOfTurnWalks.ralL 227)
  fs : FSC m t d0 (hs1 m) st
  rsp : rspOf st.data = F m - 8#64
  w16 : word st.data.dmem (F m + 16#64) = baseT t
  rdi : reg st.data .rdi = BitVec.ofNat 64 (24 * nCc t)
  rsi : reg st.data .rsi = BitVec.ofNat 64 8
  rbx : reg st.data .rbx = BitVec.ofNat 64 (nCc t)
  rbp : reg st.data .rbp = BitVec.ofNat 64 (nCc t)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (ccE t)
  r15 : reg st.data .r15 = BitVec.ofNat 64 (ccS t)

/-- **A count column's head** (242, `.L59`) at column `j`: the count buffer at `p` (header at 504, length 0), R14
the slot's third word, R15 `j`; the columns below `j` stored. -/
structure CL (k : Nat) (m : MachineData) (t : Nat) (d0 : DataMem) (p : BitVec 64) (j : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 242)
  jlt : j < nCc t
  fs : FSC m t d0 (hs3 m) st
  rsp : rspOf st.data = F m
  cb : CB d0 st.data.dmem p (nCc t)
  ap : CBap m st.data.dmem p (nCc t)
  w504 : word st.data.dmem (F m + 504#64) = BitVec.ofNat 64 (nCc t)
  w512 : word st.data.dmem (F m + 512#64) = p
  w520 : word st.data.dmem (F m + 520#64) = 0#64
  w16 : word st.data.dmem (F m + 16#64) = baseT t + BitVec.ofNat 64 (ccS t)
  rbx : reg st.data .rbx = BitVec.ofNat 64 (nCc t)
  rbp : reg st.data .rbp = BitVec.ofNat 64 t
  r12 : reg st.data .r12 = 1#64
  r14 : reg st.data .r14 = p + BitVec.ofNat 64 (16 + 24 * j)
  r15 : reg st.data .r15 = BitVec.ofNat 64 j
  el : ∀ c < j, VCAt m d0 st.data.dmem (hs3 m) (p + BitVec.ofNat 64 (24 * c)) [colC t c]

/-- **At a column's `malloc(32)`**, back at 245: the column's head's state below the return address. -/
structure CM (k : Nat) (m : MachineData) (t : Nat) (d0 : DataMem) (p : BitVec 64) (j : Nat) (st : MachineState) :
    Prop where
  ok : ∃ env, Stop.Ok env k st (.call "malloc" 245)
  jlt : j < nCc t
  fs : FSC m t d0 (hs3 m) st
  rsp : rspOf st.data = F m - 8#64
  rdi : reg st.data .rdi = BitVec.ofNat 64 32
  cb : CB d0 st.data.dmem p (nCc t)
  ap : CBap m st.data.dmem p (nCc t)
  w504 : word st.data.dmem (F m + 504#64) = BitVec.ofNat 64 (nCc t)
  w512 : word st.data.dmem (F m + 512#64) = p
  w520 : word st.data.dmem (F m + 520#64) = 0#64
  w16 : word st.data.dmem (F m + 16#64) = baseT t + BitVec.ofNat 64 (ccS t)
  rbx : reg st.data .rbx = BitVec.ofNat 64 (nCc t)
  rbp : reg st.data .rbp = BitVec.ofNat 64 t
  r12 : reg st.data .r12 = 1#64
  r14 : reg st.data .r14 = p + BitVec.ofNat 64 (16 + 24 * j)
  r15 : reg st.data .r15 = BitVec.ofNat 64 j
  el : ∀ c < j, VCAt m d0 st.data.dmem (hs3 m) (p + BitVec.ofNat 64 (24 * c)) [colC t c]

end

end

end X86.Pilot.LayoutOf
