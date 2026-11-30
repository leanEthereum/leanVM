module

public import X86.Pilot.LayoutOfTurnS262
public import X86.Pilot.LayoutOfTurnIface
public import X86.Pilot.LayoutOfTPre

/-!
# `cpu::layout::layout_of`: the three `table_blocks` calls, their state

Side `i` (0 push, 1 pull, 2 count) takes the `Vec<Vec<Coord>>` at frame `hvO i` (32, 80, 144) and pushes onto the
`Vec<Block>` at frame `272 + 24 i` (`vo`). With `s` sides done (`MS`): side `i` holds its blocks at the turn's head,
then for `i < s` the new ones (`sideB`); every array byte the blocks or the pending coordinates read is fresh at the
entry, data memory, off the registry, the padding row and every buffer (`YM`); the pending `Vec<Vec<Coord>>`s hold
the turn's coordinates (`VVY`, `VCY`). At a call (`TBc`) and back from it (`Mid`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfTurnWalks (nCc ccE ccS tbL)

@[expose] public section

/-- Side `i`'s `Vec<Vec<Coord>>` header's frame offset. -/
def hvO : Nat → Nat
  | 0 => 32
  | 1 => 80
  | _ => 144

def hv (m : MachineData) (i : Nat) : BitVec 64 := F m + BitVec.ofNat 64 (hvO i)
/-- Side `i`'s `Vec<Block>` header. -/
def vo (m : MachineData) (i : Nat) : BitVec 64 := F m + BitVec.ofNat 64 (272 + 24 * i)

/-- The pc back from the `s`-th call. -/
def midPc : Nat → Nat
  | 1 => 280
  | 2 => 289
  | _ => 298

section
variable [XHost]

/-- Side `i`'s blocks at the turn's head, its coordinates, its new blocks. -/
noncomputable def oldB (m : MachineData) (t : Nat) : Nat → List BlockM
  | 0 => pushOf m t
  | 1 => pullOf m t
  | _ => countOf m t
noncomputable def css (m : MachineData) (t : Nat) : Nat → List (List Coord)
  | 0 => pushCs m t (nFl t)
  | 1 => pullCs m t (nFl t)
  | _ => cntCs t
noncomputable def newB (m : MachineData) (t i : Nat) : List BlockM :=
  (css m t i).map (tblock (LeafCoord.gpw m) (rowsOf m) t)
/-- Side `i`'s blocks with `s` sides done. -/
noncomputable def sideB (m : MachineData) (t s i : Nat) : List BlockM :=
  if i < s then oldB m t i ++ newB m t i else oldB m t i

end

section
variable [AllocModel]

/-- **A byte the blocks or the pending coordinates read**, `s` sides done: fresh at the entry, data memory, off the
registry, the row, the `Vec<Block>` buffers and the pending `Vec<Vec<Coord>>` buffers. -/
def YM (m : MachineData) (s : Nat) (d : DataMem) (a : BitVec 64) : Prop :=
  m.dmem.get? a = none ∧ (d.get? a).isSome ∧ ¬InRange base size a ∧ ¬InRange (rowP m d) (rowC m d * 8) a ∧
    (∀ i < 3, capAt d (vo m i) ≠ 0 → ¬InRange (ptrAt d (vo m i)) (capAt d (vo m i) * 80) a) ∧
    ∀ i < 3, s ≤ i → capAt d (hv m i) ≠ 0 → ¬InRange (ptrAt d (hv m i)) (capAt d (hv m i) * 24) a

/-- A `Vec<Coord>` at `e` holding `cs`, its coordinates' bytes in `Y`. -/
structure VCY (d : DataMem) (Y : BitVec 64 → Prop) (e : BitVec 64) (cs : List Coord) : Prop where
  cap : word d e = BitVec.ofNat 64 cs.length
  len : word d (e + 16#64) = BitVec.ofNat 64 cs.length
  l63 : 32 * cs.length < 2 ^ 63
  nw : NoWrap (word d (e + 8#64)) (32 * cs.length)
  y : ∀ j < 32 * cs.length, Y (word d (e + 8#64) + BitVec.ofNat 64 j)
  c : ∀ j (h : j < cs.length), CoordAt d Y (word d (e + 8#64) + BitVec.ofNat 64 (32 * j)) cs[j]

/-- A `Vec<Vec<Coord>>` at `h` holding `css`: its buffer dangling or fresh at `d0` and live. -/
structure VVY (d0 d : DataMem) (Y : BitVec 64 → Prop) (h : BitVec 64) (css : List (List Coord)) : Prop where
  len : lenAt d h = css.length
  le : css.length ≤ capAt d h
  c63 : capAt d h * 24 < 2 ^ 63
  own : capAt d h ≠ 0 → ptrAt d h ≠ 0 ∧ live d (ptrAt d h) = some (capAt d h * 24) ∧
    Mapped d (ptrAt d h) (capAt d h * 24) ∧ NoWrap (ptrAt d h) (capAt d h * 24) ∧
    Apart (ptrAt d h) (capAt d h * 24) base size ∧ ∀ i < capAt d h * 24, d0.get? (ptrAt d h + BitVec.ofNat 64 i) = none
  el : ∀ i (hi : i < css.length), VCY d Y (ptrAt d h + BitVec.ofNat 64 (24 * i)) css[i]

variable [XHost]

/-- **The memory between the `table_blocks` calls**, `s` sides done. -/
structure MS (m : MachineData) (t : Nat) (d0 : DataMem) (s : Nat) (d : DataMem) : Prop where
  t6 : t < 6
  s3 : s ≤ 3
  bl : ∀ i < 3, BlocksAt d (YM m s d) (vo m i) (sideB m t s i)
  buf : ∀ i < 3, BufOk m d (vo m i)
  ap : ∀ i < 3, ∀ j < 3, i ≠ j → capAt d (vo m i) ≠ 0 → capAt d (vo m j) ≠ 0 →
    Apart (ptrAt d (vo m i)) (capAt d (vo m i) * 80) (ptrAt d (vo m j)) (capAt d (vo m j) * 80)
  vv : ∀ i < 3, s ≤ i → VVY d0 d (YM m s d) (hv m i) (css m t i)
  vap : ∀ i < 3, ∀ j < 3, s ≤ i → s ≤ j → i ≠ j → capAt d (hv m i) ≠ 0 → capAt d (hv m j) ≠ 0 →
    Apart (ptrAt d (hv m i)) (capAt d (hv m i) * 24) (ptrAt d (hv m j)) (capAt d (hv m j) * 24)
  vb : ∀ i < 3, ∀ j < 3, s ≤ i → capAt d (hv m i) ≠ 0 → capAt d (vo m j) ≠ 0 →
    Apart (ptrAt d (hv m i)) (capAt d (hv m i) * 24) (ptrAt d (vo m j)) (capAt d (vo m j) * 80)
  row : RowAt m t d0 d
  vr : ∀ i < 3, s ≤ i → capAt d (hv m i) ≠ 0 →
    Apart (ptrAt d (hv m i)) (capAt d (hv m i) * 24) (rowP m d) (rowC m d * 8)
  rb : ∀ j < 3, capAt d (vo m j) ≠ 0 →
    Apart (rowP m d) (rowC m d * 8) (ptrAt d (vo m j)) (capAt d (vo m j) * 80)
  fr : SameOutside m.dmem d (Wr m)
  kp : Kept m.dmem d
  lv : ∀ q, (m.dmem.get? q).isSome → live d q = live m.dmem q
  k0 : Kept m.dmem d0

/-- The registers through the three calls. -/
structure MR (m : MachineData) (t : Nat) (st : MachineState) : Prop where
  r13 : reg st.data .r13 = F m + 160#64
  rbp : reg st.data .rbp = BitVec.ofNat 64 t
  r12 : reg st.data .r12 = BitVec.ofNat 64 (tauOf m t)
  rbx : reg st.data .rbx = rowW m t
  r14 : reg st.data .r14 = rowP m st.data.dmem
  r15 : reg st.data .r15 = BitVec.ofNat 64 (widths.getD t 0)

/-- **At the `s`-th `table_blocks` call** (`s < 3`, back at `midPc (s + 1)`). -/
structure TBc (k : Nat) (m : MachineData) (t : Nat) (d0 : DataMem) (s : Nat) (st : MachineState) : Prop where
  ok : ∃ env, Stop.Ok env k st (.call tbL (midPc (s + 1)))
  s3 : s < 3
  rsp : rspOf st.data = F m - 8#64
  cf : CallFrame m (F m) (ws m) st.data
  fw : WordsAt st.data.dmem (F m) (fws m)
  od : ∀ i < 6, st.data.dmem.get? (F m + BitVec.ofNat 64 (440 + i)) = some (UInt8.ofNat i)
  mr : MR m t st
  w0 : word st.data.dmem (F m) = hv m s
  rdi : reg st.data .rdi = vo m s
  rsi : reg st.data .rsi = BitVec.ofNat 64 t
  rdx : reg st.data .rdx = BitVec.ofNat 64 (tauOf m t)
  rcx : reg st.data .rcx = rowW m t
  r8 : reg st.data .r8 = rowP m st.data.dmem
  r9 : reg st.data .r9 = BitVec.ofNat 64 (widths.getD t 0)
  ms : MS m t d0 s st.data.dmem

/-- **Back from the `s`-th `table_blocks`** (`1 ≤ s ≤ 3`, at `midPc s`). -/
structure Mid (k : Nat) (m : MachineData) (t : Nat) (d0 : DataMem) (s : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + midPc s)
  s1 : 1 ≤ s
  rsp : rspOf st.data = F m
  cf : CallFrame m (F m) (ws m) st.data
  fw : WordsAt st.data.dmem (F m) (fws m)
  od : ∀ i < 6, st.data.dmem.get? (F m + BitVec.ofNat 64 (440 + i)) = some (UInt8.ofNat i)
  mr : MR m t st
  ms : MS m t d0 s st.data.dmem

/-- **Back from `free` of the row** (302): the body with table `t` done. -/
structure FR (k : Nat) (m : MachineData) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 302)
  t6 : t < 6
  rsp : rspOf st.data = F m
  cf : CallFrame m (F m) (ws m) st.data
  fw : WordsAt st.data.dmem (F m) (fws m)
  od : ∀ i < 6, st.data.dmem.get? (F m + BitVec.ofNat 64 (440 + i)) = some (UInt8.ofNat i)
  r13 : reg st.data .r13 = F m + 160#64
  rbp : reg st.data .rbp = BitVec.ofNat 64 t
  bd : Body m st.data.dmem (t + 1)

end

end

end X86.Pilot.LayoutOf
