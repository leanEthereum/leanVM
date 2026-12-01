module

public import X86.Pilot.SdVec
public import X86.Pilot.CellsDefs

/-!
# `statement_digest`: the loop's invariant

The loop runs `header.iter().chain(cells.iter())` (`Chain`): at the head (directive 64) after `p` turns, the vector
holds the first `2 p` words of `allW` (the header's sixteen, then the cells') as bytes (`bsP`). `Fx`: what the head's
memory `d0` (back from `cells`) gives for every turn: the cells' block `c` of capacity `cw`, its words, the memory
outside the stack, the registry and the new bytes as at the entry. `Hd`: the head after `p` turns (the header's
cursor R14 while `p ≤ 8`, the cells' R12 after). `T77`: at the copy (directive 77), R14 the next word pair.
-/

namespace X86.Pilot.Sd

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Pilot.PushKit

@[expose] public section

/-- `defer.cells()` as word pairs. -/
def cellsL (m : MachineData) : List (List (BitVec 64)) :=
  elems m.dmem (cP m) 2 (nC m) ++
    [[word m.dmem (dfOf m + BitVec.ofNat 64 24), word m.dmem (dfOf m + BitVec.ofNat 64 32)]]

/-- The words hashed. -/
def allW (m : MachineData) (dw : Nat → BitVec 64) : List (BitVec 64) :=
  hdrW m.dmem (gOf m) (lsOf m) dw ++ (cellsL m).flatten

/-- The bytes after `p` turns. -/
def bsP (m : MachineData) (dw : Nat → BitVec 64) (p : Nat) : List UInt8 := ((allW m dw).take (2 * p)).flatMap wB

/-- The frame's words in the loop: the pushes, the cells' capacity and pointer, `out`, the header. -/
def wsL (m : MachineData) (dw : Nat → BitVec 64) (c cw : BitVec 64) : List (Nat × BitVec 64) :=
  ws m ++ [(24, cw), (32, c), (40, outOf m)] ++
    (List.range 16).map fun t => (104 + 8 * t, (hdrW m.dmem (gOf m) (lsOf m) dw).getD t 0)

theorem getD_mapRange {f : Nat → BitVec 64} {N t : Nat} (ht : t < N) : ((List.range N).map f).getD t 0 = f t := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht]
  rfl

/-- Pairs of words, flattened: the words. -/
theorem flat2 (d : DataMem) (p : BitVec 64) :
    ∀ n, (elems d p 2 n).flatten = (List.range (2 * n)).map fun t => word d (p + BitVec.ofNat 64 (8 * t))
  | 0 => rfl
  | n + 1 => by
    have ih := flat2 d p n
    unfold elems at ih ⊢
    rw [List.range_succ, List.map_append, List.flatten_append, ih, show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
      List.range_succ, List.range_succ]
    simp only [elem, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.map_append, List.append_assoc, List.cons_append, List.nil_append]
    rfl

theorem allW_length (m : MachineData) (dw : Nat → BitVec 64) : (allW m dw).length = 16 + 2 * (nC m + 1) := by
  simp only [allW, cellsL, hdrW, dgW, List.length_append, List.length_map, List.length_range, List.flatten_append,
    flat2, List.flatten_cons, List.flatten_nil, List.length_cons, List.length_nil, List.append_nil]
  omega

/-- A turn's bytes: the next two words'. -/
theorem bsP_succ (m : MachineData) (dw : Nat → BitVec 64) {p : Nat} (hp : p < 8 + (nC m + 1)) :
    bsP m dw (p + 1) = bsP m dw p ++ (wB ((allW m dw).getD (2 * p) 0) ++ wB ((allW m dw).getD (2 * p + 1) 0)) := by
  have hl := allW_length m dw
  unfold bsP
  rw [show 2 * (p + 1) = 2 * p + 1 + 1 by omega, List.take_add_one, List.take_add_one,
    List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
  simp only [List.flatMap_append, Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 2 * p < (allW m dw).length by omega),
    List.getElem?_eq_getElem (show 2 * p + 1 < (allW m dw).length by omega), Option.getD_some]

/-- The vector's header. -/
theorem vZ (m : MachineData) (d : DataMem) : V Gv (mH m d) = Z m + BitVec.ofNat 64 72 := rfl
theorem bZ (m : MachineData) (d : DataMem) : B Gv (mH m d) = Z m := rfl

theorem wsOk (m : MachineData) (dw : Nat → BitVec 64) (c cw : BitVec 64) : WsOk Gv (wsL m dw c cw) := by
  intro p hp
  simp only [wsL, ws, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_range] at hp
  rcases hp with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl)) | ⟨t, ht, rfl⟩ <;>
    simp only [Gv] <;> omega

section
variable [AllocModel]

variable [XHostV]

/-- What the head's memory `d0` gives every turn. -/
structure Fx (m : MachineData) (dw : Nat → BitVec 64) (d0 : DataMem) (c cw : BitVec 64) : Prop where
  dok : DaOk m.dmem (daOf m) dw
  fr0 : SameOutside m.dmem d0 (fun q => InRange (K m) (stack + 2424) q ∨ InRange base size q ∨ m.dmem.get? q = none)
  k0 : Kept m.dmem d0
  win : Win Gv (mH m d0)
  cells : elems d0 c 2 (nC m + 1) = cellsL m
  cL : nC m + 1 ≤ cw.toNat
  cM : Mapped d0 c (cw.toNat * 16)
  cN : NoWrap c (cw.toNat * 16)
  cG : Apart c (cw.toNat * 16) base size
  cnone : ∀ i < cw.toNat * 16, m.dmem.get? (c + BitVec.ofNat 64 i) = none
  c0 : c ≠ 0

/-- The registry in the loop: every entry but the cells' kept or gone, or the vector's buffer. -/
def RegOk (m : MachineData) (c : BitVec 64) (d : DataMem) : Prop :=
  ∀ q, q ≠ c → live d q = live m.dmem q ∨ live d q = none ∨
    (capW d (Z m + BitVec.ofNat 64 72) ≠ 0 ∧ q = ptrW d (Z m + BitVec.ofNat 64 72))

/-- **The head after `p` turns.** -/
structure Hd (k : Nat) (m : MachineData) (dw : Nat → BitVec 64) (d0 : DataMem) (c cw : BitVec 64) (p : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 64)
  rsp : rspOf st.data = Z m + BitVec.ofNat 64 16
  rbp : st.data.regs.get64 .rbp = Z m + BitVec.ofNat 64 48
  r13 : st.data.regs.get64 .r13 = Z m + BitVec.ofNat 64 232
  r14 : st.data.regs.get64 .r14 = if p ≤ 8 then Z m + BitVec.ofNat 64 (104 + 16 * p) else 0
  r12 : st.data.regs.get64 .r12 = if p ≤ 8 then c else c + BitVec.ofNat 64 (16 * (p - 8))
  rbx : st.data.regs.get64 .rbx = c + BitVec.ofNat 64 (16 * (nC m + 1))
  mid : Mid Gv (wsL m dw c cw) (mH m d0) (bsP m dw p) st.data
  reg : RegOk m c st.data.dmem
  lc : live st.data.dmem c = some (cw.toNat * 16)
  hp : p ≤ 8 + (nC m + 1)

/-- The next pair's place. -/
def srcP (m : MachineData) (c : BitVec 64) (p : Nat) : BitVec 64 :=
  if p < 8 then Z m + BitVec.ofNat 64 (104 + 16 * p) else c + BitVec.ofNat 64 (16 * (p - 8))

/-- **At the copy** of turn `p`. -/
structure T77 (k : Nat) (m : MachineData) (dw : Nat → BitVec 64) (d0 : DataMem) (c cw : BitVec 64) (p : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 77)
  rsp : rspOf st.data = Z m + BitVec.ofNat 64 16
  rbp : st.data.regs.get64 .rbp = Z m + BitVec.ofNat 64 48
  r13 : st.data.regs.get64 .r13 = Z m + BitVec.ofNat 64 232
  r14 : st.data.regs.get64 .r14 = srcP m c p
  r15 : st.data.regs.get64 .r15 = if p < 8 then Z m + BitVec.ofNat 64 (104 + 16 * (p + 1)) else 0
  r12 : st.data.regs.get64 .r12 = if p < 8 then c else c + BitVec.ofNat 64 (16 * (p - 8 + 1))
  rbx : st.data.regs.get64 .rbx = c + BitVec.ofNat 64 (16 * (nC m + 1))
  mid : Mid Gv (wsL m dw c cw) (mH m d0) (bsP m dw p) st.data
  reg : RegOk m c st.data.dmem
  lc : live st.data.dmem c = some (cw.toNat * 16)
  hp : p < 8 + (nC m + 1)

end

end

end X86.Pilot.Sd
