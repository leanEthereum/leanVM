module

public import NativeRustcX64.Spec.TreeFold
public import NativeRustcX64.Hasher.Bytes
public import NativeRustcX64.KeccakF.Bytes
public import NativeRustcX64.Hasher.FinalizeInv
public import Elf.X64.Got
public import NativeRustcX64.TreeFold.Exec
public import NativeRustcX64.TreeFold.Bytes
public import NativeRustcX64.TreeFold.Model
public import NativeRustc.Digest

/-!
# `tree_fold` (x86-64): where things are, what its states keep

From the entry state `m0`: the output `oAt`, `PK.seed` `sAt`, key `kAt`, leaf `lAt`, path `pAt` and
its length `nOf`; RSP at the entry `E`, the frame `fr m0 = E - 592` of 600 bytes: the return-address
slot of its calls (offset 0), its locals (8 to 543), the pushed registers (544 to 591) and its
return address (592). In the loop RSP is the frame's offset 8.
-/

namespace NativeRustcX64.TreeFold

open NativeRustc NativeRustcX64.Sym NativeRustcX64.Hasher NativeRustcX64.KeccakF

@[expose] public section

def oAt (m : MachineData) : BitVec 64 := reg m .rdi
def sAt (m : MachineData) : BitVec 64 := reg m .rsi
def kAt (m : MachineData) : BitVec 64 := reg m .rdx
def lAt (m : MachineData) : BitVec 64 := reg m .rcx
def pAt (m : MachineData) : BitVec 64 := reg m .r8
def nOf (m : MachineData) : Nat := (reg m .r9).toNat
/-- The frame's address. -/
def fr (m : MachineData) : BitVec 64 := rspOf m - 592#64

/-- The stack below the entry's RSP: what the function changes. -/
def Stk (m0 : MachineData) (p : BitVec 64) : Prop := InRange (rspOf m0 - 1264#64) 1264 p

/-- The key's layer byte. -/
def layerB (m : MachineData) : UInt8 := (leNat (bytesOf m.dmem (kAt m) 1)).toUInt8
/-- The key's tree. -/
def treeOf (m : MachineData) : Nat := leNat (bytesOf m.dmem (kAt m + 8#64) 8)
/-- The key's leaf index. -/
def leafIdx (m : MachineData) : Nat := leNat (bytesOf m.dmem (kAt m + 16#64) 4)
/-- The addresses of the loop's slots in the frame: the layer byte, the running value, the output,
`PK.seed` and `n`, and the pushed registers. -/
def InvSlot (m0 : MachineData) (p : BitVec 64) : Prop :=
  ((fr m0).toNat + 15 ≤ p.toNat ∧ p.toNat < (fr m0).toNat + 36) ∨
  ((fr m0).toNat + 64 ≤ p.toNat ∧ p.toNat < (fr m0).toNat + 88) ∨
  ((fr m0).toNat + 544 ≤ p.toNat ∧ p.toNat < (fr m0).toNat + 592)

/-- The inputs at the entry. -/
def seedOf (m : MachineData) : List UInt8 := bytesOf m.dmem (sAt m) 20
def keyOf (m : MachineData) : Sphincs.OtsKey := keyOfMem m.dmem (kAt m)
def pathOf (m : MachineData) : List (List UInt8) := digestsOfMem m.dmem (pAt m) (nOf m)

/-- The leaf at the entry. -/
def leafOf (m : MachineData) : List UInt8 := bytesOf m.dmem (lAt m) 20

/-- **The loop's state** after `z` levels, `cur` the running value, R13 `w`: the registers, the frame's slots,
and memory as at the entry but in the stack. -/
structure Inv [Kraken.Labels] (m0 : MachineData) (z w : Nat) (cur : List UInt8) (m : MachineData) : Prop where
  rsp : reg m .rsp = fr m0 + 8#64
  rbp : reg m .rbp = fr m0 + 200#64
  r14 : reg m .r14 = fr m0 + 108#64
  r15 : reg m .r15 = pAt m0 + BitVec.ofNat 64 (20 * z)
  r13 : reg m .r13 = BitVec.ofNat 64 w
  rbx : reg m .rbx = BitVec.ofNat 64 (leafIdx m0)
  r12 : reg m .r12 = UnOp.apply .bswap .W64 (BitVec.ofNat 64 (treeOf m0))
  same : SameOutside m0.dmem m.dmem (Stk m0)
  kept : Kept m0.dmem m.dmem
  pushes : ∀ p ∈ pushSlots, WordAt m.dmem (fr m0 + BitVec.ofNat 64 p.1) (reg m0 p.2)
  layer : BytesAt m.dmem (fr m0 + 15#64) [layerB m0]
  curB : BytesAt m.dmem (fr m0 + 16#64) cur
  curlen : cur.length = 20
  outP : WordAt m.dmem (fr m0 + 64#64) (oAt m0)
  seedP : WordAt m.dmem (fr m0 + 72#64) (sAt m0)
  nP : WordAt m.dmem (fr m0 + 80#64) (reg m0 .r9)

/-- `TreeFoldPre`'s addresses as numbers. -/
structure Geo (m0 : MachineData) : Prop where
  s : 1264 ≤ (rspOf m0).toNat
  s8 : (rspOf m0).toNat + 8 ≤ 2 ^ 64
  n1 : 1 ≤ nOf m0
  nLe : nOf m0 ≤ 20
  o : (oAt m0).toNat + 20 ≤ 2 ^ 64
  sd : (sAt m0).toNat + 20 ≤ 2 ^ 64
  k : (kAt m0).toNat + 24 ≤ 2 ^ 64
  l : (lAt m0).toNat + 20 ≤ 2 ^ 64
  p : (pAt m0).toNat + 20 * nOf m0 ≤ 2 ^ 64
  os : (oAt m0).toNat + 20 ≤ (sAt m0).toNat ∨ (sAt m0).toNat + 20 ≤ (oAt m0).toNat
  ok : (oAt m0).toNat + 20 ≤ (kAt m0).toNat ∨ (kAt m0).toNat + 24 ≤ (oAt m0).toNat
  op : (oAt m0).toNat + 20 ≤ (pAt m0).toNat ∨ (pAt m0).toNat + 20 * nOf m0 ≤ (oAt m0).toNat
  ost : (oAt m0).toNat + 20 + 1264 ≤ (rspOf m0).toNat ∨ (rspOf m0).toNat + 8 ≤ (oAt m0).toNat
  sst : (sAt m0).toNat + 20 + 1264 ≤ (rspOf m0).toNat ∨ (rspOf m0).toNat + 8 ≤ (sAt m0).toNat
  kst : (kAt m0).toNat + 24 + 1264 ≤ (rspOf m0).toNat ∨ (rspOf m0).toNat + 8 ≤ (kAt m0).toNat
  lst : (lAt m0).toNat + 20 + 1264 ≤ (rspOf m0).toNat ∨ (rspOf m0).toNat + 8 ≤ (lAt m0).toNat
  pst : (pAt m0).toNat + 20 * nOf m0 + 1264 ≤ (rspOf m0).toNat ∨
    (rspOf m0).toNat + 8 ≤ (pAt m0).toNat

/-- The round constants' place as numbers. -/
structure GeoRc [Kraken.Labels] (m0 : MachineData) : Prop where
  nw : rcAddr.toNat + 192 ≤ 2 ^ 64
  rs : rcAddr.toNat + 192 + 1264 ≤ (rspOf m0).toNat ∨ (rspOf m0).toNat + 8 ≤ rcAddr.toNat

end

public section

theorem sub_add_toNat {a : BitVec 64} {j : Nat} (h : j ≤ a.toNat) :
    (a - BitVec.ofNat 64 j).toNat + j = a.toNat := by
  have := Hasher.Finalize.toNat_sub_ofNat' h
  generalize (a - BitVec.ofNat 64 j).toNat = x at *
  omega

theorem stackBelow_add {m : MachineData} {n : Nat} (h : n ≤ (rspOf m).toNat) :
    (stackBelow m n).toNat + n = (rspOf m).toNat := sub_add_toNat h

theorem geo_of [Kraken.Labels] {m0 : MachineData} (hpre : TreeFoldPre m0) : Geo m0 := by
  obtain ⟨hn1, hnLe, ⟨hs, hs8, -⟩, -, -, ho, -, hsd, -, hk, -, hl, -, hp, hos, hok, hop, hot, hst,
    hkt, hlt, hpt, -⟩ := hpre
  have hb := stackBelow_add (m := m0) (n := treeFoldStack) hs
  have hu : treeFoldStack = 1264 := rfl
  unfold Apart at hot hst hkt hlt hpt
  rw [hu] at hb hot hst hkt hlt hpt
  exact ⟨hs, hs8, hn1, hnLe, ho, hsd, hk, hl, hp, hos, hok, hop,
    hot.imp (fun h => (by omega : (reg m0 .rdi).toNat + 20 + 1264 ≤ (rspOf m0).toNat))
      (fun h => (by omega : (rspOf m0).toNat + 8 ≤ (reg m0 .rdi).toNat)),
    hst.imp (fun h => (by omega : (reg m0 .rsi).toNat + 20 + 1264 ≤ (rspOf m0).toNat))
      (fun h => (by omega : (rspOf m0).toNat + 8 ≤ (reg m0 .rsi).toNat)),
    hkt.imp (fun h => (by omega : (reg m0 .rdx).toNat + 24 + 1264 ≤ (rspOf m0).toNat))
      (fun h => (by omega : (rspOf m0).toNat + 8 ≤ (reg m0 .rdx).toNat)),
    hlt.imp (fun h => (by omega : (reg m0 .rcx).toNat + 20 + 1264 ≤ (rspOf m0).toNat))
      (fun h => (by omega : (rspOf m0).toNat + 8 ≤ (reg m0 .rcx).toNat)),
    hpt.imp (fun h => (by omega : (reg m0 .r8).toNat + 20 * (reg m0 .r9).toNat + 1264 ≤ (rspOf m0).toNat))
      (fun h => (by omega : (rspOf m0).toNat + 8 ≤ (reg m0 .r8).toNat))⟩

theorem geoRc_of [Kraken.Labels] {m0 : MachineData} (hpre : TreeFoldPre m0) : GeoRc m0 := by
  obtain ⟨-, -, ⟨hs, -, -⟩, ⟨-, hnw, hrs⟩, -⟩ := hpre
  have hb := stackBelow_add (m := m0) (n := treeFoldStack) hs
  have hu : treeFoldStack = 1264 := rfl
  unfold Apart at hrs
  rw [hu] at hb hrs
  exact ⟨hnw, hrs.imp (fun h => by omega) (fun h => by omega)⟩

theorem fr_toNat {m0 : MachineData} (g : Geo m0) : (fr m0).toNat + 592 = (rspOf m0).toNat :=
  sub_add_toNat (by have := g.s; omega)

theorem chgL_base {m0 : MachineData} (g : Geo m0) :
    (rspOf m0 - 1264#64).toNat + 1264 = (rspOf m0).toNat :=
  sub_add_toNat g.s

/-- The stack below the entry's RSP, as numbers. -/
theorem stk_iff {m0 : MachineData} (g : Geo m0) (p : BitVec 64) :
    Stk m0 p ↔ (rspOf m0).toNat ≤ p.toNat + 1264 ∧ p.toNat < (rspOf m0).toNat := by
  have hb := chgL_base g
  have := g.s
  have := g.s8
  unfold Stk
  rw [inRange_iff (by omega)]
  omega

theorem slot_toNat {m0 : MachineData} (g : Geo m0) {c i : Nat} (h : c + i < 600) :
    (fr m0 + BitVec.ofNat 64 c + BitVec.ofNat 64 i).toNat = (fr m0).toNat + c + i := by
  have hf := fr_toNat g
  have := g.s8
  rw [add_ofNat_add, toNat_add_ofNat' (by omega)]
  omega

/-- The frame, as numbers. -/
theorem frame_iff {m0 : MachineData} (g : Geo m0) (p : BitVec 64) :
    InRange (fr m0) 600 p ↔ (rspOf m0).toNat ≤ p.toNat + 592 ∧ p.toNat < (rspOf m0).toNat + 8 := by
  have hb := fr_toNat g
  have := g.s
  have := g.s8
  rw [inRange_iff (by omega)]
  omega

theorem bytesAt_mono {d d' : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs)
    (hs : ∀ i < bs.length, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    BytesAt d' a bs := fun i hi => by rw [hs i hi]; exact h i hi

variable [Kraken.Labels]

/-- The loop's state in another memory that keeps the slots. -/
theorem Inv.mono {m0 m m' : MachineData} {z w w' : Nat} {cur : List UInt8} (g : Geo m0)
    (h : Inv m0 z w cur m) (hrsp : reg m' .rsp = reg m .rsp) (hrbp : reg m' .rbp = reg m .rbp)
    (hr14 : reg m' .r14 = reg m .r14) (hr15 : reg m' .r15 = reg m .r15)
    (hr13 : reg m' .r13 = BitVec.ofNat 64 w') (hrbx : reg m' .rbx = reg m .rbx)
    (hr12 : reg m' .r12 = reg m .r12) (hs : SameOutside m0.dmem m'.dmem (Stk m0))
    (hk : Kept m0.dmem m'.dmem)
    (hd : ∀ p, InvSlot m0 p → m'.dmem.get? p = m.dmem.get? p) : Inv m0 z w' cur m' where
  rsp := hrsp.trans h.rsp
  rbp := hrbp.trans h.rbp
  r14 := hr14.trans h.r14
  r15 := hr15.trans h.r15
  r13 := hr13
  rbx := hrbx.trans h.rbx
  r12 := hr12.trans h.r12
  same := hs
  kept := hk
  pushes p hp := by
    have hle : p.1 + 8 ≤ 592 := by
      simp only [pushSlots, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h1 : 544 ≤ p.1 := by
      simp only [pushSlots, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    refine bytesAt_mono (h.pushes p hp) fun i hi => hd _ ?_
    simp only [List.length_map, List.length_range] at hi
    unfold InvSlot
    rw [slot_toNat g (by omega)]
    right; right; omega
  layer := bytesAt_mono h.layer fun i hi => hd _ (by
    unfold InvSlot
    simp only [List.length_singleton] at hi
    rw [show (15#64) = BitVec.ofNat 64 15 from rfl, slot_toNat g (by omega)]
    left; omega)
  curB := bytesAt_mono h.curB fun i hi => hd _ (by
    unfold InvSlot
    rw [h.curlen] at hi
    rw [show (16#64) = BitVec.ofNat 64 16 from rfl, slot_toNat g (by omega)]
    left; omega)
  curlen := h.curlen
  outP := bytesAt_mono h.outP fun i hi => hd _ (by
    unfold InvSlot
    simp only [List.length_map, List.length_range] at hi
    rw [show (64#64) = BitVec.ofNat 64 64 from rfl, slot_toNat g (by omega)]
    right; left; omega)
  seedP := bytesAt_mono h.seedP fun i hi => hd _ (by
    unfold InvSlot
    simp only [List.length_map, List.length_range] at hi
    rw [show (72#64) = BitVec.ofNat 64 72 from rfl, slot_toNat g (by omega)]
    right; left; omega)
  nP := bytesAt_mono h.nP fun i hi => hd _ (by
    unfold InvSlot
    simp only [List.length_map, List.length_range] at hi
    rw [show (80#64) = BitVec.ofNat 64 80 from rfl, slot_toNat g (by omega)]
    right; left; omega)

/-- The loop's state with a new running value, in another memory that keeps the other slots. -/
theorem Inv.mono2 {m0 m m' : MachineData} {z z' w w' : Nat} {cur cur' : List UInt8} (g : Geo m0)
    (h : Inv m0 z w cur m) (hrsp : reg m' .rsp = reg m .rsp) (hrbp : reg m' .rbp = reg m .rbp)
    (hr14 : reg m' .r14 = reg m .r14) (hr15 : reg m' .r15 = pAt m0 + BitVec.ofNat 64 (20 * z'))
    (hr13 : reg m' .r13 = BitVec.ofNat 64 w') (hrbx : reg m' .rbx = reg m .rbx)
    (hr12 : reg m' .r12 = reg m .r12) (hs : SameOutside m0.dmem m'.dmem (Stk m0))
    (hk : Kept m0.dmem m'.dmem)
    (hd : ∀ p, InvSlot m0 p → ¬((fr m0).toNat + 16 ≤ p.toNat ∧ p.toNat < (fr m0).toNat + 36) →
      m'.dmem.get? p = m.dmem.get? p)
    (hcur : BytesAt m'.dmem (fr m0 + 16#64) cur') (hcl : cur'.length = 20) :
    Inv m0 z' w' cur' m' where
  rsp := hrsp.trans h.rsp
  rbp := hrbp.trans h.rbp
  r14 := hr14.trans h.r14
  r15 := hr15
  r13 := hr13
  rbx := hrbx.trans h.rbx
  r12 := hr12.trans h.r12
  same := hs
  kept := hk
  pushes p hp := by
    have hle : p.1 + 8 ≤ 592 := by
      simp only [pushSlots, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h1 : 544 ≤ p.1 := by
      simp only [pushSlots, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    refine bytesAt_mono (h.pushes p hp) fun i hi => hd _ ?_ ?_
    · simp only [List.length_map, List.length_range] at hi
      unfold InvSlot
      rw [slot_toNat g (by omega)]
      right; right; omega
    · simp only [List.length_map, List.length_range] at hi
      rw [slot_toNat g (by omega)]; omega
  layer := bytesAt_mono h.layer fun i hi => hd _ (by
    unfold InvSlot
    simp only [List.length_singleton] at hi
    rw [show (15#64) = BitVec.ofNat 64 15 from rfl, slot_toNat g (by omega)]
    left; omega) (by
    simp only [List.length_singleton] at hi
    rw [show (15#64) = BitVec.ofNat 64 15 from rfl, slot_toNat g (by omega)]; omega)
  curB := hcur
  curlen := hcl
  outP := bytesAt_mono h.outP fun i hi => hd _ (by
    unfold InvSlot
    simp only [List.length_map, List.length_range] at hi
    rw [show (64#64) = BitVec.ofNat 64 64 from rfl, slot_toNat g (by omega)]
    right; left; omega) (by
    simp only [List.length_map, List.length_range] at hi
    rw [show (64#64) = BitVec.ofNat 64 64 from rfl, slot_toNat g (by omega)]; omega)
  seedP := bytesAt_mono h.seedP fun i hi => hd _ (by
    unfold InvSlot
    simp only [List.length_map, List.length_range] at hi
    rw [show (72#64) = BitVec.ofNat 64 72 from rfl, slot_toNat g (by omega)]
    right; left; omega) (by
    simp only [List.length_map, List.length_range] at hi
    rw [show (72#64) = BitVec.ofNat 64 72 from rfl, slot_toNat g (by omega)]; omega)
  nP := bytesAt_mono h.nP fun i hi => hd _ (by
    unfold InvSlot
    simp only [List.length_map, List.length_range] at hi
    rw [show (80#64) = BitVec.ofNat 64 80 from rfl, slot_toNat g (by omega)]
    right; left; omega) (by
    simp only [List.length_map, List.length_range] at hi
    rw [show (80#64) = BitVec.ofNat 64 80 from rfl, slot_toNat g (by omega)]; omega)

/-- **The loop's state across a call**: the block before it wrote `Wr` and kept the callee-saved
registers (RBX, RBP, R12 to R15), the callee wrote `R` and returned 8 above, and neither touched a
slot. -/
theorem Inv.call {m0 m st st' : MachineData} {z w w' : Nat} {cur : List UInt8} (g : Geo m0)
    (h : Inv m0 z w cur m) {Wr R : BitVec 64 → Prop}
    (hWr : ∀ p, Wr p → Stk m0 p ∧ ¬InvSlot m0 p) (hR : ∀ p, R p → Stk m0 p ∧ ¬InvSlot m0 p)
    (hs1 : SameOutside m.dmem st.dmem Wr) (hk1 : Kept m.dmem st.dmem)
    (hs2 : SameOutside st.dmem st'.dmem R) (hsv : Saved st st')
    (hrsp : rspOf st' = fr m0 + 8#64) (hrbp : reg st .rbp = reg m .rbp)
    (hr14 : reg st .r14 = reg m .r14) (hr15 : reg st .r15 = reg m .r15)
    (hr13 : reg st .r13 = BitVec.ofNat 64 w') (hrbx : reg st .rbx = reg m .rbx)
    (hr12 : reg st .r12 = reg m .r12) : Inv m0 z w' cur st' := by
  refine h.mono g (by rw [h.rsp]; exact hrsp) ((hsv.1 .rbp rfl).trans hrbp)
    ((hsv.1 .r14 rfl).trans hr14) ((hsv.1 .r15 rfl).trans hr15)
    ((hsv.1 .r13 rfl).trans hr13) ((hsv.1 .rbx rfl).trans hrbx) ((hsv.1 .r12 rfl).trans hr12)
    ?_ (fun p hp => hsv.2 p (hk1 p (h.kept p hp))) ?_
  · intro p hp
    rw [hs2 p fun hr => hp (hR p hr).1, hs1 p fun hw => hp (hWr p hw).1]
    exact h.same p hp
  · intro p hp
    rw [hs2 p fun hr => (hR p hr).2 hp, hs1 p fun hw => (hWr p hw).2 hp]

end

end NativeRustcX64.TreeFold
