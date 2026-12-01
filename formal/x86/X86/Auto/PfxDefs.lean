module

public import X86.Auto.ViewInv
public import X86.Pilot.XmssTh

/-!
# `keccak256::path_fold` (leanXMSS's `layer_root`): the contract

`path_fold(leaf, e, path, visit, node)` for the 16-entry path of leanXMSS's `layer_root` on its bottom layer: the root
`leaf`, at index `e`, and `path` reach, `node(level, j, [l, r])` being `th(pp, tweak(NODE, level, j), l | r)`. A digest
is its two words. The registers: the output at RDI, the leaf's block at RSI (which the function reuses as the
accumulator), `e` at RDX, the path at RCX, the public parameter at R8. The contract is over separated cells
(`PreV`, `ownP`/`roP`): the stack below the return address (the callee's window and the frame), the leaf's block,
the output;
the path, the parameter, the round constants read-only.
-/

namespace X86.Auto.Pfx

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot
open X86.Pilot.KeccakF (rcL rcBytes tbl)
open X86.Pilot.HasherModel (keccak256L)
open X86.Model.Keccak (lane)

@[expose] public section

/-- A digest: its two words. -/
abbrev Dg := BitVec 64 × BitVec 64

def dgAt (d : DataMem) (a : BitVec 64) : Dg := (word d a, word d (a + BitVec.ofNat 64 8))

/-- The digest's 16 bytes. -/
def dgB (x : Dg) : List UInt8 := leBytesOf 8 x.1 ++ leBytesOf 8 x.2

/-- `address(tweak(NODE, level, j))`: `lo = j` (four bytes), `hi = level` (three), `t = 3`, eight zeros. -/
def addrNode (lev j : Nat) : List UInt8 :=
  leBytesOf 4 (BitVec.ofNat 64 j) ++ leBytesOf 3 (BitVec.ofNat 64 lev) ++ [3] ++ List.replicate 8 0

/-- `node`: `th(pp, tweak(NODE, level, j), l | r)`, the first two lanes of Keccak-256 of `pp | address | l | r`. -/
def nodeH (pp : List UInt8) (lev j : Nat) (l r : Dg) : Dg :=
  let s := keccak256L (pp ++ addrNode lev j ++ dgB l ++ dgB r)
  ((lane s 0).toBitVec, (lane s 1).toBitVec)

/-- One step of the fold: bit `z` of `e` says whether the node is the right child. -/
def stepH (pp : List UInt8) (e z : Nat) (cur sib : Dg) : Dg :=
  if e.testBit z then nodeH pp (z + 1) (e >>> (z + 1)) sib cur else nodeH pp (z + 1) (e >>> (z + 1)) cur sib

/-- The fold over the first `z` path entries. -/
def foldH (pp : List UInt8) (e : Nat) (sib : Nat → Dg) (leaf : Dg) : Nat → Dg
  | 0 => leaf
  | z + 1 => stepH pp e z (foldH pp e sib leaf z) (sib z)

section
variable [XHostV] [AllocModel]

def outOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def curOf (m : MachineData) : BitVec 64 := m.regs.get64 .rsi
def eOf (m : MachineData) : Nat := (m.regs.get64 .rdx).toNat
def pathOf (m : MachineData) : BitVec 64 := m.regs.get64 .rcx
def ppOf (m : MachineData) : BitVec 64 := m.regs.get64 .r8

/-- The frame's base: 168 bytes below the return address, the callee's return slot at 8. -/
abbrev b0 (m : MachineData) : BitVec 64 := fb m 168

/-- The callee's window below the frame's base. -/
def Wb (m : MachineData) : BitVec 64 := b0 m - BitVec.ofNat 64 1288

/-- The owned cells: the stack (the callee's window, the frame with the return address), the leaf's block, the
output. -/
def ownP (m : MachineData) : List Rng := [(Wb m, 1464), (curOf m, 16), (outOf m, 16)]

/-- The read-only cells: the path, the public parameter, the round constants. -/
def roP (m : MachineData) : List Rng := [(pathOf m, 256), (ppOf m, 16), (tbl rcL, 192)]

def ppB (m : MachineData) : List UInt8 := bytesOf m.dmem (ppOf m) 16
def leafOf (m : MachineData) : Dg := dgAt m.dmem (curOf m)
def sibOf (m : MachineData) (i : Nat) : Dg := dgAt m.dmem (pathOf m + BitVec.ofNat 64 (16 * i))
def rootOf (m : MachineData) : Dg := foldH (ppB m) (eOf m) (sibOf m) (leafOf m) 16

/-- **The precondition**: the cells separated, the stack and ABI, the parameter's end an address, the round
constants. -/
structure PreV (m : MachineData) : Prop where
  sep : Sep m.dmem (ownP m) (roP m)
  sp : 168 + 1288 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  ppLt : (ppOf m).toNat + 16 < 2 ^ 64
  rcAt : BytesAt m.dmem (tbl rcL) rcBytes

/-- **The postcondition**: the output is the root; only the window, the frame (but its return address), the leaf's
block and the output changed; the callee-saved registers kept. -/
def PostV (m m' : MachineData) : Prop :=
  dgAt m'.dmem (outOf m) = rootOf m ∧
    Eff m.dmem m'.dmem [(Wb m, 1456), (curOf m, 16), (outOf m, 16)] ∧ Saved m m'

end

/-! ## `th` as views -/

section
variable [XHostV] [AllocModel]

/-- **`th`'s precondition from views**: the window with the return slot and the output owned, the parameter, tweak,
payload and round constants read. -/
theorem preTh {d : MachineData}
    (hS : Sep d.dmem [(XmssTh.F d, 1304), (XmssTh.outOf d, 16)]
      [(HashHasher.ppOf d, 16), (HashHasher.twOf d, 10), (XmssTh.plOf d, 32), (tbl rcL, 192)])
    (hsp : 1296 ≤ (rspOf d).toNat) (hal : (rspOf d).toNat % 16 = 8) (hdf : d.df = false)
    (hpp : (HashHasher.ppOf d).toNat + 16 < 2 ^ 64) (hpl : (XmssTh.plOf d).toNat + 32 < 2 ^ 64)
    (hlen : XmssTh.plLen d = 32) (hrc : BytesAt d.dmem (tbl rcL) rcBytes) : XmssTh.Pre d := by
  have mF : (XmssTh.F d, 1304) ∈ [(XmssTh.F d, 1304), (XmssTh.outOf d, 16)] := by simp
  have mO : (XmssTh.outOf d, 16) ∈ [(XmssTh.F d, 1304), (XmssTh.outOf d, 16)] := by simp
  have mP : (HashHasher.ppOf d, 16) ∈ [(HashHasher.ppOf d, 16), (HashHasher.twOf d, 10), (XmssTh.plOf d, 32),
      (tbl rcL, 192)] := by simp
  have mT : (HashHasher.twOf d, 10) ∈ [(HashHasher.ppOf d, 16), (HashHasher.twOf d, 10), (XmssTh.plOf d, 32),
      (tbl rcL, 192)] := by simp
  have mM : (XmssTh.plOf d, 32) ∈ [(HashHasher.ppOf d, 16), (HashHasher.twOf d, 10), (XmssTh.plOf d, 32),
      (tbl rcL, 192)] := by simp
  have mR : (tbl rcL, 192) ∈ [(HashHasher.ppOf d, 16), (HashHasher.twOf d, 10), (XmssTh.plOf d, 32),
      (tbl rcL, 192)] := by simp
  have cF := hS.cell (List.mem_append_left _ mF)
  have cO := hS.cell (List.mem_append_left _ mO)
  have cP := hS.cell (List.mem_append_right _ mP)
  have cT := hS.cell (List.mem_append_right _ mT)
  have cM := hS.cell (List.mem_append_right _ mM)
  have cR := hS.cell (List.mem_append_right _ mR)
  have hoF := ((hS.ap_own (i := 1) (j := 0) rfl rfl (by decide)).apart (Nat.succ_pos _) (Nat.succ_pos _))
  refine ⟨hsp, cF.1, cF.2.1, hal, hdf, cO.1, cO.2.1, hoF, cP.1, hpp,
    hS.apart_ro mF mP (Nat.succ_pos _) (Nat.succ_pos _), cT.1, cT.2.1,
    hS.apart_ro mF mT (Nat.succ_pos _) (Nat.succ_pos _), hlen ▸ cM.1, by rw [hlen]; exact hpl,
    by rw [hlen]; exact hS.apart_ro mF mM (Nat.succ_pos _) (Nat.succ_pos _), hrc,
    cR.2.1, hS.apart_ro mF mR (Nat.succ_pos _) (Nat.succ_pos _)⟩

omit [XHostV] in
/-- Fewer cells of an effect. -/
theorem Eff.wk {d d' : DataMem} {F F' : List Rng} (h : Eff d d' F)
    (hF : ∀ c ∈ F, ∀ a, In c a → ∃ c' ∈ F', In c' a) : Eff d d' F' :=
  ⟨h.same.mono fun a ha => by
    rcases ha with ⟨c, hc, ha⟩ | ha | ha
    · obtain ⟨c', hc', ha'⟩ := hF c hc a ha
      exact .inl ⟨c', hc', ha'⟩
    · exact .inr (.inl ha)
    · exact .inr (.inr ha), h.kept⟩

omit [XHostV] in
/-- **`th`'s postcondition as an effect.** -/
theorem postTh {d d' : MachineData} (hq : XmssTh.Post d d') :
    Eff d.dmem d'.dmem [(XmssTh.F d, 1296), (XmssTh.outOf d, 16)] ∧ Saved d d' := by
  obtain ⟨-, -, hs, hsv⟩ := hq
  refine ⟨⟨hs.mono fun a h => ?_, hsv.2.1⟩, hsv⟩
  rcases h with h | h
  · exact .inl ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), h⟩
  · exact .inl ⟨_, List.mem_cons_self .., h⟩

end

end

end X86.Auto.Pfx
