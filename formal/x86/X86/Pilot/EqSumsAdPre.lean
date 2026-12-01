module

public import X86.Pilot.EqSumsAdAlg
public import X86.Pilot.ImageFacts

/-!
# `eq_sums`' adapter: the callers' contract and its precondition

`EqSums.Pre D` asks what `LeafBalanceCallees.EqSums.Pre` does not: the column headers' bytes below `2 ^ 63` (`c16`),
the four reduction tables (`EqTab`'s three, `field::mul`'s) apart from the stack and the registry (`tw`, `tg`), their
alignment and the pool tasks' labels (`Consts`, facts of the binary's layout). `PreW` adds the first two to the callers'
precondition; `pre_of` gives `EqSums.Pre D` from it with `K = D + 944`, the tables' bytes from the image.

`PostW` is the callers' postcondition as `EqSums.Post` gives it: the frame also leaves bytes that were not data memory
(blocks allocated and freed inside), the registry's other entries kept where there was data memory, the new block
fresh when it is not empty.
-/

namespace X86.Pilot.EqSumsAd

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
  X86.Pilot.LeafBalanceModel
open X86.Pilot.StackOpenDefs (esAt vecE)
open X86.Pilot.LeafBalanceCallees.EqSums (outOf pOf kOf cP cN colP colN colsOf)

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- The reduction tables `eq_sums` reads: `EqTab`'s three and `field::mul`'s. -/
def tabs : List (BitVec 64) := [EqTab.T1, EqTab.T2, EqTab.T3, FieldMul.tableAddr]

/-- **The binary's layout**: the tables 16-byte aligned, not wrapping; the pool tasks' labels below `2 ^ 32`. -/
structure Consts : Prop where
  al : ∀ t ∈ tabs, t.toNat % 16 = 0
  nw : ∀ t ∈ tabs, NoWrap t 16
  z38 : (Labels.label EqTabWalks.taskL).toBitVec.toNat < 2 ^ 32
  z39 : (Labels.label EqSumsWalks.taskL).toBitVec.toNat < 2 ^ 32

/-- **The callers' precondition** for `K` bytes of stack: `LeafBalanceCallees.EqSums.Pre`, the headers' bytes below
`2 ^ 63`, the tables apart from the stack and the registry. -/
structure PreW (K : Nat) (m : MachineData) : Prop where
  pre : LeafBalanceCallees.EqSums.Pre K m
  c16 : 16 * cN m ≤ 9223372036854775800
  tw : ∀ t ∈ tabs, Apart t 16 (W K m) (stack + K + 8)
  tg : ∀ t ∈ tabs, Apart t 16 base size

/-- A fresh vector's block (when not empty), the registry's other entries at data memory kept. -/
def FreshW (d d' : DataMem) (v : BitVec 64) (e : Nat) : Prop :=
  (blkAt d' v e ≠ 0 → Fresh d d' (ptrAt d' v) (blkAt d' v e) ∧ live d' (ptrAt d' v) = some (blkAt d' v e)) ∧
    ∀ q, q ≠ ptrAt d' v → (d.get? q).isSome → live d' q = live d q

/-- **The callers' postcondition**: a vector of one sum per column, `eqSumsV`, in a fresh block; every byte outside
the output, the new block, the registry, the stack and what was not data memory kept; `Saved`. -/
def PostW (K : Nat) (m m' : MachineData) : Prop :=
  VecAt m'.dmem (outOf m) 16 ∧ vecE m'.dmem (outOf m) = eqSumsV (esAt m.dmem (pOf m) (kOf m)) (colsOf m) ∧
    FreshW m.dmem m'.dmem (outOf m) 16 ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (outOf m) 24 q ∨ InRange (ptrAt m'.dmem (outOf m))
      (blkAt m'.dmem (outOf m) 16) q ∨ InRange base size q ∨ InRange (W K m) (stack + K) q ∨
        m.dmem.get? q = none) ∧ Saved m m'

/-- A reduction table at `t`, from the image. -/
theorem tb_of {D : Nat} {m : MachineData} (hc : Consts) (h : PreW (D + 944) m) {t : BitVec 64} (ht : t ∈ tabs)
    (hb : BytesAt m.dmem t ImageFacts.gSpill) : EqSums.Tb D m t := by
  obtain ⟨h0, h1⟩ := ImageFacts.gSpill_words hb
  exact ⟨Mapped.of_bytesAt hb, hc.nw t ht, hc.al t ht, h0, h1, h.tw t ht, h.tg t ht⟩

/-- **`EqSums.Pre` from the callers' precondition.** -/
theorem pre_of {D : Nat} {m : MachineData} (hc : Consts) (h : PreW (D + 944) m) : EqSums.Pre D m := by
  have hp := h.pre
  have img := hp.img
  obtain ⟨pM, pN, pW, pG, -⟩ := hp.p
  obtain ⟨hM, hN, hW, hG, -⟩ := hp.hs
  obtain ⟨oM, oN, oW, oG⟩ := hp.out
  exact ⟨hp.stk, hp.al, by have := hp.k40; exact Nat.le_trans this (by decide), pM, pN, pW, pG, oM, oN, oW, oG,
    hM, hN, hW, hG, fun t ht => (hp.cs t ht).1, fun t ht => (hp.cs t ht).2.1, fun t ht => (hp.cs t ht).2.2.1,
    fun t ht => (hp.cs t ht).2.2.2.1, h.c16,
    tb_of hc h (by simp [tabs]) (Loaded.bytesAt img (by decide +kernel)),
    tb_of hc h (by simp [tabs]) (Loaded.bytesAt img (by decide +kernel)),
    tb_of hc h (by simp [tabs]) (Loaded.bytesAt img (by decide +kernel)),
    tb_of hc h (by simp [tabs]) (Loaded.bytesAt img (by decide +kernel)), hc.z38, hc.z39⟩

end

end

end X86.Pilot.EqSumsAd
