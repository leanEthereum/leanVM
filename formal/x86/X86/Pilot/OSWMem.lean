module

public import X86.Pilot.OSWStart
public import X86.Pilot.OSWSize
public import X86.Sym.ByteChain

/-!
# `slot_weights`: what every point after `calloc` keeps

`Mem D m blk p b d`: the frame's words (the caller's and `count`, `segments`' vector at 72), `segments` a fresh live
block holding `eqV`, the output a fresh live block `p` of `16 L` bytes holding `valB m b` (the entries below `b`
written), the registry's other entries, and every byte outside the output's `Vec`, the stack, the registry and what
was not data memory kept (`Fz`).
-/

namespace X86.Pilot.OSW

open X86 X86.Sym X86.Model X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.EqTableSerial (El TblAt)

@[expose] public section

/-- A word of zero bytes. -/
theorem word_zero {d : DataMem} {a : BitVec 64} (h : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some 0) :
    word d a = 0#64 := by
  rw [X86.word_eq (fun i hi => by rw [h i hi]; rfl),
    List.map_congr_left (g := fun _ => (0 : UInt8)) (fun t ht => by rw [h t (List.mem_range.mp ht)]; rfl)]
  decide

section
variable [AllocModel]

/-- The final frame: the output's `Vec`, the stack below the return address, the registry, what was not data
memory. -/
def Fz (D : Nat) (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (outOf m) 24 q ∨ InRange (W (fr D) m) (stack + fr D) q ∨ InRange base size q ∨ m.dmem.get? q = none

/-- The frame's own words: `count`, `segments`' vector. -/
def lwA (m : MachineData) (blk : BitVec 64) : List (Nat × BitVec 64) :=
  [(8, reg m .r9), (72, BitVec.ofNat 64 (2 ^ nE m)), (80, blk), (88, BitVec.ofNat 64 (2 ^ nE m))]

/-- **What every point after `calloc` keeps.** -/
structure Mem (D : Nat) (m : MachineData) (blk p : BitVec 64) (b : Nat) (d : MachineData) : Prop where
  cf : CallFrame m (B m) (ws m ++ lwA m blk) d
  bF : Fresh m.dmem d.dmem blk (16 * 2 ^ nE m)
  bL : live d.dmem blk = some (16 * 2 ^ nE m)
  bT : TblAt d.dmem blk (eqV m) (2 ^ nE m)
  pNz : p ≠ 0
  pAl : p.toNat % 16 = 0
  pF : Fresh m.dmem d.dmem p (16 * L m)
  pL : live d.dmem p = some (16 * L m)
  pT : TblAt d.dmem p (valB m b) (L m)
  pb : Apart p (16 * L m) blk (16 * 2 ^ nE m)
  lvo : ∀ q, q ≠ blk → q ≠ p → (m.dmem.get? q).isSome → live d.dmem q = live m.dmem q
  fr : SameOutside m.dmem d.dmem (Fz D m)

/-- A byte data memory at the entry and not in the window, the output's `Vec` or the registry: kept. -/
theorem fz_keep {D : Nat} {m : MachineData} {d : DataMem} (hf : SameOutside m.dmem d (Fz D m)) {q : BitVec 64}
    (h1 : ¬InRange (outOf m) 24 q) (h2 : ¬InRange (W (fr D) m) (stack + fr D) q) (h3 : ¬InRange base size q)
    (h4 : (m.dmem.get? q).isSome) : d.get? q = m.dmem.get? q :=
  hf q fun h => by
    rcases h with h | h | h | h
    · exact h1 h
    · exact h2 h
    · exact h3 h
    · rw [h] at h4; exact absurd h4 (by decide)

end

end

end X86.Pilot.OSW
