module

public import X86.Pilot.LayoutBuildN7T44
public import X86.Pilot.NC7RgProgram

/-!
# `New_call_7`'s contract with its blocks apart

`newCall7Rg`'s contract also giving the range's output blocks pairwise apart (`ApB`): each task's block is fresh at
its head, where the earlier slots' blocks are data memory, and the earlier slots' words stay (`slot_keep`); the exit
comes only after the range's last task (`entryE`, `taskRgE`).
-/

namespace X86.Pilot.LBN7

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_d2ffa4e2 X86.Pilot.NC7Inv1 X86.Pilot.NC7Steps1
  X86.Pilot.NC7Steps4 X86.Pilot.NC7Steps5 X86.Pilot.NC7Steps11 X86.Pilot.NC7Round1 X86.Pilot.NC7Rg

@[expose] public section

variable [XHostV] [AllocModel]

/-- Slot `g`'s block. -/
def bP (m : MachineData) (d : DataMem) (g : Nat) : BitVec 64 := word d (slot m g + BitVec.ofNat 64 8)

/-- The blocks of slots `sOf m .. g` pairwise apart. -/
def ApB (m : MachineData) (d : DataMem) (g : Nat) : Prop :=
  ∀ g1 g2, sOf m ≤ g1 → g1 < g2 → g2 < g → Apart (bP m d g1) (8 * lenOf m) (bP m d g2) (8 * lenOf m)

variable {k : Nat} {m : MachineData} {d : DataMem} {g : Nat}

/-- An earlier slot's block word through task `g`. -/
theorem slot_keep (hpre : PreRC m) (hd : Hd m g d) {g1 : Nat} (h1 : sOf m ≤ g1) (h2 : g1 < g) {d' : DataMem}
    {e' : Nat} (he : e' ≤ eOf m) (hf : SameOutside d d' (XT (reb m d g) e')) : bP m d' g1 = bP m d g1 := by
  have hP := hpre.toPre
  have P' := pre_reb hpre hd
  have es := reb_s (m := m) (d := d) (g64 hd)
  have hg := hd.hi
  have n1 := slot_nat hP h1 (by omega : g1 < eOf m)
  have n2 := slot_nat hP (by omega : sOf m ≤ g) hg
  have onw := hP.oNw
  unfold NoWrap at onw
  have l1 : 24 * (g1 - sOf m) + 24 ≤ 24 * (eOf m - sOf m) := by omega
  have hm : Mapped (reb m d g).dmem (slot m g1) 24 := by
    have := (hP.oMap.shift (o := 24 * (g1 - sOf m)) (n' := 24) l1).of_kept hd.kept
    rwa [← slot_g h1] at this
  have hn : NoWrap (slot m g1) 24 := by unfold NoWrap; rw [n1]; omega
  have hW : Apart (WB (reb m d g)) (WIN + 41720) (slot m g1) 24 := by
    rw [reb_WB]
    have := hP.fO
    unfold Apart at this ⊢
    rw [n1]
    omega
  have hO : Apart (slot (reb m d g) (sOf (reb m d g))) (24 * (eOf (reb m d g) - sOf (reb m d g))) (slot m g1) 24 := by
    rw [es, reb_e, e_slot hpre hd]
    unfold Apart
    rw [n2, n1]
    omega
  have hR : Apart base size (slot m g1) 24 := by
    have := hP.oR
    unfold Apart at this ⊢
    rw [n1]
    omega
  refine word_congr fun i hi => hf _ ?_
  rw [addr_add]
  exact notXT P' hm hn hW hO hR (by rw [reb_e]; exact he) (8 + i) (by omega)

end

end X86.Pilot.LBN7

namespace X86.Pilot

@[expose] public section

end

end X86.Pilot
