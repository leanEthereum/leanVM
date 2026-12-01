module

public import X86.Pilot.NC24Defs

/-!
# `New_call_24` over its range's parents only

`NC24.Pre` asks the whole parents' array mapped and apart from the task's stack, which a pool task of a dispatch
cannot know of the other ranges' parents. `PreR`: `Pre` with those two facts over the range's parents (`Wr`'s first
part). `pMap_chunk`, `pK_chunk`: a chunk's parents from them.
-/

namespace X86.Pilot.NC24.R

open X86.Sym X86.Pilot.HashManyCall X86.Cfg
open X86.Pilot.KeccakF (tbl)
open X86.Pilot.NC24Walks (zL)

@[expose] public section

section
variable [XHostV]

/-- The range's parents. -/
def rP (m : MachineData) : BitVec 64 := pptr m + BitVec.ofNat 64 (32 * (wd m * sOf m))

/-- `Pre`, the parents mapped and apart from the stack over the range's only. -/
structure PreR (m : MachineData) : Prop where
  kLo : 3104 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  kMap : Mapped m.dmem (K m) 3112
  kNw : NoWrap (K m) 3112
  df : m.df = false
  eMap : Mapped m.dmem (envOf m) 32
  eNw : NoWrap (envOf m) 32
  eK : Apart (envOf m) 32 (K m) 3112
  hMap : Mapped m.dmem (hdr m) 24
  hNw : NoWrap (hdr m) 24
  hK : Apart (hdr m) 24 (K m) 3112
  hP : Apart (hdr m) 24 (pptr m) (32 * plen m)
  cMap : Mapped m.dmem (cptr m) (32 * clen m)
  cNw : NoWrap (cptr m) (32 * clen m)
  cLt : (cptr m).toNat + 32 * clen m < 2 ^ 64
  cK : Apart (cptr m) (32 * clen m) (K m) 3112
  cP : Apart (cptr m) (32 * clen m) (pptr m) (32 * plen m)
  pMap : Mapped m.dmem (rP m) (outN m (eOf m))
  pNw : NoWrap (pptr m) (32 * plen m)
  pLt : 32 * plen m < 2 ^ 63
  pK : Apart (rP m) (outN m (eOf m)) (K m) 3112
  zAt : BytesAt m.dmem (tbl zL) (List.replicate 200 0)
  zNw : NoWrap (tbl zL) 200
  zLo : (tbl zL).toNat < 2 ^ 32
  zK : Apart (tbl zL) 200 (K m) 3112
  zP : Apart (tbl zL) 200 (pptr m) (32 * plen m)
  w0 : 0 < wd m
  ch : ∀ i, sOf m ≤ i → i < eOf m → wd m * i < plen m ∧ 2048 * i + 2 * cnt m i ≤ clen m
  tabs : Tabs m.dmem
  tK : TabsAp (K m) 3112
  tP : TabsAp (pptr m) (32 * plen m)

/-- A chunk of the range: its parents within the range's. -/
theorem chunkR {m : MachineData} (hpre : PreR m) {i : Nat} (h1 : sOf m ≤ i) (h2 : i < eOf m) :
    wd m * sOf m ≤ wd m * i ∧ wd m * i + cnt m i ≤ min (wd m * eOf m) (plen m) ∧ wd m * sOf m < plen m := by
  have a := (hpre.ch i h1 h2).1
  have a0 := (hpre.ch (sOf m) (Nat.le_refl _) (by omega)).1
  have b1 : wd m * sOf m ≤ wd m * i := Nat.mul_le_mul_left _ h1
  have b2 : wd m * (i + 1) ≤ wd m * eOf m := Nat.mul_le_mul_left _ h2
  rw [Nat.mul_succ] at b2
  unfold cnt
  refine ⟨b1, ?_, a0⟩
  omega

theorem rP_nat {m : MachineData} (hpre : PreR m) (hs : sOf m < eOf m) :
    (rP m).toNat = (pptr m).toNat + 32 * (wd m * sOf m) := by
  have pn := hpre.pNw
  have a0 := (hpre.ch (sOf m) (Nat.le_refl _) hs).1
  unfold NoWrap at pn
  exact toNat_add_ofNat _ _ (by omega)

/-- **A chunk's parents mapped.** -/
theorem pMap_chunk {m : MachineData} (hpre : PreR m) {i : Nat} (h1 : sOf m ≤ i) (h2 : i < eOf m) :
    Mapped m.dmem (outA m i 0) (32 * cnt m i) := by
  obtain ⟨b1, b2, -⟩ := chunkR hpre h1 h2
  have h := hpre.pMap.shift (o := 32 * (wd m * i - wd m * sOf m)) (n' := 32 * cnt m i)
    (by unfold outN; omega)
  rwa [rP, BitVec.add_assoc, ← BitVec.ofNat_add, show 32 * (wd m * sOf m) + 32 * (wd m * i - wd m * sOf m) =
    32 * (wd m * i + 0) by omega] at h

/-- **A chunk's parents apart from the stack**, as numbers. -/
theorem pK_chunk {m : MachineData} (hpre : PreR m) {i : Nat} (h1 : sOf m ≤ i) (h2 : i < eOf m) :
    (pptr m).toNat + 32 * (wd m * i + cnt m i) ≤ (K m).toNat ∨
      (K m).toNat + 3112 ≤ (pptr m).toNat + 32 * (wd m * i) := by
  obtain ⟨b1, b2, -⟩ := chunkR hpre h1 h2
  have hk := hpre.pK
  unfold Apart at hk
  rw [rP_nat hpre (by omega)] at hk
  unfold outN at hk
  omega

end

end

end X86.Pilot.NC24.R
