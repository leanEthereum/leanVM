module

public import X86.Pilot.FI3Spec

/-!
# `Vec<Coord>::from_iter` over `&[C]` by `coord`, the loop's call

The head of turn `j` (`Head`): `wL` to the call of `coord` on element `j`, its output the frame's 32 bytes at 48, its
stack below this frame (`recPre`); back at 58 with element `j`'s `Coord` in the frame (`AtC`).
-/

namespace X86.Pilot.FI3

open X86.Sym X86.Code.F.From_iter_1798d114 X86.Pilot.CoordModel X86.Alloc X86.AllocModel X86.Pilot.MallocKit
  X86.Pilot.RustAllocKit X86.Cfg

@[expose] public section

variable [XHostV] [AllocModel]

/-- The facts every point of the loop keeps. -/
structure Loop (m : MachineData) (pb : BitVec 64) (j : Nat) (st : MachineState) : Prop where
  lt : j < nOf m
  r12 : st.data.regs.get64 .r12 = pb + BitVec.ofNat 64 (32 * j)
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 j
  r14 : st.data.regs.get64 .r14 = qOf m + BitVec.ofNat 64 (24 * j)
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (nOf m)
  rbx : st.data.regs.get64 .rbx = cpOf m
  r15 : st.data.regs.get64 .r15 = B m + BitVec.ofNat 64 48
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  cf : CallFrame m (B m) (ws m) st.data
  w16 : word st.data.dmem (B m + BitVec.ofNat 64 16) = outOf m
  w24 : word st.data.dmem (B m + BitVec.ofNat 64 24) = BitVec.ofNat 64 (nOf m)
  w32 : word st.data.dmem (B m + BitVec.ofNat 64 32) = pb
  fnw : NoWrap pb (32 * nOf m)
  fy : ∀ i < 32 * nOf m, Coord.Yf m (pb + BitVec.ofNat 64 i)
  fmap : Mapped st.data.dmem pb (32 * nOf m)
  done : ∀ i (h : i < (csOf m).length), i < j →
    CoordAt st.data.dmem (Coord.Yp m pb (32 * nOf m)) (pb + BitVec.ofNat 64 (32 * i)) ((csOf m)[i].coord (baseOf m))
  frame : SameOutside m.dmem st.data.dmem (Wl m)

/-- Turn `j`'s head. -/
def Head (k : Nat) (m : MachineData) (pb : BitVec 64) (j : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 52) ∧ Loop m pb j st

/-- Back from turn `j`'s call, its `Coord` in the frame at 48. -/
def AtC (k : Nat) (m : MachineData) (pb : BitVec 64) (j : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 58) ∧ Loop m pb j st ∧ ∀ h : j < (csOf m).length,
    CoordAt st.data.dmem (Coord.Yp m pb (32 * nOf m)) (B m + BitVec.ofNat 64 48) ((csOf m)[j].coord (baseOf m))

variable [Labels]

omit [XHostV] in
/-- **The call's precondition**, at element `j`. -/
theorem recPre {m : MachineData} (hpre : Pre m) {j : Nat} (hj : j < (csOf m).length) {d : MachineData}
    (hdi : Coord.outOf d = B m + BitVec.ofNat 64 48) (hsi : Coord.pOf d = qOf m + BitVec.ofNat 64 (24 * j))
    (hsp : rspOf d = B m) (hk : Kept m.dmem d.dmem) (hf : SameOutside m.dmem d.dmem (Wl m)) (hdf : d.df = false) :
    Coord.cOf d = (csOf m)[j] ∧ Coord.dOf d ≤ dM m ∧ Coord.Pre d := by
  obtain ⟨g1, g2, g3⟩ := geo hpre
  pre_facts hpre
  have hnF : nF m = 112 * dM m + stack + 272 := rfl
  have hnFd : Coord.nF d = 112 * Coord.dOf d + stack + 144 := rfl
  have hqw := hpre.qNw
  unfold NoWrap at hqw
  have hlen := hpre.len
  have gk := hpre.kG
  have jk := hpre.jk
  have jG := hpre.jG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at b0
  unfold Apart at gk jk jG
  have hZW : ∀ a, Zf m a → (m.dmem.get? a).isSome → ¬Wl m a := fun a ha hs h => by
    rcases h with h | h | h
    · exact ha.1 (h.mono (by omega))
    · exact ha.2.1 h
    · rw [h] at hs; exact absurd hs (by decide)
  have hch : CAt d.dmem (Zf m) (Coord.pOf d) (csOf m)[j] := by rw [hsi]; exact (hpre.dec j hj).keep hf hZW
  have hc : Coord.cOf d = (csOf m)[j] := Coord.cOf_eq hch
  have hdd : Coord.dOf d ≤ dM m := by unfold Coord.dOf; rw [hc]; exact depth_le _ j hj
  have hFd : (Coord.F d).toNat = (B m).toNat - Coord.nF d := by
    rw [show Coord.F d = rspOf d - BitVec.ofNat 64 (Coord.nF d) from rfl, hsp, toNat_below (by omega)]
  have hB48 : (B m + BitVec.ofNat 64 48).toNat = (B m).toNat + 48 := toNat_add_ofNat _ _ (by omega)
  have hYY : ∀ a, Zf m a → Coord.Zm d a := fun a ha => ⟨fun h => ha.1 (by
    rw [inRange_iff (by omega)] at h
    rw [inRange_iff (by omega)]
    omega), ha.2.1, fun h => ha.1 (by
    rw [hdi, inRange_iff (by omega)] at h
    rw [inRange_iff (by omega)]
    omega), ha.2.2⟩
  have hpj : (qOf m + BitVec.ofNat 64 (24 * j)).toNat = (qOf m).toNat + 24 * j := toNat_add_ofNat _ _ (by omega)
  refine ⟨hc, hdd, by rw [hc]; exact hch.mono hYY, by rw [hsi]; unfold NoWrap; omega,
    by rw [hdi]; exact (kmap hpre hk).shift (by omega), by rw [hdi]; unfold NoWrap; omega,
    by rw [hdi]; unfold Apart; omega, by rw [hdi]; unfold Apart; omega, by rw [hdi]; unfold Apart; omega,
    by rw [hsp]; omega, ?_, by unfold NoWrap; omega, by unfold Apart; omega, hdf, hpre.jMap.of_kept hk, hpre.jNw,
    fun t ht => ?_, by unfold Apart; omega, hpre.jG⟩
  · exact (Coord.mapped_sub hpre.kMap hpre.kNw (by omega) (by omega)).of_kept hk
  · rw [← hpre.jt t ht]
    refine hf.word fun i hi h => ?_
    rw [← add_ofNat_add] at h
    have hji : (Coord.jtT + BitVec.ofNat 64 (8 * t + i)).toNat = Coord.jtT.toNat + (8 * t + i) :=
      toNat_add_ofNat _ _ (by omega)
    rcases h with h | h | h
    · rw [inRange_iff (by omega)] at h; omega
    · rw [inRange_iff (by omega)] at h; omega
    · have := hpre.jMap (8 * t + i) (by omega)
      rw [h] at this
      exact absurd this (by decide)

end

end X86.Pilot.FI3
