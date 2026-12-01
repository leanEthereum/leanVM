module

public import X86.Pilot.FI3
public import X86.Pilot.RegVCoordKit

/-!
# `Vec<Coord>::from_iter` over `&[C]` with the registry kept: the kit

`FI3.PostV`: `Post` and `LvKeep` (every registry entry at an entry data byte kept); `RetV`, `HeadV`, `AtCV` the
cuts with it. The stack and the output miss the registry (`nbF`, `nbO`, `nbB`), and so do `wC`'s writes (`x1_nb`).
-/

namespace X86.Pilot.FI3

open X86.Sym X86.Code.F.From_iter_1798d114 X86.Pilot.CoordModel X86.Alloc X86.AllocModel X86.Pilot.MallocKit
  X86.Pilot.RustAllocKit X86.Cfg

@[expose] public section

section
variable [AllocModel]

/-- `Post`, every registry entry at a data byte kept. -/
noncomputable def PostV (m m' : MachineData) : Prop := Post m m' ∧ LvKeep m m'.dmem

def RetV (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ PostV m st.data

variable [Labels]

theorem nbF {m : MachineData} (hpre : Pre m) {a : BitVec 64} (h : InRange (F m) (nF m) a) :
    ¬InRange base size a := fun hb => by
  have g := hpre.kG
  have w := hpre.kNw
  have b0 := base_nw (self := ‹AllocModel›)
  unfold Apart at g
  rw [inRange_iff (w.mono (by omega) : NoWrap (F m) (nF m))] at h
  rw [inRange_iff b0] at hb
  unfold NoWrap at w b0
  omega

theorem nbO {m : MachineData} (hpre : Pre m) {a : BitVec 64} (h : InRange (outOf m) 24 a) :
    ¬InRange base size a := fun hb => by
  have g := hpre.oG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold Apart at g
  rw [inRange_iff hpre.oNw] at h
  rw [inRange_iff b0] at hb
  omega

theorem nbB {m : MachineData} (hpre : Pre m) {a : BitVec 64} {lo n : Nat}
    (h : InRange (B m + BitVec.ofNat 64 lo) n a) (hle : lo + n ≤ 128) (hn : 0 < n) : ¬InRange base size a :=
  nbF hpre (inF hpre h hle hn)

end

variable [XHostV] [AllocModel]

def HeadV (k : Nat) (m : MachineData) (pb : BitVec 64) (j : Nat) (st : MachineState) : Prop :=
  Head k m pb j st ∧ LvKeep m st.data.dmem

def AtCV (k : Nat) (m : MachineData) (pb : BitVec 64) (j : Nat) (st : MachineState) : Prop :=
  AtC k m pb j st ∧ LvKeep m st.data.dmem

/-- A byte `wC` may write is not the registry's. -/
theorem x1_nb {m : MachineData} {pb : BitVec 64} {j : Nat} {st : MachineState} (hpre : Pre m)
    (hL : Loop m pb j st) {a : BitVec 64} (h : X1 m pb j a) : ¬InRange base size a := by
  rcases h with h | h | h
  · exact nbB hpre h (by decide) (by decide)
  · obtain ⟨-, -, hpe⟩ := atc_geo hpre hL
    have hj := hL.lt
    have hfn := hL.fnw
    unfold NoWrap at hfn
    rw [inRange_iff (by omega)] at h
    have := (hL.fy (a.toNat - pb.toNat) (by omega)).2
    rwa [show pb + BitVec.ofNat 64 (a.toNat - pb.toNat) = a by
      apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega] at this
  · exact nbO hpre h

end

end X86.Pilot.FI3
