module

public import X86.Pilot.Coord

/-!
# `tables::C::coord` with the registry kept: the kit

`LvKeep m d`: every registry entry at a byte of `m`'s data memory as in `m`. `Coord.PostV`: `Post` and `LvKeep`;
`RetCV`, `HeadV`, `AtCV` the cuts with it. The entry walks write the frame and the output only (`exitEV`), apart
from the registry (`nbF`, `nbO`, `nbB`); `wC` writes the frame, the element and the output (`x1_nb`).
-/

namespace X86.Pilot

open X86.Sym X86.Alloc X86.AllocModel

@[expose] public section

section
variable [AllocModel]

/-- Every registry entry at a byte of `m`'s data memory kept in `d`. -/
def LvKeep (m : MachineData) (d : DataMem) : Prop := ∀ q, (m.dmem.get? q).isSome → live d q = live m.dmem q

/-- A frame missing the registry keeps every entry. -/
theorem lvWalk {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ a, X a → ¬InRange base size a) : ∀ q, live d' q = live d q :=
  MallocKit.live_eq hf fun i hi h => hX _ h (by
    have b0 := base_nw (self := ‹AllocModel›)
    rw [inRange_iff b0, toNat_add_ofNat _ _ (by unfold NoWrap at b0; omega)]
    unfold NoWrap at b0
    omega)

theorem LvKeep.walk {m : MachineData} {d d' : DataMem} (h : LvKeep m d) {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hX : ∀ a, X a → ¬InRange base size a) : LvKeep m d' :=
  fun q hq => (lvWalk hf hX q).trans (h q hq)

/-- A callee keeping every entry at its entry's data bytes keeps `LvKeep`. -/
theorem LvKeep.call {m m1 : MachineData} {d : DataMem} (h : LvKeep m m1.dmem) (hk : Kept m.dmem m1.dmem)
    (h1 : LvKeep m1 d) : LvKeep m d :=
  fun q hq => (h1 q (hk q hq)).trans (h q hq)

end

end

namespace Coord

open X86.Sym X86.Code.F.Coord_83ad8409 X86.Pilot.CoordModel X86.Alloc X86.AllocModel X86.Pilot.MallocKit
  X86.Pilot.RustAllocKit X86.Cfg

@[expose] public section

section
variable [AllocModel]

/-- `Post`, every registry entry at a data byte kept. -/
noncomputable def PostV (m m' : MachineData) : Prop := Post m m' ∧ LvKeep m m'.dmem

variable [XHostV]

/-- `RetC` with `LvKeep`, shaped as `Spec`'s goal for `PostV`. -/
def RetCV (m : MachineData) (cc : Coord) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
    ((CoordAt st.data.dmem (Yf m) (outOf m) cc ∧ SameOutside m.dmem st.data.dmem (Wr m) ∧ Saved m st.data) ∧
      LvKeep m st.data.dmem)

omit [XHostV] in
theorem RetC.v {m : MachineData} {cc : Coord} {st : MachineState} (h : RetC m cc st)
    (hl : LvKeep m st.data.dmem) : RetCV m cc st := ⟨h.1, h.2.1, h.2.2, hl⟩

def HeadV (k : Nat) (m : MachineData) (q : BitVec 64) (cs : List C) (pb : BitVec 64) (j : Nat)
    (st : MachineState) : Prop := Head k m q cs pb j st ∧ LvKeep m st.data.dmem

def AtCV (k : Nat) (m : MachineData) (q : BitVec 64) (cs : List C) (pb : BitVec 64) (j : Nat)
    (st : MachineState) : Prop := AtC k m q cs pb j st ∧ LvKeep m st.data.dmem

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

theorem nbO {m : MachineData} (hpre : Pre m) {a : BitVec 64} (h : InRange (outOf m) 32 a) :
    ¬InRange base size a := fun hb => by
  have g := hpre.oG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold Apart at g
  rw [inRange_iff hpre.oNw] at h
  rw [inRange_iff b0] at hb
  omega

theorem nbB {m : MachineData} (hpre : Pre m) {a : BitVec 64} {lo n : Nat}
    (h : InRange (B m + BitVec.ofNat 64 lo) n a) (hle : lo + n ≤ 112) (hn : 0 < n) : ¬InRange base size a :=
  nbF hpre (inF hpre h hle hn)

/-- An entry walk writing bytes `[lo, 112)` of the frame and `[0, hi)` of the output keeps every entry. -/
theorem exitEV {m : MachineData} (hpre : Pre m) {r : BitVec 64} {S : SState} {st : MachineState}
    (hm : Match (EE m r) S st.data) {lo hi : Nat} (hlo : 8 ≤ lo) (hhi : hi ≤ 32)
    (hww : writesWithin S [(0, lo, 112), (3, 0, hi)] = true) : LvKeep m st.data.dmem := by
  have hwf := ee_wf hpre (r := r)
  obtain ⟨g1, g2, -, -, -⟩ := geo hpre
  pre_facts hpre
  have hnF : nF m = 112 * dOf m + stack + 144 := rfl
  have hf : SameOutside m.dmem st.data.dmem (fun a => InRange (F m) (nF m) a ∨ InRange (outOf m) 32 a) := by
    refine (hm.sameOutside_within hwf hww).mono fun a ⟨p, hp, b, sz, hb, h1, h2⟩ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      simp only at h1 h2
      refine .inl ?_
      unfold InRange
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
      omega
    · simp only [Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      simp only at h1 h2
      refine .inr ?_
      unfold InRange
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
      omega
  exact fun q _ => lvWalk hf (fun a h => h.elim (nbF hpre) (nbO hpre)) q

theorem exitRV {m : MachineData} (hpre : Pre m) {r : BitVec 64} {S : SState} {st : MachineState}
    (hm : Match (EE m r) S st.data) {t : Nat} (hok : retOk S t = true) : LvKeep m st.data.dmem := by
  simp only [retOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨-, -⟩, -⟩, hww⟩, -⟩ := hok
  exact exitEV hpre hm (by decide) (by decide) hww

/-- A byte `wC` may write is not the registry's. -/
theorem x1_nb {k : Nat} {m : MachineData} {q : BitVec 64} {cs : List C} {pb : BitVec 64} {j : Nat}
    {st : MachineState} (hpre : Pre m) (hA : AtC k m q cs pb j st) {a : BitVec 64} (h : X1 m pb j a) :
    ¬InRange base size a := by
  rcases h with h | h | h
  · exact nbB hpre h (by decide) (by decide)
  · obtain ⟨-, -, hpe⟩ := atc_geo hpre hA
    have hj := hA.lt
    have hfn := hA.fnw
    unfold NoWrap at hfn
    rw [inRange_iff (by omega)] at h
    have := (hA.fy (a.toNat - pb.toNat) (by omega)).2
    rwa [show pb + BitVec.ofNat 64 (a.toNat - pb.toNat) = a by
      apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega] at this
  · exact nbO hpre h

end

end

end Coord

end X86.Pilot
