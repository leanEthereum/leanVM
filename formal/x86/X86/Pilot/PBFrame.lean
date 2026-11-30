module

public import X86.Pilot.PBDefs
public import X86.Pilot.PBWalks
public import X86.Pilot.ReplayScMem
public import X86.Cfg.Tac2

/-!
# `coverage::Region::plan`: the frame and the memory every point keeps

The frame is region 0 of every walk: `B m`, 320 bytes up to the return address's end (RSP `B + 16` in the body, the
calls' return slot at 8, the pushes at 264..312). `Mem m d`: every byte outside the registry, the window and what was
not data memory at the entry as it was, the caller's registry entries kept. Read-only objects (`RO`) keep their
bytes (`Mem.ro`), and a block not data memory at the entry is apart from every one of them (`born_apart`).
-/

namespace X86.Pilot.PB

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.PBModel X86.Pilot.MallocKit X86.Cfg
open X86.Pilot.ReplaySc (nin0)

@[expose] public section

/-- The frame's base. -/
def B (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 312

/-- The caller's words: the pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(264, reg m .rbx), (272, reg m .r12), (280, reg m .r13), (288, reg m .r14), (296, reg m .r15), (304, reg m .rbp),
    (312, word m.dmem (rspOf m))]

def pushes : List (Reg64 × Nat) := [(.rbx, 264), (.r12, 272), (.r13, 280), (.r14, 288), (.r15, 296), (.rbp, 304)]

section
variable [AllocModel]

/-- What every point may have changed: the registry, the window, what was not data memory. -/
def Y (m : MachineData) (q : BitVec 64) : Prop :=
  InRange base size q ∨ InRange (W m) (stack + 600) q ∨ m.dmem.get? q = none

/-- **The memory every point keeps.** -/
structure Mem (m d : MachineData) : Prop where
  fr : SameOutside m.dmem d.dmem (Y m)
  keep : Keep m d

/-- The frame's place as numbers. -/
theorem geo {m : MachineData} (hpre : Pre m) :
    (B m).toNat = (rspOf m).toNat - 312 ∧ (W m).toNat = (rspOf m).toNat - (stack + 600) ∧
      stack + 600 ≤ (rspOf m).toNat ∧ (rspOf m).toNat + 8 ≤ 2 ^ 64 := by
  have h := hpre.stk.sp
  have w := hpre.stk.wNw
  have hW := hpre.stk.nat.1
  unfold NoWrap at w
  rw [hW] at w
  refine ⟨toNat_below (by omega_only [h]), hW, h, by omega_only [w, h]⟩

/-- The frame: data memory, not wrapping, apart from the registry. -/
theorem B_ok {m : MachineData} (hpre : Pre m) :
    Mapped m.dmem (B m) 320 ∧ NoWrap (B m) 320 ∧ Apart (B m) 320 base size := by
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  have hm := hpre.stk.wMap
  have hn := hpre.stk.wNw
  have hg := hpre.stk.wG
  unfold W at hW
  obtain ⟨m1, n1⟩ := part_ok hm hn (Kept.refl _) (b := B m) (n := 320) (by omega_only [hB, hW, h0, h1])
    (by omega_only [hB, hW, h0, h1])
  refine ⟨m1, n1, ?_⟩
  unfold Apart at hg ⊢
  rw [hW] at hg
  omega_only [hg, hB, hW, h0, h1]

omit [AllocModel] in
theorem B_ret (m : MachineData) : B m + BitVec.ofNat 64 312 = rspOf m := below_add _ _

omit [AllocModel] in
theorem B_ret8 (m : MachineData) : B m + BitVec.ofNat 64 320 = rspOf m + 8#64 := by
  rw [show (320 : Nat) = 312 + 8 from rfl, BitVec.ofNat_add, ← BitVec.add_assoc, B_ret]

/-- A byte of the frame below the pushes is in the window. -/
theorem frame_in {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h : InRange (B m) 312 q) :
    InRange (W m) (stack + 600) q := by
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  unfold W at hW
  rw [inRange_iff (by omega_only [hB, h0, h1])] at h
  rw [inRange_iff (by unfold W; omega_only [hW, h0, h1])]
  unfold W
  omega_only [h, hB, hW, h0, h1]

theorem Mem.refl (m : MachineData) : Mem m m := ⟨SameOutside.refl _ _, fun _ _ => rfl⟩

/-- Through writes inside the window, the registry kept. -/
theorem Mem.walk {m d d' : MachineData} (h : Mem m d) {X : BitVec 64 → Prop} (hf : SameOutside d.dmem d'.dmem X)
    (hX : ∀ q, X q → InRange (W m) (stack + 600) q) (hl : ∀ q, live d'.dmem q = live d.dmem q) : Mem m d' :=
  ⟨(h.fr.trans hf).mono fun q hq => by
    rcases hq with hq | hq
    · exact hq
    · exact .inr (.inl (hX q hq)), fun q hq => (hl q).trans (h.keep q hq)⟩

/-- A read-only object's bytes are the entry's. -/
theorem Mem.ro {m d : MachineData} (hpre : Pre m) (h : Mem m d) {a : BitVec 64} {n : Nat} (hro : RO m a n) {i : Nat}
    (hi : i < n) : d.dmem.get? (a + BitVec.ofNat 64 i) = m.dmem.get? (a + BitVec.ofNat 64 i) := by
  obtain ⟨hm, hn, hw, hg⟩ := hro
  refine h.fr _ fun hy => ?_
  rcases hy with hy | hy | hy
  · exact nin0 hn base_nw hg (Nat.le_refl _) hi hy
  · exact nin0 hn hpre.stk.wNw hw (by omega) hi hy
  · have := hm i hi
    rw [hy] at this
    exact absurd this (by decide)

/-- A read-only object's claims are the entry's. -/
theorem Mem.claimsEq {m d : MachineData} (hpre : Pre m) (h : Mem m d) {a : BitVec 64} {n : Nat}
    (hro : RO m a (64 * n)) :
    claims d.dmem a n = claims m.dmem a n := by
  unfold PB.claims bytesOf
  refine List.map_congr_left fun i hi => List.map_congr_left fun j hj => ?_
  have hi' := List.mem_range.mp hi
  have hj' := List.mem_range.mp hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, h.ro hpre hro (by omega)]

/-- A read-only object's word is the entry's. -/
theorem Mem.word {m d : MachineData} (hpre : Pre m) (h : Mem m d) {a : BitVec 64} {n o : Nat} (hro : RO m a n)
    (ho : o + 8 ≤ n) : word d.dmem (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) :=
  word_congr fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add, h.ro hpre hro (by omega)]

end

end

end X86.Pilot.PB
