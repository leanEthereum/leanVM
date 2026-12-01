module

public import X86.Pilot.DRdS139d

/-!
# `round`: the messages pushed and `reserve(0)` (154 to 167), the kit

`slot`: where the two words go, `16 len` into the messages' block, which has room (`Grown`). `R2`: at `reserve(0)`'s
call, the walk's writes (the length word, the slot, the return address). `rs2_pre`: `reserve(0)`'s precondition
(no growth). `Z2`: what the push and `reserve(0)` may change, seen from 154.
-/

namespace X86.Pilot.DRd.F1

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.SampleVecModel X86.Pilot.GrowKit
open X86.Pilot.ADCallees.RoundAD (selfOf msOf csOf uOf mOf hdrs blks msg smp)

@[expose] public section

/-- `n + 2` elements: the first `n`, then two. -/
theorem elV_two (d : DataMem) (p : BitVec 64) (n : Nat) : elV d p (n + 2) =
    elV d p n ++ [word128 d (p + BitVec.ofNat 64 (16 * n)), word128 d (p + BitVec.ofNat 64 (16 * (n + 1)))] := by
  simp only [elV, List.range_succ, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
    List.cons_append, List.nil_append]

section
variable [AllocModel] {K : Nat} {m : MachineData}

/-- Two nonempty ranges of a layout by index are apart. -/
theorem layAp {d : DataMem} {ps : List (BitVec 64 × Nat)} (h : Lay K m d ps) {i j : Nat} (hij : i ≠ j)
    {a b : BitVec 64 × Nat} (ha : (LL K m ps)[i]? = some a) (hb : (LL K m ps)[j]? = some b) (ha0 : a.2 ≠ 0)
    (hb0 : b.2 ≠ 0) : Apart a.1 a.2 b.1 b.2 := by
  obtain ⟨hi, ea⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hj, eb⟩ := List.getElem?_eq_some_iff.mp hb
  rcases Nat.lt_or_gt_of_ne hij with hl | hl
  · have := List.pairwise_iff_getElem.mp h.sep i j hi hj hl
    rw [ea, eb] at this
    exact this ha0 hb0
  · have := List.pairwise_iff_getElem.mp h.sep j i hj hi hl
    rw [ea, eb] at this
    exact (this hb0 ha0).symm

variable [XHostV]

/-- Where `push` writes the two words. -/
def slot (m : MachineData) (d : DataMem) : BitVec 64 := ptrAt d (msOf m) + BitVec.ofNat 64 (16 * lenAt d (msOf m))

/-- The messages' block at 154 and the slot, as numbers. -/
theorem slotG {k : Nat} (hpre : Pre K m) {st : MachineState} (hA : A154 k K m st) :
    blkR st.data.dmem (msOf m) 16 = (ptrAt st.data.dmem (msOf m), capAt st.data.dmem (msOf m) * 16) ∧
      (ptrAt st.data.dmem (msOf m)).toNat + capAt st.data.dmem (msOf m) * 16 ≤ 2 ^ 64 ∧
      lenAt st.data.dmem (msOf m) + 2 ≤ capAt st.data.dmem (msOf m) ∧
      lenAt st.data.dmem (msOf m) + 2 < 2 ^ 56 ∧
      (slot m st.data.dmem).toNat = (ptrAt st.data.dmem (msOf m)).toNat + 16 * lenAt st.data.dmem (msOf m) := by
  have hv := hA.ms.vec
  have hr := hA.ms.room
  have hl := hA.ms.len
  have hf := hpre.rd.fit.1
  have hc0 : capAt st.data.dmem (msOf m) ≠ 0 := by omega
  obtain ⟨-, -, -, o4, -, -⟩ := hv.own hc0
  unfold NoWrap at o4
  refine ⟨by unfold blkR blkAt; rw [ite_eq_right (show ¬capAt st.data.dmem (msOf m) = 0 from hc0)], o4, hr,
    by omega, ?_⟩
  unfold slot
  rw [toNat_add_ofNat _ _ (by have := hv.capOk; omega)]

/-- At `reserve(0)`'s call, from 154 (`d0`). -/
structure R2 (K : Nat) (m d0 d : MachineData) : Prop where
  rsp : rspOf d = B m + BitVec.ofNat 64 8
  rdi : reg d .rdi = msOf m
  rsi : reg d .rsi = BitVec.ofNat 64 0
  fr : SameOutside d0.dmem d.dmem (fun q => InRange (msOf m + BitVec.ofNat 64 16) 8 q ∨
    InRange (slot m d0.dmem) 32 q ∨ ((B m).toNat + 8 ≤ q.toNat ∧ q.toNat < (B m).toNat + 16))
  kept : Kept d0.dmem d.dmem
  df : d.df = d0.df
  regs : ∀ r, calleeSaved r = true → reg d r = reg d0 r
  len : (word d.dmem (msOf m + BitVec.ofNat 64 16)).toNat = lenAt d0.dmem (msOf m) + 2
  s0 : word d.dmem (slot m d0.dmem) = ADModel.lo (msg m).1
  s8 : word d.dmem (slot m d0.dmem + BitVec.ofNat 64 8) = ADModel.hi (msg m).1
  s16 : word d.dmem (slot m d0.dmem + BitVec.ofNat 64 16) = ADModel.lo (msg m).2
  s24 : word d.dmem (slot m d0.dmem + BitVec.ofNat 64 24) = ADModel.hi (msg m).2

/-- The stack window's complement. -/
theorem outW2 (hpre : Pre K m) {q : BitVec 64} (hq : ¬InRange (W K m) (stack + K + 8) q) :
    q.toNat < (W K m).toNat ∨ (B m).toNat + 160 ≤ q.toNat := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  have hW := hpre.rd.stk.wNw
  unfold NoWrap at hW
  rw [inRange_iff hW] at hq
  omega

/-- What the push and `reserve(0)` may change, seen from 154. -/
def Z2 (K : Nat) (m : MachineData) (d0 : DataMem) (q : BitVec 64) : Prop :=
  InRange (msOf m) 24 q ∨ InRange (slot m d0) 32 q ∨ ((W K m).toNat ≤ q.toNat ∧ q.toNat < (B m).toNat + 16)

/-- The slot lies in the messages' block. -/
theorem slot_in {k : Nat} (hpre : Pre K m) {st : MachineState} (hA : A154 k K m st) {q : BitVec 64}
    (hq : InRange (slot m st.data.dmem) 32 q) :
    InRange (blkR st.data.dmem (msOf m) 16).1 (blkR st.data.dmem (msOf m) 16).2 q := by
  obtain ⟨hb, hn, hr, hl, hs⟩ := slotG hpre hA
  rw [hb]
  rw [inRange_iff (by omega), hs] at hq
  dsimp only
  rw [inRange_iff hn]
  omega

/-- A range of 154's layout but the messages' header and block and the stack: out of `Z2`. -/
theorem z2_ix {k : Nat} (hpre : Pre K m) {st : MachineState} (hA : A154 k K m st) {i : Nat} (h1 : i ≠ 1)
    (h5 : i ≠ 5) (h10 : i ≠ 10) {a : BitVec 64 × Nat}
    (ha : (LL K m [blkR m.dmem (csOf m) 16, blkR m.dmem (uOf m) 16, blkR m.dmem (mOf m) 16,
      blkR st.data.dmem (msOf m) 16])[i]? = some a) {q : BitVec 64} (hq : InRange a.1 a.2 q) :
    ¬Z2 K m st.data.dmem q := by
  have hL := hA.h2.lay
  have o5 := outW2 hpre (layOut hL h5 ha rfl hq)
  rintro (h | h | h)
  · exact layOut hL h1 ha rfl hq h
  · exact layOut hL h10 ha rfl hq (slot_in hpre hA h)
  · omega

/-- The frame's bytes from 24: out of `Z2`. -/
theorem z2_fr {k : Nat} (hpre : Pre K m) {st : MachineState} (hA : A154 k K m st) {q : BitVec 64}
    (h1 : (B m).toNat + 24 ≤ q.toNat) (h2 : q.toNat < (B m).toNat + 160) : ¬Z2 K m st.data.dmem q := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  have hL := hA.h2.lay
  have hW := hpre.rd.stk.wNw
  unfold NoWrap at hW
  have hq5 : InRange (W K m) (stack + K + 8) q := by rw [inRange_iff hW]; omega
  rintro (h | h | h)
  · exact layOut hL (i := 5) (j := 1) (by decide) rfl rfl hq5 h
  · exact layOut hL (i := 5) (j := 10) (by decide) rfl rfl hq5 (slot_in hpre hA h)
  · omega

end

end

end X86.Pilot.DRd.F1
