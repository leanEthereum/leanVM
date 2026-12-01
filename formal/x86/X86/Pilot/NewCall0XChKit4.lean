module

public import X86.Pilot.NewCall0XChKit3

/-!
# `__aggregate_with`'s witness task (`New_call`): `chain_ends`' loop, a call's change outside the frame

`fo_reg`, `fo_fresh`, `fo_alloc`, `fo_free`: the bytes an allocator call or a block allocated since the head may
change lie outside the frame from offset 16. `dg_kb`: the digests through kept bytes.
-/

namespace X86.Pilot.NewCall0XChKit4

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees
  X86.Pilot.NewCall0Model X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts
  X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XChModel X86.Pilot.NewCall0XChCuts X86.Pilot.NewCall0XChAl
  X86.Pilot.STHPush

@[expose] public section

variable [AllocModel] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- A byte of the registry: outside the frame. -/
theorem fo_reg (hpre : Pre m) {q : BitVec 64} (hq : InRange base size q) :
    q.toNat < (R m).toNat ∨ (R m).toNat + 3392 ≤ q.toNat :=
  Classical.byContradiction fun hc =>
    r_not_reg hpre (q := q) (by omega) (by omega) _ hq (inRange_at base q).symm

/-- A byte not data memory after the head's frame was: outside the frame. -/
theorem fo_alloc (hpre : Pre m) {st : MachineState} (hB : XB m i d0 st) {d1 : DataMem}
    (hk : Kept st.data.dmem d1) {a q : BitVec 64} {n : Nat} (hfa : ∀ j < n, d1.get? (a + BitVec.ofNat 64 j) = none)
    (hq : InRange a n q) : q.toNat < (R m).toNat ∨ (R m).toNat + 3392 ≤ q.toNat :=
  Classical.byContradiction fun hc => by
    have := hk q (hB.kp q (frame_d0x hpre hB (q := q) (by omega) (by omega)))
    rw [fresh_at hfa hq] at this
    exact absurd this (by decide)

/-- **An allocator call's bytes**: outside the frame from 16. -/
theorem fo_call (hpre : Pre m) {st : MachineState} (hB : XB m i d0 st) {d1 : DataMem} (hk : Kept st.data.dmem d1)
    {a : BitVec 64} {n s : Nat} (hfa : ∀ j < n, d1.get? (a + BitVec.ofNat 64 j) = none) :
    ∀ q : BitVec 64, (InRange a n q ∨ InRange base size q ∨
      (R m).toNat + 8 - s ≤ q.toNat ∧ q.toNat < (R m).toNat + 8) →
      q.toNat < (R m).toNat + 16 ∨ (R m).toNat + 3392 ≤ q.toNat := fun q hq => by
  rcases hq with hq | hq | hq
  · have := fo_alloc hpre hB hk hfa hq
    omega
  · have := fo_reg hpre hq
    omega
  · omega

/-- **A `free`'s bytes**, of a block allocated since the head: outside the frame from 16. -/
theorem fo_free (hpre : Pre m) {st : MachineState} (hB : XB m i d0 st) {d : DataMem} {p : BitVec 64} {n s : Nat}
    (hF : FB d0 d p n) :
    ∀ q : BitVec 64, (InRange p n q ∨ InRange base size q ∨
      (R m).toNat + 8 - s ≤ q.toNat ∧ q.toNat < (R m).toNat + 8) →
      q.toNat < (R m).toNat + 16 ∨ (R m).toNat + 3392 ≤ q.toNat := fun q hq => by
  rcases hq with hq | hq | hq
  · have := fresh_out hpre hB hF.fresh hq
    omega
  · have := fo_reg hpre hq
    omega
  · omega

omit [AllocModel] in
/-- **The digests through kept bytes**. -/
theorem dg_kb {f : Nat} {d d' : DataMem} {p : BitVec 64} {w n : Nat} (hk : KB d d' p (w * n)) (hw : 16 ≤ w)
    (h : DgAt m i f d p w n) : DgAt m i f d' p w n := fun k hk' => by
  refine Eq.trans ?_ (h k hk')
  unfold bytesOf
  refine List.map_congr_left fun t ht => congrArg (fun o => Option.getD o 0) ?_
  have ht := List.mem_range.mp ht
  have : w * (k + 1) ≤ w * n := Nat.mul_le_mul_left _ hk'
  rw [Nat.mul_succ] at this
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hk _ (by omega)

omit [AllocModel] in
/-- A block not data memory after `d`'s change: apart from what `d` maps. -/
theorem ap_new {d d1 : DataMem} {a p : BitVec 64} {n n' : Nat} (hn : 0 < n) (hnw : NoWrap a n)
    (hfa : ∀ j < n, d1.get? (a + BitVec.ofNat 64 j) = none) (hk : Kept d d1) (hn' : 0 < n') (hm : Mapped d p n') :
    Apart a n p n' :=
  apart_fresh hn hn' hnw hfa fun j hj => hk _ (hm j hj)

variable [XHostV]

/-- **A new block** of the round. -/
theorem ob_new {f : Nat} {st : MachineState} (h : YB m i d0 f st) {d1 d2 : DataMem} {a : BitVec 64} {n : Nat}
    (hF : FB d0 d2 a n) (hfa : ∀ j < n, d1.get? (a + BitVec.ofNat 64 j) = none) (hk : Kept st.data.dmem d1)
    (hb : HB m i d2 = HB m i st.data.dmem) : OB m i d0 d2 a n :=
  ⟨hF, by
    rw [hb]
    intro y hy hne
    have fb := h.xh.h.2.2 y hy hne
    exact ap_new hF.pos hF.nw hfa hk fb.pos fb.map⟩

/-- A new block apart from a block of the round. -/
theorem ap_ob {st : MachineState} {d1 d2 : DataMem} {a p : BitVec 64} {n n' : Nat} (hF : FB d0 d2 a n)
    (hfa : ∀ j < n, d1.get? (a + BitVec.ofNat 64 j) = none) (hk : Kept st.data.dmem d1)
    (hO : OB m i d0 st.data.dmem p n') : Apart a n p n' :=
  ap_new hF.pos hF.nw hfa hk hO.1.pos hO.1.map

end

end X86.Pilot.NewCall0XChKit4
