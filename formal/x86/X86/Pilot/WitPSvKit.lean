module

public import X86.Pilot.WitPChalKit2
public import X86.Pilot.WitPSmp
public import X86.Pilot.StackOpenHeadPs2
public import X86.Pilot.StackOpenHeadKit3
public import X86.Code.F.Sample_vec

/-!
# `Witness::prove`'s `sample_vec` calls: the kit

`Sep` through a step (`Sep.keep`) and the stream and hints it pins; a call site of `sample_vec` (`SvAt`: the walk
from a cut wrote `L` bytes from region 0's offset 24, the result slot at region 0's offset `o`, `ps` the state);
the callee's frame (`SvX`): the caller's words miss it (`svX_ws`), its bytes lie on the stack, in the registry, in
the state's 232 bytes or were not data memory (`svX_cls`).
-/

namespace X86.Pilot.WitPChal

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.RustAllocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts
open X86.Pilot.StackOpenDefs (at' psOf)
open X86.Pilot.StackOpenHead (stream_congr merkle_congr)

@[expose] public section

/-- `sample_vec`'s label. -/
def svL : Label := X86.Code.F.Sample_vec.sym

section
variable [XHost] [AllocModel]

omit [XHost] in
/-- `Sep` through a change outside the stack, the registry, the state's 232 bytes and bytes that were not data. -/
theorem Sep.keep {K : Nat} {m : MachineData} {dg d d' : DataMem} (h : Sep K m dg d) {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X)
    (hX : ∀ q, X q → InRange (Stack K m).1 (Stack K m).2 q ∨ InRange base size q ∨ InRange (psP m) 232 q ∨
      d.get? q = none) : Sep K m dg d' := fun q hq => by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h q hq
  refine ⟨(hf q fun hx => ?_).trans h1, h2, h3, h4, h5⟩
  rcases hX q hx with h' | h' | h' | h'
  · exact h3 h'
  · exact h4 h'
  · exact h5 h'
  · rw [h1] at h'; rw [h'] at h2; exact absurd h2 (by decide)

omit [XHost] in
theorem Sep.stream {K : Nat} {m : MachineData} {dg d : DataMem} (h : Sep K m dg d) :
    (psOf d (psP m)).stream = (psOf dg (psP m)).stream :=
  stream_congr fun q hq => (h q (.inr hq)).1

omit [XHost] in
theorem Sep.merkle {K : Nat} {m : MachineData} {dg d : DataMem} (h : Sep K m dg d) :
    (psOf d (psP m)).merkle = (psOf dg (psP m)).merkle :=
  merkle_congr fun q hq => (h q (.inl hq)).1

omit [XHost] in
/-- **A call site of `sample_vec`**, reached from the cut `st` by a walk that wrote only `L` bytes from region 0's
offset 24 (the return address among them): RSP at region 0's 24, the result slot at its `o`, `ps` the state, `n`
challenges. -/
structure SvAt (K : Nat) (m : MachineData) (o L n : Nat) (st st1 : MachineState) : Prop where
  sp : rspOf st1.data = G m + BitVec.ofNat 64 24
  di : SampleVec.outOf st1.data = G m + BitVec.ofNat 64 o
  si : SampleVec.sfOf st1.data = psP m
  dx : SampleVec.nOf st1.data = n
  k1 : Kept st.data.dmem st1.data.dmem
  f1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 24) L)
  df : st1.data.df = st.data.df
  L1 : 24 + L ≤ o
  L8 : 8 ≤ L
  o2 : o + 24 ≤ 87936
  n5 : n ≤ 5

omit [XHost] in
/-- **`sample_vec`'s frame**: the result slot, bytes that were not data, the registry, the window of
`__rust_alloc` and `sample`'s stack below the call, the state's 232 bytes. -/
def SvX (m : MachineData) (o : Nat) (d1 : MachineData) (q : BitVec 64) : Prop :=
  InRange (G m + BitVec.ofNat 64 o) 24 q ∨ d1.dmem.get? q = none ∨ InRange base size q ∨
    InRange (WR 80 d1) (stack + 112) q ∨ InRange (SampleVec.T d1) 384 q ∨ InRange (psP m) 232 q

/-- The windows below the call as numbers. -/
theorem sv_nums {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 : MachineState} {o L n : Nat} (h : SvAt K m o L n st st1) :
    (WR 80 st1.data).toNat = (G m).toNat + 24 - (stack + 112) ∧
      (SampleVec.T st1.data).toNat = (G m).toNat + 24 - 384 := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have h0 := gm.h0
  have h8 := gm.h8
  have a1 := gm.al1
  have a2 := gm.al2
  have hr1 : (rspOf st1.data).toNat = (G m).toNat + 24 := by
    rw [h.sp, toNat_add_ofNat _ _ (by omega)]
  refine ⟨?_, ?_⟩
  · unfold WR; rw [toNat_below (by omega), hr1]
  · unfold SampleVec.T; rw [toNat_below (by omega), hr1]

/-- **The caller's words at the call site.** -/
theorem svCf {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 : MachineState} (bd : Body K m st) {o L n : Nat} (h : SvAt K m o L n st st1) :
    CallFrame m (PB m) (svWs m) st1.data := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have h0 := gm.h0
  have h8 := gm.h8
  have a1 := gm.al1
  have a2 := gm.al2
  have pb := gm.pb
  have hL := h.L1
  have ho := h.o2
  refine bd.cf.keep h.f1 (fun p hp j hj hx => ?_) h.df h.k1
  simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
  have hp48 : p.1 ≤ 48 := by rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
    toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at hx
  omega

/-- **The caller's words miss `sample_vec`'s frame.** -/
theorem svX_ws {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 : MachineState} (bd : Body K m st) {o L n : Nat} (h : SvAt K m o L n st st1) :
    ∀ p ∈ svWs m, ∀ j < 8, ¬SvX m o st1.data (PB m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have h0 := gm.h0
  have h8 := gm.h8
  have a1 := gm.al1
  have a2 := gm.al2
  have pb := gm.pb
  have hs1 := gm.s1
  have hs2 := gm.s2
  have ho := h.o2
  obtain ⟨hWR, hT⟩ := sv_nums hK hpre h
  obtain ⟨pM, -, -⟩ := stackPart hpre (b := PB m) (n := 56) (by omega) (by omega)
  have hk01 : Kept m.dmem st1.data.dmem := bd.cf.kept.trans h.k1
  have psS := hpre.psS
  have psN := hpre.psN
  unfold Apart at psS
  unfold NoWrap at psN
  rw [hs1, hs2] at psS
  have bn := base_nw (self := ‹AllocModel›)
  have gA := (stackPart hpre (b := PB m) (n := 56) (by omega) (by omega)).2.2
  unfold NoWrap at bn
  unfold Apart at gA
  intro p hp j hj hx
  simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
  have hp48 : p.1 ≤ 48 := by rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have e : (PB m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j).toNat = (PB m).toNat + (p.1 + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
  rcases hx with h' | h' | h' | h' | h' | h'
  · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega), e] at h'
    omega
  · have := (pM.of_kept hk01) (p.1 + j) (by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at this
    rw [h'] at this
    exact absurd this (by decide)
  · rw [inRange_iff base_nw, e] at h'; omega
  · rw [inRange_iff (by omega), hWR, e] at h'; omega
  · rw [inRange_iff (by omega), hT, e] at h'; omega
  · rw [inRange_iff (by omega), e] at h'; omega

/-- **`sample_vec`'s frame and the walk's bytes** lie on the stack, in the registry, in the state's 232 bytes, or
were not data memory. -/
theorem svX_cls {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 : MachineState} {o L n : Nat} (h : SvAt K m o L n st st1) :
    ∀ q, (InRange (G m + BitVec.ofNat 64 24) L q ∨ SvX m o st1.data q) →
      InRange (Stack K m).1 (Stack K m).2 q ∨ InRange base size q ∨ InRange (psP m) 232 q ∨
        st1.data.dmem.get? q = none := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have h0 := gm.h0
  have h8 := gm.h8
  have a1 := gm.al1
  have a2 := gm.al2
  have hL := h.L1
  have ho := h.o2
  obtain ⟨hWR, hT⟩ := sv_nums hK hpre h
  have stin : ∀ {b q : BitVec 64} {n : Nat}, (rspOf m).toNat - (stack + 87976 + K) ≤ b.toNat →
      b.toNat + n ≤ (rspOf m).toNat + 8 → InRange b n q → InRange (Stack K m).1 (Stack K m).2 q :=
    fun h1 h2 h => stack_in hpre (by omega) h1 h2 h
  have e24 : (G m + BitVec.ofNat 64 24).toNat = (G m).toNat + 24 := toNat_add_ofNat _ _ (by omega)
  have eo : (G m + BitVec.ofNat 64 o).toNat = (G m).toNat + o := toNat_add_ofNat _ _ (by omega)
  intro q hq
  rcases hq with h' | h' | h' | h' | h' | h' | h'
  · exact .inl (stin (by rw [e24]; omega) (by rw [e24]; omega) h')
  · exact .inl (stin (by rw [eo]; omega) (by rw [eo]; omega) h')
  · exact .inr (.inr (.inr h'))
  · exact .inr (.inl h')
  · exact .inl (stin (by rw [hWR]; omega) (by rw [hWR]; omega) h')
  · exact .inl (stin (by rw [hT]; omega) (by rw [hT]; omega) h')
  · exact .inr (.inr (.inl h'))

omit [XHost] in
/-- **`sample_vec`'s frame** from its postcondition. -/
theorem svX_frame {K : Nat} {m : MachineData} {st st1 : MachineState} {o L n : Nat} (h : SvAt K m o L n st st1)
    {d' : MachineData} (hq : SampleVec.Post st1.data d') : SameOutside st1.data.dmem d'.dmem (SvX m o st1.data) := by
  obtain ⟨-, -, -, -, hn', hfr, -⟩ := hq
  refine hfr.mono fun q hq => ?_
  rcases hq with h' | h' | h' | h' | h' | h'
  · rw [h.di] at h'; exact .inl h'
  · rcases Nat.eq_zero_or_pos (SampleVec.nOf st1.data) with hz | hz
    · unfold InRange at h'; rw [hz] at h'; omega
    · obtain ⟨-, -, ⟨-, fz, -, -⟩, -, -⟩ := hn' (by omega)
      refine .inr (.inl ?_)
      have e : SampleVec.blk st1.data d' + BitVec.ofNat 64 (q - SampleVec.blk st1.data d').toNat = q := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      have := fz _ h'
      rwa [e] at this
  · exact .inr (.inr (.inl h'))
  · exact .inr (.inr (.inr (.inl h')))
  · exact .inr (.inr (.inr (.inr (.inl h'))))
  · rw [h.si] at h'; exact .inr (.inr (.inr (.inr (.inr h'))))

end

end

end X86.Pilot.WitPChal
