module

public import X86.Pilot.WitPHeadSteps
public import X86.Pilot.WitPSvUse

/-!
# `Witness::prove`'s head: a call that writes only its result slot, its stack and fresh bytes

A call site reached from a cut by a walk that wrote `L` bytes from region 0's offset 24 (`CS`), and a callee whose
frame is its result slot (`n` bytes at region 0's offset `o`), bytes not data memory, the registry and `w` bytes of
stack below the call (`CX`): the caller's words miss the frame (`hcWs`), `Body` (`hcBody`), the stream and hints
(`hcSep`), the transcript (`hcTr`), the frame words outside the walk's bytes and the slot (`hcWord`), the bytes the
call allocated (`hcFresh`) and the vectors in them (`hcOwn`) kept.
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts
open X86.Pilot.StackOpenDefs (at' vecE psOf PSOk)
open X86.Pilot.WitPChal (G Geo geo stackPart stack_in bd_stk bd_gone cfo_then aG mapped_get none_of_kept Sep.keep)

@[expose] public section

section
variable [XHostV] [AllocModel]

omit [XHostV] in
/-- **A call site** reached from a cut by a walk that wrote only `L` bytes from region 0's offset 24 (the return
address among them): RSP at region 0's 24. -/
structure CS (m : MachineData) (L : Nat) (st st1 : MachineState) : Prop where
  sp : rspOf st1.data = G m + BitVec.ofNat 64 24
  k1 : Kept st.data.dmem st1.data.dmem
  f1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 24) L)
  df : st1.data.df = st.data.df
  L8 : 8 ≤ L
  L2 : 24 + L ≤ 87936

omit [XHostV] in
/-- **A callee's frame**: its result slot (`n` bytes at region 0's offset `o`), bytes that were not data, the
registry, `w` bytes of stack below the call. -/
def CX (m : MachineData) (o n w : Nat) (d1 : MachineData) (q : BitVec 64) : Prop :=
  InRange (G m + BitVec.ofNat 64 o) n q ∨ d1.dmem.get? q = none ∨ InRange base size q ∨
    InRange (G m + BitVec.ofNat 64 24 - BitVec.ofNat 64 w) w q

/-- The frame's sizes: the slot above the return address in region 0, the window within the callees' stack. -/
structure CXOk (K o n w : Nat) : Prop where
  o32 : 32 ≤ o
  on : o + n ≤ 87936
  w24 : w + 8 ≤ stack + K

/-- The window's base as a number. -/
theorem cx_w {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m) {w : Nat}
    (hw : w + 8 ≤ stack + K) :
    (G m + BitVec.ofNat 64 24 - BitVec.ofNat 64 w).toNat = (G m).toNat + 24 - w := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have h0 := gm.h0
  have h8 := gm.h8
  have a1 := gm.al1
  have a2 := gm.al2
  rw [toNat_below (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]

/-- **The caller's words at the call site.** -/
theorem hcCf {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 : MachineState} (bd : Body K m st) {L : Nat} (h : CS m L st st1) :
    CallFrame st.data (PB m) (svWs m) st1.data := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have h0 := gm.h0
  have h8 := gm.h8
  have a1 := gm.al1
  have a2 := gm.al2
  have pb := gm.pb
  have hL := h.L2
  refine ⟨bd.cf.words.keep h.f1 fun p hp j hj hx => ?_, h.df, h.k1⟩
  simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
  have hp48 : p.1 ≤ 48 := by rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
    toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at hx
  omega

/-- **The caller's words miss the callee's frame.** -/
theorem hcWs {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 : MachineState} (bd : Body K m st) {L : Nat} (h : CS m L st st1) {o n w : Nat} (hx : CXOk K o n w) :
    ∀ p ∈ svWs m, ∀ j < 8, ¬CX m o n w st1.data (PB m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have h0 := gm.h0
  have h8 := gm.h8
  have a1 := gm.al1
  have a2 := gm.al2
  have pb := gm.pb
  have ho := hx.on
  have hw := hx.w24
  have eW := cx_w hK hpre hw
  obtain ⟨pM, -, -⟩ := bd_stk hpre (by omega) bd (b := PB m) (n := 56) (by omega) (by omega)
  have gA := (stackPart hpre (b := PB m) (n := 56) (by omega) (by omega)).2.2
  have bn := base_nw (self := ‹AllocModel›)
  unfold NoWrap at bn
  unfold Apart at gA
  intro p hp j hj hc
  simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
  have hp48 : p.1 ≤ 48 := by rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have e : (PB m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j).toNat = (PB m).toNat + (p.1 + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
  rcases hc with h' | h' | h' | h'
  · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega), e] at h'
    omega
  · have := (pM.of_kept h.k1) (p.1 + j) (by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at this
    rw [h'] at this
    exact absurd this (by decide)
  · rw [inRange_iff base_nw, e] at h'; omega
  · rw [inRange_iff (by omega), eW, e] at h'; omega

/-- **The walk's bytes and the callee's frame** lie on the stack, in the registry, or were not data memory. -/
theorem hcCls {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 : MachineState} {L : Nat} (h : CS m L st st1) {o n w : Nat} (hx : CXOk K o n w) :
    ∀ q, (InRange (G m + BitVec.ofNat 64 24) L q ∨ CX m o n w st1.data q) →
      InRange (Stack K m).1 (Stack K m).2 q ∨ InRange base size q ∨ st1.data.dmem.get? q = none := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have h0 := gm.h0
  have h8 := gm.h8
  have a1 := gm.al1
  have a2 := gm.al2
  have hL := h.L2
  have ho := hx.on
  have hw := hx.w24
  have eW := cx_w hK hpre hw
  have stin : ∀ {b q : BitVec 64} {n : Nat}, (rspOf m).toNat - (stack + 87976 + K) ≤ b.toNat →
      b.toNat + n ≤ (rspOf m).toNat + 8 → InRange b n q → InRange (Stack K m).1 (Stack K m).2 q :=
    fun h1 h2 h => stack_in hpre (by omega) h1 h2 h
  have e24 : (G m + BitVec.ofNat 64 24).toNat = (G m).toNat + 24 := toNat_add_ofNat _ _ (by omega)
  have eo : (G m + BitVec.ofNat 64 o).toNat = (G m).toNat + o := toNat_add_ofNat _ _ (by omega)
  intro q hq
  rcases hq with h' | h' | h' | h' | h'
  · exact .inl (stin (by rw [e24]; omega) (by rw [e24]; omega) h')
  · exact .inl (stin (by rw [eo]; omega) (by rw [eo]; omega) h')
  · exact .inr (.inr h')
  · exact .inr (.inl h')
  · exact .inl (stin (by rw [eW]; omega) (by rw [eW]; omega) h')

/-- The walk to a call site keeps the registry. -/
theorem hcWalkLive {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 : MachineState} {L : Nat} (h : CS m L st st1) : ∀ q, live st1.data.dmem q = live st.data.dmem q := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have h0 := gm.h0
  have h8 := gm.h8
  have a1 := gm.al1
  have a2 := gm.al2
  have gA := (stackPart hpre (b := G m) (n := 87936) (by omega) (by omega)).2.2
  unfold Apart at gA
  have bn := base_nw (self := ‹AllocModel›)
  unfold NoWrap at bn
  have hL := h.L2
  have e24 : (G m + BitVec.ofNat 64 24).toNat = (G m).toNat + 24 := toNat_add_ofNat _ _ (by omega)
  refine live_eq h.f1 fun i hi hx => ?_
  rw [inRange_iff (by rw [e24]; omega), e24, toNat_add_ofNat _ _ (by omega)] at hx
  omega

/-- **What every cut keeps**, back from the call. -/
theorem hcBody {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 st2 : MachineState} (bd : Body K m st) {L : Nat} (h : CS m L st st1) {o n w : Nat} (hx : CXOk K o n w)
    (hsp2 : rspOf st2.data = rspOf st1.data + 8#64)
    (hf : SameOutside st1.data.dmem st2.data.dmem (CX m o n w st1.data))
    (hlv : ∀ q, (st1.data.dmem.get? q).isSome → live st2.data.dmem q = live st1.data.dmem q)
    (hcf2 : CallFrame st.data (PB m) (svWs m) st2.data) : Body K m st2 := by
  have cls := hcCls hK hpre h hx
  have toWr : ∀ q, (InRange (G m + BitVec.ofNat 64 24) L q ∨ CX m o n w st1.data q) → Wr K m q := fun q hc => by
    rcases cls q hc with h' | h' | h'
    · exact .inr (.inr (.inl h'))
    · exact .inr (.inr (.inr (.inl h')))
    · rcases bd_gone bd (none_of_kept h.k1 h') with h'' | h''
      · exact .inr (.inr (.inr (.inr (.inl h''))))
      · exact .inr (.inr (.inr (.inr (.inr h''))))
  refine ⟨?_, cfo_then bd.cf hcf2, (bd.fr.trans (h.f1.trans hf)).mono fun q hc => hc.elim id (toWr q),
    fun q hq1 hb => ?_⟩
  · rw [hsp2, h.sp, BitVec.add_assoc, show BitVec.ofNat 64 24 + 8#64 = BitVec.ofNat 64 32 by decide]
    exact below_add (B m) 32
  · rw [hlv q (h.k1 q (bd.cf.kept q hb hq1)), hcWalkLive hK hpre h q]
    exact bd.lv q hq1 hb

/-- **The stream and hints**, back from the call. -/
theorem hcSep {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 st2 : MachineState} {L : Nat} (h : CS m L st st1) {o n w : Nat} (hx : CXOk K o n w)
    (hf : SameOutside st1.data.dmem st2.data.dmem (CX m o n w st1.data)) (sep : ∃ dg, Sep K m dg st.data.dmem) :
    ∃ dg, Sep K m dg st2.data.dmem := by
  obtain ⟨dg, hs⟩ := sep
  have cls := hcCls hK hpre h hx
  refine ⟨dg, Sep.keep hs (h.f1.trans hf) fun q hc => ?_⟩
  rcases cls q hc with h' | h' | h'
  · exact .inl h'
  · exact .inr (.inl h')
  · exact .inr (.inr (.inr (none_of_kept h.k1 h')))

end

end

end X86.Pilot.WitPHead
