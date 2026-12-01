module

public import X86.Pilot.ToBytesModel

/-!
# `AggregateProof::to_bytes`: the top-level cuts, and the contract from its steps

Every cut runs with RSP 16 above `B G m` (`ByteVecKit`'s frame, the calls' RSP) and keeps `Mid`: the caller's words
(`wsB`: `out` at `160(%rsp)`, the saves, the return address, and a cut's own slots), the output vector holding the
bytes so far, every other byte as `Xf` allows. The cuts: the point loop's head at element `i` (`A28`), past the point
(`A38`), the stream loop's head at element `j` (`A70`), past the stream (`A86`), the phases' loop head at phase `p`
(`A102`), the exit (`A513`). `Steps` states the seven steps between them (the phase step is `ToBytesPhase`'s);
`spec_of_steps` assembles the contract by the loops' measures. `Mid` here is `ByteVecKit.Mid` with `Lv`: every registry
entry at a byte of data memory at the entry as it was (`PostT`: `Post` with it).
-/

namespace X86.Pilot.ToBytes

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit

@[expose] public section

/-- `out`, the saves and the return address, from region 0. -/
def wsB (m : MachineData) : List (Nat × BitVec 64) :=
  [(176, outOf m), (232, reg m .rbx), (240, reg m .r12), (248, reg m .r13), (256, reg m .r14), (264, reg m .r15),
    (272, reg m .rbp), (280, word m.dmem (rspOf m))]

/-- The stream loop's slots: `self`, the phases' count. -/
def ws70 (m : MachineData) : List (Nat × BitVec 64) := wsB m ++ [(24, selfOf m), (72, sw m 64)]

/-- The phases' loop slot: the phases' end. -/
def ws102 (m : MachineData) : List (Nat × BitVec 64) := wsB m ++ [(168, phA m (phasesN m))]

/-- The point's count and first `i` elements. -/
def ptB (m : MachineData) (i : Nat) : List UInt8 := le8 (sw m 16) ++ bytesOf m.dmem (pointP m) (16 * i)

/-- Then the stream's length and first `j` elements. -/
def stB (m : MachineData) (j : Nat) : List UInt8 :=
  ptB m (pointN m) ++ u32le (streamN m) ++ streamBytes ((streamOf m).take j)

/-- A frame address. -/
abbrev fa (m : MachineData) (o : Nat) : BitVec 64 := B G m + BitVec.ofNat 64 o

section
variable [AllocModel]

/-- Every registry entry at a byte of data memory at the entry as it was. -/
def Lv (m : MachineData) (d : DataMem) : Prop := ∀ q, (m.dmem.get? q).isSome → live d q = live m.dmem q

/-- **What every cut keeps**: `ByteVecKit.Mid`, and `Lv`. -/
structure Mid (G : Geo) (ws : List (Nat × BitVec 64)) (m : MachineData) (bs : List UInt8) (d : MachineData) : Prop
    extends ByteVecKit.Mid G ws m bs d where
  lv : Lv m d.dmem

/-- `Mid` from `ByteVecKit.Mid` and an earlier `Mid` whose registry entries at data memory at the entry are kept. -/
theorem Mid.ofLv {G : Geo} {ws ws0 : List (Nat × BitVec 64)} {m d d' : MachineData} {bs bs0 : List UInt8}
    (h : ByteVecKit.Mid G ws m bs d') (hM : Mid G ws0 m bs0 d)
    (hl : ∀ q, (m.dmem.get? q).isSome → live d'.dmem q = live d.dmem q) : Mid G ws m bs d' :=
  ⟨h, fun q hq => (hl q hq).trans (hM.lv q hq)⟩

/-- `Post`, and every registry entry at a byte of data memory at the entry kept. -/
def PostT (m m' : MachineData) : Prop := Post m m' ∧ ∀ q, (m.dmem.get? q).isSome → live m'.dmem q = live m.dmem q

variable [XHostV]

/-- **The point loop's head** (28) at element `i`. -/
structure A28 (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  ip : st.pc = Host.addrOf (k + 28)
  lt : i < pointN m
  rsp : rspOf st.data = fa m 16
  rbx : st.data.regs.get64 .rbx = pointP m + BitVec.ofNat 64 (16 * i)
  r13 : st.data.regs.get64 .r13 = pointP m + BitVec.ofNat 64 (16 * pointN m)
  r12 : st.data.regs.get64 .r12 = fa m 32
  r14 : st.data.regs.get64 .r14 = fa m 48
  r15 : st.data.regs.get64 .r15 = fa m 120
  rbp : st.data.regs.get64 .rbp = selfOf m
  mid : Mid G (wsB m) m (ptB m i) st.data

/-- **Past the point** (38). -/
structure A38 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  ip : st.pc = Host.addrOf (k + 38)
  rsp : rspOf st.data = fa m 16
  rbp : st.data.regs.get64 .rbp = selfOf m
  mid : Mid G (wsB m) m (ptB m (pointN m)) st.data

/-- **The stream loop's head** (70) at element `j`. -/
structure A70 (k : Nat) (m : MachineData) (j : Nat) (st : MachineState) : Prop where
  ip : st.pc = Host.addrOf (k + 70)
  lt : j < streamN m
  rsp : rspOf st.data = fa m 16
  rbp : st.data.regs.get64 .rbp = streamP m + BitVec.ofNat 64 (16 * j)
  rbx : st.data.regs.get64 .rbx = streamP m + BitVec.ofNat 64 (16 * streamN m)
  r12 : st.data.regs.get64 .r12 = fa m 120
  r13 : st.data.regs.get64 .r13 = fa m 32
  r14 : st.data.regs.get64 .r14 = fa m 40
  r15 : st.data.regs.get64 .r15 = fa m 40
  mid : Mid G (ws70 m) m (stB m j) st.data

/-- **Past the stream** (86). -/
structure A86 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  ip : st.pc = Host.addrOf (k + 86)
  rsp : rspOf st.data = fa m 16
  mid : Mid G (ws70 m) m (stB m (streamN m)) st.data

/-- **The phases' loop head** (102) at phase `p`. -/
structure A102 (k : Nat) (m : MachineData) (p : Nat) (st : MachineState) : Prop where
  ip : st.pc = Host.addrOf (k + 102)
  lt : p < phasesN m
  rsp : rspOf st.data = fa m 16
  rsi : st.data.regs.get64 .rsi = phA m p
  r14 : st.data.regs.get64 .r14 = fa m 36
  rax : st.data.regs.get64 .rax = 0
  mid : Mid G (ws102 m) m (preBytes m ++ donePh m p) st.data

/-- **The exit** (513): the vector holds the encoding. -/
structure A513 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  ip : st.pc = Host.addrOf (k + 513)
  rsp : rspOf st.data = fa m 16
  mid : Mid G (wsB m) m (enc m) st.data

/-- Returned with the postcondition. -/
def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ PostT m st.data

/-- **The steps**: the entry, a point turn, past the point, a stream turn, past the stream, a phase, the exit. -/
structure Steps (k : Nat) : Prop where
  entry : ∀ m, Pre m → Eventually (stepX) (fun st => A28 k m 0 st ∨ A38 k m st) ⟨m, Host.addrOf k⟩
  pturn : ∀ m, Pre m → ∀ i st, A28 k m i st →
    Eventually (stepX) (fun st' => A28 k m (i + 1) st' ∨ A38 k m st') st
  s38 : ∀ m, Pre m → ∀ st, A38 k m st → Eventually (stepX) (fun st' => A70 k m 0 st' ∨ A86 k m st') st
  sturn : ∀ m, Pre m → ∀ j st, A70 k m j st →
    Eventually (stepX) (fun st' => A70 k m (j + 1) st' ∨ A86 k m st') st
  s86 : ∀ m, Pre m → ∀ st, A86 k m st → Eventually (stepX) (fun st' => A102 k m 0 st' ∨ A513 k m st') st
  phase : ∀ m, Pre m → ∀ p st, A102 k m p st →
    Eventually (stepX) (fun st' => A102 k m (p + 1) st' ∨ A513 k m st') st
  exit : ∀ m, Pre m → ∀ st, A513 k m st → Eventually (stepX) (Ret m) st

/-- **The contract from the steps.** -/
theorem spec_of_steps {k : Nat} (hs : Steps k) : Spec (Host.addrOf k) Pre PostT := by
  intro m hpre
  have hE : ∀ st, A513 k m st → Eventually (stepX) (Ret m) st := hs.exit m hpre
  have hP : ∀ p st, A102 k m p st → Eventually (stepX) (A513 k m) st := by
    intro p st h
    refine loop (fun N st => ∃ p, N = phasesN m - p ∧ A102 k m p st) (fun N st ⟨p, hN, hA⟩ => ?_)
      ⟨p, rfl, h⟩
    refine Eventually.mono (hs.phase m hpre p st hA) fun st' h' => ?_
    rcases h' with h' | h'
    · have := h'.lt
      exact .inr ⟨phasesN m - (p + 1), by omega, p + 1, rfl, h'⟩
    · exact .inl h'
  have h86 : ∀ st, A86 k m st → Eventually (stepX) (A513 k m) st := fun st h =>
    Eventually.bind (hs.s86 m hpre st h) fun st' h' => h'.elim (hP 0 st') (fun h => .done _ h)
  have hS : ∀ j st, A70 k m j st → Eventually (stepX) (A86 k m) st := by
    intro j st h
    refine loop (fun N st => ∃ j, N = streamN m - j ∧ A70 k m j st) (fun N st ⟨j, hN, hA⟩ => ?_) ⟨j, rfl, h⟩
    refine Eventually.mono (hs.sturn m hpre j st hA) fun st' h' => ?_
    rcases h' with h' | h'
    · have := h'.lt
      exact .inr ⟨streamN m - (j + 1), by omega, j + 1, rfl, h'⟩
    · exact .inl h'
  have h38 : ∀ st, A38 k m st → Eventually (stepX) (A86 k m) st := fun st h =>
    Eventually.bind (hs.s38 m hpre st h) fun st' h' => h'.elim (hS 0 st') (fun h => .done _ h)
  have hT : ∀ i st, A28 k m i st → Eventually (stepX) (A38 k m) st := by
    intro i st h
    refine loop (fun N st => ∃ i, N = pointN m - i ∧ A28 k m i st) (fun N st ⟨i, hN, hA⟩ => ?_) ⟨i, rfl, h⟩
    refine Eventually.mono (hs.pturn m hpre i st hA) fun st' h' => ?_
    rcases h' with h' | h'
    · have := h'.lt
      exact .inr ⟨pointN m - (i + 1), by omega, i + 1, rfl, h'⟩
    · exact .inl h'
  refine Eventually.bind (hs.entry m hpre) fun st h0 => ?_
  refine Eventually.bind (h0.elim (hT 0 st) (fun h => .done _ h)) fun st1 h1 => ?_
  refine Eventually.bind (h38 st1 h1) fun st2 h2 => ?_
  refine Eventually.bind (h86 st2 h2) fun st3 h3 => ?_
  exact hE st3 h3

end

end

end X86.Pilot.ToBytes
