module

public import X86.Pilot.AHxLc585
public import X86.Pilot.AHxWeLoopDefs

/-!
# `apply_hint`, arm 8: the loop's cuts

The loop runs from a reference memory `e` where the `Mem` is the entry's (`LC`: for a stack destination the entry's
memory, for a heap one `log_at`'s return), with the base `K`. `LK`: what every cut keeps (the frame's words, memory
changed since `e` in the arm's window only). `I624`: the head at `j` (the word of the first `j` cells in R14, RBP);
`H651`: after the last cell; `H690`: the destination check with `max(log, floor)` in R13; `ORet`: the return with
`OkQ`. `lo_eval`, `hi_eval`, `lt_eval`, `lg_eval`: the binary's steps as `AHxLcDefs`' functions.
-/

namespace X86.Pilot.AHxLc

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec
  X86.Pilot.ExecScalarsCuts X86.Pilot.PutModel X86.Cfg X86.Pilot.ExecPages X86.Pilot.AHxInv
open X86.Pilot.PBits (MemAt WinN)
open X86.Pilot.AHxLimb (N)
open X86.Pilot.AHxBd (withMem)

@[expose] public section

theorem lo_eval [Labels] {E : Env} {v : W2} {j lo : BitVec 64} (h15 : E.regs .r15 = j) (h14 : E.regs .r14 = lo)
    (h72 : E.load 0 72 8 = v.1) (h80 : E.load 0 80 8 = v.2) : loS.eval E = loB v j lo := by
  unfold loS cxS shlS bitM t64 loB shlB bitB t64B
  simp only [Sym.eval, SBool.eval, h15, h14, h72, h80]

theorem hi_eval [Labels] {E : Env} {v : W2} {j hi : BitVec 64} (h15 : E.regs .r15 = j) (hbp : E.regs .rbp = hi)
    (h72 : E.load 0 72 8 = v.1) (h80 : E.load 0 80 8 = v.2) : hiS.eval E = hiB v j hi := by
  unfold hiS shlS bitM t64 hiB shlB bitB t64B
  simp only [Sym.eval, SBool.eval, h15, hbp, h72, h80]

theorem lt_eval [Labels] {E : Env} {lo hi : BitVec 64} (h14 : E.regs .r14 = lo) (hbp : E.regs .rbp = hi) :
    ltS.eval E = ltB lo hi := by
  unfold ltS ltB
  simp only [SBool.eval, Sym.eval, h14, hbp]

theorem lg_eval [Labels] {E : Env} {lo hi fl : BitVec 64} (h14 : E.regs .r14 = lo) (hbp : E.regs .rbp = hi)
    (h52 : E.load 0 52 4 = fl) (hlt : ltB lo hi = false) : lgS.eval E = logF (lo, hi) fl := by
  unfold lgS l0S lzS mH mL logF l0B mHB mLB
  simp only [Sym.eval, SBool.eval, h14, hbp, h52, hlt, Bool.false_eq_true, ↓reduceIte]

/-- An empty word is below 2: `floor`. -/
theorem logF_zero (mw : MemW) (K : Nat) (fl : BitVec 64) : logF (wordF mw K 0) fl = fl := by
  have h : ltB (BitVec.ofNat 64 0) (BitVec.ofNat 64 0) = true := by decide
  simp only [logF, wordF, h, ↓reduceIte]

section
variable [XHostV] [AllocModel]

/-- The loop's fixed facts: see the module doc. -/
structure LC (m : MachineData) (e : DataMem) (K : Nat) : Prop where
  mem : MemAt N (withMem m e) (MOf m)
  mo : memOf e (MOf m) = memOf m.dmem (MOf m)
  k32 : K < 2 ^ 32
  hp : word e (MOf m + BitVec.ofNat 64 8) = word m.dmem (MOf m + BitVec.ofNat 64 8)
  hl : word e (MOf m + BitVec.ofNat 64 16) = word m.dmem (MOf m + BitVec.ofNat 64 16)
  lab : BytesAt e MemCell.lab (List.replicate 24 0)
  tab : AHxWe.TabAt m e
  fit : dsE m < 2 ^ 28 → putE (memOf m.dmem (MOf m)) (dsE m) (xvM m K) ≠ none

/-- What every cut of the loop keeps: see the module doc. -/
structure LK (m : MachineData) (e : DataMem) (K : Nat) (d : MachineData) : Prop where
  w16 : word d.dmem (R 208 m + BitVec.ofNat 64 16) = BitVec.ofNat 64 K
  w24 : word d.dmem (R 208 m + BitVec.ofNat 64 24) = MOf m
  w32 : wordN d.dmem (R 208 m + BitVec.ofNat 64 32) 4 = BitVec.ofNat 64 (fpOf m)
  w52 : wordN d.dmem (R 208 m + BitVec.ofNat 64 52) 4 = flW m
  w56 : word d.dmem (R 208 m + BitVec.ofNat 64 56) = word m.dmem (MOf m + BitVec.ofNat 64 8)
  w128 : word d.dmem (R 208 m + BitVec.ofNat 64 128) = dsW m
  ws : WordsAt d.dmem (R 208 m) (ApplyHint.ws m)
  df : d.df = m.df
  so : SameOutside e d.dmem (WinN N m)
  kp : Kept e d.dmem

/-- The loop's head at `j`. -/
structure I624 (k : Nat) (m : MachineData) (e : DataMem) (K : Nat) (st : MachineState) (j : Nat) : Prop where
  pc : st.pc = Host.addrOf (k + 624)
  rsp : rspOf st.data = R 208 m + BitVec.ofNat 64 8
  rax : reg st.data .rax = nbW m
  rbx : reg st.data .rbx = word m.dmem (MOf m + BitVec.ofNat 64 16)
  r15 : reg st.data .r15 = BitVec.ofNat 64 j
  r14 : reg st.data .r14 = (wordF (memOf m.dmem (MOf m)) K j).1
  rbp : reg st.data .rbp = (wordF (memOf m.dmem (MOf m)) K j).2
  jlt : j < nbOf m
  lk : LK m e K st.data

/-- After the last cell. -/
structure H651 (k : Nat) (m : MachineData) (e : DataMem) (K : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 651)
  rsp : rspOf st.data = R 208 m + BitVec.ofNat 64 8
  r14 : reg st.data .r14 = (wdM m K).1
  rbp : reg st.data .rbp = (wdM m K).2
  lk : LK m e K st.data

/-- The destination check with `max(log, floor)`. -/
structure H690 (k : Nat) (m : MachineData) (e : DataMem) (K : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 690)
  rsp : rspOf st.data = R 208 m + BitVec.ofNat 64 8
  r12 : reg st.data .r12 = dsW m
  r13 : reg st.data .r13 = lgM m K
  r14 : reg st.data .r14 = BitVec.ofNat 64 (fpOf m)
  rbp : reg st.data .rbp = MOf m
  ws : WordsAt st.data.dmem (R 208 m) (ApplyHint.ws m)
  df : st.data.df = m.df
  so : SameOutside e st.data.dmem (WinN N m)
  kp : Kept e st.data.dmem

/-- The return with `OkQ`. -/
def ORet (m : MachineData) (e : DataMem) (K : Nat) (s : MachineState) : Prop :=
  s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧ OkQ m e K s.data ∧ Regs m s.data

end

end

end X86.Pilot.AHxLc
