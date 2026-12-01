module

public import X86.Pilot.AHxDg76
public import X86.Pilot.AHxWeGP

/-!
# `apply_hint`, arm 11: the loop's cuts

As arm 12's (`AHxWe.LC`, `LK`, `I232`): the loop runs from a reference memory `e` (the `Mem` the entry's), base `K`, the
word `(lo, hi)` and `start` `sv`. `LKd`: the frame's words (the word's low half at 16, the `Mem` at 24, `digit_bits` at
56) and the run so far as an effect from `e`; `I125`: the loop's head at digit `j` (RBX the digits left, RBP the cell,
R12 the digit's bit, R13 the word's high half, R14 the mask's complement, R15 zero); `LRetd`: the return.
`dig_eval`: the binary's digit.
-/

namespace X86.Pilot.AHxDg

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec
  X86.Pilot.ExecScalarsCuts X86.Pilot.PutModel X86.Cfg X86.Pilot.ExecPages X86.Pilot.AHxInv
open X86.Pilot.PBits (MemAt WinN putsF)
open X86.Pilot.AHxLimb (N)
open X86.Pilot.AHxBd (withMem)
open X86.Pilot.AHxWe (TabQ TabOk TabAt)

@[expose] public section

theorem dig_eval [Labels] {E : Env} {lo hi mk : BitVec 64} {a : Nat} (h12 : E.regs .r12 = BitVec.ofNat 64 a)
    (h13 : E.regs .r13 = hi) (h14 : E.regs .r14 = mk) (h15 : E.regs .r15 = 0#64) (hlo : E.load 0 16 8 = lo) :
    digS.eval E = digB lo hi mk (BitVec.ofNat 64 a) := by
  unfold digS digB
  simp only [Sym.eval, SBool.eval, h12, h13, h14, h15, hlo]

section
variable [XHostV] [AllocModel]

/-- The loop's `put`s. -/
def fDm (m : MachineData) (lo hi : BitVec 64) (sv K : Nat) : Nat → Nat × W2 := fD lo hi (mkB (dbW m)) sv (dbOf m) K

/-- The loop's fixed facts. -/
structure LCd (m : MachineData) (e : DataMem) (lo hi : BitVec 64) (sv K : Nat) : Prop where
  mem : MemAt N (withMem m e) (MOf m)
  mo : memOf e (MOf m) = memOf m.dmem (MOf m)
  k32 : K < 2 ^ 32
  sv32 : sv < 2 ^ 32
  fit : (runD m lo hi sv K).isSome
  tab : TabAt m e

/-- What every cut of the loop keeps at digit `j`. -/
structure LKd (m : MachineData) (e : DataMem) (lo hi : BitVec 64) (sv K j : Nat) (d : MachineData) : Prop where
  w16 : word d.dmem (R 208 m + BitVec.ofNat 64 16) = lo
  w24 : word d.dmem (R 208 m + BitVec.ofNat 64 24) = MOf m
  w56 : wordN d.dmem (R 208 m + BitVec.ofNat 64 56) 4 = dbW m
  ws : WordsAt d.dmem (R 208 m) (ApplyHint.ws m)
  df : d.df = m.df
  le : j ≤ ndOf m
  eff : ∃ mw, putsF (fDm m lo hi sv K) (memOf m.dmem (MOf m)) j = some mw ∧
    MemEff e d.dmem (MOf m) (WinN N m) mw

/-- The loop's head at digit `j`. -/
structure I125 (k : Nat) (m : MachineData) (e : DataMem) (lo hi : BitVec 64) (sv K : Nat) (st : MachineState)
    (j : Nat) : Prop where
  pc : st.pc = Host.addrOf (k + 125)
  rsp : rspOf st.data = R 208 m + BitVec.ofNat 64 8
  rbx : reg st.data .rbx = BitVec.ofNat 64 (ndOf m - j)
  rbp : reg st.data .rbp = BitVec.ofNat 64 ((K + j) % 2 ^ 32)
  r12 : reg st.data .r12 = BitVec.ofNat 64 ((sv + j * dbOf m) % 2 ^ 32)
  r13 : reg st.data .r13 = hi
  r14 : reg st.data .r14 = mkB (dbW m)
  r15 : reg st.data .r15 = 0#64
  lk : LKd m e lo hi sv K j st.data

/-- The loop's return. -/
def LRetd (m : MachineData) (e : DataMem) (lo hi : BitVec 64) (sv K : Nat) (s : MachineState) : Prop :=
  s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧
    (∀ mw, runD m lo hi sv K = some mw → reg s.data .rax = 0 ∧ MemEff e s.data.dmem (MOf m) (WinN N m) mw) ∧
    Regs m s.data

end

end

end X86.Pilot.AHxDg
