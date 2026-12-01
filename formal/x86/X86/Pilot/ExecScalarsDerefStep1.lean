module

public import X86.Pilot.ExecScalarsDerefDefs
public import X86.Pilot.ExecScalarsDerefWalks
public import X86.Pilot.ExecScalarsXorStep1
public import X86.Pilot.ExecScalarsBackDefs

/-!
# `cpu::execute::execute_scalars`: the `DEREF` arm to the pointer's read

`wD1` from the arm: the mode's byte at frame word 16, the cell's bound check refuted by the model's success, then
`Mem::read(a1)` by `ReadSpec` (`d1`, to the cut `DA` at 451). `DerefAddrOk`: from `DA` to the mode's dispatch
(`derefAddr`'s calls); `derefPre`: `DerefPreOk` from it and `d1`.
-/

namespace X86.Pilot.ExecScalarsDerefStep1

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsXorDefs X86.Pilot.ExecScalarsXor X86.Pilot.ExecScalarsHeadStep
open X86.Pilot.ExecScalarsXorKit X86.Pilot.ExecScalarsRead X86.Pilot.ExecScalarsSetStep1
open X86.Pilot.ExecScalarsXorStep1 X86.Pilot.ExecScalarsDerefDefs X86.Pilot.ExecScalarsBack
open X86.Code.F.Execute_execute_scalars_3f9f3033

@[expose] public section

variable [AllocModel] [XHostV]

section
variable {S : Sem} (GR : GRep S)

/-- **After the pointer's read** (451): the word `p` in RAX:RDX, the `Mem` at `m1`, `a1` in R15, the record's word at
8 in R12 (`o2` its low half), `o3` at frame word 8, the mode at 16. -/
structure DA (k : Nat) (m : MachineData) (s : StW S.G) (a1 o3 md : Nat) (m1 : MemW) (p : W2) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 451)
  bd : Body GR m st
  dec : DecAt GR m st.data.dmem (m1, s.g, s.adv) (trCounted s)
  r14 : reg st.data .r14 = BitVec.ofNat 64 s.fp
  w48 : word st.data.dmem (at' (Fr m) 48) = BitVec.ofNat 64 (s.tr.bc s.pc)
  w60 : u32 st.data.dmem (at' (Fr m) 60) = s.pc + 1
  sv : Saved2 m s st.data.dmem
  ok : OkW s
  pc1 : s.pc + 1 < 2 ^ 32
  rax : reg st.data .rax = p.1
  rdx : reg st.data .rdx = p.2
  rbp : reg st.data .rbp = BitVec.ofNat 64 s.fp
  rbx : reg st.data .rbx = BitVec.ofNat 64 s.pc
  r12 : reg st.data .r12 = word m.dmem (at' (opA m s.pc) 8)
  r15 : reg st.data .r15 = BitVec.ofNat 64 a1
  a28 : a1 < maxCells
  o32 : o3 < 2 ^ 32
  md8 : md < 256
  w8 : word st.data.dmem (at' (Fr m) 8) = BitVec.ofNat 64 o3
  w16 : word st.data.dmem (at' (Fr m) 16) = BitVec.ofNat 64 md
  jt : JtOk m
  lt : s.pc < (ctx m).nops

/-- **From the pointer's read to the mode's dispatch**: `derefAddr`'s `log_below`, maybe `g_pow` and a second
`log_below`. -/
def DerefAddrOk (k : Nat) : Prop :=
  ∀ m s st a1 o2 o3 md m1 p a2 g1, DA GR k m s a1 o3 md m1 p st → o2 = u32 m.dmem (at' (opA m s.pc) 8) →
    p.2 = 0 → derefAddr S s.g p.1 o2 p = .ok (a2, g1) → Eventually stepX (DM GR k m s a1 a2 o3 md m1 g1) st

end

end

end X86.Pilot.ExecScalarsDerefStep1
