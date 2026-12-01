module

public import X86.Pilot.ExecScalarsJumpDefs

/-!
# `cpu::execute::execute_scalars`: the `JUMP` arm's cuts

`JUMP` (`c`, `d`, `f`) on the cells `ca`, `cb`, `cc`: after `read(ca)` (`JA`, 676), `read(cb)` (`JB`, 682),
`read(cc)` (`JC`, 688), `bump_access_counts` (`JD`, 700), the first `log_below` (`JE`, 710), the second (`JF`, 718).
The cells stay in R13, R12, R15 until the bumps; the first word's low half in RBP, the second's at frame word 8, the
third's at frame word 16.
-/

namespace X86.Pilot.ExecScalarsJumpCuts

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsXorDefs

@[expose] public section

variable [AllocModel] [XHostV] {S : Sem} (GR : GRep S)

/-- **After the first read** (676): its word in RAX:RDX, the `Mem` at `m1`. -/
structure JA (k : Nat) (m : MachineData) (s : StW S.G) (ca cb cc : Nat) (m1 : MemW) (va : W2)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 676)
  bd : Body GR m st
  dec : DecAt GR m st.data.dmem (m1, s.g, s.adv) (trCounted s)
  kp : XK m s ca cb cc st
  rax : reg st.data .rax = va.1
  rdx : reg st.data .rdx = va.2
  rbx : reg st.data .rbx = at' (Fr m) 272
  r13 : reg st.data .r13 = BitVec.ofNat 64 ca
  r12 : reg st.data .r12 = BitVec.ofNat 64 cb
  r15 : reg st.data .r15 = BitVec.ofNat 64 cc

/-- **After the second read** (682): the first word's low half in RBP, the second word in RAX:RDX. -/
structure JB (k : Nat) (m : MachineData) (s : StW S.G) (ca cb cc : Nat) (m2 : MemW) (va vb : W2)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 682)
  bd : Body GR m st
  dec : DecAt GR m st.data.dmem (m2, s.g, s.adv) (trCounted s)
  kp : XK m s ca cb cc st
  rbp : reg st.data .rbp = va.1
  rax : reg st.data .rax = vb.1
  rdx : reg st.data .rdx = vb.2
  rbx : reg st.data .rbx = at' (Fr m) 272
  r13 : reg st.data .r13 = BitVec.ofNat 64 ca
  r12 : reg st.data .r12 = BitVec.ofNat 64 cb
  r15 : reg st.data .r15 = BitVec.ofNat 64 cc

/-- **After the third read** (688): the second word's low half at frame word 8, the third word in RAX:RDX. -/
structure JC (k : Nat) (m : MachineData) (s : StW S.G) (ca cb cc : Nat) (m3 : MemW) (va vb vf : W2)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 688)
  bd : Body GR m st
  dec : DecAt GR m st.data.dmem (m3, s.g, s.adv) (trCounted s)
  kp : XK m s ca cb cc st
  rbp : reg st.data .rbp = va.1
  rax : reg st.data .rax = vf.1
  rdx : reg st.data .rdx = vf.2
  rbx : reg st.data .rbx = at' (Fr m) 272
  r13 : reg st.data .r13 = BitVec.ofNat 64 ca
  r12 : reg st.data .r12 = BitVec.ofNat 64 cb
  r15 : reg st.data .r15 = BitVec.ofNat 64 cc
  w8 : word st.data.dmem (at' (Fr m) 8) = vb.1

/-- **After `bump_access_counts`** (700): the counts before the bumps at 520, the third word's low half at frame
word 16. -/
structure JD (k : Nat) (m : MachineData) (s : StW S.G) (ca cb cc : Nat) (mw : MemW) (va vb vf : W2)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 700)
  bd : Body GR m st
  dec : DecAt GR m st.data.dmem ((MemW.bump [ca, cb, cc] mw).2, s.g, s.adv) (trCounted s)
  kp : XK m s ca cb cc st
  rbp : reg st.data .rbp = va.1
  w8 : word st.data.dmem (at' (Fr m) 8) = vb.1
  w16 : word st.data.dmem (at' (Fr m) 16) = vf.1
  row : u32s st.data.dmem (at' (Fr m) 520) 3 = (MemW.bump [ca, cb, cc] mw).1

/-- **After the first `log_below`** (710): the destination `npc`, the `GPow` at `g1`. -/
structure JE (k : Nat) (m : MachineData) (s : StW S.G) (ca cb cc : Nat) (mw : MemW) (vf : W2) (npc : Nat)
    (g1 : S.G) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 710)
  bd : Body GR m st
  dec : DecAt GR m st.data.dmem ((MemW.bump [ca, cb, cc] mw).2, g1, s.adv) (trCounted s)
  kp : XK m s ca cb cc st
  rax : reg st.data .rax = 1
  rdx : reg st.data .rdx = BitVec.ofNat 64 npc
  rbx : reg st.data .rbx = BitVec.ofNat 64 4
  r12 : reg st.data .r12 = at' (Fr m) 640
  w16 : word st.data.dmem (at' (Fr m) 16) = vf.1
  row : u32s st.data.dmem (at' (Fr m) 520) 3 = (MemW.bump [ca, cb, cc] mw).1
  npc32 : npc < 2 ^ 32

/-- **After the second `log_below`** (718): the next `fp` in RDX, `npc` at frame word 60, the `GPow` at `g2`. -/
structure JF (k : Nat) (m : MachineData) (s : StW S.G) (ca cb cc : Nat) (mw : MemW) (npc nfp : Nat) (g2 : S.G)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 718)
  bd : Body GR m st
  dec : DecAt GR m st.data.dmem ((MemW.bump [ca, cb, cc] mw).2, g2, s.adv) (trCounted s)
  r14 : reg st.data .r14 = BitVec.ofNat 64 s.fp
  w48 : word st.data.dmem (at' (Fr m) 48) = BitVec.ofNat 64 (s.tr.bc s.pc)
  w60 : u32 st.data.dmem (at' (Fr m) 60) = npc
  sv : Saved2 m s st.data.dmem
  ok : OkW s
  rax : reg st.data .rax = 1
  rdx : reg st.data .rdx = BitVec.ofNat 64 nfp
  rbx : reg st.data .rbx = BitVec.ofNat 64 4
  row : u32s st.data.dmem (at' (Fr m) 520) 3 = (MemW.bump [ca, cb, cc] mw).1
  npc32 : npc < 2 ^ 32
  nfp28 : nfp < maxCells

end

end X86.Pilot.ExecScalarsJumpCuts
