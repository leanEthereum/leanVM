module

public import X86.Pilot.ExecScalarsBackDefs

/-!
# `cpu::execute::execute_scalars`: the `MUL` back-solve's cuts

Between the calls of the back-solve, each with `BK`: after `cell(c)` (`C361`), after `cell(a)` with `c` written
(`C369`), after `cell(b)` (`C377`, `a`'s state byte and its being written in RBX's and RBP's low bytes), `b` the
known operand (`C909`), after the known cell `kc` with the target `tg` (`CK`, at 389 for `a`, 915 for `b`), after
`cell(c)` with the known word `kn` saved (`C403`), after `F128::inv` (`C408`), after `field::mul` (`C413`), after
`put` (`C418`, the `Mem` at `mb`). From `CK` on, `hbs` is what the model's back-solve is.
-/

namespace X86.Pilot.ExecScalarsBack

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsMulDefs

@[expose] public section

variable [AllocModel] [XHostV] {S : Sem} (GR : GRep S)

structure C361 (k : Nat) (m : MachineData) (s : StW S.G) (ca cb cc : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 361)
  bk : BK GR m s ca cb cc s.mem st
  cl : cellOf st.data.dmem (at' (Fr m) 64) = s.mem.cell cc

structure C369 (k : Nat) (m : MachineData) (s : StW S.G) (ca cb cc : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 369)
  bk : BK GR m s ca cb cc s.mem st
  cl : cellOf st.data.dmem (at' (Fr m) 64) = s.mem.cell ca
  wc : s.mem.written cc = true
  r13 : reg st.data .r13 = at' (Fr m) 64

structure C377 (k : Nat) (m : MachineData) (s : StW S.G) (ca cb cc : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 377)
  bk : BK GR m s ca cb cc s.mem st
  cl : cellOf st.data.dmem (at' (Fr m) 64) = s.mem.cell cb
  wc : s.mem.written cc = true
  rbx : low .W8 (reg st.data .rbx) = low .W8 (BitVec.ofNat 64 (s.mem.cell ca).st)
  rbp : low .W8 (reg st.data .rbp) = low .W8 (BitVec.ofNat 64 (if (s.mem.cell ca).st = 2 then 1 else 0))
  sa : (s.mem.cell ca).st < 256

structure C909 (k : Nat) (m : MachineData) (s : StW S.G) (ca cb cc : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 909)
  bk : BK GR m s ca cb cc s.mem st
  wc : s.mem.written cc = true
  wa : s.mem.written ca = false
  wb : s.mem.written cb = true

structure CK (k : Nat) (m : MachineData) (s : StW S.G) (ca cb cc o kc tg : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + o)
  bk : BK GR m s ca cb cc s.mem st
  cl : cellOf st.data.dmem (at' (Fr m) 64) = s.mem.cell kc
  r13 : reg st.data .r13 = at' (Fr m) 64
  hbs : backSolve S ca cb cc s.mem = if s.mem.get kc = (0, 0) then .error .backSolve
    else s.mem.putS tg (S.mulE (s.mem.get cc) (S.invE (s.mem.get kc)))
  tg28 : tg < maxCells

structure C403 (k : Nat) (m : MachineData) (s : StW S.G) (ca cb cc : Nat) (kn : W2) (tg : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 403)
  bk : BK GR m s ca cb cc s.mem st
  cl : cellOf st.data.dmem (at' (Fr m) 64) = s.mem.cell cc
  rbx : reg st.data .rbx = kn.1
  w488 : word st.data.dmem (at' (Fr m) 488) = kn.2
  w436 : u32 st.data.dmem (at' (Fr m) 436) = tg
  hbs : backSolve S ca cb cc s.mem = s.mem.putS tg (S.mulE (s.mem.get cc) (S.invE kn))
  tg28 : tg < maxCells

structure C408 (k : Nat) (m : MachineData) (s : StW S.G) (ca cb cc : Nat) (kn : W2) (tg : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 408)
  bk : BK GR m s ca cb cc s.mem st
  rax : reg st.data .rax = (F128Inv.invF128 kn.1 kn.2).1
  rdx : reg st.data .rdx = (F128Inv.invF128 kn.1 kn.2).2
  r13 : reg st.data .r13 = (s.mem.get cc).1
  rbp : reg st.data .rbp = (s.mem.get cc).2
  w436 : u32 st.data.dmem (at' (Fr m) 436) = tg
  hbs : backSolve S ca cb cc s.mem = s.mem.putS tg (S.mulE (s.mem.get cc) (S.invE kn))
  tg28 : tg < maxCells

structure C413 (k : Nat) (m : MachineData) (s : StW S.G) (ca cb cc : Nat) (kn : W2) (tg : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 413)
  bk : BK GR m s ca cb cc s.mem st
  rax : reg st.data .rax = (mulW (s.mem.get cc) (F128Inv.invF128 kn.1 kn.2)).1
  rdx : reg st.data .rdx = (mulW (s.mem.get cc) (F128Inv.invF128 kn.1 kn.2)).2
  w436 : u32 st.data.dmem (at' (Fr m) 436) = tg
  hbs : backSolve S ca cb cc s.mem = s.mem.putS tg (S.mulE (s.mem.get cc) (S.invE kn))
  tg28 : tg < maxCells

structure C418 (k : Nat) (m : MachineData) (s : StW S.G) (ca cb cc : Nat) (mb : MemW) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 418)
  bk : BK GR m s ca cb cc mb st
  rax : reg st.data .rax = 0

end

end X86.Pilot.ExecScalarsBack
