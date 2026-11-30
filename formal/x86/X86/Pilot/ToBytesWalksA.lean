module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public meta import X86.Sym

/-!
# The walks of `AggregateProof::to_bytes`: the entry, the point, the stream, the exit

Drafted by `scripts/walkgen.py To_bytes --no-unroll --cuts ...` (the cuts are the contract's cut points). Walk `wI`
starts at directive `I`; region 0 is the stack, 288 bytes up to the return address's end (`B G m`), RSP at its
offset; further regions are the aliases each walk's accesses need.
-/

namespace X86.Pilot.ToBytesWalksA

open X86.Sym

@[expose] public section

/-- The cuts. -/
def cuts : List Nat :=
  [28, 38, 70, 86, 102, 131, 145, 156, 161, 170, 191, 203, 215, 223, 234, 251, 266, 284, 314, 328, 343, 351, 382, 411,
    430, 442, 453, 466, 485, 501, 513]

/-- `w38` from directive 38 with RSP alone: the registers the point loop sets are not the entry's on the short path. -/
def S38b : SState := ((init [288, 72] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .rbp) 1 0

/-- `usize::try_from` into `u32` as the binary computes it: the value shifted up when it fits, else 513. -/
def cvt (x : Sym) : Sym :=
  .ite (.cmp .eq .W64 (.bin .and .W64 (.bin .shr .W64 x (.lit 32)) (.bin .shr .W64 x (.lit 32))) (.lit 0))
    (.bin .shl .W64 x (.lit 32)) (.lit 513)

/-- `w60` from directive 60 with RSP alone (as `w38b`). -/
def S60b : SState := ((init [288, 40] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.load 0 24 8) 1 0

/-- The exit's pops. -/
def pops : List (Reg64 × Nat) := [(.rbx, 232), (.r12, 240), (.r13, 248), (.r14, 256), (.r15, 264), (.rbp, 272)]

end

end X86.Pilot.ToBytesWalksA
