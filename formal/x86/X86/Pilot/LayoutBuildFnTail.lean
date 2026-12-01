module

public import X86.Pilot.LayoutBuildFnKit

/-!
# `cpu::layout::build`: after the slots' `malloc` (directive 761 to the `callq` at 780)

`At761`: back from `malloc(24 held)`, the block `T7` in RAX nonnull, owned and apart; `fnTail`: `wF1` (the null check
refuted, the slots' vector `(held, T7)` at 136, the closure at 264) to `At780`.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.LayoutBuildFnWalks X86.Cfg
open X86.Code.F.Layout_build_449cb0cf (code jumps)

@[expose] public section

/-- The words the shape and the inputs leave in the frame (392 to 448). -/
def LW (m : MachineData) (B : Bufs) : List (Nat × BitVec 64) :=
  [(392, BitVec.ofNat 64 (nLog (nrows m))), (400, 12#64), (408, 2#64), (432, 0#64), (440, B.I),
    (448, BitVec.ofNat 64 (nrows m))]

section
variable [AllocModel] [XHostV]

/-- **Back from the slots' `malloc`** (directive 761). -/
structure At761 (D : Nat) (V : Vals) (k : Nat) (m : MachineData) (B : Bufs) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 761)
  rsp : rspOf st.data = F m
  rax : reg st.data .rax ≠ 0
  rbx : reg st.data .rbx = BitVec.ofNat 64 (nHeld m)
  rbp : reg st.data .rbp = BitVec.ofNat 64 (slots * steps m)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (2 ^ nLog (nrows m))
  r13 : reg st.data .r13 = wptr m B 4
  r15 : reg st.data .r15 = BitVec.ofNat 64 (nLog (nrows m))
  fw : WordsAt st.data.dmem (F m) (fws m B ++ LW m B)
  keep : st.data.dmem.get? (F m + BitVec.ofNat 64 240) = some 0
  cols : ColsP (fun c => c < 4 ∨ DoneB 6 c) V m st.data.dmem B
  bd : BodyF D V m B st.data
  t7 : Own m st.data.dmem (reg st.data .rax) (24 * nHeld m)
  t7d : Disj (B.listF m ++ [(reg st.data .rax, 24 * nHeld m)])

end

end

end X86.Pilot.LayoutBuild
