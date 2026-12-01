module

public import X86.Pilot.LayoutBuildDefs
public import X86.Model.Keccak
public import X86.Spec.CallFrame
public import X86.Code.F.Layout_build_449cb0cf

/-!
# `cpu::layout::build`: the frame and the first phase's cuts

The frame's base `F m` is RSP inside the body, 744 below the entry RSP; the pushes lie at 696 to 736, the return
address at 744 (`ws`). What every cut keeps (`Keep`): every byte outside the window, the registry and the bytes
fresh at the entry as it was (the result is written only at the end), the registry's entries at the entry's data
bytes. A temporary buffer (`Own`): dangling (8) when empty, else live, fresh at the entry, not wrapping, apart from
the registry.

The first phase (`g_powers`, then `q = vec![0; committed_len]`), one cut after each call's merge point:

- `At6` (block 6, `.LLayout_build_449cb0cf_4`): `g_powers`' buffer from `malloc` (or the dangling 8), before `dispatch`;
- `At7` (block 7): its words `g_pow(i)`;
- `At13` (block 13, `.LLayout_build_449cb0cf_8`): `q`'s buffer from `__rust_alloc` (or 8), the fill value 0 at 432;
- `At14` (block 14): `q` zero.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Model.Keccak
open X86.Code.F.Layout_build_449cb0cf (code b6Offset b7Offset b13Offset b14Offset)

@[expose] public section

/-- The frame's base: RSP inside the body. -/
def F (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 744

/-- The caller's words: the pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(696, reg m .rbx), (704, reg m .r12), (712, reg m .r13), (720, reg m .r14), (728, reg m .r15),
    (736, reg m .rbp), (744, word m.dmem (rspOf m))]

/-- KECCAK row `x`'s output lane `j`: Keccak-f of its input lanes `V.inp x`. -/
def stOf (f : Nat → BitVec 64) : KeccakState := Vector.ofFn fun j => UInt64.ofBitVec (f j.val)

section
variable [AllocModel]

/-- **What every cut keeps**: the bytes outside the window, the registry and the fresh ones; the registry's entries
at the entry's data bytes. -/
structure Keep (D : Nat) (m : MachineData) (d : DataMem) : Prop where
  fr : SameOutside m.dmem d fun a =>
    InRange (W D m) (wN D) a ∨ InRange base size a ∨ m.dmem.get? a = none
  lv : ∀ q, (m.dmem.get? q).isSome → live d q = live m.dmem q

/-- **A temporary buffer** of `n` bytes at `p`. -/
def Own (m : MachineData) (d : DataMem) (p : BitVec 64) (n : Nat) : Prop :=
  (n = 0 → p = 8#64) ∧ (n ≠ 0 → p ≠ 0 ∧ live d p = some n ∧ Mapped d p n ∧ NoWrap p n ∧
    Apart p n base size ∧ ∀ i < n, m.dmem.get? (p + BitVec.ofNat 64 i) = none)

/-- Buffers pairwise apart, the empty ones aside. -/
def Disj (bs : List (BitVec 64 × Nat)) : Prop :=
  bs.Pairwise fun a b => a.2 ≠ 0 → b.2 ≠ 0 → Apart a.1 a.2 b.1 b.2

/-- The registry changed only at the buffers `ps`. -/
def LiveAt (m : MachineData) (d : DataMem) (ps : List (BitVec 64)) : Prop :=
  ∀ q, live d q ≠ live m.dmem q → q ∈ ps

/-! ## The first phase's cuts -/

variable [XHostV]

/-- `g_powers`' words below `i`. -/
def GpAt (m : MachineData) (d : DataMem) (G : BitVec 64) : Prop :=
  ∀ i < gpn m, word d (G + BitVec.ofNat 64 (8 * i)) = gp m i

/-- **Before `g_powers`' dispatch** (block 6): RAX the buffer `G`, RDI and RBX its length, R13 the layout, R14 the
execution, R15 the result; `cells` at 592, the program at 16. -/
structure At6 (D k : Nat) (m : MachineData) (G : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + b6Offset)
  rsp : rspOf st.data = F m
  rax : reg st.data .rax = G
  rdi : reg st.data .rdi = BitVec.ofNat 64 (gpn m)
  rbx : reg st.data .rbx = BitVec.ofNat 64 (gpn m)
  r13 : reg st.data .r13 = layP m
  r14 : reg st.data .r14 = execP m
  r15 : reg st.data .r15 = outOf m
  cf : CallFrame m (F m) (ws m) st.data
  fw : WordsAt st.data.dmem (F m) [(16, progP m), (592, BitVec.ofNat 64 (cells m))]
  gB : Own m st.data.dmem G (8 * gpn m)
  kp : Keep D m st.data.dmem
  lv : LiveAt m st.data.dmem [G]

/-- **`g_powers` done** (block 7): its buffer's words; `(cap, ptr)` at 368, 376; RBX its length; RBP the size
bound `isize::MAX - 7`. -/
structure At7 (D k : Nat) (m : MachineData) (G : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + b7Offset)
  rsp : rspOf st.data = F m
  rbx : reg st.data .rbx = BitVec.ofNat 64 (gpn m)
  rbp : reg st.data .rbp = 9223372036854775800#64
  r13 : reg st.data .r13 = layP m
  r14 : reg st.data .r14 = execP m
  r15 : reg st.data .r15 = outOf m
  cf : CallFrame m (F m) (ws m) st.data
  fw : WordsAt st.data.dmem (F m)
    [(16, progP m), (368, BitVec.ofNat 64 (gpn m)), (376, G), (592, BitVec.ofNat 64 (cells m))]
  gB : Own m st.data.dmem G (8 * gpn m)
  gV : GpAt m st.data.dmem G
  kp : Keep D m st.data.dmem
  lv : LiveAt m st.data.dmem [G]

/-- **Before `q`'s fill** (block 13): RBP `q`'s buffer `Q`, R12 its length; the fill value 0 at 432, `q`'s capacity
at 232, `g_powers`' length at 384. -/
structure At13 (D k : Nat) (m : MachineData) (G Q : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + b13Offset)
  rsp : rspOf st.data = F m
  rbp : reg st.data .rbp = Q
  r12 : reg st.data .r12 = BitVec.ofNat 64 (qn m)
  r13 : reg st.data .r13 = layP m
  r14 : reg st.data .r14 = execP m
  r15 : reg st.data .r15 = outOf m
  cf : CallFrame m (F m) (ws m) st.data
  fw : WordsAt st.data.dmem (F m)
    [(16, progP m), (232, BitVec.ofNat 64 (qn m)), (368, BitVec.ofNat 64 (gpn m)), (376, G),
      (384, BitVec.ofNat 64 (gpn m)), (432, 0#64), (592, BitVec.ofNat 64 (cells m))]
  gB : Own m st.data.dmem G (8 * gpn m)
  gV : GpAt m st.data.dmem G
  qB : Own m st.data.dmem Q (8 * qn m)
  dj : Disj [(G, 8 * gpn m), (Q, 8 * qn m)]
  kp : Keep D m st.data.dmem
  lv : LiveAt m st.data.dmem [G, Q]

/-- **`q` zero** (block 14): as `At13`, the execution also at 64, `q`'s words 0. -/
structure At14 (D k : Nat) (m : MachineData) (G Q : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + b14Offset)
  rsp : rspOf st.data = F m
  rbp : reg st.data .rbp = Q
  r12 : reg st.data .r12 = BitVec.ofNat 64 (qn m)
  r13 : reg st.data .r13 = layP m
  r15 : reg st.data .r15 = outOf m
  cf : CallFrame m (F m) (ws m) st.data
  fw : WordsAt st.data.dmem (F m)
    [(16, progP m), (64, execP m), (232, BitVec.ofNat 64 (qn m)), (368, BitVec.ofNat 64 (gpn m)), (376, G),
      (384, BitVec.ofNat 64 (gpn m)), (592, BitVec.ofNat 64 (cells m))]
  gB : Own m st.data.dmem G (8 * gpn m)
  gV : GpAt m st.data.dmem G
  qB : Own m st.data.dmem Q (8 * qn m)
  qZ : ∀ j < qn m, word st.data.dmem (Q + BitVec.ofNat 64 (8 * j)) = 0
  dj : Disj [(G, 8 * gpn m), (Q, 8 * qn m)]
  kp : Keep D m st.data.dmem
  lv : LiveAt m st.data.dmem [G, Q]

end

end

end X86.Pilot.LayoutBuild
