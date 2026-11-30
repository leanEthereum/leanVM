module

public import X86.Pilot.DropCoord
public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Ptr_drop_glue_592b49e8
public meta import X86.Code.F.Ptr_drop_glue_592b49e8
public meta import X86.Sym

/-!
# The drop glue of `GPow`: the model and the walks

`cpu::hints::GPow` holds three vectors (capacity at 0, 24, 56; pointer at 8, 32, 64) and an `Option<Box<T>>` at 88
whose `T` starts with a vector. Its drop glue frees each nonzero capacity's buffer, then, the box nonnull, the inner
vector's buffer and the box (a tail jump to `free`). Region 0 is `self` (96 bytes), region 1 the frame (24 bytes from
16 below the return address: `free`'s return address, the push of RBX, the return address), region 2 the box's first
16 bytes. Cuts: after each `free` (7, 12, 25), after the third vector (17), the box nonnull (21).
-/

namespace X86.Pilot.DropGPow

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DropKit X86.Code.F.Ptr_drop_glue_592b49e8

@[expose] public section

def cuts : List Nat := [7, 12, 17, 21, 25]

def eS : SState := init [96, 24] [(.rdi, .ptr 0 0), (.rsp, .ptr 1 16)]
def bS : SState := init [96, 24] [(.rsp, .ptr 1 8), (.rbx, .ptr 0 0)]
def xS : SState := init [96, 24, 16] [(.rsp, .ptr 1 8), (.rbx, .ptr 2 0)]

sym_walk wE := run code jumps cuts 0 eS
sym_walk w7 := run code jumps cuts 7 bS
sym_walk w12 := run code jumps cuts 12 bS
sym_walk w17 := run code jumps cuts 17 bS
sym_walk w21 := run code jumps cuts 21 xS
sym_walk w25 := run code jumps cuts 25 xS

def kept5 : List Reg64 := [.rbp, .r12, .r13, .r14, .r15]

/-- RSP at `o` in region 1, the other callee-saved registers untouched. -/
def ptOk (S : SState) (o : Nat) : Bool :=
  S.reg .rsp == some (.ptr 1 (o : Int)) && kept5.all fun q => S.reg q == some (.reg q)

theorem wE_ok : (ptOk wE.S0 8 && ptOk wE.S1 0 && wE.S0.reg .rbx == some (.ptr 0 0) &&
    wE.S1.reg .rbx == some (.ptr 0 0) && wE.S1.reg .rdi == some (.load 0 8 8) &&
    loadSym wE.S0.mem 1 8 8 == .reg .rbx && loadSym wE.S1.mem 1 8 8 == .reg .rbx &&
    writesWithin wE.S0 [(1, 0, 16)] && writesWithin wE.S1 [(1, 0, 16)] &&
    wE.S0.regions == [96, 24] && wE.S1.regions == [96, 24]) = true := by decide +kernel

/-- A walk from a point to a cut or a call to `free` on the vector at `p`. -/
def vecOk (S0 S1 : SState) (p : Nat) : Bool :=
  ptOk S0 8 && ptOk S1 0 && S0.reg .rbx == some (.ptr 0 0) && S1.reg .rbx == some (.ptr 0 0) &&
    S1.reg .rdi == some (.load 0 p 8) && S0.mem == [] && writesWithin S1 [(1, 0, 8)]

theorem w7_ok : vecOk w7.S0 w7.S1 32 = true := by decide +kernel
theorem w12_ok : vecOk w12.S0 w12.S1 64 = true := by decide +kernel

theorem w17_ok : (w17.S0.reg .rsp == some (.ptr 1 24) && popsOk w17.S0 1 [(.rbx, 8)] && w17.S0.mem == [] &&
    ptOk w17.S1 8 && w17.S1.reg .rbx == some (.load 0 88 8) && w17.S1.mem == []) = true := by decide +kernel

theorem w21_ok : (ptOk w21.S0 8 && ptOk w21.S1 0 && w21.S0.reg .rbx == some (.ptr 2 0) &&
    w21.S1.reg .rbx == some (.ptr 2 0) && w21.S1.reg .rdi == some (.load 2 8 8) && w21.S0.mem == [] &&
    writesWithin w21.S1 [(1, 0, 8)]) = true := by decide +kernel

theorem w25_ok : (w25.S0.reg .rsp == some (.ptr 1 16) && w25.S0.reg .rdi == some (.ptr 2 0) &&
    popsOk w25.S0 1 [(.rbx, 8)] && w25.S0.mem == []) = true := by decide +kernel

/-! ## The model -/

section
variable [AllocModel]

def selfOf (m : MachineData) : BitVec 64 := reg m .rdi
def wOf (m : MachineData) (o : Nat) : BitVec 64 := word m.dmem (selfOf m + BitVec.ofNat 64 o)
def boxOf (m : MachineData) : BitVec 64 := wOf m 88
def bw (m : MachineData) (o : Nat) : BitVec 64 := word m.dmem (boxOf m + BitVec.ofNat 64 o)
def sz (m : MachineData) (p : BitVec 64) : Nat := (live m.dmem p).getD 0

/-- A vector's block, if its capacity is nonzero. -/
def vb (m : MachineData) (c p : BitVec 64) : List (BitVec 64 × Nat) := if c = 0 then [] else [(p, sz m p)]

/-- The box's blocks: its vector's, then the box's. -/
def boxB (m : MachineData) : List (BitVec 64 × Nat) :=
  if boxOf m = 0 then [] else vb m (bw m 0) (bw m 8) ++ [(boxOf m, sz m (boxOf m))]

def blocks (m : MachineData) : List (BitVec 64 × Nat) :=
  vb m (wOf m 0) (wOf m 8) ++ vb m (wOf m 24) (wOf m 32) ++ vb m (wOf m 56) (wOf m 64) ++ boxB m

/-- The stack: `free`'s, below the push and its return address. -/
def K : Nat := stack + 16
def W (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 K
/-- Region 1's base. -/
def F (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 16

def OwnB (m : MachineData) (b : BitVec 64 × Nat) : Prop :=
  b.1 ≠ 0 ∧ live m.dmem b.1 = some b.2 ∧ Mapped m.dmem b.1 b.2 ∧ NoWrap b.1 b.2 ∧ Apart b.1 b.2 base size ∧
    Apart b.1 b.2 (W m) (K + 8) ∧ Apart b.1 b.2 (selfOf m) 96

/-- The precondition: `self` and the stack data memory, not wrapping, apart from each other and the registry; DF
clear; every block owned, the blocks distinct and apart; a nonnull box of at least 16 bytes. -/
structure Pre (m : MachineData) : Prop where
  sMap : Mapped m.dmem (selfOf m) 96
  sNw : NoWrap (selfOf m) 96
  sp : K ≤ (rspOf m).toNat
  wMap : Mapped m.dmem (W m) (K + 8)
  wNw : NoWrap (W m) (K + 8)
  wG : Apart (W m) (K + 8) base size
  sW : Apart (selfOf m) 96 (W m) (K + 8)
  sG : Apart (selfOf m) 96 base size
  df : m.df = false
  own : ∀ b ∈ blocks m, OwnB m b
  dist : (blocks m).Pairwise fun b b' => b.1 ≠ b'.1 ∧ Apart b.1 b.2 b'.1 b'.2
  box : boxOf m ≠ 0 → 16 ≤ sz m (boxOf m)

/-- The postcondition: every block freed, the stack the only other change, the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  Eff m m' (blocks m) (W m) K ∧ ∀ r, calleeSaved r = true → reg m' r = reg m r

end

end

end X86.Pilot.DropGPow
