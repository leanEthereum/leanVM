module

public import X86.Pilot.ZeroedKit
public import X86.Pilot.FromElemU64
public import X86.Pilot.FromElemUsize
public import X86.Pilot.MsoWalks
public import X86.Cfg.Tac

/-!
# `multilinear::stack_offsets`: the model and the contract

`stack_offsets(sizes)` (`crates/verifier/src/multilinear.rs`): `offsets = vec![0; n]`, `total = 0`; for each `size`
from the largest down to 0, each index whose size is `size`, in order, gets `total`, and `total += 1 << size`
(wrapping, the shift taken mod 64, as the release build); then `(offsets, log2_ceil(total))`. The model folds the
same loops (`maxTo`, `pass`, `levels`). The points: `Fix` (what holds from the return of `vec![0; n]` on), `MH` the
maximum's loop, `IH` the passes' head (44) and the scan's body (47) at level `kk` (counted from the largest), index `j`.
-/

namespace X86.Pilot.Mso

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ZeroedKit

@[expose] public section

/-- `1 << lv`, the shift taken mod 64. -/
def pow2 (lv : BitVec 64) : BitVec 64 := 1#64 <<< (lv.toNat % 64)

/-- The largest of `s 0, ..., s (j - 1)` (unsigned), 0 for `j = 0`. -/
def maxTo (s : Nat → BitVec 64) : Nat → BitVec 64
  | 0 => 0
  | j + 1 => if (s j).toNat < (maxTo s j).toNat then maxTo s j else s j

/-- The offsets so far and `total`. -/
structure OSt where
  offs : Nat → BitVec 64
  tot : BitVec 64

/-- Index `j` at level `lv`. -/
def stepJ (s : Nat → BitVec 64) (lv : BitVec 64) (a : OSt) (j : Nat) : OSt :=
  if s j = lv then ⟨fun t => if t = j then a.tot else a.offs t, a.tot + pow2 lv⟩ else a

/-- Indices `0..j` at level `lv`. -/
def pass (s : Nat → BitVec 64) (lv : BitVec 64) (a : OSt) : Nat → OSt
  | 0 => a
  | j + 1 => stepJ s lv (pass s lv a j) j

/-- The first `kk` levels from `mx` down, each over the `n` indices. -/
def levels (s : Nat → BitVec 64) (n mx : Nat) : Nat → OSt
  | 0 => ⟨fun _ => 0, 0⟩
  | kk + 1 => pass s (BitVec.ofNat 64 (mx - kk)) (levels s n mx kk) n

/-- The largest size as a number. -/
def mxN (s : Nat → BitVec 64) (n : Nat) : Nat := (maxTo s n).toNat

/-- `stack_offsets` on the `n` sizes `s`: the offsets (at indices below `n`) and `total`. -/
def stackOffsets (s : Nat → BitVec 64) (n : Nat) : OSt := levels s n (mxN s n) (mxN s n + 1)

/-- `value.saturating_sub(1)`. -/
def satSub1 (t : BitVec 64) : BitVec 64 := if t.toNat < 1 then 0 else t - 1

/-- `log2_ceil(value)`: `64 - value.saturating_sub(1).leading_zeros()`. -/
def log2Ceil (t : BitVec 64) : BitVec 64 := BitVec.ofNat 64 64 - (satSub1 t).clz

theorem shiftCount_W64 (y : BitVec 64) : shiftCount .W64 y = y.toNat % 64 := by
  simp only [shiftCount, shiftMask, low, Width.bits, BitVec.toNat_setWidth]
  rw [show (0x3f : Nat) = 2 ^ 6 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by decide)]

theorem shl_one (y : BitVec 64) : BinOp.apply .shl .W64 1#64 y = pow2 y := by
  simp only [BinOp.apply, low_W64, ext_W64, shiftCount_W64]
  rfl

section
variable [AllocModel]

def outOf (m : MachineData) : BitVec 64 := reg m .rdi
def szP (m : MachineData) : BitVec 64 := reg m .rsi
def nOf (m : MachineData) : Nat := (reg m .rdx).toNat
/-- `sizes[j]` at the entry. -/
def sOf (m : MachineData) (j : Nat) : BitVec 64 := word m.dmem (szP m + BitVec.ofNat 64 (8 * j))
def mxOf (m : MachineData) : Nat := mxN (sOf m) (nOf m)
/-- Level `kk`'s size. -/
def lvOf (m : MachineData) (kk : Nat) : BitVec 64 := BitVec.ofNat 64 (mxOf m - kk)
/-- The state at level `kk`, index `j`. -/
def cur (m : MachineData) (kk j : Nat) : OSt := pass (sOf m) (lvOf m kk) (levels (sOf m) (nOf m) (mxOf m) kk) j
/-- The frame: the callee's return address, `offsets`' header, four pushes, the return address. -/
def F (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 64
/-- The offsets' buffer, as `out` holds it at the return. -/
def blk (m m' : MachineData) : BitVec 64 := word m'.dmem (outOf m + BitVec.ofNat 64 8)

/-- The caller's words: the pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(32, reg m .rbx), (40, reg m .r12), (48, reg m .r14), (56, reg m .r15), (64, word m.dmem (rspOf m))]

/-- What may change before the return: the buffer `q`, the registry, the stack below the return address. -/
def Chg (m : MachineData) (q a : BitVec 64) : Prop :=
  InRange q (8 * nOf m) a ∨ InRange base size a ∨ InRange (WZ 96 m) (stack + 128) a ∨ InRange (ZZ 96 m) 40 a

/-- The precondition: the stack `vec![0; n]` and the frame use (`ZStk 96`); `8 n` at most `isize::MAX - 7` (a
slice's bound); `out`'s 32 bytes data memory, not wrapping, apart from the stack and the registry; the sizes data
memory, apart from the stack, the registry and `out`. -/
structure Pre (m : MachineData) : Prop where
  stk : ZStk 96 m
  n8 : 8 * nOf m ≤ 9223372036854775800
  oMap : Mapped m.dmem (outOf m) 32
  oNw : NoWrap (outOf m) 32
  oW : Apart (outOf m) 32 (WZ 96 m) (stack + 136)
  oZ : Apart (outOf m) 32 (ZZ 96 m) 48
  oG : Apart (outOf m) 32 base size
  sMap : Mapped m.dmem (szP m) (8 * nOf m)
  sNw : NoWrap (szP m) (8 * nOf m)
  sW : nOf m ≠ 0 → Apart (szP m) (8 * nOf m) (WZ 96 m) (stack + 136)
  sZ : nOf m ≠ 0 → Apart (szP m) (8 * nOf m) (ZZ 96 m) 48
  sG : nOf m ≠ 0 → Apart (szP m) (8 * nOf m) base size
  sO : nOf m ≠ 0 → Apart (szP m) (8 * nOf m) (outOf m) 32

/-- The block `q` of `offsets`: dangling (8) for `n = 0`, else fresh, aligned, in the registry. -/
def BlkOk (m : MachineData) (q : BitVec 64) (d : DataMem) : Prop :=
  (nOf m = 0 → q = BitVec.ofNat 64 8) ∧
    (nOf m ≠ 0 → q ≠ 0 ∧ q.toNat % 8 = 0 ∧ Fresh m.dmem d q (8 * nOf m) ∧ Adds m.dmem d q (8 * nOf m))

/-- The postcondition: `out` is `(Vec { cap: n, ptr, len: n }, log2_ceil(total))`, `ptr` the block (`BlkOk`) whose
word `j` is `offsets[j]` of `stack_offsets(sizes)`; every byte outside `out`, the block, the registry and the stack
below the return address as it was; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  word m'.dmem (outOf m) = reg m .rdx ∧ word m'.dmem (outOf m + BitVec.ofNat 64 16) = reg m .rdx ∧
    word m'.dmem (outOf m + BitVec.ofNat 64 24) = log2Ceil (stackOffsets (sOf m) (nOf m)).tot ∧
    BlkOk m (blk m m') m'.dmem ∧
    (∀ j < nOf m, word m'.dmem (blk m m' + BitVec.ofNat 64 (8 * j)) = (stackOffsets (sOf m) (nOf m)).offs j) ∧
    SameOutside m.dmem m'.dmem (fun a => InRange (outOf m) 32 a ∨ Chg m (blk m m') a) ∧ Saved m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- From `vec![0; n]`'s return on: the frame, `offsets`' header, the block, what has changed. -/
structure Fix (m : MachineData) (q : BitVec 64) (d : MachineData) : Prop where
  rsp : rspOf d = F m + BitVec.ofNat 64 8
  rbx : reg d .rbx = outOf m
  r14 : reg d .r14 = szP m
  cs : ∀ r ∈ [Reg64.rbp, .r13], reg d r = reg m r
  cf : CallFrame m (F m) (ws m) d
  w8 : word d.dmem (F m + BitVec.ofNat 64 8) = reg m .rdx
  w16 : word d.dmem (F m + BitVec.ofNat 64 16) = q
  w24 : word d.dmem (F m + BitVec.ofNat 64 24) = reg m .rdx
  blk : BlkOk m q d.dmem
  frame : SameOutside m.dmem d.dmem (Chg m q)

variable [XHostV]

/-- The maximum's loop head (21): `max(sizes[0..=i])` in RAX. -/
structure MH (k : Nat) (m : MachineData) (q : BitVec 64) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 21)
  lt : i + 1 < nOf m
  fix : Fix m q st.data
  rax : reg st.data .rax = maxTo (sOf m) (i + 1)
  rcx : reg st.data .rcx = BitVec.ofNat 64 (nOf m - 1)
  rdx : reg st.data .rdx = BitVec.ofNat 64 i
  r15 : reg st.data .r15 = reg m .rdx
  zero : ∀ t < nOf m, word st.data.dmem (q + BitVec.ofNat 64 (8 * t)) = 0

/-- The passes' head (`i = 44`) or the scan's body (`i = 47`), level `kk`, index `j`. -/
structure IH (k : Nat) (m : MachineData) (q : BitVec 64) (kk j i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + i)
  kle : kk ≤ mxOf m
  jn : j ≤ nOf m
  fix : Fix m q st.data
  rax : reg st.data .rax = lvOf m kk
  rcx : reg st.data .rcx = (cur m kk j).tot
  rdx : reg st.data .rdx = szP m + BitVec.ofNat 64 (8 * nOf m)
  rsi : reg st.data .rsi = q
  rdi : reg st.data .rdi = reg m .rdx
  r8 : reg st.data .r8 = 1#64
  r9 : reg st.data .r9 = pow2 (lvOf m kk)
  r10 : reg st.data .r10 = BitVec.ofNat 64 j
  r12 : reg st.data .r12 = szP m + BitVec.ofNat 64 (8 * j)
  offs : ∀ t < nOf m, word st.data.dmem (q + BitVec.ofNat 64 (8 * t)) = (cur m kk j).offs t

end

/-- The stack's numbers. -/
theorem nums [AllocModel] {m : MachineData} (h : Pre m) :
    (WZ 96 m).toNat = (rspOf m).toNat - (stack + 128) ∧ (ZZ 96 m).toNat = (rspOf m).toNat - 168 ∧
      (F m).toNat = (rspOf m).toNat - 64 ∧ stack + 128 ≤ (rspOf m).toNat ∧ 168 ≤ (rspOf m).toNat ∧
      (rspOf m).toNat + 8 ≤ 2 ^ 64 ∧ (rspOf m).toNat % 16 = 8 := by
  have hs := h.stk
  obtain ⟨hW, -, hZ⟩ := hs.nat
  have h1 := hs.sp
  have h2 := hs.zLo
  have w0 := hs.wNw
  unfold NoWrap at w0
  refine ⟨by omega, by omega, toNat_below (by omega), by omega, by omega, by omega, hs.al⟩

end

end X86.Pilot.Mso
