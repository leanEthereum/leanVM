module

public import X86.Pilot.Dlog
public import X86.Pilot.GPowNoteDefs
public import X86.Pilot.GPowNoteCrs
public import X86.Pilot.GPowNoteShort
public import X86.Pilot.GPowNoteTail
public import X86.Pilot.LogBelowWalks

/-!
# `cpu::hints::GPow::log_below`: the contract

`log_below(&mut self, x, bound) -> Option<u32>` (`crates/stable_prover/lean_vm_core/src/cpu/hints.rs`): RDI the
`GPow` at `s` (`GPowX`), RSI `x`, RDX `bound`. `index.get(x)` (`WordMap::get`); on a hit `k`, `Some(k)` if
`k < bound`. Else `resolve`: up to 64 turns of `coarse.get(y)` then `y = div_by_g(y)`, a hit `k` at turn `j` giving
`k + j`; else `dlog(x, log2_ceil(bound))`. A result `k < bound` is announced (`note(k)`) and returned. The model:
`resM` (the result) and `notedM` (what `note` was called with). The frame `FL` (112 below the entry RSP): the
callees' return slot, `bound` at 8, `x` at 16, `dlog`'s result at 24, the pushes from 64, the return address at 112.
The window `WL`: `note`'s and `dlog`'s stacks below the frame, the frame, the return address.
-/

namespace X86.Pilot.LogBelow

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.GPowX X86.Pilot.ExtKit

@[expose] public section

/-! ## The model -/

/-- `div_by_g`: a shift, the reduction folded back on an odd value. -/
def divByG (y : BitVec 64) : BitVec 64 :=
  if y &&& 1 = 0 then y >>> 1 else (y >>> 1) ^^^ BitVec.ofNat 64 0x800000000000000D

/-- `WordMap::get` on a state: none on an empty table. -/
def getS (c : St) (key : BitVec 64) : Option (BitVec 64) := if c.2.1 = 0 then none else Dlog.getM c key

/-- `resolve` over the coarse map `c` from turn `j` at `y`, `f` turns more. -/
def resAt (c : St) : Nat → Nat → BitVec 64 → Option Nat
  | 0, _, _ => none
  | f + 1, j, y =>
    match getS c y with
    | some v => some (v.toNat + j)
    | none => resAt c f (j + 1) (divByG y)

/-- `log2_ceil(bound)` as the binary computes it: 0 below 2, else `64 - (bound - 1).leading_zeros()` as a `u32`. -/
def nbM (b : BitVec 64) : Nat :=
  if b.toNat < 2 then 0
  else (Dlog.trunc32 (BinOp.apply .sub .W32 (BitVec.ofNat 64 64) (UnOp.apply .lzcnt .W64 (b - 1)))).toNat

/-- `dlog`'s result as a `usize`. -/
def dlogK (r : Option (Nat × BitVec 64)) : Option Nat :=
  r.map fun p => ((BitVec.ofNat 64 p.1 <<< 17) ||| p.2).toNat

/-- `resolve`, else `dlog`. -/
def candM (c : St) (x b : BitVec 64) : Option Nat :=
  match resAt c 64 0 x with
  | some K => some K
  | none => dlogK (Dlog.dlogM x (nbM b))

def xL (m : MachineData) : BitVec 64 := reg m .rsi
def bndL (m : MachineData) : BitVec 64 := reg m .rdx
/-- The index map's state. -/
def siOf (m : MachineData) : St := stOf m.dmem (selfOf m + BitVec.ofNat 64 24)
/-- The coarse map's state. -/
def scOf (m : MachineData) : St := stOf m.dmem (selfOf m + BitVec.ofNat 64 56)

/-- What `note` is called with, if anything. -/
def notedM (m : MachineData) : Option Nat :=
  match getS (siOf m) (xL m) with
  | some _ => none
  | none =>
    match candM (scOf m) (xL m) (bndL m) with
    | some K => if K < (bndL m).toNat then some K else none
    | none => none

/-- The result. -/
def resM (m : MachineData) : Option Nat :=
  match getS (siOf m) (xL m) with
  | some v => if v.toNat < (bndL m).toNat then some v.toNat else none
  | none => notedM m

/-- The powers' length after. -/
def lenN (m : MachineData) : Nat :=
  match notedM m with
  | some K => max (lenW m.dmem (selfOf m)) (K + 1)
  | none => lenW m.dmem (selfOf m)

/-- The coarse map's turns after. -/
def cntN (m : MachineData) : Nat :=
  match notedM m with
  | some K => K + 1 - lenW m.dmem (selfOf m)
  | none => 0

/-- The index map after. -/
def idxN (m : MachineData) : St :=
  match notedM m with
  | some K => stepM (siOf m) (powM (pw m.dmem (selfOf m)) (lenW m.dmem (selfOf m)) K) (BitVec.ofNat 64 K)
  | none => siOf m

/-! ## Places -/

/-- The frame. -/
def FL (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 112

/-- The caller's words: the pushes and the return address. -/
def wsL (m : MachineData) : List (Nat × BitVec 64) :=
  [(64, reg m .rbx), (72, reg m .r12), (80, reg m .r13), (88, reg m .r14), (96, reg m .r15), (104, reg m .rbp),
    (112, word m.dmem (rspOf m))]

/-- With `bound` and `x` saved. -/
def wsB (m : MachineData) : List (Nat × BitVec 64) := wsL m ++ [(8, bndL m), (16, xL m)]

section
variable [AllocModel]

/-- The window. -/
def WL (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 (stack + 424)

/-- A box at `B` for the `GPow` of `m`: `BabyOk`, it and its table apart from the window, the `GPow`'s 96 bytes and
its three blocks. -/
structure BoxOk (m : MachineData) (d : DataMem) (B : BitVec 64) : Prop where
  ok : Dlog.BabyOk d B
  w : Dlog.Away d B (WL m) (stack + 432)
  s : Dlog.Away d B (selfOf m) 96
  p : Dlog.Away d B (ptrW m.dmem (selfOf m)) (capW m.dmem (selfOf m) * 8)
  i : mN m.dmem (selfOf m + BitVec.ofNat 64 24) ≠ 0 →
    Dlog.Away d B (mP m.dmem (selfOf m + BitVec.ofNat 64 24)) (24 * mN m.dmem (selfOf m + BitVec.ofNat 64 24))
  c : mN m.dmem (selfOf m + BitVec.ofNat 64 56) ≠ 0 →
    Dlog.Away d B (mP m.dmem (selfOf m + BitVec.ofNat 64 56)) (24 * mN m.dmem (selfOf m + BitVec.ofNat 64 56))

section
variable [XHostV]

/-- The precondition: the window data memory, not wrapping, apart from the registry; RSP `8 mod 16`; DF clear; a
`GPowOk` apart from the window and from the box word; its 96 bytes data memory, not wrapping, apart from the registry
and the window; `bound ≤ 2^30`; the maps' lengths below `2^36` and `2^37` and below their sizes, a nonempty map's
size at least 2; `inv`'s table
(`F64Inv.T`) data memory, not wrapping, apart from the registry, the window and the `GPow`; a box, if any, `BoxOk`. -/
structure Pre (m : MachineData) : Prop where
  sp : stack + 424 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  wMap : Mapped m.dmem (WL m) (stack + 432)
  wNw : NoWrap (WL m) (stack + 432)
  wG : Apart (WL m) (stack + 432) base size
  df : m.df = false
  gp : GPowOk m.dmem (selfOf m)
  aw : Away m.dmem (selfOf m) (WL m) (stack + 432)
  a88 : Away m.dmem (selfOf m) (selfOf m + BitVec.ofNat 64 88) 8
  sMap : Mapped m.dmem (selfOf m) 96
  sNw : NoWrap (selfOf m) 96
  sG : Apart (selfOf m) 96 base size
  sW : Apart (selfOf m) 96 (WL m) (stack + 432)
  bnd : (bndL m).toNat ≤ 2 ^ 30
  cl : mL m.dmem (selfOf m + BitVec.ofNat 64 56) < 2 ^ 36
  il : mL m.dmem (selfOf m + BitVec.ofNat 64 24) < 2 ^ 37
  cH : mN m.dmem (selfOf m + BitVec.ofNat 64 56) ≠ 0 → 2 ≤ mN m.dmem (selfOf m + BitVec.ofNat 64 56) ∧
    mL m.dmem (selfOf m + BitVec.ofNat 64 56) < mN m.dmem (selfOf m + BitVec.ofNat 64 56)
  iH : mN m.dmem (selfOf m + BitVec.ofNat 64 24) ≠ 0 → 2 ≤ mN m.dmem (selfOf m + BitVec.ofNat 64 24) ∧
    mL m.dmem (selfOf m + BitVec.ofNat 64 24) < mN m.dmem (selfOf m + BitVec.ofNat 64 24)
  tAt : BytesAt m.dmem F64Inv.T F64Inv.stepBytes
  tNw : NoWrap F64Inv.T 128
  tG : Apart F64Inv.T 128 base size
  tW : Apart F64Inv.T 128 (WL m) (stack + 432)
  tS : Apart F64Inv.T 128 (selfOf m) 96
  box : Dlog.boxOf m.dmem (selfOf m) ≠ 0 → BoxOk m m.dmem (Dlog.boxOf m.dmem (selfOf m))

/-- The memory between the entry and `note`: changed only in the box word, the window, the registry and bytes that
were not data memory; data memory and its registry entries kept; a box `BoxOk`, the old one if any, else new. -/
structure Mid (m : MachineData) (d : DataMem) : Prop where
  so : SameOutside m.dmem d fun q => InRange (selfOf m + BitVec.ofNat 64 88) 8 q ∨
    InRange (WL m) (stack + 424) q ∨ InRange base size q ∨ m.dmem.get? q = none
  kp : Kept m.dmem d
  lv : ∀ q, (m.dmem.get? q).isSome → live d q = live m.dmem q
  bk : Dlog.boxOf m.dmem (selfOf m) ≠ 0 → Dlog.boxOf d (selfOf m) = Dlog.boxOf m.dmem (selfOf m)
  bOk : Dlog.boxOf d (selfOf m) ≠ 0 → BoxOk m d (Dlog.boxOf d (selfOf m))
  bNew : Dlog.boxOf m.dmem (selfOf m) = 0 → Dlog.boxOf d (selfOf m) ≠ 0 →
    Dlog.NewIn m.dmem (Dlog.boxOf d (selfOf m)) 40 ∧
    Dlog.NewIn m.dmem (mP d (Dlog.boxOf d (selfOf m))) (24 * mN d (Dlog.boxOf d (selfOf m)))

end

/-- What `log_below` keeps from `d0`: every byte outside `note`'s changes (`GPowN.ChgN`) and the box word; data
memory outside `note`'s freed blocks, and its registry entries. -/
structure GlL (d0 : DataMem) (s W : BitVec 64) (nW : Nat) (d : DataMem) : Prop where
  so : SameOutside d0 d fun q => GPowN.ChgN d0 s W nW q ∨ InRange (s + BitVec.ofNat 64 88) 8 q
  mp : ∀ q, ¬GPowN.FrN d0 s q → (d0.get? q).isSome → (d.get? q).isSome
  lv : ∀ q, ¬GPowN.FrN d0 s q → (d0.get? q).isSome → live d q = live d0 q

/-- The memory at the exit: a `GPowOk`, the powers, the maps as after `note(notedM)` (nothing if none); the three
blocks made of freed and fresh bytes; `GlL`; a box `BabyOk`, the old one if any, else new. -/
structure MemPost (m : MachineData) (d : DataMem) : Prop where
  gp : GPowOk d (selfOf m)
  len : lenW d (selfOf m) = lenN m
  pv : ∀ j < lenN m, pw d (selfOf m) j = powM (pw m.dmem (selfOf m)) (lenW m.dmem (selfOf m)) j
  crs : MapIs d (selfOf m + BitVec.ofNat 64 56)
    (crsM (scOf m) (pw m.dmem (selfOf m)) (lenW m.dmem (selfOf m)) (cntN m))
  idx : MapIs d (selfOf m + BitVec.ofNat 64 24) (idxN m)
  nP : GPowN.NewInN m.dmem (selfOf m) (ptrW d (selfOf m)) (capW d (selfOf m) * 8)
  nC : GPowN.NewInN m.dmem (selfOf m) (mP d (selfOf m + BitVec.ofNat 64 56))
    (24 * mN d (selfOf m + BitVec.ofNat 64 56))
  nI : GPowN.NewInN m.dmem (selfOf m) (mP d (selfOf m + BitVec.ofNat 64 24))
    (24 * mN d (selfOf m + BitVec.ofNat 64 24))
  gl : GlL m.dmem (selfOf m) (WL m) (stack + 424) d
  bk : Dlog.boxOf m.dmem (selfOf m) ≠ 0 → Dlog.boxOf d (selfOf m) = Dlog.boxOf m.dmem (selfOf m)
  bOk : Dlog.boxOf d (selfOf m) ≠ 0 → Dlog.BabyOk d (Dlog.boxOf d (selfOf m))
  bNew : Dlog.boxOf m.dmem (selfOf m) = 0 → Dlog.boxOf d (selfOf m) ≠ 0 →
    Dlog.NewIn m.dmem (Dlog.boxOf d (selfOf m)) 40 ∧
    Dlog.NewIn m.dmem (mP d (Dlog.boxOf d (selfOf m))) (24 * mN d (Dlog.boxOf d (selfOf m)))

section
variable [XHostV]

/-- The postcondition: EAX the result's tag, EDX its value; `MemPost`; the callee-saved registers and DF kept. -/
def Post (m m' : MachineData) : Prop :=
  reg m' .rax = (if (resM m).isSome then 1 else 0) ∧ (∀ K, resM m = some K → reg m' .rdx = BitVec.ofNat 64 K) ∧
    MemPost m m'.dmem ∧ (∀ r, calleeSaved r = true → reg m' r = reg m r) ∧ m'.df = m.df

/-- The return's postcondition. -/
def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

end

end

/-! ## Places as numbers -/

/-- The places as numbers. -/
structure Geo [AllocModel] (m : MachineData) : Prop where
  f : (FL m).toNat = (rspOf m).toNat - 112
  w : (WL m).toNat = (rspOf m).toNat - (stack + 424)
  lo : stack + 424 ≤ (rspOf m).toNat
  top : (rspOf m).toNat + 8 ≤ 2 ^ 64

theorem geo_of [AllocModel] {m : MachineData} (sp : stack + 424 ≤ (rspOf m).toNat)
    (wNw : NoWrap (WL m) (stack + 432)) : Geo m := by
  have hw : (WL m).toNat = (rspOf m).toNat - (stack + 424) := toNat_below (by omega)
  have hf : (FL m).toNat = (rspOf m).toNat - 112 := toNat_below (by omega)
  unfold NoWrap at wNw
  exact ⟨hf, hw, sp, by omega⟩

theorem FL_add (m : MachineData) : FL m + BitVec.ofNat 64 112 = rspOf m := below_add _ _

end

end X86.Pilot.LogBelow
