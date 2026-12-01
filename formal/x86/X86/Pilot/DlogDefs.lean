module

public import X86.Pilot.DlogModel
public import X86.Pilot.GetOrInsertNz
public import X86.Pilot.WordMapGet
public import X86.Pilot.MallocKit
public import X86.Cfg.Tac
public import X86.Cfg.Tac2Kit

/-!
# `cpu::hints::GPow::dlog`: the contract

`dlog(&mut self, x, nbits) -> Option<u128>`: RDI the result's slot (`sret`, 32 bytes: the tag word, a zero word, the
value's halves), RSI the `GPow` (its `baby: Option<Box<(WordMap, F64)>>` at 88), RDX `x`, ECX `nbits`. Without a
baby map it builds one on the stack (`get_or_insert(g^j, j)` for `j < 2^17`), inverts `g^(2^17)` (`F64::inv`), boxes
both (`malloc(40)`, a trap on null) and stores the box; then the giant steps (`WordMap::get`, an inline product). The
frame `F` (96 below the entry RSP): the callees' return slot, `sret` at 8, the baby map's header at 16 (`Vec { cap,
ptr, n }`, `len`), the pushes from 48, the return address at 96. The window `WD`: the callees' stacks and the frame.
A box (`BabyOk`): the map's header, the giant step at 32; its map the model's `babyM`.
-/

namespace X86.Pilot.Dlog

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.GetOrInsert X86.Pilot.GPowX X86.Cfg

@[expose] public section

def selfOf (m : MachineData) : BitVec 64 := reg m .rsi
/-- The result's slot. -/
def retP (m : MachineData) : BitVec 64 := reg m .rdi
def xOf (m : MachineData) : BitVec 64 := reg m .rdx
def trunc32 (x : BitVec 64) : BitVec 64 := UnOp.apply .trunc .W32 x
/-- `nbits`, a `u32`. -/
def nbOf (m : MachineData) : Nat := (trunc32 (reg m .rcx)).toNat
/-- The box word of the `GPow` at `s`. -/
def boxOf (d : DataMem) (s : BitVec 64) : BitVec 64 := word d (s + BitVec.ofNat 64 88)
/-- The frame. -/
def F (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 96
/-- The baby map's header. -/
def H (m : MachineData) : BitVec 64 := F m + BitVec.ofNat 64 16

/-- The caller's words: `sret`, the pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(8, reg m .rdi), (48, reg m .rbx), (56, reg m .r12), (64, reg m .r13), (72, reg m .r14), (80, reg m .r15),
    (88, reg m .rbp), (96, word m.dmem (rspOf m))]

/-- Bytes not data memory. -/
def NewIn (d : DataMem) (b : BitVec 64) (n : Nat) : Prop := ∀ i < n, d.get? (b + BitVec.ofNat 64 i) = none

/-- The result `Option<u128>` at `r`: `Some(a << 17 | j)` as the tag 1, a zero word, the value's halves. -/
def ResIs (d : DataMem) (r : BitVec 64) : Option (Nat × BitVec 64) → Prop
  | some (a, j) => word d r = 1 ∧ word d (r + BitVec.ofNat 64 8) = 0 ∧
    word d (r + BitVec.ofNat 64 16) = (BitVec.ofNat 64 a <<< 17) ||| j ∧
    word d (r + BitVec.ofNat 64 24) = BitVec.ofNat 64 a >>> 47
  | none => word d r = 0 ∧ word d (r + BitVec.ofNat 64 8) = 0

section
variable [AllocModel]

/-- The window: the callees' stacks, the frame, the return address. -/
def WD (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 (stack + 288)

/-- What `dlog` may change: `sret`, the box word, the window below the return address, the registry, and bytes that
were not data memory. -/
def Chg (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (retP m) 32 q ∨ InRange (selfOf m + BitVec.ofNat 64 88) 8 q ∨ InRange (WD m) (stack + 288) q ∨
    InRange base size q ∨ m.dmem.get? q = none

/-- What every point keeps of the entry: memory outside `Chg`, data memory, the registry's old entries. -/
structure Gl (m : MachineData) (d : DataMem) : Prop where
  so : SameOutside m.dmem d (Chg m)
  kp : Kept m.dmem d
  lv : ∀ q, (m.dmem.get? q).isSome → live d q = live m.dmem q

/-- **A box** at `B`: data memory, not wrapping, apart from the registry; the map at `B` (`MapOk`) the model's
`babyM`, its table apart from the box; the giant step at 32. -/
structure BabyOk (d : DataMem) (B : BitVec 64) : Prop where
  map : Mapped d B 40
  nw : NoWrap B 40
  bG : Apart B 40 base size
  ok : MapOk d B
  is : MapIs d B babyM
  tB : Apart (mP d B) (24 * mN d B) B 40
  giant : word d (B + BitVec.ofNat 64 32) = giantM

/-- A box and its table apart from a range. -/
structure Away (d : DataMem) (B a : BitVec 64) (n : Nat) : Prop where
  b : Apart B 40 a n
  t : Apart (mP d B) (24 * mN d B) a n

section
variable [XHostV]

/-- The precondition: the window data memory, not wrapping, apart from the registry; RSP `8 mod 16`; DF clear; the
`GPow` (96 bytes), `sret` and `inv`'s table (`F64Inv.T`) data memory, not wrapping, apart from the registry, the window
and each other; a box, if any, `BabyOk`, it and its table apart from the window and `sret`. -/
structure Pre (m : MachineData) : Prop where
  sp : stack + 288 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  wMap : Mapped m.dmem (WD m) (stack + 296)
  wNw : NoWrap (WD m) (stack + 296)
  wG : Apart (WD m) (stack + 296) base size
  df : m.df = false
  sMap : Mapped m.dmem (selfOf m) 96
  sNw : NoWrap (selfOf m) 96
  sG : Apart (selfOf m) 96 base size
  sW : Apart (selfOf m) 96 (WD m) (stack + 296)
  rMap : Mapped m.dmem (retP m) 32
  rNw : NoWrap (retP m) 32
  rG : Apart (retP m) 32 base size
  rW : Apart (retP m) 32 (WD m) (stack + 296)
  rS : Apart (retP m) 32 (selfOf m) 96
  tAt : BytesAt m.dmem F64Inv.T F64Inv.stepBytes
  tNw : NoWrap F64Inv.T 128
  tG : Apart F64Inv.T 128 base size
  tW : Apart F64Inv.T 128 (WD m) (stack + 296)
  tR : Apart F64Inv.T 128 (retP m) 32
  tS : Apart F64Inv.T 128 (selfOf m) 96
  box : boxOf m.dmem (selfOf m) ≠ 0 → BabyOk m.dmem (boxOf m.dmem (selfOf m)) ∧
    Away m.dmem (boxOf m.dmem (selfOf m)) (WD m) (stack + 296) ∧ Away m.dmem (boxOf m.dmem (selfOf m)) (retP m) 32

/-- The postcondition: the result the model's (`dlogM`); a box `BabyOk`, the old one if any, else its bytes and its
table's not data memory before; `Gl`; the callee-saved registers and DF kept. -/
def Post (m m' : MachineData) : Prop :=
  ResIs m'.dmem (retP m) (dlogM (xOf m) (nbOf m)) ∧ boxOf m'.dmem (selfOf m) ≠ 0 ∧
    BabyOk m'.dmem (boxOf m'.dmem (selfOf m)) ∧
    (boxOf m.dmem (selfOf m) ≠ 0 → boxOf m'.dmem (selfOf m) = boxOf m.dmem (selfOf m)) ∧
    (boxOf m.dmem (selfOf m) = 0 → NewIn m.dmem (boxOf m'.dmem (selfOf m)) 40 ∧
      NewIn m.dmem (mP m'.dmem (boxOf m'.dmem (selfOf m))) (24 * mN m'.dmem (boxOf m'.dmem (selfOf m)))) ∧
    Gl m m'.dmem ∧ (∀ r, calleeSaved r = true → reg m' r = reg m r) ∧ m'.df = m.df

/-- The return's postcondition. -/
def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

end

/-! ## Places -/

/-- The places as numbers. -/
structure Geo (m : MachineData) : Prop where
  f : (F m).toNat = (rspOf m).toNat - 96
  h : (H m).toNat = (rspOf m).toNat - 80
  w : (WD m).toNat = (rspOf m).toNat - (stack + 288)
  lo : stack + 288 ≤ (rspOf m).toNat
  top : (rspOf m).toNat + 8 ≤ 2 ^ 64

theorem geo_of {m : MachineData} (sp : stack + 288 ≤ (rspOf m).toNat) (wNw : NoWrap (WD m) (stack + 296)) :
    Geo m := by
  have hw : (WD m).toNat = (rspOf m).toNat - (stack + 288) := toNat_below (by omega)
  have hf : (F m).toNat = (rspOf m).toNat - 96 := toNat_below (by omega)
  unfold NoWrap at wNw
  refine ⟨hf, ?_, hw, sp, by omega⟩
  unfold H
  rw [toNat_add_ofNat _ _ (by omega), hf]
  omega

theorem Gl.refl (m : MachineData) : Gl m m.dmem := ⟨SameOutside.refl _ _, fun _ h => h, fun _ _ => rfl⟩

/-- `Gl` through a change inside the window. -/
theorem Gl.win {m : MachineData} {d d' : DataMem} (hg : Gl m d) (hf : SameOutside d d' (InRange (WD m) (stack + 288)))
    (hk : Kept d d') (hl : ∀ q, live d' q = live d q) : Gl m d' :=
  ⟨(hg.so.trans hf).mono fun _ h => h.elim id fun h => .inr (.inr (.inl h)), hg.kp.trans hk,
    fun q hq => (hl q).trans (hg.lv q hq)⟩

end

end

end X86.Pilot.Dlog
