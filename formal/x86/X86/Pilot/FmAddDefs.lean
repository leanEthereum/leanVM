module

public import X86.Pilot.FmAddModel
public import X86.Pilot.FmAddWalks
public import X86.Pilot.GPow

/-!
# `leaf::Formula::add`, the contract

`add(c, w, public, terms, constant)`: the `Coord` in RDI, `w` in RSI (low) and RDX (high), `public` in RCX, the
`Vec<(Term, F128)>` header in R8, the constant (low word, then high) in R9. The `Coord` decoded at RDI (`cOf`, unique)
has depth `dOf`: each level's frame is 208 bytes below its return address and `grow_one` takes `stack + 216` below
its own, so the precondition gives `nK = 208 d + 424` bytes of stack (`Stk`). Every byte the function reads but does
not write (the tree, the jump table, `g_pow`'s tables) is data memory outside what it writes (`Ro`). The result is
`fA` at the tables' `g_pow` (`gpw`) on the entry's terms (`ents`) and constant (`kOf`), with the block grown
(`Grown`), every byte outside `Wr` kept (`Mid`).
-/

namespace X86.Pilot.FmAdd

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.LeafBalanceModel (Tm pushT mulBase)

@[expose] public section

def cP (m : MachineData) : BitVec 64 := reg m .rdi
def loOf (m : MachineData) : BitVec 64 := reg m .rsi
def hiOf (m : MachineData) : BitVec 64 := reg m .rdx
def pubOf (m : MachineData) : BitVec 64 := reg m .rcx
def vOf (m : MachineData) : BitVec 64 := reg m .r8
def kP (m : MachineData) : BitVec 64 := reg m .r9
def wOf (m : MachineData) : V := pair (hiOf m) (loOf m)
/-- The constant at `k`. -/
def kAt (d : DataMem) (k : BitVec 64) : V := pair (word d (k + 8#64)) (word d k)

open Classical in
/-- The `Coord` at RDI. -/
noncomputable def cOf (m : MachineData) : Coord :=
  if h : ∃ c, CoordAt m.dmem (fun _ => True) (cP m) c then Classical.choose h else .index

noncomputable def dOf (m : MachineData) : Nat := (cOf m).depth
/-- The stack below the return address the call needs, beyond the allocator's. -/
noncomputable def nK (m : MachineData) : Nat := 208 * dOf m + 424

/-- The frame: 216 bytes below the return address. -/
def B (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 216

/-- The caller's words: the pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(168, reg m .rbx), (176, reg m .r12), (184, reg m .r13), (192, reg m .r14), (200, reg m .r15), (208, reg m .rbp),
    (216, word m.dmem (rspOf m))]

section
variable [XHostV]

def jtT : BitVec 64 := (Labels.label jtL).toBitVec

/-- `g_pow(e)` of a `u32`, its tables read in `m`. -/
def gpw0 (m : MachineData) (e : Nat) : BitVec 64 :=
  if e / 65536 = 0 then GPow.gLo m e else XmulXAt.mulF64 (GPow.gLo m (e % 65536)) (GPow.gHi m (e / 65536))

/-- `g_pow(e as u32)`. -/
def gpw (m : MachineData) (e : Nat) : BitVec 64 := gpw0 m (e % 2 ^ 32)

theorem gpowM_eq (m : MachineData) : GPow.gpowM m = gpw m (GPow.eOf m) := by
  unfold gpw GPow.eOf
  rw [Nat.mod_mod]
  rfl

end

section
variable [AllocModel]

def lenM (m : MachineData) : Nat := lenAt m.dmem (vOf m)
def capM (m : MachineData) : Nat := capAt m.dmem (vOf m)
def ptrM (m : MachineData) : BitVec 64 := ptrAt m.dmem (vOf m)
def blkM (m : MachineData) : Nat := blkAt m.dmem (vOf m) 40

/-- What the call may write that was data memory: the header, the constant, the block, the registry, the stack
below the return address. -/
noncomputable def Wr (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (vOf m) 24 q ∨ InRange (kP m) 16 q ∨ InRange (ptrM m) (blkM m) q ∨ InRange base size q ∨
    InRange (W (nK m) m) (stack + nK m) q

/-- A byte the call reads but never writes: data memory, outside `Wr` and the return address. -/
noncomputable def Ro (m : MachineData) (q : BitVec 64) : Prop :=
  (m.dmem.get? q).isSome ∧ ¬Wr m q ∧ ¬InRange (rspOf m) 8 q

/-- A byte of the tree: one the call only reads, off the jump table. -/
noncomputable def Rt [XHostV] (m : MachineData) (q : BitVec 64) : Prop := Ro m q ∧ ¬InRange jtT 56 q

/-- The model's result. -/
noncomputable def res [XHostV] (m : MachineData) : List (Tm × V) × V :=
  fA (gpw m) (pubOf m).toNat (wOf m) (cOf m) (ents m.dmem (ptrM m) (lenM m), kAt m.dmem (kP m))

/-- **The precondition.** -/
structure Pre [XHostV] (m : MachineData) : Prop where
  stk : Stk (nK m) m
  al : (rspOf m).toNat % 16 = 8
  dec : CoordAt m.dmem (Rt m) (cP m) (cOf m)
  top : ∀ i < 32, Rt m (cP m + BitVec.ofNat 64 i)
  pNw : NoWrap (cP m) 32
  pub : PubOk (pubOf m).toNat (cOf m)
  vM : Mapped m.dmem (vOf m) 24
  vN : NoWrap (vOf m) 24
  vG : Apart (vOf m) 24 base size
  vW : Apart (vOf m) 24 (W (nK m) m) (stack + nK m + 8)
  kM : Mapped m.dmem (kP m) 16
  kN : NoWrap (kP m) 16
  kG : Apart (kP m) 16 base size
  kW : Apart (kP m) 16 (W (nK m) m) (stack + nK m + 8)
  vk : Apart (vOf m) 24 (kP m) 16
  vec : VecAt m.dmem (vOf m) 40
  kinds : KindsOk m.dmem (ptrM m) (lenM m)
  bW : capM m ≠ 0 → Apart (ptrM m) (capM m * 40) (W (nK m) m) (stack + nK m + 8)
  bk : capM m ≠ 0 → Apart (ptrM m) (capM m * 40) (kP m) 16
  fit : lenM m + cnt (cOf m) ≤ 2 ^ 56
  jR : ∀ i < 56, Ro m (jtT + BitVec.ofNat 64 i)
  jNw : NoWrap jtT 56
  jw : ∀ t < 7, word m.dmem (jtT + BitVec.ofNat 64 (8 * t)) = (Labels.label (jtLab t)).toBitVec
  lR : ∀ i < 524288, Ro m (GPow.loT + BitVec.ofNat 64 i)
  lNw : NoWrap GPow.loT 524288
  hR : ∀ i < 524288, Ro m (GPow.hiT + BitVec.ofNat 64 i)
  hNw : NoWrap GPow.hiT 524288
  mR : ∀ i < 8, Ro m (GPow.mT + BitVec.ofNat 64 i)
  mAt : BytesAt m.dmem GPow.mT GPow.mBytes
  mNw : NoWrap GPow.mT 8
  lh : Apart GPow.loT 524288 GPow.hiT 524288

/-- **The vector and the constant at a point**, relative to the entry `m`: terms `ts`, constant `kv`, `n` more pushes
fitting; the block grown from the entry's, every byte outside `Wr` and bytes not data memory kept. -/
structure Mid (m : MachineData) (d : DataMem) (n : Nat) (ts : List (Tm × V)) (kv : V) : Prop where
  vec : VecAt d (vOf m) 40
  kinds : KindsOk d (ptrAt d (vOf m)) (lenAt d (vOf m))
  ents : ents d (ptrAt d (vOf m)) (lenAt d (vOf m)) = ts
  k : kAt d (kP m) = kv
  grown : Grown m.dmem d (ptrM m) (blkM m) (ptrAt d (vOf m)) (blkAt d (vOf m) 40)
  fr : SameOutside m.dmem d (fun q => Wr m q ∨ m.dmem.get? q = none)
  ko : KeptOut m.dmem d (InRange (ptrM m) (blkM m))
  bW : capAt d (vOf m) ≠ 0 → Apart (ptrAt d (vOf m)) (capAt d (vOf m) * 40) (W (nK m) m) (stack + nK m + 8)
  bk : capAt d (vOf m) ≠ 0 → Apart (ptrAt d (vOf m)) (capAt d (vOf m) * 40) (kP m) 16
  fit : lenAt d (vOf m) + n ≤ 2 ^ 56
  cap0 : capM m ≠ 0 → capAt d (vOf m) ≠ 0

/-- Returned with the vector and the constant `r`. -/
def RetR (m : MachineData) (r : List (Tm × V) × V) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Mid m st.data.dmem 0 r.1 r.2 ∧
    SavedOut m st.data (InRange (ptrM m) (blkM m))

/-- **The postcondition**: the model's vector and constant. -/
def Post [XHostV] (m m' : MachineData) : Prop :=
  Mid m m'.dmem 0 (res m).1 (res m).2 ∧ SavedOut m m' (InRange (ptrM m) (blkM m))

end

end

end X86.Pilot.FmAdd
