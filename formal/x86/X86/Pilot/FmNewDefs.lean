module

public import X86.Pilot.FmNewWalks
public import X86.Pilot.FmAddTurn2
public import X86.Pilot.LeafBalanceCallees
public import X86.Pilot.RustAlloc

/-!
# `leaf::Formula::new`, the contract

`new(block, offset, alpha, beta, public)` (`crates/stable_prover/lean_vm_core/src/leaf.rs`): the 64-byte `Formula` in
RDI, the `Block` in RSI, `offset` in RDX, `alpha`'s pointer and length in RCX and R8, `beta`'s low word in R9, its high
word and `public` the stack arguments. The model is `formulaNewG` at the binary's `g_pow` tables (`FmAdd.gpw`), which is
`LeafBalanceModel.formulaNew` at `gPow` (`formulaNewG_gPow`); the bridge's `X86Bridge.Field.gpowM_eq_of_image` gives
`g_pow` as `x^e` over the loaded image. A term is decoded by its kind (`FmAdd.ents`, `KindsOk`). The vector's block is
fresh (`FmAdd.Grown` from no block: its bytes were not data memory, every other registry entry kept or gone); bytes that
were not data memory may change. `add` recurses 208 bytes per `Sum` level: `K` covers the coordinates' depth.
-/

namespace X86.Pilot.FmNew

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.LeafBalanceModel (Tm Blk Fm)
open X86.Pilot.LeafBalanceCallees (BlkAt)
open X86.Pilot.StackOpenDefs (esAt)

@[expose] public section

/-! ## The model -/

/-- `Formula::new`'s loop: `add` over `coords` zipped with `alpha`, from no terms and `beta`, `g_pow` as `g`. -/
def foldN (g : Nat → BitVec 64) (pub : Nat) (cs : List Coord) (al : List V) (beta : V) : List (Tm × V) × V :=
  (cs.zip al).foldl (fun acc cw => FmAdd.fA g pub cw.2 cw.1 acc) ([], beta)

/-- `Formula::new(block, offset, alpha, beta, public)`, `g_pow` as `g`. -/
def formulaNewG (g : Nat → BitVec 64) (b : Blk) (offset : Nat) (alpha : List V) (beta : V) (pub : Nat) : Fm :=
  let r := foldN g pub b.coords alpha beta
  ⟨r.1, offset, 2 ^ b.kappa, b.rows, r.2⟩

theorem formulaNewG_gPow (b : Blk) (offset : Nat) (alpha : List V) (beta : V) (pub : Nat) :
    formulaNewG LeafBalanceModel.gPow b offset alpha beta pub =
      LeafBalanceModel.formulaNew b offset alpha beta pub := by
  unfold formulaNewG LeafBalanceModel.formulaNew foldN
  simp only [FmAdd.fA_gPow]

/-! ## The arguments -/

def outOf (m : MachineData) : BitVec 64 := reg m .rdi
def blkP (m : MachineData) : BitVec 64 := reg m .rsi
def offOf (m : MachineData) : Nat := (reg m .rdx).toNat
def alP (m : MachineData) : BitVec 64 := reg m .rcx
def alN (m : MachineData) : Nat := (reg m .r8).toNat
def betaOf (m : MachineData) : V := pair (word m.dmem (rspOf m + 8#64)) (reg m .r9)
def pubOf (m : MachineData) : Nat := (word m.dmem (rspOf m + 16#64)).toNat
/-- The frame: 128 bytes below the return address. -/
def F (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 128

/-- `alpha`'s elements. -/
def alOf (m : MachineData) : List V := esAt m.dmem (alP m) (alN m)

/-- The stack a call needs below its return address, beyond the allocator's: `add`'s at the deepest coordinate,
`208 d + 424`, below `New`'s 128. -/
def kNeed (b : Blk) : Nat := 208 * Coord.depthL b.coords + 560

section
variable [XHostV] [AllocModel] (K : Nat) (b : Blk)

/-- A byte the call only reads: data memory, off the stack below the return address, the registry and the output. -/
def RoN (m : MachineData) (q : BitVec 64) : Prop :=
  (m.dmem.get? q).isSome ∧ ¬InRange (W K m) (stack + K + 8) q ∧ ¬InRange base size q ∧ ¬InRange (outOf m) 64 q

/-- **The precondition**, for the block `b`: `K` bytes of stack covering `add`'s recursion (`kNeed`); the stack
arguments (not wrapping, apart from the `Block` and `alpha`), the `Block`, its coordinates' bytes (off `add`'s jump
table), `alpha`, the jump table and `g_pow`'s tables read only (`RoN`); the output's 64 bytes; the length
`Vec::with_capacity` accepts (`40 len ≤ isize::MAX`), the pushes fitting, every `Public(s)` with `public + s` not
wrapping, `kappa < 64` (`1 << kappa`). -/
structure Pre (m : MachineData) : Prop where
  stk : Stk K m
  al : (rspOf m).toNat % 16 = 8
  kOk : kNeed b ≤ K
  args : ∀ i < 16, RoN K m (rspOf m + 8#64 + BitVec.ofNat 64 i)
  argsLe : (rspOf m).toNat + 24 ≤ 2 ^ 64
  bArgs : Apart (blkP m) 80 (rspOf m + 8#64) 16
  aArgs : alN m ≠ 0 → Apart (alP m) (16 * alN m) (rspOf m + 8#64) 16
  oM : Mapped m.dmem (outOf m) 64
  oN : NoWrap (outOf m) 64
  oW : Apart (outOf m) 64 (W K m) (stack + K + 8)
  oG : Apart (outOf m) 64 base size
  blk : ∀ i < 80, RoN K m (blkP m + BitVec.ofNat 64 i)
  blkNw : NoWrap (blkP m) 80
  coords : BlkAt m.dmem (fun q => RoN K m q ∧ ¬InRange FmAdd.jtT 56 q) (blkP m) b
  len : b.coords.length ≤ 230584300921369395
  cnt : FmAdd.cntL b.coords ≤ 2 ^ 56
  pub : ∀ i (h : i < b.coords.length), FmAdd.PubOk (pubOf m) b.coords[i]
  kappa : b.kappa < 64
  alR : ∀ i < 16 * alN m, RoN K m (alP m + BitVec.ofNat 64 i)
  alNw : NoWrap (alP m) (16 * alN m)
  img : X86.Code.ImageLoaded m
  jR : ∀ i < 56, RoN K m (FmAdd.jtT + BitVec.ofNat 64 i)
  jNw : NoWrap FmAdd.jtT 56
  lR : ∀ i < 524288, RoN K m (GPow.loT + BitVec.ofNat 64 i)
  lNw : NoWrap GPow.loT 524288
  hR : ∀ i < 524288, RoN K m (GPow.hiT + BitVec.ofNat 64 i)
  hNw : NoWrap GPow.hiT 524288
  mR : ∀ i < 8, RoN K m (GPow.mT + BitVec.ofNat 64 i)
  mNw : NoWrap GPow.mT 8
  lh : Apart GPow.loT 524288 GPow.hiT 524288

/-- **A `Formula` at `a`**: the terms vector (each term decoded by its kind), `offset`, `size`, `rows`, the constant. -/
structure NewAt (d : DataMem) (a : BitVec 64) (f : Fm) : Prop where
  vec : VecAt d a 40
  kinds : FmAdd.KindsOk d (ptrAt d a) (lenAt d a)
  terms : FmAdd.ents d (ptrAt d a) (lenAt d a) = f.terms
  offset : (word d (a + 24#64)).toNat = f.offset
  size : (word d (a + 32#64)).toNat = f.size
  rows : (word d (a + 40#64)).toNat = f.rows
  constant : pair (word d (a + 56#64)) (word d (a + 48#64)) = f.constant

/-- The model's result. -/
noncomputable def res (m : MachineData) : Fm :=
  formulaNewG (FmAdd.gpw m) b (offOf m) (alOf m) (betaOf m) (pubOf m)

/-- **The postcondition**: the model's `Formula` at `out`, its terms in a fresh block; every byte outside the output,
the registry, the stack below the return address and the bytes that were not data memory as it was. -/
def Post (m m' : MachineData) : Prop :=
  NewAt m'.dmem (outOf m) (res b m) ∧
    FmAdd.Grown m.dmem m'.dmem 0 0 (ptrAt m'.dmem (outOf m)) (blkAt m'.dmem (outOf m) 40) ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (outOf m) 64 q ∨ InRange base size q ∨
      InRange (W K m) (stack + K) q ∨ m.dmem.get? q = none) ∧
    Saved m m'

end

end

end X86.Pilot.FmNew
