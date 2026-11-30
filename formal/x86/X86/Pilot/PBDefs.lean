module

public import X86.Pilot.PBModel
public import X86.Pilot.PushKit
public import X86.Cfg.Sim2Alloc

/-!
# `coverage::Region::plan`: the contracts

`plan(out, scheme, raw, n_raw, children, n_children)` (RDI to R9; the binary's `Region::plan` with `declare = None`):
`out` the 96-byte `Region` (`signers`, `dups`, `raw_order`, `slots`, each a `Vec` header: capacity, pointer,
length), `raw` the raw claims (64 bytes each), `children` the `[Vec<Claim>; 2]` of each child (48 bytes, the scheme's
`Vec` at `24 scheme`).

`Sf.Pre`/`Sf.Post` are `sorted_firsts`' contract as this function needs it, the hypothesis its program theorem
takes: the precondition `Cov.Pre`'s fields (`X86/Pilot/CovDefs.lean`); the result a vector of `u64`s owned by the
caller, `CovModel.sortedFirsts` of the claims (`PBModel.firsts`), its block not data memory at the entry.

All objects the function only reads are data memory at the entry, not wrapping, apart from the stack window and the
registry (`RO`); every block the function allocates is not data memory at the entry, so apart from all of them.
-/

namespace X86.Pilot.PB

open X86 X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.PBModel X86.Pilot.MallocKit X86.Cfg

@[expose] public section

/-- The `n` claims at `p`, 64 bytes each. -/
def claims (d : DataMem) (p : BitVec 64) (n : Nat) : List (List UInt8) :=
  (List.range n).map fun i => bytesOf d (p + BitVec.ofNat 64 (64 * i)) 64

/-- The `n` words at `p`, as numbers. -/
def words (d : DataMem) (p : BitVec 64) (n : Nat) : List Nat :=
  (List.range n).map fun i => (word d (p + BitVec.ofNat 64 (8 * i))).toNat

theorem claims_length (d : DataMem) (p : BitVec 64) (n : Nat) : (claims d p n).length = n := by
  simp [claims]

section
variable [AllocModel]

/-- The caller's registry entries kept. -/
def Keep (m0 d : MachineData) : Prop := ∀ q, (m0.dmem.get? q).isSome → live d.dmem q = live m0.dmem q

/-- A vector the function returns: `VecAt`, its block not data memory at the entry `m`. -/
def VecOf (m d : MachineData) (v : BitVec 64) (e : Nat) : Prop :=
  VecAt d.dmem v e ∧ ∀ i < capAt d.dmem v * e, m.dmem.get? (ptrAt d.dmem v + BitVec.ofNat 64 i) = none

/-! ## `sorted_firsts` -/

namespace Sf

def outOf (m : MachineData) : BitVec 64 := reg m .rdi
def clOf (m : MachineData) : BitVec 64 := reg m .rsi
def nOf (m : MachineData) : Nat := (reg m .rdx).toNat

/-- `sorted_firsts(claims)`'s precondition (`Cov.Pre`'s fields). -/
structure Pre (m : MachineData) : Prop where
  win : AllocWin m 176 120
  fMap : Mapped m.dmem (rspOf m - BitVec.ofNat 64 176) 184
  al : (rspOf m).toNat % 16 = 8
  nLt : nOf m * 64 < 2 ^ 63
  cMap : Mapped m.dmem (clOf m) (64 * nOf m)
  cNw : NoWrap (clOf m) (64 * nOf m)
  cW : Apart (clOf m) (64 * nOf m) (winBase m 176 120) (stack + 120 + 176 + 8)
  cG : Apart (clOf m) (64 * nOf m) base size
  oMap : Mapped m.dmem (outOf m) 24
  oNw : NoWrap (outOf m) 24
  oW : Apart (outOf m) 24 (winBase m 176 120) (stack + 120 + 176 + 8)
  oG : Apart (outOf m) 24 base size
  oc : Apart (outOf m) 24 (clOf m) (64 * nOf m)

/-- `sorted_firsts(claims)`'s postcondition: `out` a vector of `u64`s (its block not data memory at the entry) holding
`sortedFirsts` of the claims; the caller's registry entries kept; every byte outside `out`, the registry, the frame
and window and what was not data memory as it was; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  VecOf m m' (outOf m) 8 ∧
    words m'.dmem (ptrAt m'.dmem (outOf m)) (lenAt m'.dmem (outOf m)) = firsts (claims m.dmem (clOf m) (nOf m)) ∧
    Keep m m' ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (outOf m) 24 q ∨ InRange base size q ∨
      InRange (winBase m 176 120) (stack + 296) q ∨ m.dmem.get? q = none) ∧
    Saved m m'

end Sf

/-! ## `plan` -/

def outOf (m : MachineData) : BitVec 64 := reg m .rdi
def scOf (m : MachineData) : Nat := (reg m .rsi).toNat
def rawP (m : MachineData) : BitVec 64 := reg m .rdx
def nR (m : MachineData) : Nat := (reg m .rcx).toNat
def chP (m : MachineData) : BitVec 64 := reg m .r8
def nC (m : MachineData) : Nat := (reg m .r9).toNat

/-- Child `k`'s `Vec` of the scheme's claims. -/
def chV (m : MachineData) (k : Nat) : BitVec 64 := chP m + BitVec.ofNat 64 (48 * k + 24 * scOf m)
def chPtr (m : MachineData) (k : Nat) : BitVec 64 := word m.dmem (chV m k + BitVec.ofNat 64 8)
def chLen (m : MachineData) (k : Nat) : Nat := (word m.dmem (chV m k + BitVec.ofNat 64 16)).toNat

/-- The raw claims. -/
def rawL (m : MachineData) : List (List UInt8) := claims m.dmem (rawP m) (nR m)
/-- Each child's claims of the scheme. -/
def chL (m : MachineData) : List (List (List UInt8)) :=
  (List.range (nC m)).map fun k => claims m.dmem (chPtr m k) (chLen m k)
/-- The claims' count. -/
def tot (m : MachineData) : Nat := nR m + ((List.range (nC m)).map (chLen m)).sum

/-- The window: every callee's stack below the frame, the frame, then the return address. -/
def W (m : MachineData) : BitVec 64 := MallocKit.W 600 m

/-- Read only: data memory at the entry, not wrapping, apart from the window and the registry. -/
def RO (m : MachineData) (a : BitVec 64) (n : Nat) : Prop :=
  Mapped m.dmem a n ∧ NoWrap a n ∧ Apart a n (W m) (stack + 608) ∧ Apart a n base size

/-- The precondition: the stack every callee uses below the frame (`Stk 600`), aligned as at a call; the scheme 0 or
1; `out`, the raw claims, the children and each child's claims of the scheme `RO`; fewer than `2 ^ 50` claims in all
(so every vector's layout fits). -/
structure Pre (m : MachineData) : Prop where
  stk : Stk 600 m
  al : (rspOf m).toNat % 16 = 8
  sc : scOf m ≤ 1
  out : RO m (outOf m) 96
  raw : RO m (rawP m) (64 * nR m)
  ch : RO m (chP m) (48 * nC m)
  cl : ∀ k < nC m, RO m (chPtr m k) (64 * chLen m k)
  tot : tot m < 2 ^ 50

/-- What the function may change: `out`, the registry, the window, what was not data memory. -/
def Fr (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (outOf m) 96 q ∨ InRange base size q ∨ InRange (W m) (stack + 600) q ∨ m.dmem.get? q = none

/-- The postcondition: `out` is `plan`'s region of the raw claims and the children's, each vector owned by the
caller (`VecOf`); the caller's registry entries kept; every byte outside `Fr` as it was; the callee-saved registers
kept, every byte of data memory still data memory. -/
def Post (m m' : MachineData) : Prop :=
  VecOf m m' (outOf m) 64 ∧
    claims m'.dmem (ptrAt m'.dmem (outOf m)) (lenAt m'.dmem (outOf m)) = (plan (rawL m) (chL m)).signers ∧
  VecOf m m' (outOf m + 24#64) 64 ∧
    claims m'.dmem (ptrAt m'.dmem (outOf m + 24#64)) (lenAt m'.dmem (outOf m + 24#64)) =
      (plan (rawL m) (chL m)).dups ∧
  VecOf m m' (outOf m + 48#64) 8 ∧
    words m'.dmem (ptrAt m'.dmem (outOf m + 48#64)) (lenAt m'.dmem (outOf m + 48#64)) =
      (plan (rawL m) (chL m)).rawOrder ∧
  VecOf m m' (outOf m + 72#64) 8 ∧
    words m'.dmem (ptrAt m'.dmem (outOf m + 72#64)) (lenAt m'.dmem (outOf m + 72#64)) =
      (plan (rawL m) (chL m)).slots ∧
  Keep m m' ∧ SameOutside m.dmem m'.dmem (Fr m) ∧ Saved m m'

end

end

end X86.Pilot.PB
