module

public import ProverAsm.Commit.X64.RunLayers.Lone.Kit
public import ProverAsm.Commit.X64.RunLayers.Oct.Cuts
public import ProverAsm.Commit.X64.RunLayers.Oct.Contract

/-!
# What the radix-8 closure's cut proofs share

The stack as the lone-layer closure's (`Lone/Kit.lean`), with a frame of 1384 bytes: region `4`, from
`fBase`, 1384 bytes below `fTop` (the pushes' bottom aligned down to 32); below it the outer memory
`Out`, down to `r0 - S`. The lemmas that do not depend on the frame are `Lone`'s.

`OctBase`: the facts every cut carries: the direction flag clear and memory as at the entry outside
the block and the `S` bytes below the entry RSP.
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Statement.Commit
open ProverAsm.Commit.X64.RunLayers.Lone (fTop rsp_sub fTop_toNat scratch_iff offStack_iff)
open LeanVM.Parameters

set_option Elab.async false

@[expose] public section

/-! ## The stack -/

/-- The frame's base (region `4`): 1384 bytes below its top, RSP less 8. -/
def fBase (m0 : MachineData) : BitVec 64 := fTop m0 - BitVec.ofNat 64 1384

/-- The outer memory: the stack below the frame, from `S` bytes below the entry RSP. -/
def Out (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  InRange (rspOf m0 - BitVec.ofNat 64 S) ((fBase m0).toNat - ((rspOf m0).toNat - S)) a

section
variable {m0 : MachineData} {S : Nat}

/-- The frame's geometry: its base 1384 below its top, which is at most 79 below the entry RSP. -/
theorem frame_geom (h : 1600 ≤ (rspOf m0).toNat) :
    (fBase m0).toNat + 1384 = (fTop m0).toNat ∧ (fTop m0).toNat + 48 ≤ (rspOf m0).toNat ∧
      (rspOf m0).toNat ≤ (fTop m0).toNat + 79 ∧ (fTop m0).toNat % 32 = 0 := by
  have ht := fTop_toNat (m0 := m0) (by omega)
  have hb : (fBase m0).toNat = (fTop m0).toNat - 1384 := rsp_sub (by omega)
  refine ⟨by omega, by omega, by omega, ?_⟩
  rw [ht]
  omega

/-- The outer memory, in numbers. -/
theorem out_iff (hS : S ≤ (rspOf m0).toNat) (h : 1600 ≤ S) {a : BitVec 64} :
    Out S m0 a ↔ (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (fBase m0).toNat := by
  have hg := frame_geom (m0 := m0) (by omega)
  unfold Out
  rw [inRange_iff (by rw [rsp_sub hS]; have := (fBase m0).isLt; omega), rsp_sub hS]
  omega

end

/-! ## The facts every cut carries -/

/-- The direction flag clear; memory as at the entry outside the block and the `S` bytes below the
entry RSP. -/
def OctBase (S : Nat) (a : OctArgs) (m0 d : MachineData) : Prop :=
  d.df = false ∧
    SameOutside m0.dmem d.dmem (fun p ↦ InRange a.blk (8 * a.be) p ∨ scratch m0 S p)

/-- The table `.LCPI635_0`'s address. -/
abbrev tabAddr [Kraken.Labels] : BitVec 64 := (Kraken.Labels.label! ".LCPI635_0").toBitVec

/-- The ghosts from `c10` on: the label regions' bases, the frame's base, the captures' pointers. -/
def G10 [Kraken.Labels] (a : OctArgs) (m0 : MachineData) (g : Nat → BitVec 64) : Prop :=
  g 18 = gotAddr "memcpy" ∧ g 19 = tabAddr ∧ g 20 = fBase m0 ∧ g 21 = a.pLayer ∧ g 22 = a.pGlobal ∧
    g 25 = a.pBe ∧ g 26 = a.pSrc ∧ g 27 = a.pE ∧ g 28 = a.pN

/-- The ghosts from `c11` on: also `sub`'s and `num_blocks`' pointers and `self`. -/
def G11 [Kraken.Labels] (a : OctArgs) (m0 : MachineData) (g : Nat → BitVec 64) : Prop :=
  G10 a m0 g ∧ g 23 = a.pSub ∧ g 24 = a.pNb ∧ g 29 = a.self

/-- The regions of `c10`. -/
def R10 [Kraken.Labels] (a : OctArgs) (m0 : MachineData) : List (BitVec 64 × Nat) :=
  [(rspOf m0 - BitVec.ofNat 64 48, 56), (a.env, 72), (gotAddr "memcpy", 8), (tabAddr, 32),
    (fBase m0, 1384), (a.pLayer, 8), (a.pGlobal, 16), (a.pBe, 8), (a.pSrc, 16), (a.pE, 8),
    (a.pN, 8)]

/-- The regions of `c11` and the cuts after it, before the loops' rows. -/
def R14 [Kraken.Labels] (a : OctArgs) (m0 : MachineData) : List (BitVec 64 × Nat) :=
  R10 a m0 ++ [(a.pSub, 8), (a.pNb, 8), (a.self, 48)]

end

end ProverAsm.Commit.X64.RunLayers.Oct
