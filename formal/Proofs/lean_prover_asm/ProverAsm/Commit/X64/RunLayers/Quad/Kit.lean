module

public import ProverAsm.Commit.X64.RunLayers.Layout
public import ProverAsm.Commit.X64.RunLayers.Quad.Cuts

/-!
# What the radix-4 closure's cut proofs share

The closures' common stack and lemmas (`RunLayers/Kit.lean`, `RunLayers/Layout.lean`), with a frame
of 680 bytes (`Frame 800 680`, `Slots 680 slots`) and `QuadPre`'s layout (`Layout QuadPre …`): region `4`, from
`fBase 680`, 680 bytes below `fTop`; below it the outer memory `Out 680`, down to `r0 - S`.

`QuadBase`: the facts every cut carries: the direction flag clear and memory as at the entry outside
the block and the `S` bytes below the entry RSP.
-/

namespace ProverAsm.Commit.X64.RunLayers.Quad

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Statement.Commit

set_option Elab.async false

@[expose] public section

/-- The facts every cut carries. -/
abbrev QuadBase (S : Nat) (a : QuadArgs) (m0 d : MachineData) : Prop := CutBase S a.blk (8 * a.be) m0 d

/-- The table `.LCPI636_0`'s address. -/
abbrev tabAddr [Kraken.Labels] : BitVec 64 := (Kraken.Labels.label! ".LCPI636_0").toBitVec

/-- The ghosts from `c10` on: the label regions' bases, the frame's base, the captures' pointers. -/
def G10 [Kraken.Labels] (a : QuadArgs) (m0 : MachineData) (g : Nat → BitVec 64) : Prop :=
  g 18 = gotAddr "memcpy" ∧ g 19 = tabAddr ∧ g 20 = fBase 680 m0 ∧ g 21 = a.pLayer ∧ g 22 = a.pGlobal ∧
    g 25 = a.pBe ∧ g 26 = a.pSrc ∧ g 27 = a.pQ ∧ g 28 = a.pN

/-- The ghosts from `c11` on: also `sub`'s and `num_blocks`' pointers. -/
def G11 [Kraken.Labels] (a : QuadArgs) (m0 : MachineData) (g : Nat → BitVec 64) : Prop :=
  G10 a m0 g ∧ g 23 = a.pSub ∧ g 24 = a.pNb

/-- The regions of `c10`. -/
def R10 [Kraken.Labels] (a : QuadArgs) (m0 : MachineData) : List (BitVec 64 × Nat) :=
  [(rspOf m0 - BitVec.ofNat 64 48, 56), (a.env, 72), (gotAddr "memcpy", 8), (tabAddr, 32),
    (fBase 680 m0, 680), (a.pLayer, 8), (a.pGlobal, 16), (a.pBe, 8), (a.pSrc, 16), (a.pQ, 8),
    (a.pN, 8)]

/-- The regions of `c11` and the cuts after it, before the loops' rows. -/
def R13 [Kraken.Labels] (a : QuadArgs) (m0 : MachineData) : List (BitVec 64 × Nat) :=
  R10 a m0 ++ [(a.pSub, 8), (a.pNb, 8)]

/-- The read-only regions off the stack: the captures, `memcpy`'s slot, the table, the words the
captures point to. -/
def offs [Kraken.Labels] (a : QuadArgs) : List (BitVec 64 × Nat) :=
  [(a.env, 72), (gotAddr "memcpy", 8), (tabAddr, 32), (a.pLayer, 8), (a.pGlobal, 16), (a.pBe, 8),
    (a.pSrc, 16), (a.pQ, 8), (a.pN, 8), (a.pSub, 8), (a.pNb, 8)]

instance : Frame 800 680 := ⟨by decide⟩
instance : Slots 680 slots := ⟨by decide⟩

instance [Kraken.Labels] : Layout QuadPre ".LCPI636_0" QuadArgs.env QuadArgs.self QuadArgs.blk
    QuadArgs.N QuadArgs.be QuadArgs.b QuadArgs.cells QuadArgs.cellRegions offs where
  parts h := by
    obtain ⟨h1, -, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, -, -, -, -, -, -, -, -, h21, h22, -⟩ := h
    exact ⟨h1, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h21, h22⟩
  env_mem a := by simp [QuadArgs.cellRegions]
  tab_al := by decide
  offs_mem a x hx := by
    simp only [offs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [QuadArgs.cellRegions]

/-- `R13`'s regions: the pushes' frame, the frame, the others off the stack. -/
theorem R13_ok [Kraken.Labels] {a : QuadArgs} {m0 : MachineData} :
    RegOk 680 m0 (offs a) (R13 a m0) :=
  regOk_of (by unfold offs; simp) (by unfold offs; simp) (by unfold offs; simp) fun x hx => by
    simp only [List.append_eq, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [offs]

/-- The regions `R13`: off the stack, the pushes' frame or the frame. -/
theorem R13_cases [Kraken.Labels] {a : QuadArgs} {m0 : MachineData} {r : Nat} {x : BitVec 64 × Nat}
    (h : (R13 a m0)[r]? = some x) :
    x ∈ offs a ∨ x = (rspOf m0 - BitVec.ofNat 64 48, 56) ∨ x = (fBase 680 m0, 680) :=
  R13_ok.cases h

end

end ProverAsm.Commit.X64.RunLayers.Quad
