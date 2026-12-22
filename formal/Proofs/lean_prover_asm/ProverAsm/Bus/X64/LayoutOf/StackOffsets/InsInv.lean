module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.InsFacts

/-!
# `insertion_sort_shift_left`: the facts its cuts carry

Over the slice `v` (RDI at the entry) of `n` indices `xs`, the closure's `sizes` at `sp`. At step
`i` (`Outer`) the slice holds a permutation `L` of `xs` whose first `i` are sorted; R8 (ghost 19)
is `v + 8 i`, R14 (20) `v + 8 (i - 1)`, R9 (21) `-8 (i - 1)` mod `2^64`, RCX (18) the slice's end. The step
takes `tmp = L[i]` (RBX, ghost 22) out; the inner loop (`Inner`) moves the hole left (`holeAt`),
R15 (26) `-8 (i - p)`, every word it passed above `tmp`.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Ins

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir

set_option Elab.async false

@[expose] public section

section
variable (rt : Runtime) (σ : RtState) (sizes xs : List Nat) (sp : BitVec 64) (m0 : MachineData)

/-- What every cut keeps: the direction flag, the runtime's invariant, the slice's end. -/
def Base (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ rt.Inv σ d.dmem ∧ g 18 = reg m0 .rdi + BitVec.ofNat 64 (8 * xs.length)

/-- Step `i` of the outer loop over `L`. -/
def Outer (i : Nat) (L : List Nat) (g : Nat → BitVec 64) : Prop :=
  1 ≤ i ∧ i < xs.length ∧ g 19 = reg m0 .rdi + BitVec.ofNat 64 (8 * i) ∧
    g 20 = reg m0 .rdi + BitVec.ofNat 64 (8 * (i - 1)) ∧ g 21 = BitVec.ofNat 64 (2 ^ 64 - 8 * (i - 1)) ∧
    L.Perm xs ∧ (L.take i).Pairwise (KeyLe sizes)

/-- The inner loop at `p`: `tmp`, every word from `p - 1` to `i` above it. -/
def Inner (i : Nat) (L : List Nat) (p : Nat) (g : Nat → BitVec 64) : Prop :=
  Outer sizes xs m0 i L g ∧ 1 ≤ p ∧ p ≤ i ∧ g 26 = BitVec.ofNat 64 (2 ^ 64 - 8 * (i - p)) ∧
    (g 22).toNat = L.getD i 0 ∧ L.getD i 0 < sizes.length ∧
    ∀ r, p - 1 ≤ r → r < i → KeyLt sizes (L.getD i 0) (L.getD r 0)

/-- The outer loop's head. -/
def PH (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base rt σ xs m0 g d ∧ ∃ i L, Outer sizes xs m0 i L g ∧ UsizesAt d.dmem (reg m0 .rdi) L

/-- After the first bounds check: `tmp` and `sizes`' length (ghost 33). -/
def PH2 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base rt σ xs m0 g d ∧ ∃ i L, Outer sizes xs m0 i L g ∧ UsizesAt d.dmem (reg m0 .rdi) L ∧
    (g 22).toNat = L.getD i 0 ∧ L.getD i 0 < sizes.length ∧ (g 33).toNat = sizes.length

/-- After both: `tmp`, `L[i - 1]` (ghost 23), `sizes` (24) and their words in it (28, 29). -/
def PC (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base rt σ xs m0 g d ∧ ∃ i L, Outer sizes xs m0 i L g ∧ UsizesAt d.dmem (reg m0 .rdi) L ∧
    (g 22).toNat = L.getD i 0 ∧ L.getD i 0 < sizes.length ∧
    (g 23).toNat = L.getD (i - 1) 0 ∧ L.getD (i - 1) 0 < sizes.length ∧ g 24 = sp ∧
    g 28 = sp + g 22 * BitVec.ofNat 64 8 ∧ g 29 = sp + g 23 * BitVec.ofNat 64 8

/-- The inner loop: `L[p - 1]` (ghost 25) to store at `p` (ghost 27). -/
def PI (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base rt σ xs m0 g d ∧ ∃ i L p y, Inner sizes xs m0 i L p g ∧
    UsizesAt d.dmem (reg m0 .rdi) (holeAt L p i y) ∧ (g 25).toNat = L.getD (p - 1) 0 ∧
    g 27 = reg m0 .rdi + BitVec.ofNat 64 (8 * p)

/-- The inner loop's read: the hole at `h ≥ 1`, the words from `h - 1` (ghost 31). -/
def PK (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base rt σ xs m0 g d ∧ ∃ i L h, Inner sizes xs m0 i L (h + 1) g ∧ 1 ≤ h ∧
    UsizesAt d.dmem (reg m0 .rdi) (holeAt L h i (L.getD h 0)) ∧
    g 31 = reg m0 .rdi + BitVec.ofNat 64 (8 * (h - 1))

/-- The inner loop's compare: `L[h - 1]` (ghost 25) and the two sizes' words. -/
def PJ (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base rt σ xs m0 g d ∧ ∃ i L h, Inner sizes xs m0 i L (h + 1) g ∧ 1 ≤ h ∧
    UsizesAt d.dmem (reg m0 .rdi) (holeAt L h i (L.getD h 0)) ∧
    (g 25).toNat = L.getD (h - 1) 0 ∧ L.getD (h - 1) 0 < sizes.length ∧ g 24 = sp ∧
    g 28 = sp + g 22 * BitVec.ofNat 64 8 ∧ g 29 = sp + g 25 * BitVec.ofNat 64 8

/-- The insert: the hole at `h` (ghost 32), `L[h - 1]` not above `tmp`, `L[h..i)` above. -/
def PT (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base rt σ xs m0 g d ∧ ∃ i L h y, Outer sizes xs m0 i L g ∧ h ≤ i ∧
    UsizesAt d.dmem (reg m0 .rdi) (holeAt L h i y) ∧ (g 22).toNat = L.getD i 0 ∧
    g 32 = reg m0 .rdi + BitVec.ofNat 64 (8 * h) ∧
    (0 < h → ¬KeyLt sizes (L.getD i 0) (L.getD (h - 1) 0)) ∧
    ∀ r, h ≤ r → r < i → KeyLt sizes (L.getD i 0) (L.getD r 0)

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Ins
