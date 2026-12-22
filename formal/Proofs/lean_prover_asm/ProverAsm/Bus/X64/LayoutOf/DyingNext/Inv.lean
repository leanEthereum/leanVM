module

public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Entry
public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Live

/-!
# `dying_next`: the facts its cuts carry

The iterator's front at the entry is `fr`. With an entry left it is the edge after `k` of the tree
`n`'s entries, or its lazy root with `k = 0` (`Sit`, `k < count n`); with none left the same with
`count n ≤ k`, or taken. Every cut carries the memory with the blocks `F` freed (`Mem`).

- An entry left (`BaseA`): the front handle's tag still `1`, the length's new value (ghost 23)
  `count n - k - 1`. The front edge's leaf (`PEd`, `PRt`); the lazy root's descent (`PRd`, `PRx`);
  the climb over the nodes the front climbs out of (`PCl`, `PCc`, `PCa`), the `j`th of the path
  (`stepAt`) with the first `j` freed; the descent to the next leaf edge (`PNr`, `PNx`) below the
  entry's node `s` (`Split`, `path_split`'s parts), all climbed nodes freed.
- None left (`BaseB`): the tag `0`, the length `0`. The lazy root's descent (`PZd`, `PZx`), the climb
  that frees the path (`PZ`, `PZl`, `PZa`, `PZc`), the result (`PZf`).

A descent's node (`NodeD`) or edge word (`SlotD`) leads to the target leaf edge in `r` loads from
it; its subtree's blocks are live and not freed (`Live`).
-/

@[expose] public section

namespace ProverAsm.Bus.X64.LayoutOf.DyingNext

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables

/-! ## The model's parts -/

/-- The front is the edge after `k` of the tree `n`'s entries, at height `h`, or its lazy root. -/
def Sit (fr : Front) (n : Node) (h k : Nat) : Prop :=
  fr = .edge n h k ∨ (fr = .root n h ∧ k = 0)

/-- The path's `j`th node. -/
def stepAt (n : Node) (k j : Nat) : Step := (path n k).getD j ⟨0, 0, 0, 0⟩

/-- `path_split`'s parts: the nodes `pre` the front climbs out of, the entry's node `s`. -/
def Split (d : DataMem) (n : Node) (h k : Nat) (pre : List Step) (s : Step) (post : List Step) :
    Prop :=
  path n k = pre ++ s :: post ∧ (∀ x ∈ pre, x.len ≤ x.idx) ∧ s.idx < s.len ∧
    kvAt n h k = (s.addr, pre.length, s.idx) ∧ climbed n k = pre.map Step.blk ∧
    (pre = [] → frontEdge n (k + 1) = (s.addr, s.idx + 1)) ∧
    (pre ≠ [] → ∃ c : Node, UsizeAt d (off s.addr (544 + 8 * (s.idx + 1))) c.addr.toNat ∧
      ShapeAt d (pre.length - 1) (some (s.addr, s.idx + 1)) c ∧
      frontEdge n (k + 1) = frontEdge c 0 ∧ ∀ b ∈ nodeBlocks c, b ∈ restBlocks n (k + 1))

/-- The first `j` of the path's blocks. -/
def freedTo (n : Node) (k j : Nat) : List (BitVec 64 × Nat) := ((path n k).take j).map Step.blk

/-- A block live at the entry and not freed. -/
def Live (bs F : List (BitVec 64 × Nat)) (b : BitVec 64 × Nat) : Prop := b ∈ bs ∧ b ∉ F

/-- **A descent's node** at `a`: its subtree's first leaf edge is `tgt`, at height `r`; its blocks
live and not freed. -/
def NodeD (D : DataMem) (bs F : List (BitVec 64 × Nat)) (tgt : BitVec 64 × Nat) (r : Nat)
    (a : BitVec 64) : Prop :=
  ∃ c par, c.addr = a ∧ ShapeAt D r par c ∧ frontEdge c 0 = tgt ∧ ∀ b ∈ nodeBlocks c, Live bs F b

/-- **A descent's edge word** at `a`, in a block live and not freed: it holds a node `NodeD` at
height `r - 1`. -/
def SlotD (D : DataMem) (bs F : List (BitVec 64 × Nat)) (tgt : BitVec 64 × Nat) (r : Nat)
    (a : BitVec 64) : Prop :=
  0 < r ∧ (∃ b, Live bs F b ∧ ∃ o, o + 8 ≤ b.2 ∧ a = b.1 + BitVec.ofNat 64 o) ∧
    ∃ c par, UsizeAt D a c.addr.toNat ∧ ShapeAt D (r - 1) par c ∧ frontEdge c 0 = tgt ∧
      ∀ b ∈ nodeBlocks c, Live bs F b

section
variable [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (fr : Front)

/-! ## An entry left -/

/-- What the cuts with an entry left keep: the memory with `F` freed, the tag, the new length. -/
def BaseA (n : Node) (h k : Nat) (F : List (BitVec 64 × Nat)) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  Sit fr n h k ∧ k < count n ∧ Mem rt σ0 m0 fr.blocks F d ∧ UsizeAt d.dmem (reg m0 .rsi) 1 ∧
    g 23 = BitVec.ofNat 64 (count n - k - 1)

/-- `ed`: the front edge's leaf (19), its height (21) and index (22). -/
def PEd (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ n h k, BaseA rt σ0 m0 fr n h k [] g d ∧ fr = .edge n h k ∧ g 19 = (frontEdge n k).1 ∧
    g 21 = 0 ∧ g 22 = BitVec.ofNat 64 (frontEdge n k).2

/-- `rt`: the first leaf (19), after the lazy root's descent. -/
def PRt (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ n h, BaseA rt σ0 m0 fr n h 0 [] g d ∧ fr = .root n h ∧ g 19 = (frontEdge n 0).1 ∧
    (frontEdge n 0).2 = 0

/-- `rd`: the lazy root's descent a step at a time, the node (19) at height `h - done`. -/
def PRd (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ n h, BaseA rt σ0 m0 fr n h 0 [] g d ∧ fr = .root n h ∧ (g 24).toNat = h ∧
    (g 21).toNat < (g 22).toNat ∧ (g 22).toNat = (g 24).toNat % 8 ∧
    NodeD m0.dmem fr.blocks [] (frontEdge n 0) (h - (g 21).toNat) (g 19)

/-- `rx j`: the lazy root's descent by 8, the node (19) at height `left - j`. -/
def PRx (j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ n h, BaseA rt σ0 m0 fr n h 0 [] g d ∧ fr = .root n h ∧ 8 ∣ (g 22).toNat ∧ 8 ≤ (g 22).toNat ∧
    NodeD m0.dmem fr.blocks [] (frontEdge n 0) ((g 22).toNat - j) (g 19)

/-- `cl`: the climb, at the path's `j`th node (19), its height `j` (21). -/
def PCl (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ n h k pre s post j, BaseA rt σ0 m0 fr n h k (freedTo n k j) g d ∧
    Split m0.dmem n h k pre s post ∧ j < pre.length ∧ g 19 = (stepAt n k j).addr ∧
    g 21 = BitVec.ofNat 64 j

/-- `cc`: the `free` of the path's `j`th node (19); its parent (25) and the edge's index (22), the
parent's height (21). -/
def PCc (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ n h k pre s post j, BaseA rt σ0 m0 fr n h k (freedTo n k j) g d ∧
    Split m0.dmem n h k pre s post ∧ j < pre.length ∧ g 19 = (stepAt n k j).addr ∧
    g 25 = (stepAt n k (j + 1)).addr ∧ g 22 = BitVec.ofNat 64 (stepAt n k (j + 1)).idx ∧
    g 21 = BitVec.ofNat 64 (j + 1)

/-- `ca`: after the `free`, the parent (25), the edge's index (22), its height (21). -/
def PCa (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ n h k pre s post j, BaseA rt σ0 m0 fr n h k (freedTo n k (j + 1)) g d ∧
    Split m0.dmem n h k pre s post ∧ j < pre.length ∧
    g 25 = (stepAt n k (j + 1)).addr ∧ g 22 = BitVec.ofNat 64 (stepAt n k (j + 1)).idx ∧
    g 21 = BitVec.ofNat 64 (j + 1)

/-- What the descent to the next leaf edge keeps: the climbed nodes freed, the entry's node (25),
height (21) and index (22). -/
def BaseN (n : Node) (h k : Nat) (pre : List Step) (s : Step) (post : List Step)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  BaseA rt σ0 m0 fr n h k (pre.map Step.blk) g d ∧ Split m0.dmem n h k pre s post ∧ pre ≠ [] ∧
    g 25 = s.addr ∧ g 21 = BitVec.ofNat 64 pre.length ∧ g 22 = BitVec.ofNat 64 s.idx

/-- `nr`: the descent a step at a time, the edge word (26) `left` loads from the leaf edge. -/
def PNr (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ n h k pre s post, BaseN rt σ0 m0 fr n h k pre s post g d ∧
    (g 27).toNat < (g 28).toNat ∧ (g 28).toNat = (g 21).toNat % 8 ∧
    SlotD m0.dmem fr.blocks (pre.map Step.blk) (frontEdge n (k + 1)) ((g 21).toNat - (g 27).toNat) (g 26)

/-- `nx j`: the descent by 8: at `j = 0` the edge word (26), else the node (19). -/
def PNx (j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ n h k pre s post, BaseN rt σ0 m0 fr n h k pre s post g d ∧
    8 ∣ (g 29).toNat ∧ 8 ≤ (g 29).toNat ∧
    if j = 0 then SlotD m0.dmem fr.blocks (pre.map Step.blk) (frontEdge n (k + 1)) (g 29).toNat (g 26)
    else NodeD m0.dmem fr.blocks (pre.map Step.blk) (frontEdge n (k + 1)) ((g 29).toNat - j) (g 19)

/-! ## None left -/

/-- What the cuts with none left keep: the memory with `F` freed, the tag `0`, the length `0`. -/
def BaseB (F : List (BitVec 64 × Nat)) (d : MachineData) : Prop :=
  Mem rt σ0 m0 fr.blocks F d ∧ UsizeAt d.dmem (reg m0 .rsi) 0 ∧
    UsizeAt d.dmem (off (reg m0 .rsi) 64) 0

/-- `zd`: the lazy root's descent at the end, a step at a time. -/
def PZd (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ n h, fr = .root n h ∧ count n = 0 ∧ BaseB rt σ0 m0 fr [] d ∧ (g 24).toNat = h ∧
    (g 21).toNat < (g 22).toNat ∧ (g 22).toNat = (g 24).toNat % 8 ∧
    NodeD m0.dmem fr.blocks [] (frontEdge n 0) (h - (g 21).toNat) (g 19)

/-- `zx j`: by 8. -/
def PZx (j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ n h, fr = .root n h ∧ count n = 0 ∧ BaseB rt σ0 m0 fr [] d ∧ 8 ∣ (g 22).toNat ∧
    8 ≤ (g 22).toNat ∧ NodeD m0.dmem fr.blocks [] (frontEdge n 0) ((g 22).toNat - j) (g 19)

/-- `z`: the path's `j`th node (19), the first `j` freed. -/
def PZ (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ n h k j, Sit fr n h k ∧ count n ≤ k ∧ BaseB rt σ0 m0 fr (freedTo n k j) d ∧
    j < (path n k).length ∧ g 19 = (stepAt n k j).addr

/-- `zl`: its `free`, below the root; its parent (25). -/
def PZl (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ n h k j, Sit fr n h k ∧ count n ≤ k ∧ BaseB rt σ0 m0 fr (freedTo n k j) d ∧
    j + 1 < (path n k).length ∧ g 19 = (stepAt n k j).addr ∧ g 25 = (stepAt n k (j + 1)).addr

/-- `za`: after it, the parent (25). -/
def PZa (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ n h k j, Sit fr n h k ∧ count n ≤ k ∧ BaseB rt σ0 m0 fr (freedTo n k (j + 1)) d ∧
    j + 1 < (path n k).length ∧ g 25 = (stepAt n k (j + 1)).addr

/-- `zc`: the root's `free`. -/
def PZc (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ n h k j, Sit fr n h k ∧ count n ≤ k ∧ BaseB rt σ0 m0 fr (freedTo n k j) d ∧
    j + 1 = (path n k).length ∧ g 19 = (stepAt n k j).addr

/-- `zf`: the step's blocks freed, the front taken, no result. -/
def PZf (_ : Nat → BitVec 64) (d : MachineData) : Prop :=
  BaseB rt σ0 m0 fr fr.step.2.2 d ∧ (∀ f ∈ fr.step.2.2, f ∈ fr.blocks) ∧ fr.step.1 = .taken ∧
    fr.step.2.1 = none

end

end ProverAsm.Bus.X64.LayoutOf.DyingNext

end
