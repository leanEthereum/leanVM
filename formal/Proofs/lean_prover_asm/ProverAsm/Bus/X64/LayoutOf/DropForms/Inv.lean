module

public import ProverAsm.Bus.X64.LayoutOf.DropForms.Facts

/-!
# `drop_glue::<[Form]>`: the facts its cuts carry

The function drops the forms in order: at form `i` (ghost 20) the trees before it are freed, those
after it whole. A form's tree `n` (height `h`) is dropped as `IntoIter` drops it, `dying_next`
inlined: the front after `k` of its entries (`FrontAt` in the entry's memory, DyingNext's model),
the keys of the first `j` entries freed, the nodes `C` climbed out of freed (`TreeAt`). The live
blocks are listed exactly (`MemL`): the tree's live nodes (`restBlocks` less `C`), its keys not yet
freed (`keysFrom`), the forms after it.

Ghost 23 (R15) is the count of entries the code has still to hand out, `count n - k` until the
entry `k` is handed out; the drop's end climbs from the front edge after the last entry freeing the
path (`PZ`, `PZl`, `PZa`, `PZc`), as `dying_next`'s end does.

The cuts' parts are DyingNext's (`Split`, `stepAt`, `freedTo`, `NodeD`, `SlotD`), over the tree's
live nodes `restBlocks n k` less those freed.
-/

namespace ProverAsm.Bus.X64.LayoutOf.DropForms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables
open ProverAsm.Bus.X64.LayoutOf.DyingNext
open ProverAsm.Model.Layout.Verifier (FormRs)

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (fs : List FormRs)
  (ns : List (Option Node))

/-- **The memory with the live blocks `L`**, the trees' others freed. -/
def MemL (L : List (BitVec 64 × Nat)) (d : MachineData) : Prop := ∃ F, Mem rt σ0 m0 ns L F d

/-! ## The forms -/

/-- `f`: the form `i` at 21, the trees before it freed. -/
def PF (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i, (g 20).toNat = i ∧ i < fs.length ∧ g 21 = off (reg m0 .rdi) (24 * i) ∧
    MemL rt σ0 m0 ns (treeBlocks (ns.drop i)) d

/-- `fo`: the form `i` with a root (19), its tree `n`. -/
def PFo (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i n, (g 20).toNat = i ∧ i < fs.length ∧ ns[i]? = some (some n) ∧ g 19 = n.addr ∧
    g 21 = off (reg m0 .rdi) (24 * i) ∧ MemL rt σ0 m0 ns (treeBlocks (ns.drop i)) d

/-- `zr`: after the form `i`'s root's `free`, its tree freed. -/
def PZr (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i, (g 20).toNat = i ∧ i < fs.length ∧ MemL rt σ0 m0 ns (treeBlocks (ns.drop (i + 1))) d

/-! ## A form's tree -/

/-- **The form `i`'s tree `n` (height `h`) being dropped**: the front after `k` of its entries, the
keys of the first `j` freed, the nodes `C` climbed out of freed; the live blocks the tree's live
nodes less `C` (`Lt`), its keys from `j` on, the forms after it. -/
def TreeAt (i : Nat) (n : Node) (h k j : Nat) (C : List (BitVec 64 × Nat)) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  (g 20).toNat = i ∧ i < fs.length ∧ ns[i]? = some (some n) ∧ NodeAt m0.dmem h none n ∧
    FrontAt m0.dmem h none n k ∧ k ≤ count n ∧
    ∃ Lt, (Lt ++ C).Perm (restBlocks n k) ∧
      MemL rt σ0 m0 ns (Lt ++ keysFrom n j ++ treeBlocks (ns.drop (i + 1))) d

/-- An entry `k` left to hand out: the front after `k`, `count n - k` entries left (ghost 23). -/
def Left (n : Node) (k : Nat) (g : Nat → BitVec 64) : Prop :=
  k < count n ∧ g 23 = BitVec.ofNat 64 (count n - k)

/-! ### The lazy root's descent -/

/-- `rd`: the descent a step at a time, the node (19) at height `h - done` (27); the height's low
three bits (28), the height (22). -/
def PRd (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i n h, TreeAt rt σ0 m0 fs ns i n h 0 0 [] g d ∧ Left n 0 g ∧ (g 22).toNat = h ∧
    (g 27).toNat < (g 28).toNat ∧ (g 28).toNat = h % 8 ∧
    NodeD m0.dmem (restBlocks n 0) [] (frontEdge n 0) (h - (g 27).toNat) (g 19)

/-- `rx j`: the descent by 8, the node (19) at height `left - j` (29). -/
def PRx (j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i n h, TreeAt rt σ0 m0 fs ns i n h 0 0 [] g d ∧ Left n 0 g ∧ 8 ∣ (g 29).toNat ∧
    8 ≤ (g 29).toNat ∧ NodeD m0.dmem (restBlocks n 0) [] (frontEdge n 0) ((g 29).toNat - j) (g 19)

/-- `rt`: the first leaf (19). -/
def PRt (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i n h, TreeAt rt σ0 m0 fs ns i n h 0 0 [] g d ∧ Left n 0 g ∧ frontEdge n 0 = (g 19, 0)

/-! ### An entry's key -/

/-- `kl`, `kn`: the entry `k` handed out, its node (19 in a leaf, else 25, a live block of at least
544 bytes), its index (24), `3 ·` it (31), its key (30, region 3); the front after it at the leaf
(19) and the index (28 in a leaf, else `0`). -/
def PKey (inLeaf : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i n h k, TreeAt rt σ0 m0 fs ns i n h (k + 1) k [] g d ∧ Left n k g ∧
    (kvAt n h k).1 = g (if inLeaf then 19 else 25) ∧ (kvAt n h k).2.2 = (g 24).toNat ∧
    (inLeaf = true ↔ (kvAt n h k).2.1 = 0) ∧ (g 31).toNat = 3 * (g 24).toNat ∧
    g 30 = off (g (if inLeaf then 19 else 25)) (8 + 24 * (g 24).toNat) ∧
    (∃ sz, 544 ≤ sz ∧ (g (if inLeaf then 19 else 25), sz) ∈ restBlocks n (k + 1)) ∧
    frontEdge n (k + 1) = (g 19, if inLeaf then (g 28).toNat else 0)

/-- `kf`: the `free` of the entry `k`'s key's buffer (32); the front at the leaf (19) and the index
(28). -/
def PKf (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i n h k, TreeAt rt σ0 m0 fs ns i n h (k + 1) k [] g d ∧ Left n k g ∧
    ∃ hk : k < (keyBufs n).length, ((keyBufs n)[k]).cap ≠ 0 ∧ g 32 = ((keyBufs n)[k]).ptr ∧
      frontEdge n (k + 1) = (g 19, (g 28).toNat)

/-- `ka`: after it, the key freed. -/
def PKa (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i n h k, TreeAt rt σ0 m0 fs ns i n h (k + 1) (k + 1) [] g d ∧ Left n k g ∧
    frontEdge n (k + 1) = (g 19, (g 28).toNat)

/-! ### The climb to the next entry -/

/-- `cl`: the climb, at the path's `j`th node (19), its height `j` (22). -/
def PCl (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i n h k pre s post j, TreeAt rt σ0 m0 fs ns i n h k k (freedTo n k j) g d ∧ Left n k g ∧
    Split m0.dmem n h k pre s post ∧ j < pre.length ∧ g 19 = (stepAt n k j).addr ∧
    g 22 = BitVec.ofNat 64 j

/-- `cc`: the `free` of the path's `j`th node (19); its parent (25), the edge's index (24), the
parent's height (22). -/
def PCc (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i n h k pre s post j, TreeAt rt σ0 m0 fs ns i n h k k (freedTo n k j) g d ∧ Left n k g ∧
    Split m0.dmem n h k pre s post ∧ j < pre.length ∧ g 19 = (stepAt n k j).addr ∧
    g 25 = (stepAt n k (j + 1)).addr ∧ g 24 = BitVec.ofNat 64 (stepAt n k (j + 1)).idx ∧
    g 22 = BitVec.ofNat 64 (j + 1)

/-- `ca`: after the `free`, the parent (25), the edge's index (24), its height (22). -/
def PCa (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i n h k pre s post j, TreeAt rt σ0 m0 fs ns i n h k k (freedTo n k (j + 1)) g d ∧ Left n k g ∧
    Split m0.dmem n h k pre s post ∧ j < pre.length ∧ g 25 = (stepAt n k (j + 1)).addr ∧
    g 24 = BitVec.ofNat 64 (stepAt n k (j + 1)).idx ∧ g 22 = BitVec.ofNat 64 (j + 1)

/-! ### The descent to the next leaf edge -/

/-- What the descent keeps: the climbed nodes freed, the entry's node (25), index (24), height
(22). -/
def BaseN (i : Nat) (n : Node) (h k : Nat) (pre : List Step) (s : Step) (post : List Step)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  TreeAt rt σ0 m0 fs ns i n h k k (pre.map Step.blk) g d ∧ Left n k g ∧
    Split m0.dmem n h k pre s post ∧ pre ≠ [] ∧ g 25 = s.addr ∧ g 22 = BitVec.ofNat 64 pre.length ∧
    g 24 = BitVec.ofNat 64 s.idx

/-- `nr`: a step at a time, the edge word (26) `height - done` (27) loads from the leaf edge; the
height's low three bits (28). -/
def PNr (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i n h k pre s post, BaseN rt σ0 m0 fs ns i n h k pre s post g d ∧
    (g 27).toNat < (g 28).toNat ∧ (g 28).toNat = (g 22).toNat % 8 ∧
    SlotD m0.dmem (restBlocks n k) (pre.map Step.blk) (frontEdge n (k + 1))
      ((g 22).toNat - (g 27).toNat) (g 26)

/-- `nx j`: by 8, the steps left (29): at `j = 0` the edge word (26), else the node (19). -/
def PNx (j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i n h k pre s post, BaseN rt σ0 m0 fs ns i n h k pre s post g d ∧
    8 ∣ (g 29).toNat ∧ 8 ≤ (g 29).toNat ∧
    if j = 0 then
      SlotD m0.dmem (restBlocks n k) (pre.map Step.blk) (frontEdge n (k + 1)) (g 29).toNat (g 26)
    else
      NodeD m0.dmem (restBlocks n k) (pre.map Step.blk) (frontEdge n (k + 1)) ((g 29).toNat - j) (g 19)

/-! ### The end -/

/-- `zd`: an empty tree's descent to its first leaf, a step at a time (as `rd`). -/
def PZd (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i n h, TreeAt rt σ0 m0 fs ns i n h 0 0 [] g d ∧ count n = 0 ∧ (g 22).toNat = h ∧
    (g 27).toNat < (g 28).toNat ∧ (g 28).toNat = h % 8 ∧
    NodeD m0.dmem (restBlocks n 0) [] (frontEdge n 0) (h - (g 27).toNat) (g 19)

/-- `zx j`: by 8. -/
def PZx (j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i n h, TreeAt rt σ0 m0 fs ns i n h 0 0 [] g d ∧ count n = 0 ∧ 8 ∣ (g 29).toNat ∧
    8 ≤ (g 29).toNat ∧ NodeD m0.dmem (restBlocks n 0) [] (frontEdge n 0) ((g 29).toNat - j) (g 19)

/-- `z`: no entry left, the path's `j`th node (19), the first `j` freed. -/
def PZ (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i n h k j, TreeAt rt σ0 m0 fs ns i n h k k (freedTo n k j) g d ∧ count n ≤ k ∧
    j < (path n k).length ∧ g 19 = (stepAt n k j).addr

/-- `zl`: its `free`, below the root; its parent (25). -/
def PZl (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i n h k j, TreeAt rt σ0 m0 fs ns i n h k k (freedTo n k j) g d ∧ count n ≤ k ∧
    j + 1 < (path n k).length ∧ g 19 = (stepAt n k j).addr ∧ g 25 = (stepAt n k (j + 1)).addr

/-- `za`: after it, the parent (25). -/
def PZa (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i n h k j, TreeAt rt σ0 m0 fs ns i n h k k (freedTo n k (j + 1)) g d ∧ count n ≤ k ∧
    j + 1 < (path n k).length ∧ g 25 = (stepAt n k (j + 1)).addr

/-- `zc`: the root's `free` (19). -/
def PZc (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i n h k j, TreeAt rt σ0 m0 fs ns i n h k k (freedTo n k j) g d ∧ count n ≤ k ∧
    j + 1 = (path n k).length ∧ g 19 = (stepAt n k j).addr

end

end

end ProverAsm.Bus.X64.LayoutOf.DropForms
