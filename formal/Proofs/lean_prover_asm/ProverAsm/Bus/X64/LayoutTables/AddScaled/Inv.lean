module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Cuts
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Measure
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Model
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Occupancy
public import ProverAsm.Bus.X64.LayoutTables.ContractCallees
public import ProverAsm.Bus.X64.LayoutTables.Frame
public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Descent

/-!
# `Form::add_scaled`: the facts its cuts carry

The function from `m0`, `self` (`reg m0 .rdi`) holding `f` in the tree `tf`, `other` (`reg m0 .rsi`)
holding `g` in the tree `tg`: after `k` of `other`'s entries `self` holds `fk k`, `f` with the first `k`
of `g`'s terms added (`FormRs.addScaled` of the prefix). Every cut carries `World`: the runtime at some
`σ` (`RtOk`), `self` a sorted form in a tree `n` whose blocks, with the spare blocks `xs` (the key's
clone until it is freed or in the tree), replace `tf`'s among the live blocks, each `tf`'s or new.

`other` is read only, its memory `m0`'s (`Frame.mine_kept`): `OtherAt t h` its tree `t` at height `h`.
Its front is DyingNext's model with nothing freed: the lazy root's descent `PLd`, `PLx`, `PLt` as
`PRd`, `PRx`, `PRt`; the climb `PAc` along `Split`'s nodes `pre`; the descent below the entry's node
`PEd`, `PEx` as `PNr`, `PNx`; the entry `PKv` (`kvAt`, `Split`). From the entry on, `Got k t` names the
entry's key `m` and coefficient `c` (`g.terms[k]`), the coefficient's limbs in the frame (25, 26, 27),
the front after it (23, 24) and the entries left (22).

The search is `AddScaled.search` in `self`'s tree `T`: at node 30 below the parents `ctx`, `Around T m
ctx nd` (the entries before `nd`'s below `m`, those after above it). Found (`PFd`), the entry's key in
`self`'s node 30 at index 49; not found at a leaf (`PVac`), the leaf edge 49. The value's update `PV`,
`PV2`: the tree holds the entry of `m`, its value 51 the old coefficient's.

The insertion's cuts (`insertCuts`) state their own facts; they start from `PVac` and end at `PV`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Model.Layout.Verifier
open ProverAsm.Bus.X64.LayoutOf.DyingNext (count frontEdge kvAt Split stepAt NodeD SlotD nodeBlocks Step)

set_option Elab.async false

@[expose] public section

/-- `f` with the first `k` of `g`'s terms added, each times `E::ONE`. -/
def fk (f g : FormRs) (k : Nat) : FormRs := f.addScaled ⟨g.terms.take k⟩ 1

/-- The three limbs of `x`. -/
def Limbs (x : E) (a b c : BitVec 64) : Prop :=
  x = eNew (UInt64.ofBitVec a) (UInt64.ofBitVec b) (UInt64.ofBitVec c)

section
variable [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (f g : FormRs)
  (tf tg : Option Node)

/-! ## The memory -/

/-- **The world at a cut**: the runtime at `σ`; `self` holds the sorted form `fc` in the tree `n`; `n`'s
blocks and the spare blocks `xs` replace `tf`'s among the live blocks, each `tf`'s or handed out since the
entry, pairwise apart; a leaf `self` stays a leaf while it has at most eleven terms, and so does a null-root one
once its root is allocated (a leaf, height `0`); an occupied `tf` keeps the tree occupied. -/
def World (σ : RtState) (fc : FormRs) (n : Option Node) (xs : List (BitVec 64 × Nat)) (d : MachineData) :
    Prop :=
  RtOk rt σ0 m0 σ d ∧ d.df = false ∧ FormAt d.dmem (reg m0 .rdi) fc n ∧ fc.Sorted ∧
    SwapLive σ0 σ (formBlocks tf) (formBlocks n ++ xs) ∧
    (∀ b ∈ formBlocks n ++ xs, b ∈ formBlocks tf ∨ NewBlk σ0 m0 σ d b.1 b.2) ∧
    (formBlocks n ++ xs).Pairwise (fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) ∧
    (HeightsAt m0.dmem (reg m0 .rdi) 1 0 → HeightsAt d.dmem (reg m0 .rdi) 1 0 ∨ 12 ≤ fc.terms.length) ∧
    (UsizeAt m0.dmem (reg m0 .rdi) 0 → HeightsAt d.dmem (reg m0 .rdi) 1 0 ∨ 12 ≤ fc.terms.length ∨ n = none) ∧
    (Occupied tf → Occupied n)

/-- **The world's runtime part**: the runtime at `σ`; the blocks `bl` replace `tf`'s among the live
blocks, each `tf`'s or handed out since the entry, pairwise apart. `World` is this with `self`'s form in
the blocks' tree (`world_m`). -/
def WorldM (σ : RtState) (bl : List (BitVec 64 × Nat)) (d : MachineData) : Prop :=
  RtOk rt σ0 m0 σ d ∧ d.df = false ∧ SwapLive σ0 σ (formBlocks tf) bl ∧
    (∀ b ∈ bl, b ∈ formBlocks tf ∨ NewBlk σ0 m0 σ d b.1 b.2) ∧ bl.Pairwise (fun b b' ↦ Apart b.1 b.2 b'.1 b'.2)

/-- `other`'s tree `t` at height `h`, in the entry's memory. -/
def OtherAt (t : Node) (h : Nat) : Prop :=
  tg = some t ∧ UsizeAt m0.dmem (reg m0 .rsi) t.addr.toNat ∧ UsizeAt m0.dmem (off (reg m0 .rsi) 8) h ∧
    UsizeAt m0.dmem (off (reg m0 .rsi) 16) g.terms.length ∧ NodeAt m0.dmem h none t ∧ t.entries = g.terms

/-- **After `k` of `other`'s entries**, `k` below their count: `self` holds `fk f g k` in some tree, no
spare block; the entries left (22) `count t - k`. -/
def Base (t : Node) (h k : Nat) (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  OtherAt m0 g tg t h ∧ k < count t ∧ g' 22 = BitVec.ofNat 64 (count t - k) ∧
    ∃ σ n, World rt σ0 m0 tf σ (fk f g k) n [] d

/-! ## The loop and `other`'s front -/

/-- `o0`: the first entry, `other`'s root (23) and height (24). -/
def PO0 (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ t h, Base rt σ0 m0 f g tf tg t h 0 g' d ∧ g' 23 = t.addr ∧ (g' 24).toNat = h

/-- `o1`: the entry `k > 0`, the front's leaf (23) and index (24). -/
def PO1 (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ t h k, Base rt σ0 m0 f g tf tg t h k g' d ∧ 0 < k ∧ frontEdge t k = (g' 23, (g' 24).toNat)

/-- `ld`: the lazy root's descent a step at a time, the node (32) at height `h - done` (35); the
height's low three bits (36). -/
def PLd (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ t h, Base rt σ0 m0 f g tf tg t h 0 g' d ∧ (g' 24).toNat = h ∧ (g' 35).toNat < (g' 36).toNat ∧
    (g' 36).toNat = h % 8 ∧ NodeD m0.dmem (nodeBlocks t) [] (frontEdge t 0) (h - (g' 35).toNat) (g' 32)

/-- `lx j`: the lazy root's descent by 8, the node (32) at height `left - j` (35). -/
def PLx (j : Nat) (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ t h, Base rt σ0 m0 f g tf tg t h 0 g' d ∧ 8 ∣ (g' 35).toNat ∧ 8 ≤ (g' 35).toNat ∧
    NodeD m0.dmem (nodeBlocks t) [] (frontEdge t 0) ((g' 35).toNat - j) (g' 32)

/-- `lt`: the first leaf (32). -/
def PLt (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ t h, Base rt σ0 m0 f g tf tg t h 0 g' d ∧ frontEdge t 0 = (g' 32, 0)

/-- `ac`: the climb at the path's `j`th node (32), its height (35), its parent (36), the entry `k` above
it (`Split`'s `s`). -/
def PAc (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ t h k pre s post j, Base rt σ0 m0 f g tf tg t h k g' d ∧ Split m0.dmem t h k pre s post ∧
    j < pre.length ∧ g' 32 = (stepAt t k j).addr ∧ g' 36 = (stepAt t k (j + 1)).addr ∧
    (g' 35).toNat = j

/-- What the descent below the entry `k`'s node keeps: the node (32), its index (33), its height (31). -/
def BaseE (t : Node) (h k : Nat) (pre : List Step) (s : Step) (post : List Step)
    (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base rt σ0 m0 f g tf tg t h k g' d ∧ Split m0.dmem t h k pre s post ∧ pre ≠ [] ∧ g' 32 = s.addr ∧
    (g' 33).toNat = s.idx ∧ (g' 31).toNat = pre.length

/-- `ed`: the descent a step at a time, the edge's word (36), the steps done (35), the height's low
three bits (34). -/
def PEd (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ t h k pre s post, BaseE rt σ0 m0 f g tf tg t h k pre s post g' d ∧ (g' 35).toNat < (g' 34).toNat ∧
    (g' 34).toNat = pre.length % 8 ∧
    SlotD m0.dmem (nodeBlocks t) [] (frontEdge t (k + 1)) (pre.length - (g' 35).toNat) (g' 36)

/-- `ex j`: the descent by 8: at `j = 0` the edge's word (36), else the node (36); the steps left (35). -/
def PEx (j : Nat) (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ t h k pre s post, BaseE rt σ0 m0 f g tf tg t h k pre s post g' d ∧ 8 ∣ (g' 35).toNat ∧
    8 ≤ (g' 35).toNat ∧
    if j = 0 then SlotD m0.dmem (nodeBlocks t) [] (frontEdge t (k + 1)) (g' 35).toNat (g' 36)
    else NodeD m0.dmem (nodeBlocks t) [] (frontEdge t (k + 1)) ((g' 35).toNat - j) (g' 36)

/-- `kv`: the entry `k` at index 33 of node 32 (`kvAt`), three times the index (34); the front after it
(23, 24). -/
def PKv (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ t h k, Base rt σ0 m0 f g tf tg t h k g' d ∧ kvAt t h k = (g' 32, (kvAt t h k).2.1, (g' 33).toNat) ∧
    (g' 34).toNat = 3 * (g' 33).toNat ∧ frontEdge t (k + 1) = (g' 23, (g' 24).toNat)

/-! ## The entry's key -/

/-- **The entry `k` handed out**: its key `m` in the buffer `kb` (a block of `other`'s tree), its
coefficient `c`, `g`'s term `k`; the coefficient's limbs at `288(%rsp)` (25, 26, 27), the front after it
(23, 24), the entries left (22) `count t - k`. -/
def Got (t : Node) (h k : Nat) (kb : Buf) (m : List Nat) (c : E) (g' : Nat → BitVec 64) : Prop :=
  OtherAt m0 g tg t h ∧ k < count t ∧ g.terms[k]? = some (m, c) ∧
    (UsizesAt m0.dmem (off (kvAt t h k).1 (8 + 24 * (kvAt t h k).2.2)) kb m ∧
      (kb.cap ≠ 0 → (kb.ptr, 8 * kb.cap) ∈ formBlocks tg)) ∧ Limbs c (g' 25) (g' 26) (g' 27) ∧
    frontEdge t (k + 1) = (g' 23, (g' 24).toNat) ∧ g' 22 = BitVec.ofNat 64 (count t - k)

/-- The spare blocks `xs`, each handed out since the entry. -/
def Spare (σ : RtState) (xs : List (BitVec 64 × Nat)) (d : MachineData) : Prop :=
  ∀ b ∈ xs, NewBlk σ0 m0 σ d b.1 b.2

/-- `kc1`, `kc2`: after `malloc(8 · len)` (39): the key's bytes (38), its length (29) and `8 · len`
(37); the result null, or (`kc2`: always) a new block, the world's spare one. -/
def PKc (nonNull : Bool) (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ t h k kb m c, Got m0 g tg t h k kb m c g' ∧ g' 38 = kb.ptr ∧ (g' 29).toNat = m.length ∧
    (g' 37).toNat = 8 * m.length ∧ 0 < m.length ∧
    ((g' 39 = 0 ∧ nonNull = false) ∨
      (g' 39 ≠ 0 ∧ (g' 39).toNat % 8 = 0 ∧ ∃ σ n, World rt σ0 m0 tf σ (fk f g k) n [(g' 39, 8 * m.length)] d ∧
        Spare σ0 m0 σ [(g' 39, 8 * m.length)] d))

/-- The key's clone (28), its length (29): the buffer of capacity `len` (the dangling `8` for an empty
key), its blocks `xs` (none for an empty key). -/
def Clone (m : List Nat) (xs : List (BitVec 64 × Nat)) (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  (g' 29).toNat = m.length ∧ (∀ i (hi : i < m.length), UsizeAt d.dmem (off (g' 28) (8 * i)) m[i]) ∧
    xs = (Buf.mk m.length (g' 28)).block 8 ∧ (m = [] → g' 28 = 8#64) ∧ (g' 28).toNat % 8 = 0

/-- `kc3` (and `k0`, `PK0`): the key's clone (28) made; `self` holds `fk f g k`, the clone a spare block. -/
def PCl (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ t h k kb m c σ n xs, Got m0 g tg t h k kb m c g' ∧ World rt σ0 m0 tf σ (fk f g k) n xs d ∧
    Clone m xs g' d ∧ Spare σ0 m0 σ xs d

/-- `k0`: an empty key (29), its clone the dangling `8`. -/
def PK0 (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  PCl rt σ0 m0 f g tf tg g' d ∧ g' 29 = 0

/-- `er`, `er2`: `self` empty, after `malloc(544)` (39) for its root: null, or (`er2`: always) a new
block, with the clone the world's spare ones. -/
def PEr (nonNull : Bool) (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ t h k kb m c xs, Got m0 g tg t h k kb m c g' ∧
    ((g' 39 = 0 ∧ nonNull = false) ∨
      (g' 39 ≠ 0 ∧ (g' 39).toNat % 16 = 0 ∧ ∃ σ, World rt σ0 m0 tf σ (fk f g k) none ((g' 39, 544) :: xs) d ∧
        Clone m xs g' d ∧ Spare σ0 m0 σ ((g' 39, 544) :: xs) d))

/-! ## The search -/

/-- **The search at node `nd`** (30) of `self`'s tree `T` (height `H`), below the parents `ctx`, at height
`hl`: the entry `k`'s key `m` in its clone (28, 29), a spare block. -/
def Search (t : Node) (h k : Nat) (kb : Buf) (m : List Nat) (c : E) (T : Node) (H : Nat) (ctx : Path)
    (nd : Node) (hl : Nat) (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ σ xs, Got m0 g tg t h k kb m c g' ∧ World rt σ0 m0 tf σ (fk f g k) (some T) xs d ∧
    Clone m xs g' d ∧ Spare σ0 m0 σ xs d ∧ UsizeAt d.dmem (off (reg m0 .rdi) 8) H ∧ Around T m ctx nd ∧
        ctx.length + hl = H ∧
    PathShape hl ctx ∧ NodeAt d.dmem hl (ctx.head?.map fun q ↦ (q.1.addr, q.2)) nd ∧ g' 30 = nd.addr

/-- `sn`: the node (30), its height (31). -/
def PSn (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ t h k kb m c T H ctx nd, Search rt σ0 m0 f g tf tg t h k kb m c T H ctx nd (g' 31).toNat g' d

/-- The scan at key `i` of `nd`: the keys before it below `m`; the length (40), the keys' end (41). -/
def Scan (m : List Nat) (nd : Node) (i : Nat) (g' : Nat → BitVec 64) : Prop :=
  i ≤ nd.keys.length ∧ (g' 40).toNat = nd.keys.length ∧ g' 41 = off nd.addr (8 + 24 * nd.keys.length) ∧
    ∀ j (hj : j < nd.keys.length), j < i → monoCmp m nd.keys[j].2.1 = .gt

/-- `sk i`: key `i` of the node. -/
def PSk (i : Nat) (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ t h k kb m c T H ctx nd, Search rt σ0 m0 f g tf tg t h k kb m c T H ctx nd (g' 31).toNat g' d ∧
    Scan m nd i g'

/-- `sw i`: key `i`'s words from 44: its buffer (43) and length (46), the shorter length (45), the words
before 44 equal. -/
def PSw (i : Nat) (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ t h k kb m c T H ctx nd, Search rt σ0 m0 f g tf tg t h k kb m c T H ctx nd (g' 31).toNat g' d ∧
    Scan m nd i g' ∧ ∃ hi : i < nd.keys.length, g' 43 = nd.keys[i].1.ptr ∧
      (g' 46).toNat = nd.keys[i].2.1.length ∧ (g' 45).toNat = min m.length nd.keys[i].2.1.length ∧
      (g' 44).toNat < (g' 45).toNat ∧ m.take (g' 44).toNat = nd.keys[i].2.1.take (g' 44).toNat

/-- `sd`: down edge 42 of the internal node, where `findKey` stops without `m`; the height left (31) one
less. -/
def PSd (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ t h k kb m c T H ctx nd hl, Search rt σ0 m0 f g tf tg t h k kb m c T H ctx nd hl g' d ∧ 0 < hl ∧
    (g' 31).toNat + 1 = hl ∧ findKey m nd.keys = ((g' 42).toNat, false)

/-- `fd`: found, `m` the node's key 49. -/
def PFd (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ t h k kb m c T H ctx nd hl, Search rt σ0 m0 f g tf tg t h k kb m c T H ctx nd hl g' d ∧
    findKey m nd.keys = ((g' 49).toNat, true)

/-- `vac`: not found at a leaf, the edge 49 where `m` goes; the leaf's length (40), its keys (56). -/
def PVac (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ t h k kb m c T H ctx nd, Search rt σ0 m0 f g tf tg t h k kb m c T H ctx nd 0 g' d ∧
    findKey m nd.keys = ((g' 49).toNat, false) ∧ (g' 40).toNat = nd.keys.length ∧ g' 56 = off nd.addr 8

/-! ## The value -/

/-- **The entry `k`'s key in `self`'s tree** `T` (no spare block), at index 49 of node 30 below the
parents `ctx` (the node at a height `hl`, the parents above it); its value plus `c` gives
`fk f g (k + 1)`. -/
def HitAt (t : Node) (h k : Nat) (c : E) (T : Node) (ctx : Path) (nd : Node) (g' : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  ∃ kb m σ fc, Got m0 g tg t h k kb m c g' ∧ World rt σ0 m0 tf σ fc (some T) [] d ∧ fc.terms = T.entries ∧
    plug ctx nd = T ∧ g' 30 = nd.addr ∧ (∃ hl, PathShape hl ctx ∧ Shape hl nd) ∧
    ∃ hi : (g' 49).toNat < nd.keys.length,
      nd.keys[(g' 49).toNat].2.1 = m ∧
      (plug ctx (nd.setKey (g' 49).toNat (nd.keys[(g' 49).toNat].1, m, nd.keys[(g' 49).toNat].2.2 + 1 * c))).entries =
        (fk f g (k + 1)).terms

/-- `fd`'s `free`, `ff`: the clone freed, or `v`: the value's update next. -/
def PV (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ t h k c T ctx nd, HitAt rt σ0 m0 f g tf tg t h k c T ctx nd g' d

/-- `v2`: after `E::ONE * c` (52, 53, 54); three times the index (50), the value (51), the entries left
after this one (55). -/
def PV2 (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ t h k c T ctx nd, HitAt rt σ0 m0 f g tf tg t h k c T ctx nd g' d ∧ Limbs (1 * c) (g' 52) (g' 53) (g' 54) ∧
    (g' 50).toNat = 3 * (g' 49).toNat ∧ g' 51 = off nd.addr (272 + 24 * (g' 49).toNat) ∧
    g' 55 = g' 22 - 1

end

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
