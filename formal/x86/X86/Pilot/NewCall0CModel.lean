module

public import X86.Pilot.NewCall0XModel
public import X86.Pilot.RV2Model
public import X86.Pilot.LayoutOfDefs
public import X86.Pilot.GrpOrdModel

/-!
# `__aggregate_with`'s witness task (`New_call`): a child slot's meaning

For `i < n_children` the slot is (`crates/aggregation/src/node.rs`)
```
let summary = verifier::replay_unchecked(guest.stacked_bytecode().len(), guest.fiat_shamir_iv(), &pi, proof)
    .map_err(|_| AggregateError::InvalidChild)?;
let fresh: Vec<F128> = summary.bytecode_point.iter().copied().map(from_scalar).collect();
Ok((fresh, gen_verify(kbc, proof, &summary)?))
```
Every error is `InvalidChild`, so the replay's model (`rpl`) is an `Option`. It is `verifier::replay` (`lib.rs`) on
the transcript's observable state (`RV2.WS`), each call its callee's model (`RVKc`, `RV2`), `layout::sizes` (`sizes`)
and `bus::replay_bus` (`bus`) as the Rust computes them; the challenges a sumcheck keeps (`rsc`) from `RVKc.rsIter`.
`gen_verify` (`child.rs`, `gv`) over the layout `layout_of` computes (`LayoutOf`'s model over the image in memory),
`leaf::layout`'s offsets (`LayoutOf.offsets`), `col_kappa_sources` (`ColKappa.colKappaSources`), `group_order`
(`GrpOrdModel`), and `merkle_hints` (`mh`) with Keccak-256 over bytes (`kec`).

The child's inputs (`cIn`): the stream and the proof record of `children[i].1.proof` (closure words 16, 24; 160 bytes
a child, the proof at 112: the stream's pointer and length at 8 and 16, the openings at 32 and 40), the guest's
bytecode length (word 120) and Fiat-Shamir IV (at 128), `public_inputs[i]`'s 32 bytes, `kbc`.
-/

namespace X86.Pilot.NewCall0CModel

open X86 X86.Model X86.Model.Keccak X86.Model.Sponge X86.Pilot.ADCallees X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0XModel

@[expose] public section

/-- An extension-field element: its limbs `c0`, `c1`. -/
abbrev E := BitVec 64 × BitVec 64
abbrev WS := RV2.WS

/-- A callee's result as an option. -/
def opt : RV2.Res → Option WS
  | .ok x => some x
  | .error _ => none

/-! ## The replay's callees on `WS` -/

section
variable (z : RVKc.Strm)

def skS (c : Nat) : WS → Option WS := fun x => opt (RV2.lift (RVKc.skipScalars z c) x)
def gr (b : Nat) : WS → Option WS := fun x => opt (RV2.lift (RVKc.grindCheck z b) x)
def ns : WS → Option WS := fun x => opt (RV2.lift (RVKc.nextScalar z) x)
def rs (c t : Nat) : WS → Option WS := fun x => opt (RV2.lift (RVKc.replaySumcheck z c t) x)
/-- `n` next scalars. -/
def nsN : Nat → WS → Option WS
  | 0, x => some x
  | n + 1, x => (ns z x).bind (nsN n)

/-- `replay_sumcheck(transcript, count, rounds, _, Some(&mut v))`: its challenges and the state. -/
def rsc (count rounds : Nat) (x : WS) : Option (List E × WS) :=
  let r := RVKc.rsIter z count rounds ⟨x.1, x.2.1, [], false⟩
  if r.err then none else some (r.chs.map fun l => (l.getD 0 0, l.getD 1 0), (r.s, r.off, x.2.2))

end

/-- `k` samples and their values, in order. -/
def smps : Nat → WS → List E × WS
  | 0, x => ([], x)
  | k + 1, x => ((sample x.1).2 :: (smps k ((sample x.1).1, x.2)).1, (smps k ((sample x.1).1, x.2)).2)

/-! ## `layout::sizes` -/

/-- `TABLE_LOG_FLOORS`, the stacked widths, the push blocks, `TABLE_WIDTHS`. -/
def floors : List Nat := [0, 0, 0, 0, 0, 9]
def stackedW : List Nat := [13, 13, 7, 14, 14, 28]
def pushB : List Nat := [5, 5, 3, 5, 5, 28]
def tableW : List Nat := [13, 13, 7, 14, 14, 92]

/-- `log2_ceil` of a `u64`. -/
def lc (v : Nat) : Nat := RVKc.log2Ceil v

/-- The layout's sizes: `log_memory`, `log_bytecode - BUS_BITS`, `stack_log`, the tables' log heights. -/
structure Sz where
  lm : Nat
  lb : Nat
  sl : Nat
  hs : List Nat

/-- `layout::sizes(bytecode_len, log_memory, table_rows)`: `log2_strict` of the bytecode length, the ranges
(`log_memory` 1 to 30, each row count at most `2 ^ 30`, `log_bytecode` 4 to 34), the heights, `q_keccak = log_steps +
slot_bits()` (6 at depth 12), the stack's words and `stack_log = max(16, log2_ceil(words))`. -/
def sizes (bl lm : Nat) (rows : List Nat) : Option Sz :=
  if ¬(bl ≠ 0 ∧ 2 ^ Nat.log2 bl = bl) then none
  else if ¬(1 ≤ lm ∧ lm ≤ 30 ∧ rows.all (· ≤ 2 ^ 30) = true ∧ 4 ≤ Nat.log2 bl ∧ Nat.log2 bl ≤ 34) then
    none
  else
    let hs := (rows.zip floors).map fun p => max (lc p.1) p.2
    let words := 3 * 2 ^ lm + 2 ^ (Nat.log2 bl - 4) + 2 ^ (hs.getD 5 0 + 6) +
      ((stackedW.zip hs).map fun p => p.1 * 2 ^ p.2).sum
    some ⟨lm, Nat.log2 bl - 4, max 16 (lc words), hs⟩

/-! ## `bus::replay_bus` -/

/-- The push side's rows and its depth. -/
def busRows (s : Sz) : Nat := 1 + 2 ^ s.lm + 2 ^ s.lb + ((pushB.zip s.hs).map fun p => p.1 * 2 ^ p.2).sum
def busDepth (s : Sz) : Nat := lc (busRows s)

/-- A layer's step: 1 at an odd layer, else 2. -/
def stp (layer : Nat) : Nat := if layer % 2 = 1 then 1 else 2

/-- A GKR layer at `layer`, the point `pt`: `grind_check(grinding_bits(N_TREES - 1))`, `sample`, the sumcheck
(`(1 << step) + 1` coefficients, `pt.len()` rounds, its challenges `x`), `skip_scalars(N_TREES << step)`,
`grind_check(grinding_bits(step << (layer == step)))`, then `step` samples inserted before `x`. -/
def layer1 (z : RVKc.Strm) (layer : Nat) (pt : List E) (x : WS) : Option (List E × WS) := do
  let x ← gr z (RVKc.grindingBits 2) x
  let x := ((sample x.1).1, x.2)
  let (xs, x) ← rsc z (2 ^ stp layer + 1) pt.length x
  let x ← skS z (3 * 2 ^ stp layer) x
  let x ← gr z (RVKc.grindingBits (stp layer * (if layer = stp layer then 2 else 1))) x
  some ((smps (stp layer) x).1 ++ xs, (smps (stp layer) x).2)

/-- The layers from `layer` down to 0, `f` the fuel. -/
def layers (z : RVKc.Strm) : Nat → Nat → List E → WS → Option (List E × WS)
  | 0, _, pt, x => some (pt, x)
  | f + 1, layer, pt, x =>
    if layer = 0 then some (pt, x) else (layer1 z layer pt x).bind fun r => layers z f (layer - stp layer) r.1 r.2

/-- **`replay_bus(sizes, transcript)`**: the depth below 64, `grind_check(bus_grinding_bits(depth))`,
`skip_samples(17)`, `skip_scalars(2)`, the layers, `skip_scalars(5)`, the point truncated to `log_bytecode`, the
bytecode's sumcheck (`3`, `BUS_BITS` rounds, its challenges appended), `next_scalar`. -/
def bus (z : RVKc.Strm) (s : Sz) (x : WS) : Option (List E × WS) :=
  if ¬busDepth s < 64 then none
  else do
    let x ← gr z (RVKc.grindingBits (2 ^ busDepth s)) x
    let x := (skip 17 x.1, x.2)
    let x ← skS z 2 x
    let (pt, x) ← layers z 64 (busDepth s) [] x
    let x ← skS z 5 x
    let (cs, x) ← rsc z 3 4 x
    let x ← ns z x
    some (pt.take s.lb ++ cs, x)

/-! ## `replay` -/

/-- What a child's replay reads: the stream, the proof record, the bytecode length. -/
structure CP where
  z : RVKc.Strm
  pr : BitVec 64
  bl : Nat

/-- The replay's `Summary`, as `gen_verify` and the slot read it. -/
structure Sm where
  lm : Nat
  rows : List Nat
  rate : Nat
  pt : List E

section
variable [XHostV]

/-- `replay_whir`'s inputs at `stack_log` `n` and rate `r`: `derive_config`'s table entry from memory. -/
def wpC (P : CP) (n r : Nat) : RV2.WP :=
  ⟨P.z, P.pr, n, r, word P.z.d (WdcModel.T + BitVec.ofNat 64 (240 * (r - 1) + 16 * (n - 16))),
    (word P.z.d (WdcModel.T + BitVec.ofNat 64 (240 * (r - 1) + 16 * (n - 16) + 8))).toNat⟩

/-- After the bus: the table sumcheck (`grind_check(grinding_bits(4))`, `sample`, `replay_sumcheck(4, max height)`,
each table's columns), the public input's `sample`, `replay_keccak` at the KECCAK height and depth 12, the ring
switch (`grind_check(13)`, `skip_samples(16)`), `sample`, `replay_whir`, `finish`. -/
def tail (P : CP) (s : Sz) (rate : Nat) (x : WS) : Option WS := do
  let x ← gr P.z (RVKc.grindingBits 4) x
  let x := ((sample x.1).1, x.2)
  let x ← rs P.z 4 (s.hs.foldl max 0) x
  let x ← tableW.foldlM (fun x w => skS P.z w x) x
  let x := ((sample x.1).1, x.2)
  let x ← opt (RV2.lift (RVKc.replayKeccak P.z (s.hs.getD 5 0) 12 (s.hs.getD 5 0)) x)
  let x ← gr P.z 13 x
  let x := (skip 16 x.1, x.2)
  let x := ((sample x.1).1, x.2)
  let x ← opt (RV2.replayWhir (wpC P s.sl rate) x)
  if x.2.1 = P.z.L ∧ x.2.2 = (wpC P s.sl rate).oc then some x else none

/-- The announced scalars' low limbs: `log_memory`, the six row counts, the rate. -/
def annLo (z : RVKc.Strm) (k : Nat) : Nat := (RVKc.c0 z k).toNat

/-- **`verifier::replay`** from `Transcript::new`'s sponge `s0`: the eight announced scalars, their high limbs zero,
the rate 1 to 4, `sizes`, `stack_log` 16 to 30, the root (`skip_scalars(2)`) and its OOD sample
(`grind_check(15)`, `skip_samples(stack_log)`, `next_scalar`), `replay_bus`, `tail`. -/
def rpl (P : CP) (s0 : Sponge) : Option Sm := do
  let x ← nsN P.z 8 (s0, 0, 0)
  if ¬(∀ k ∈ List.range 8, RVKc.c1 P.z k = 0) then none
  else if ¬(1 ≤ annLo P.z 7 ∧ annLo P.z 7 ≤ 4) then none
  else
    let rows := (List.range 6).map fun k => annLo P.z (k + 1)
    let s ← sizes P.bl (annLo P.z 0) rows
    if ¬(16 ≤ s.sl ∧ s.sl ≤ 30) then none
    else
      let x ← skS P.z 2 x
      let x ← gr P.z 15 x
      let x := (skip s.sl x.1, x.2)
      let x ← ns P.z x
      let (pt, x) ← bus P.z s x
      let _ ← tail P s (annLo P.z 7) x
      some ⟨annLo P.z 0, rows, annLo P.z 7, pt⟩

end

/-! ## Keccak-256 over bytes -/

/-- Eight little-endian bytes' word. -/
def leW (bs : List UInt8) : UInt64 := UInt64.ofNat (Nat.ofBytes (bs.take 8))

/-- A rate block (136 bytes) XORed into the state's first 17 lanes, then permuted. -/
def absorbB (s : KeccakState) (blk : List UInt8) : KeccakState :=
  keccakF1600 (Vector.ofFn fun j => if j.val < 17 then lane s j.val ^^^ leW (blk.drop (8 * j.val)) else lane s j.val)

/-- Keccak's padding to whole 136-byte blocks: `0x01`, zeros, `0x80` into the last byte. -/
def pad (bs : List UInt8) : List UInt8 :=
  let n := 136 - bs.length % 136
  if n = 1 then bs ++ [0x81] else bs ++ [0x01] ++ List.replicate (n - 2) 0 ++ [0x80]

/-- The blocks, `f` the fuel. -/
def absorbAll : Nat → KeccakState → List UInt8 → KeccakState
  | 0, s, _ => s
  | f + 1, s, bs => if bs.isEmpty then s else absorbAll f (absorbB s (bs.take 136)) (bs.drop 136)

/-- **Keccak-256** (`keccak256::hash`): the digest, the first four lanes' bytes. -/
def kec (bs : List UInt8) : List UInt8 :=
  let s := absorbAll (pad bs).length (Vector.ofFn fun _ => 0) (pad bs)
  (List.range 4).flatMap fun j => leBytesOf 8 (lane s j).toBitVec

/-- `hash_to_scalars`: the digest's halves as two elements (`c0`, `c1` little-endian each). -/
def h2s (h : List UInt8) : List V :=
  [BitVec.ofNat 64 (Nat.ofBytes ((h.drop 8).take 8)) ++ BitVec.ofNat 64 (Nat.ofBytes (h.take 8)),
    BitVec.ofNat 64 (Nat.ofBytes ((h.drop 24).take 8)) ++ BitVec.ofNat 64 (Nat.ofBytes ((h.drop 16).take 8))]

/-! ## `gen_verify` -/

section
variable [XHostV]

/-- A machine whose memory is `d` and RSI `kbc`: `layout_of`'s model reads nothing else of it. -/
def mD (d : DataMem) (kbc : BitVec 64) : MachineData := { dmem := d, regs := Reg64s.set64 {} .rsi kbc }

/-- `layout_of(kbc, log_memory, rows)`'s values `gen_verify` reads: the bus blocks, the taus, the placements. -/
noncomputable def pushL (d : DataMem) (kbc : BitVec 64) (sm : Sm) : List LayoutOf.BlockM :=
  LayoutOf.pushM (LeafCoord.gpw (mD d kbc)) (fun t => sm.rows.getD t 0) (LayoutOf.flOf (mD d kbc)) kbc
    (BitVec.ofNat 64 sm.lm) (LayoutOf.fpcOf (mD d kbc)) 6
noncomputable def pullL (d : DataMem) (kbc : BitVec 64) (sm : Sm) : List LayoutOf.BlockM :=
  LayoutOf.pullM (LeafCoord.gpw (mD d kbc)) (fun t => sm.rows.getD t 0) (LayoutOf.flOf (mD d kbc)) kbc
    (BitVec.ofNat 64 sm.lm) (LayoutOf.fpcOf (mD d kbc)) 6
def countL (d : DataMem) (kbc : BitVec 64) (sm : Sm) : List LayoutOf.BlockM :=
  LayoutOf.countM (LeafCoord.gpw (mD d kbc)) (fun t => sm.rows.getD t 0) 6
def tauL (sm : Sm) (t : Nat) : Nat := LayoutOf.tau (fun t => sm.rows.getD t 0) t
def ksL (kbc : BitVec 64) (sm : Sm) : List (Option (BitVec 64)) :=
  LayoutOf.kappas kbc (BitVec.ofNat 64 sm.lm) (tauL sm)

/-- `leaf::layout` of a side: its blocks' stack offsets and total. -/
def sideL (bs : List LayoutOf.BlockM) : Mso.OSt := LayoutOf.offsets (bs.map (·.kappa))

/-- The three sides. -/
noncomputable def sidesL (d : DataMem) (kbc : BitVec 64) (sm : Sm) : List (List LayoutOf.BlockM) :=
  [pushL d kbc sm, pullL d kbc sm, countL d kbc sm]

/-- `group_order(members)`: the members' places and groups insertion-sorted, each run's group counted. -/
def grpOrd (d : DataMem) (ms : List ((BitVec 64 × BitVec 64) × Bool)) : List V :=
  let gs := (List.range ms.length).map fun j => ((ms.take (j + 1)).filter (·.2)).length - 1
  let el : Nat → GrpOrd.El := fun j =>
    ((ms.getD j ((0, 0), false)).1.1, (ms.getD j ((0, 0), false)).1.2, BitVec.ofNat 64 (gs.getD j 0))
  (GrpOrd.runs (GrpOrd.srt el ms.length) ms.length).map fun g => cnt d g.toNat

/-- A column source's value. -/
def srcV (kbc : BitVec 64) : Option (Nat × ColKappa.Adj) → Option (BitVec 64 × BitVec 64)
  | some (s, a) => some (BitVec.ofNat 64 s, ColKappa.adjV kbc a)
  | none => none

/-- `col_group_order(kbc, placements)`'s members: each committed column with a source, a group starting where the
source changes. -/
def colMs (kbc : BitVec 64) (ps : List (BitVec 64 × BitVec 64)) : List ((BitVec 64 × BitVec 64) × Bool) :=
  ((ps.zip ColKappa.colKappaSources).foldl (fun (acc : List ((BitVec 64 × BitVec 64) × Bool) ×
      Option (BitVec 64 × BitVec 64)) pc =>
    match srcV kbc pc.2 with
    | some s => (acc.1 ++ [((0, pc.1.2), some s != acc.2)], some s)
    | none => acc) ([], none)).1

/-- A placeholder block. -/
def bm0 : LayoutOf.BlockM := ⟨0, 0, [], [], none⟩

/-- `block_group_order(blocks, sides)`'s members: per side its blocks at their offsets, a group starting at a side's
first block, a boundary block, or an owner change. -/
def blockMs (sides : List (List LayoutOf.BlockM)) : List ((BitVec 64 × BitVec 64) × Bool) :=
  (List.range 3).flatMap fun s =>
    let bs := sides.getD s []
    (List.range bs.length).map fun b =>
      ((BitVec.ofNat 64 s, (sideL bs).offs b),
        b == 0 || (bs.getD b bm0).owner.isNone || (bs.getD b bm0).owner != (bs.getD (b - 1) bm0).owner)

/-- `merkle_cap_depth(queries, depth)`. -/
def capDepth (q depth : Nat) : Nat :=
  let near := min (max (Nat.log2 (q.nextPowerOfTwo) - 5) 2) depth
  depth - (depth - near) / 6 * 6

/-! ### The Merkle openings -/

section
variable (P : CP)

def ob : BitVec 64 := word P.z.d (P.pr + BitVec.ofNat 64 32)
def oc : Nat := (word P.z.d (P.pr + BitVec.ofNat 64 40)).toNat
/-- Level `l`'s paths and their count. -/
def pp (l : Nat) : BitVec 64 := word P.z.d (ob P + BitVec.ofNat 64 (24 * l + 8))
def pl (l : Nat) : Nat := (word P.z.d (ob P + BitVec.ofNat 64 (24 * l + 16))).toNat
/-- Path `j` of level `l`: its leaf's words, its siblings, its leaf index. -/
def pA (l j : Nat) : BitVec 64 := pp P l + BitVec.ofNat 64 (56 * j)
def leafW (l j : Nat) : List (BitVec 64) :=
  (List.range (word P.z.d (pA P l j + BitVec.ofNat 64 16)).toNat).map fun t =>
    word P.z.d (word P.z.d (pA P l j + BitVec.ofNat 64 8) + BitVec.ofNat 64 (8 * t))
def nSib (l j : Nat) : Nat := (word P.z.d (pA P l j + BitVec.ofNat 64 40)).toNat
def sib (l j h : Nat) : List UInt8 :=
  bytesAt P.z.d (word P.z.d (pA P l j + BitVec.ofNat 64 32) + BitVec.ofNat 64 (32 * h)) 32
def lIdx (l j : Nat) : Nat := (word P.z.d (pA P l j + BitVec.ofNat 64 48)).toNat

/-- Level `l`'s tree depth and cap depth. -/
def dep (l : Nat) : Nat := if pl P l = 0 then 0 else nSib P l 0
def cd (l : Nat) : Nat := capDepth (pl P l) (dep P l)

/-- A leaf row's cells: one lane a cell at level 0, two after. -/
def rowV (l j : Nat) : List V :=
  let w := leafW P l j
  if l = 0 then w.map fun a => 0#64 ++ a
  else (List.range (w.length / 2)).map fun i => w.getD (2 * i + 1) 0 ++ w.getD (2 * i) 0

/-- The walk of path `j` up its siblings from height `h`: the node, the index, the path siblings' scalars, the cap's
nodes and the active flags. -/
structure MW where
  node : List UInt8
  idx : Nat
  sibs : List V
  nodes : Nat → List UInt8
  act : Nat → Bool

def walkH (l j : Nat) (w : MW) (h : Nat) : MW :=
  let s := sib P l j h
  let (lt, rt) := if w.idx % 2 = 0 then (w.node, s) else (s, w.node)
  let nd : Nat → List UInt8 := fun q => if q = w.idx then w.node else if q = w.idx ^^^ 1 then s else w.nodes q
  let ac : Nat → Bool := fun q => if q = w.idx / 2 then true else w.act q
  let w' : MW := if h < dep P l - cd P l then ⟨w.node, w.idx, w.sibs ++ h2s s, w.nodes, w.act⟩
    else ⟨w.node, w.idx, w.sibs, nd, ac⟩
  ⟨kec (lt ++ rt), w.idx / 2, w'.sibs, w'.nodes, w'.act⟩

/-- Path `j`'s walk from the leaf's hash. -/
def walk (l j : Nat) (nodes : Nat → List UInt8) (act : Nat → Bool) : MW :=
  (List.range (nSib P l j)).foldl (walkH P l j)
    ⟨kec ((leafW P l j).flatMap fun a => leBytesOf 8 a), 2 ^ dep P l + lIdx P l j, [], nodes, act⟩

/-- Level `l` from opening `j` on: the hints, the cap's nodes, the active flags. -/
def opens (l : Nat) (st : List Strm × (Nat → List UInt8) × (Nat → Bool)) (j : Nat) :
    List Strm × (Nat → List UInt8) × (Nat → Bool) :=
  let w := walk P l j st.2.1 st.2.2
  (hPush (hPush st.1 (nm "merkle_leaf_rows") (rowV P l j)) (nm "merkle_children") w.sibs,
    fun q => if q = 1 then w.node else w.nodes q, w.act)

/-- Level `l`'s pushes: each opening's, then the cap's nodes' scalars and the active flags. -/
def level (hs : List Strm) (l : Nat) : List Strm :=
  let r := (List.range (pl P l)).foldl (opens P l) (hs, fun _ => List.replicate 32 0, fun _ => false)
  hPush (hPush r.1 (nm "merkle_caps") ((List.range (2 * 2 ^ cd P l)).flatMap fun q => h2s (r.2.1 q)))
    (nm "merkle_cap_active") ((List.range (2 ^ cd P l)).map fun q => if r.2.2 q then 1 else 0)

/-- **`merkle_hints(hints, proof)`**: every level's pushes. -/
def mh (hs : List Strm) : List Strm := (List.range (oc P)).foldl (level P) hs

end

/-- The stream's first 8192 scalars as cells, zeros past its end. -/
def streamV (z : RVKc.Strm) : List V :=
  (List.range 8192).map fun j => if j < z.L then RVKc.c1 z j ++ RVKc.c0 z j else 0

/-- **`gen_verify(kbc, proof, &summary)`**: `None` (`InvalidChild`) for a stream past 8192 scalars or a side's `mu`
past 40; else the hints: the stream, `zc_tau_max`, `table_logs`, the column and block group orders, the Merkle
witness. -/
noncomputable def gv (d : DataMem) (kbc : BitVec 64) (P : CP) (sm : Sm) : Option (List Strm) :=
  if 8192 < P.z.L ∨ (sidesL d kbc sm).any (fun bs => 40 < (Mso.log2Ceil (sideL bs).tot).toNat) then none
  else
    let taus := (List.range 6).map (tauL sm)
    let hs := hPush [] (nm "stream") (streamV P.z)
    let hs := hPush hs (nm "zc_tau_max") [cnt d (taus.foldl max 0)]
    let hs := hPush hs (nm "table_logs") (taus.map (cnt d))
    let hs := hPush hs (nm "col_group_order") (grpOrd d (colMs kbc (LayoutOf.placements (ksL kbc sm))))
    let hs := hPush hs (nm "block_group_order") (grpOrd d (blockMs (sidesL d kbc sm)))
    some (mh P hs)

/-! ## The slot -/

variable [AllocModel]

/-- Child `i`'s entry, its proof, the guest. -/
def chA (m : MachineData) (i : Nat) : BitVec 64 := cw m 16 + BitVec.ofNat 64 (160 * i)
def prA (m : MachineData) (i : Nat) : BitVec 64 := chA m i + BitVec.ofNat 64 112
def gA (m : MachineData) : BitVec 64 := cw m 32
/-- `public_inputs[i]`. -/
def piA (m : MachineData) (i : Nat) : BitVec 64 := word m.dmem (cw m 8 + BitVec.ofNat 64 8) + BitVec.ofNat 64 (32 * i)
/-- `kbc`. -/
def kbcOf (m : MachineData) : BitVec 64 := word m.dmem (cw m 40)

/-- The child's replay inputs. -/
def cIn (m : MachineData) (i : Nat) : CP :=
  ⟨⟨m.dmem, word m.dmem (prA m i + BitVec.ofNat 64 8), (word m.dmem (prA m i + BitVec.ofNat 64 16)).toNat, false⟩,
    prA m i, (word m.dmem (gA m + BitVec.ofNat 64 120)).toNat⟩

/-- `Transcript::new`'s sponge: Keccak-f of the IV's and the public input's words, nothing pending. -/
def s0 (m : MachineData) (i : Nat) : Sponge :=
  ⟨keccakF1600 (Vector.ofFn fun j => UInt64.ofBitVec
    (if j.val < 4 then word m.dmem (gA m + BitVec.ofNat 64 (128 + 8 * j.val))
      else if j.val < 8 then word m.dmem (piA m i + BitVec.ofNat 64 (8 * (j.val - 4))) else 0)), [], none⟩

/-- **The child slot's model**: `None` for `Err(InvalidChild)`, else the fresh point and the hints. -/
noncomputable def chRes (m : MachineData) (i : Nat) : Option (List E × List Strm) :=
  (rpl (cIn m i) (s0 m i)).bind fun sm => (gv m.dmem (kbcOf m) (cIn m i) sm).map fun hs => (sm.pt, hs)

/-- The error's words. -/
def errWs : List (BitVec 64) := [BitVec.ofNat 64 (2 ^ 64 - 1), 2]

/-- **A child slot's meaning**: `Err(InvalidChild)`'s words, or the fresh vector (16-byte cells `c1 ++ c0` from the
point) and the hints. -/
noncomputable def RVc : SlotV := fun m i d ws =>
  match chRes m i with
  | some (pt, hs) => (ws.getD 2 0).toNat = pt.length ∧ (ws.getD 2 0).toNat ≤ (ws.getD 0 0).toNat ∧
      elV d (ws.getD 1 0) pt.length = pt.map (fun e => e.2 ++ e.1) ∧
      HintsW d (ws.getD 3 0) (ws.getD 4 0) (ws.getD 5 0) hs
  | none => ws.take 2 = errWs

/-- **A child slot's blocks**: the fresh vector's and the hints'. -/
noncomputable def BLc : SlotB := fun m i d ws =>
  match chRes m i with
  | some (_, hs) => ((ws.getD 1 0, (ws.getD 0 0).toNat * 16) :: hBlksW d (ws.getD 3 0) (ws.getD 4 0) hs.length
      fun j => (hs.getD j ([], [])).2.length).filter (·.2 ≠ 0)
  | none => []

end

end

end X86.Pilot.NewCall0CModel
