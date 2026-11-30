module

public import X86.Pilot.ADCallees
public import X86.Pilot.ToBytesDefs

/-!
# `Node::__aggregate_with`: the model

`aggregation::node::__aggregate_with::<StableProver>(guest, children, raw_lean_xmss, raw_lean_sphincs, None,
OutputClaims::All, log_inv_rate)` (`crates/aggregation/src/node.rs`), as `fv_entry::prove` calls it, word by word: the
checks, the coverage (`Region::plan`), the children's carried claims and statements, the pool's witnesses, the hint
streams in the Rust's order, the deferred claim (a leaf's or the batching's), the statement's digest and the proof.

The callees' values are `Fns`, the models of the functions it calls for a value (each tied to the binary by its
contract: a program theorem's model where one is proved, a hypothesis contract otherwise, `NodeAggCallees`). A claim
is its 64 bytes (`[pk.to_bytes(), message]`), an element a `V` (low limb first), a stream `ADCallees.Strm`.

`run F I` is `none` where the Rust returns an error; the contract assumes `run F I = some o` (the caller's success).
-/

namespace X86.Pilot.NodeAggModel

open X86 X86.Model X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.SampleVecModel

@[expose] public section

/-- A claim: the key's 32 bytes, then the message's. -/
abbrev Claim := List UInt8

/-- A DA root's 32 bytes. -/
abbrev Root := List UInt8

/-- A deferred bytecode claim: the point, the value. -/
abbrev Defer := List V × V

/-- A proof (`verifier::Proof`): the stream's words, the phases' Merkle paths. -/
structure ProofV where
  stream : List (BitVec 64 × BitVec 64)
  phases : List (List ToBytes.Path)

/-- A child: its claims (`AggregateClaims`) and its proof's carried point. -/
structure ChildV where
  xmss : List Claim
  sphincs : List Claim
  da : Option Root
  point : List V

/-- **The input**: the rate, the guest's stacked bytecode's length, the children, the raw signatures' claims. -/
structure In where
  rate : Nat
  nTable : Nat
  /-- The guest's Fiat-Shamir IV's 32 bytes. -/
  iv : List UInt8
  children : List ChildV
  xmss : List Claim
  sphincs : List Claim

/-- One scheme's coverage (`coverage::Region`): the declared claims, the duplicates, the raw signatures' order, the
slots. -/
structure Region where
  signers : List Claim
  dups : List Claim
  rawOrder : List Nat
  slots : List Nat

/-- **The callees' models.** -/
structure Fns where
  /-- `cells::count` (`g_pow`). -/
  count : Nat → V
  /-- `verifier::da::digest`. -/
  daDigest : Option Root → List UInt8
  /-- `Region::plan(raw, children, None)`. -/
  plan : List Claim → List (List Claim) → Option Region
  /-- `bytecode_sums(table, point)`. -/
  sums : List V → List V
  /-- `DeferredBytecodeClaim::from_sums(point, sums)`'s value. -/
  value : List V → List V → V
  /-- `DeferredBytecodeClaim::cells`. -/
  dcells : Defer → List V
  /-- `statement_digest(guest, [xmss, sphincs], da, defer)`. -/
  digest : List Claim → List Claim → Option Root → Defer → List V
  /-- The pool task's result for item `i` (`P::map_collect`'s closure): the fresh point and the hints, or an error. -/
  wit : Nat → Option (List V × List Strm)
  /-- `DeferredBytecodeClaim::leaf(table)`. -/
  leaf : Defer
  /-- `aggregate_deferred_claims(table, public_inputs, claims, sums)`: the hints and the reduced claim. -/
  batch : List (List V) → List Defer → List V → Option (List Strm × Defer)
  /-- `P::prove(guest, hints, public_input, log_inv_rate)` with its error mapped. -/
  prove : List Strm → List V → Nat → Option ProofV

/-! ## The value helpers -/

/-- The element of 16 little-endian bytes (`pack_16_bytes`). -/
def pack16 (b : List UInt8) : V :=
  BitVec.ofNat 128 ((List.range 16).foldr (fun i acc => acc * 256 + (b.getD i 0).toNat) 0)

/-- `claim_cells`: the claim's four 16-byte cells. -/
def cells (c : Claim) : List V := (List.range 4).map fun t => pack16 (c.drop (16 * t))

/-- `hash_to_scalars` of a digest: its two 16-byte cells. -/
def h2s (b : List UInt8) : List V := [pack16 b, pack16 (b.drop 16)]

/-- `list_split(n)`: the counts of `n / CLAIM_BIG`, then of the rest's groups and remainder. -/
def split (F : Fns) (n : Nat) : List V := [F.count (n / 136), F.count (n % 136 / 17), F.count (n % 17)]

/-! ## The hints -/

/-- `entries` appended to stream `name`, a new stream at the end if there is none (`stream(name).append`). -/
def hApp (hs : List Strm) (name : List UInt8) (es : List (List V)) : List Strm :=
  match hs.findIdx? (·.1 == name) with
  | some i => hs.modify i fun s => (s.1, s.2 ++ es)
  | none => hs ++ [(name, es)]

/-- `Hints::extend`: `other`'s streams appended in order. -/
def hExt (hs other : List Strm) : List Strm := other.foldl (fun h s => hApp h s.1 s.2) hs

/-- A stream's name. -/
def nm (s : String) : List UInt8 := s.toUTF8.toList

/-! ## The checks -/

/-- Byte strings strictly increasing (`[[u8; 32]; 2]`'s order). -/
def ltB : List UInt8 → List UInt8 → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: xs, b :: ys => if a < b then true else if b < a then false else ltB xs ys

/-- A list strictly sorted (`is_sorted`). -/
def sorted (l : List Claim) : Bool := (l.zip l.tail).all fun (a, b) => ltB a b

/-- `bytecode_vars(table)`: the table's length's trailing zeros. -/
def vars (I : In) : Nat := Nat.log2 I.nTable

/-! ## The children's slots -/

/-- One region's slot pushes for a child's `len` claims from slot `at`: the split, the monotonicity flag, then each
offset as a gap or an index. -/
def slotPushes (F : Fns) (r : Region) (at_ len : Nat) (hs : List Strm) : List Strm :=
  let offs := (r.slots.drop at_).take len
  if offs.isEmpty then hs else
  let mono := (offs.zip offs.tail).all fun (a, b) => decide (a < b)
  let hs := hPush hs (nm "signers_split") (split F offs.length)
  let hs := hPush hs (nm "child_mono") [F.count (if mono then 1 else 0)]
  (offs.foldl (fun (acc : List Strm × Nat) o =>
    if mono then (hPush acc.1 (nm "child_claim_gap") [F.count (o - acc.2)], o + 1)
    else (hPush acc.1 (nm "child_claim_index") [F.count o], acc.2)) (hs, 0)).1

/-- **Child `i`'s pushes**, its slots from `at`: the meta, the two regions' slots, the carried claim, the DA digest,
the verification's witness. -/
def childPushes (F : Fns) (rx rs : Region) (c : ChildV) (carried : Defer) (verified : List Strm) (atX atS : Nat)
    (hs : List Strm) : List Strm :=
  let hs := hPush hs (nm "child_meta") [F.count c.xmss.length, F.count c.sphincs.length]
  let hs := slotPushes F rx atX c.xmss.length hs
  let hs := slotPushes F rs atS c.sphincs.length hs
  let hs := hPush hs (nm "child_defer") (F.dcells carried)
  let hs := hPush hs (nm "child_da") (h2s (F.daDigest c.da))
  hExt hs verified

/-! ## The node -/

/-- The result's values. -/
structure Out where
  xmss : List Claim
  sphincs : List Claim
  da : Option Root
  point : List V
  proof : ProofV

/-- The hints up to the children's (`meta`, `fs_seed`, the declared claims, the duplicates, the raw signatures). -/
def headHints (F : Fns) (I : In) (rx rs : Region) (sigs : List (List Strm)) : List Strm :=
  let mt := [rx.signers.length, rx.dups.length, rx.rawOrder.length, rs.signers.length, rs.dups.length,
    rs.rawOrder.length, I.children.length, 0].map F.count
  let hs := hPush (hPush [] (nm "meta") mt) (nm "fs_seed") (h2s I.iv)
  let hs := [rx, rs].foldl (fun hs r =>
    let hs := if r.signers.isEmpty then hs else hPush hs (nm "signers_split") (split F r.signers.length)
    r.signers.foldl (fun hs c => hPush hs (nm "claims") (cells c)) hs) hs
  let hs := [rx, rs].foldl (fun hs r => r.dups.foldl (fun hs c => hPush hs (nm "dup_claims") (cells c)) hs) hs
  let nX := rx.rawOrder.length
  let hs := ((rx.slots.take nX).zip (sigs.take nX)).foldl
    (fun hs (o, s) => hExt (hPush hs (nm "raw_index") [F.count o]) s) hs
  ((rs.slots.take rs.rawOrder.length).zip (sigs.drop nX)).foldl
    (fun hs (o, s) => hExt (hPush hs (nm "sp_raw_index") [F.count o]) s) hs

/-- The children's hints after `hs`, child by child, each region's slots continuing from the raw signatures'. -/
def childHints (F : Fns) (I : In) (rx rs : Region) (carried : List Defer) (verified : List (List Strm))
    (hs : List Strm) : List Strm :=
  ((List.range I.children.length).foldl (fun (acc : List Strm × Nat × Nat) i =>
    let c := I.children.getD i ⟨[], [], none, []⟩
    (childPushes F rx rs c (carried.getD i ([], 0)) (verified.getD i []) acc.2.1 acc.2.2 acc.1,
      acc.2.1 + c.xmss.length, acc.2.2 + c.sphincs.length))
    (hs, rx.rawOrder.length, rs.rawOrder.length)).1

/-- **`__aggregate_with`**: the result's values, or `none` where the Rust returns an error. -/
def run (F : Fns) (I : In) : Option Out := do
  guard (1 ≤ I.rate ∧ I.rate ≤ 4)
  guard (I.children.length ≤ 16)
  guard (I.children.all fun c => c.point.length = vars I)
  let daPick := (I.children.findIdx? (·.da.isSome)).getD I.children.length
  let daRoot := (I.children.getD daPick ⟨[], [], none, []⟩).da
  guard (I.children.all fun c => sorted c.xmss && sorted c.sphincs)
  let rx ← F.plan I.xmss (I.children.map (·.xmss))
  let rs ← F.plan I.sphincs (I.children.map (·.sphincs))
  guard ¬(rx.signers.isEmpty ∧ rs.signers.isEmpty ∧ daRoot.isNone)
  let carriedSums := I.children.map fun c => F.sums c.point
  let carried := I.children.zipWith (fun c s => (c.point, F.value c.point s)) carriedSums
  let pis := (I.children.zip carried).map fun (c, d) => F.digest c.xmss c.sphincs c.da d
  let n := I.children.length
  let ws ← (List.range (n + rx.rawOrder.length + rs.rawOrder.length)).mapM F.wit
  let hs := headHints F I rx rs ((ws.drop n).map (·.2))
  let hs := childHints F I rx rs carried ((ws.take n).map (·.2)) hs
  let fresh := (ws.take n).map fun w => (w.1, F.value w.1 (F.sums w.1))
  let freshSums := (ws.take n).map fun w => F.sums w.1
  let (hs, defer) ← if n = 0 then pure (hPush hs (nm "leaf_defer") [F.leaf.2], F.leaf) else do
    let claims := (fresh.zip carried).flatMap fun (f, c) => [f, c]
    let sums := (freshSums.zip carriedSums).flatMap fun (f, c) => f ++ c
    let (bh, reduced) ← F.batch pis claims sums
    pure (hExt hs bh, reduced)
  let hs := hPush hs (nm "da_pick") [F.count daPick]
  let pi := F.digest rx.signers rs.signers daRoot defer
  let proof ← F.prove hs pi I.rate
  pure ⟨rx.signers, rs.signers, daRoot, defer.1, proof⟩

end

end X86.Pilot.NodeAggModel
