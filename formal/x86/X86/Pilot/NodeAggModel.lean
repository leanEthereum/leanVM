module

public import X86.Pilot.ADCallees
public import X86.Pilot.ToBytesDefs
public import X86.Pilot.IsaFromDefs

/-!
# `Node::__aggregate_with`: the model

`aggregation::node::__aggregate_with::<StableProver>(guest, children, raw_lean_xmss, raw_lean_sphincs, None,
OutputClaims::All, log_inv_rate)` (`crates/aggregation/src/node.rs`), as `fv_entry::prove` calls it, word by word: the
checks, the coverage (`Region::plan`), the children's carried claims and statements, the pool's witnesses, the hint
streams in the Rust's order, the deferred claim (a leaf's or the batching's), the statement's digest and the proof.

The callees' values are `Fns`, the models of the functions it calls for a value (each tied to the binary by its
contract: a program theorem's model where one is proved, a hypothesis contract otherwise, `NodeAggCallees`). Each is
a function of everything its callee reads, as a value without addresses, and is `none` exactly where the callee
does not return normally (an error, a panic, a search that does not end). A claim is its 64 bytes (`[pk.to_bytes(),
message]`), an element a `V` (low limb first), a stream `ADCallees.Strm`.

`run F G I` is `none` where the Rust returns an error or does not return, on the guest `G` (what `prove` reads of it)
and the input `I`; the contract assumes `run F G I = some o` (the caller's success).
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

/-- **The input**: the rate, the guest's stacked bytecode, its IV and instruction count, the children and their
proofs, the raw signatures' claims and elements. -/
structure In where
  rate : Nat
  nTable : Nat
  /-- The guest's Fiat-Shamir IV's 32 bytes. -/
  iv : List UInt8
  /-- The stacked bytecode's words (`guest.stacked_bytecode()`). -/
  table : List (BitVec 64)
  /-- `guest.prog.len()`, whose trailing zeros are `kbc`. -/
  nOps : Nat
  children : List ChildV
  /-- The children's proofs (`children[i].1.proof`). -/
  proofs : List ProofV
  xmss : List Claim
  sphincs : List Claim
  /-- The raw signers' elements as laid out (`(pk, message, sig)`, 2468 and 7804 bytes). -/
  xmssEl : List (List UInt8)
  sphincsEl : List (List UInt8)

/-- An `RHint` as the guest's bytes carry it: the words its variant keeps (its tag first), an `AllocArm`'s sizes, a
name's bytes. -/
abbrev RH := List Nat × List Nat × List UInt8

/-- **The guest as `prove` reads it** (`isa::Program`): `main_frame`, the instructions, the hints by pc, the stacked
bytecode, the Fiat-Shamir IV. -/
structure Guest where
  mainFrame : Nat
  ops : List IsaFrom.Op
  hints : List (Nat × List RH)
  table : List (BitVec 64)
  iv : List UInt8

/-- One scheme's coverage (`coverage::Region`): the declared claims, the duplicates, the raw signatures' order, the
slots. -/
structure Region where
  signers : List Claim
  dups : List Claim
  rawOrder : List Nat
  slots : List Nat

/-- **The callees' models**, each over what its callee reads, `none` where it does not return normally. -/
structure Fns where
  /-- `cells::count` (`g_pow`). -/
  count : Nat → V
  /-- `verifier::da::digest` (`none`: no passing nonce). -/
  daDigest : Option Root → Option (List UInt8)
  /-- `Region::plan(raw, children, None)`. -/
  plan : List Claim → List (List Claim) → Option Region
  /-- `bytecode_sums(table, point)`. -/
  sums : List (BitVec 64) → List V → Option (List V)
  /-- `DeferredBytecodeClaim::from_sums(point, sums)`'s value. -/
  value : List V → List V → Option V
  /-- `DeferredBytecodeClaim::cells`. -/
  dcells : Defer → List V
  /-- `statement_digest(guest, [xmss, sphincs], da, defer)`: the guest's IV, the lists, the root, the claim. -/
  digest : List UInt8 → List Claim → List Claim → Option Root → Defer → Option (List V)
  /-- The pool task of a child (`replay_unchecked` and `gen_verify`): the guest's bytecode length and IV, `kbc`,
  `public_inputs[i]`, the child's proof; the fresh point and the hints. -/
  witC : Nat → List UInt8 → Nat → List V → ProofV → Option (List V × List Strm)
  /-- The pool task of a raw leanXMSS signer (`lean_xmss_hints`), over its element's 2468 bytes. -/
  witX : List UInt8 → Option (List Strm)
  /-- The pool task of a raw leanSPHINCS signer (`lean_sphincs_hints`), over its element's 7804 bytes. -/
  witS : List UInt8 → Option (List Strm)
  /-- `aggregate_deferred_claims(table, public_inputs, claims, sums)`: the hints and the reduced claim. -/
  batch : List (BitVec 64) → List (List V) → List Defer → List V → Option (List Strm × Defer)
  /-- An `RHint`'s meaning from its view (`NodeAggCallees.rhView`: its bytes without pointers, its vector's bytes):
  the layout `prove` reads it by. -/
  hintOf : List UInt8 → List UInt8 → RH
  /-- `P::prove(guest, hints, public_input, log_inv_rate)`: the proof. -/
  prove : Guest → List Strm → List V → Nat → Option ProofV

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

/-- `usize::trailing_zeros` of a count below `2 ^ 64`. -/
def tz (n : Nat) : Nat := ((List.range 64).find? fun k => n / 2 ^ k % 2 = 1).getD 64

/-- `kbc`: the instruction count's trailing zeros. -/
def kbc (I : In) : Nat := tz I.nOps

/-- `DeferredBytecodeClaim::leaf(table)`: `vars` zeros, the table's first word. -/
def leafOf (I : In) : Defer := (List.replicate (vars I) 0, ADModel.ofW (I.table.getD 0 0))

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

/-- **Child `i`'s pushes**, its slots from `at`: the meta, the two regions' slots, the carried claim, the DA digest
`daD`, the verification's witness. -/
def childPushes (F : Fns) (rx rs : Region) (c : ChildV) (carried : Defer) (daD : List UInt8) (verified : List Strm)
    (atX atS : Nat) (hs : List Strm) : List Strm :=
  let hs := hPush hs (nm "child_meta") [F.count c.xmss.length, F.count c.sphincs.length]
  let hs := slotPushes F rx atX c.xmss.length hs
  let hs := slotPushes F rs atS c.sphincs.length hs
  let hs := hPush hs (nm "child_defer") (F.dcells carried)
  let hs := hPush hs (nm "child_da") (h2s daD)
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
def childHints (F : Fns) (I : In) (rx rs : Region) (carried : List Defer) (das : List (List UInt8))
    (verified : List (List Strm)) (hs : List Strm) : List Strm :=
  ((List.range I.children.length).foldl (fun (acc : List Strm × Nat × Nat) i =>
    let c := I.children.getD i ⟨[], [], none, []⟩
    (childPushes F rx rs c (carried.getD i ([], 0)) (das.getD i []) (verified.getD i []) acc.2.1 acc.2.2 acc.1,
      acc.2.1 + c.xmss.length, acc.2.2 + c.sphincs.length))
    (hs, rx.rawOrder.length, rs.rawOrder.length)).1

/-- The carried claims' sums: `bytecode_sums` of each child's point. -/
def cSums (F : Fns) (I : In) : Option (List (List V)) := I.children.mapM fun c => F.sums I.table c.point

/-- The carried claims (`from_sums`) from their sums. -/
def cClaims (F : Fns) (I : In) (ss : List (List V)) : Option (List Defer) :=
  (I.children.zip ss).mapM fun (c, s) => (F.value c.point s).map fun v => (c.point, v)

/-- The children's statements (`statement_digest` of each child's claims and carried claim). -/
def cPis (F : Fns) (I : In) (cs : List Defer) : Option (List (List V)) :=
  (I.children.zip cs).mapM fun (c, d) => F.digest I.iv c.xmss c.sphincs c.da d

/-- **The pool closure's result for index `i`**: a child's replay and witness, then the raw leanXMSS signers' in the
region's raw order, then the leanSPHINCS ones'. -/
def item (F : Fns) (I : In) (rx rs : Region) (pis : List (List V)) (i : Nat) : Option (List V × List Strm) :=
  let n := I.children.length
  if i < n then F.witC I.nTable I.iv (kbc I) (pis.getD i []) (I.proofs.getD i ⟨[], []⟩)
  else if i < n + rx.rawOrder.length then
    (F.witX (I.xmssEl.getD (rx.rawOrder.getD (i - n) 0) [])).map fun hs => ([], hs)
  else (F.witS (I.sphincsEl.getD (rs.rawOrder.getD (i - n - rx.rawOrder.length) 0) [])).map fun hs => ([], hs)

/-- **`__aggregate_with`**: the result's values, or `none` where the Rust returns an error or does not return. -/
def run (F : Fns) (G : Guest) (I : In) : Option Out := do
  guard (1 ≤ I.rate ∧ I.rate ≤ 4)
  guard (I.children.length ≤ 16)
  guard (I.children.all fun c => c.point.length = vars I)
  let daPick := (I.children.findIdx? (·.da.isSome)).getD I.children.length
  let daRoot := (I.children.getD daPick ⟨[], [], none, []⟩).da
  guard (I.children.all fun c => sorted c.xmss && sorted c.sphincs)
  let rx ← F.plan I.xmss (I.children.map (·.xmss))
  let rs ← F.plan I.sphincs (I.children.map (·.sphincs))
  guard ¬(rx.signers.isEmpty ∧ rs.signers.isEmpty ∧ daRoot.isNone)
  guard ((rx.rawOrder.all fun j => decide (j < I.xmssEl.length)) &&
    (rs.rawOrder.all fun j => decide (j < I.sphincsEl.length)))
  let carriedSums ← cSums F I
  let carried ← cClaims F I carriedSums
  let pis ← cPis F I carried
  let n := I.children.length
  let ws ← (List.range (n + rx.rawOrder.length + rs.rawOrder.length)).mapM (item F I rx rs pis)
  let das ← I.children.mapM fun c => F.daDigest c.da
  let hs := headHints F I rx rs ((ws.drop n).map (·.2))
  let hs := childHints F I rx rs carried das ((ws.take n).map (·.2)) hs
  let freshSums ← (ws.take n).mapM fun w => F.sums I.table w.1
  let fresh ← ((ws.take n).zip freshSums).mapM fun (w, s) => (F.value w.1 s).map fun v => (w.1, v)
  let (hs, defer) ← if n = 0 then pure (hPush hs (nm "leaf_defer") [(leafOf I).2], leafOf I) else do
    let claims := (fresh.zip carried).flatMap fun (f, c) => [f, c]
    let sums := (freshSums.zip carriedSums).flatMap fun (f, c) => f ++ c
    let (bh, reduced) ← F.batch I.table pis claims sums
    pure (hExt hs bh, reduced)
  let hs := hPush hs (nm "da_pick") [F.count daPick]
  let pi ← F.digest I.iv rx.signers rs.signers daRoot defer
  let proof ← F.prove G hs pi I.rate
  pure ⟨rx.signers, rs.signers, daRoot, defer.1, proof⟩

end

end X86.Pilot.NodeAggModel
