module

public import X86.Pilot.NodeAggModel
public import X86.Pilot.IsaFromDefs

/-!
# `leanvm_fv_prove`: the model

`fv_entry::leanvm_fv_prove(guest, guest_len, input, input_len, out, out_cap)` (`crates/fv_entry/src/lib.rs`), as
`prove` runs it, step for step:

- the guest: `isa::Program::from_bytes` (`crates/isa/src/bytes.rs`): three words (`main_frame`, the instruction count
  `n`, the hint count), `n` instruction records of twelve words (`opR`), each hint's record of eleven words, its pc
  first, with an `AllocArm`'s sizes or a name after it (`hintsR`), nothing left, `n` a power of two at most `2^30`
  (`compiledOf`); then `Program::from` (`progOf`: the stacked bytecode's length `16 n` and its Fiat-Shamir IV, the
  words of `IsaFrom.encode` over `g_pow`'s tables `G_LOW` and `G_HIGH`);
- the input: `decode(input, &guest)` over `Reader` (`decodeW`), as `formal/x86_bridge`'s `X86Bridge.Decode.decodeW`
  states it, word for word (each definition here is the bridge's of the same shape): `Reader::proof` refuses a child
  whose point is not `varsOf c` long, the stacked bytecode's length's trailing zeros (its log: the length is a power
  of two);
- the node: `__aggregate_with` (`NodeAggModel.run` over `Ms.F`) on the guest as `prove` reads it (`guestOfC`) and
  the input `nodeIn` builds (the raw signers' elements laid out as the binary holds them, `xElem`, `sElem`);
- the output: `encodeOutput` over the claims' bytes (`claimsBytes`, `AggregateClaims::to_bytes`) and the proof's
  (`proofBytesO`, `AggregateProof::to_bytes`).

Words are `u32` values as numbers (`Nat.ofBytes` of four bytes), keys, messages, signatures and siblings bytes, field
elements `V` (the high word first, `word128`'s order). An instruction or hint record keeps the words its Rust value
retains (the `to_bytes` words), the rest of its record dropped.
-/

namespace X86.Pilot.FvPModel

open X86 X86.Model X86.Pilot.NodeAggModel

@[expose] public section

/-! ## Reading bytes (`Reader`) -/

/-- A step of a reader: the value and the bytes left, or `None`. -/
abbrev Rd (α : Type) : Type := StateT (List UInt8) Option α

/-- A failed read: `None` (`failure`, written out so that proofs compute it). -/
def failR {α : Type} : Rd α := fun _ => none

/-- `take(n)`: `split_at_checked`. -/
def takeR (n : Nat) : Rd (List UInt8) := fun r => if n ≤ r.length then some (r.take n, r.drop n) else none

/-- `as_chunks::<N>().0` of `n * N` bytes: `n` chunks of `N` bytes. -/
def chunks (N : Nat) : Nat → List UInt8 → List (List UInt8)
  | 0, _ => []
  | n + 1, bs => bs.take N :: chunks N n (bs.drop N)

/-- `len()`: a little-endian `u32`. -/
def lenR : Rd Nat := do return Nat.ofBytes (← takeR 4)

/-- `bytes()`: a length, then that many bytes. -/
def bytesR : Rd (List UInt8) := do takeR (← lenR)

/-- `word()`: a little-endian `u64`. -/
def wordR : Rd (BitVec 64) := do return BitVec.ofNat 64 (Nat.ofBytes (← takeR 8))

/-- `items::<N>()`: a count `n`, then `n * N` bytes at once as `n` chunks. -/
def itemsR (N : Nat) : Rd (List (List UInt8)) := do
  let n ← lenR
  return chunks N n (← takeR (n * N))

/-- `for _ in 0..n { v.push(f()?) }` on a vector holding `acc`. -/
def loopR {α : Type} (f : Rd α) : Nat → List α → Rd (List α)
  | 0, acc => pure acc
  | n + 1, acc => do loopR f n (acc ++ [← f])

/-- `isa`'s `Reader::fill` of `n` words: `n` little-endian `u32`s. -/
def wordsR (n : Nat) : Rd (List Nat) := do return (chunks 4 n (← takeR (4 * n))).map Nat.ofBytes

/-! ## The guest (`Program::from_bytes`) -/

/-- The words an instruction keeps, by its tag (`op_words`). -/
def opLen (w : List Nat) : Nat :=
  match w.getD 0 0 with
  | 2 => 6
  | 3 => 5
  | 5 => 12
  | _ => 4

/-- `op`'s checks: a known tag, a `Deref`'s mode below 3, a `Keccak`'s flags below 2 and output cells below 3. -/
def opOk (w : List Nat) : Bool :=
  match w.getD 0 0 with
  | 0 | 1 | 2 | 4 => true
  | 3 => decide (w.getD 4 0 < 3)
  | 5 => decide (w.getD 9 0 < 2) && decide (w.getD 10 0 < 2) && decide (w.getD 11 0 < 3)
  | _ => false

/-- An instruction record: twelve words, decoded by `op`. -/
def opR : Rd (List Nat) := do
  let w ← wordsR 12
  if opOk w then return w.take (opLen w) else failR

/-- A hint (`RHint`): the words it keeps (its tag first), an `AllocArm`'s sizes, a name's bytes. -/
structure HintV where
  w : List Nat
  sizes : List Nat
  name : List UInt8

/-- The words a hint keeps, by its tag (`hint_words`, a `DigitDecomposeExp`'s cell only when set). -/
def hintLen (w : List Nat) : Nat :=
  match w.getD 0 0 with
  | 0 => 2
  | 1 => 7
  | 7 | 13 => 4
  | 8 => 6
  | 9 | 10 => 5
  | 11 => if w.getD 8 0 = 1 then 10 else 9
  | 12 => 8
  | 15 => 2
  | _ => 3

/-- `hint`'s checks: a known tag, a `BitsDest`'s tag below 2, a flag below 2. -/
def hintOk (w : List Nat) : Bool :=
  match w.getD 0 0 with
  | 8 => decide (w.getD 1 0 < 2)
  | 9 | 10 | 12 => decide (w.getD 2 0 < 2)
  | 11 => decide (w.getD 2 0 < 2) && decide (w.getD 8 0 < 2)
  | t => decide (t < 16)

/-- `string(n)`: `n` bytes, each ASCII. -/
def nameR (n : Nat) : Rd (List UInt8) := do
  let bs ← takeR n
  if bs.all (·.toNat < 128) then return bs else failR

/-- **`hint`**: a hint record's ten words after its pc, then its sizes or name. -/
def hintR (w : List Nat) : Rd HintV :=
  if hintOk w then
    match w.getD 0 0 with
    | 4 => do return ⟨w.take 3, ← loopR (do return (← wordsR 1).getD 0 0) (w.getD 3 0) [], []⟩
    | 6 => do return ⟨w.take 3, [], ← nameR (w.getD 3 0)⟩
    | 7 => do return ⟨w.take 4, [], ← nameR (w.getD 4 0)⟩
    | 15 => do return ⟨w.take 2, [], ← nameR (w.getD 2 0)⟩
    | _ => pure ⟨w.take (hintLen w), [], []⟩
  else failR

/-- `hints.last_mut()`: the hint joins the last group if its pc is that group's, else starts one. -/
def pushHint (hs : List (Nat × List HintV)) (pc : Nat) (h : HintV) : List (Nat × List HintV) :=
  match hs.getLast? with
  | some (p, l) => if p = pc then hs.dropLast ++ [(p, l ++ [h])] else hs ++ [(pc, [h])]
  | none => hs ++ [(pc, [h])]

/-- The hint records: `count` more, the last pc `last`, the groups so far `hs`, `n` instructions. -/
def hintsR (n : Nat) : Nat → Nat → List (Nat × List HintV) → Rd (List (Nat × List HintV))
  | 0, _, hs => pure hs
  | k + 1, last, hs => do
    let w ← wordsR 11
    let pc := w.getD 0 0
    if pc < last ∨ n ≤ pc then failR
    else
      let h ← hintR (w.drop 1)
      hintsR n k pc (pushHint hs pc h)

/-- A compiled program as the bytes carry it (`CompiledProgram`, no function ranges or source lines). -/
structure CompiledV where
  mainFrame : Nat
  ops : List (List Nat)
  hints : List (Nat × List HintV)

/-- The reads of `from_bytes`: the header, the instructions, the hints. -/
def programR : Rd CompiledV := do
  let hd ← wordsR 3
  let n := hd.getD 1 0
  let ops ← loopR opR n []
  let hints ← hintsR n (hd.getD 2 0) 0 []
  return ⟨hd.getD 0 0, ops, hints⟩

/-- **`Program::from_bytes`** before `Program::from`: `None` where a read fails, bytes are left, or the instruction
count is not a power of two at most `2 ^ 30` (`MAX_LOG_BYTECODE`). -/
def compiledOf (g : List UInt8) : Option CompiledV :=
  match programR.run g with
  | some (c, []) =>
    if c.ops.length ≠ 0 ∧ c.ops.length &&& (c.ops.length - 1) = 0 ∧ c.ops.length ≤ 2 ^ 30 then some c else none
  | _ => none

/-- What the node reads of a `Program` (`Program::from`'s result): the stacked bytecode's length, the Fiat-Shamir
IV's 32 bytes, the stacked words, the instruction count. -/
structure ProgV where
  nTable : Nat
  iv : List UInt8
  table : List (BitVec 64)
  nOps : Nat

/-! ## `Program::from` -/

/-- Word `i` of a table's little-endian bytes. -/
def tw (t : ByteArray) (i : Nat) : BitVec 64 := BitVec.ofNat 64 (Nat.ofBytes ((t.data.toList.drop (8 * i)).take 8))

/-- `g_pow(e)` (`isa::program::g_pow`): `G_LOW[e]`, or `G_LOW[e & 0xFFFF] * G_HIGH[e >> 16]` in `K`. -/
def gpI (e : Nat) : BitVec 64 :=
  if e / 65536 = 0 then tw X86.Tables.gLow e
  else XmulXAt.mulF64 (tw X86.Tables.gLow (e % 65536)) (tw X86.Tables.gHigh (e / 65536))

/-- The `Op` an instruction's words decode to (`op`; the `SET` immediate's limbs two words each). -/
def opOfW (w : List Nat) : IsaFrom.Op :=
  let g := fun i => w.getD i 0
  match g 0 with
  | 0 => .xor (g 1) (g 2) (g 3)
  | 1 => .mul (g 1) (g 2) (g 3)
  | 2 => .set (g 1) (BitVec.ofNat 64 (g 2 + 2 ^ 32 * g 3)) (BitVec.ofNat 64 (g 4 + 2 ^ 32 * g 5))
  | 3 => .deref (g 1) (g 2) (g 3) (match g 4 with
    | 0 => .cell
    | 1 => .pc
    | _ => .fp)
  | 4 => .jump (g 1) (g 2) (g 3)
  | _ => .keccak (g 1) (g 2) (g 3) (g 4) (g 5) (g 6) (g 7) (g 8) (g 9 = 1) (g 10 = 1) (match g 11 with
    | 0 => .one
    | 1 => .two
    | _ => .all)

/-- `stacked[i]`: slot `i / n` of instruction `i % n`, its tuple (`encode`) from slot 3 to 15, else zero. -/
def stvM (ops : List (List Nat)) (i : Nat) : BitVec 64 :=
  if 3 ≤ i / ops.length ∧ i / ops.length < 16 then
    (IsaFrom.encode gpI (opOfW (ops.getD (i % ops.length) []))).getD (i / ops.length - 3) 0
  else 0

/-- The stacked bytecode, `16 n` words. -/
def stackedM (ops : List (List Nat)) : List (BitVec 64) := (List.range (16 * ops.length)).map (stvM ops)

/-- A state's first four lanes' bytes. -/
def ivBytes (s : X86.Model.Keccak.KeccakState) : List UInt8 :=
  (List.range 4).flatMap fun j => ByteVecKit.le8 (X86.Model.Keccak.lane s j).toBitVec

/-- **`Program::from`**: the stacked bytecode's length and `fiat_shamir_iv`, Keccak-256 of `TAG` and the words'
little-endian bytes. -/
def progOf (c : CompiledV) : ProgV :=
  ⟨16 * c.ops.length, ivBytes (HasherModel.keccak256L (IsaFrom.tagB ++ (stackedM c.ops).flatMap ByteVecKit.le8)),
    stackedM c.ops, c.ops.length⟩

/-- **The guest as `prove` reads it** (`NodeAggModel.Guest`): `main_frame`, the instructions, each hint's kept words,
sizes and name, the stacked words, the IV. -/
def guestOfC (c : CompiledV) : Guest :=
  ⟨c.mainFrame, c.ops.map opOfW, c.hints.map fun g => (g.1, g.2.map fun h => (h.w, h.sizes, h.name)), stackedM c.ops,
    (progOf c).iv⟩

/-! ## The input (`decode`) -/

/-- `guest.stacked_bytecode().len().trailing_zeros()`, the number of variables of a child's point: the log of the
stacked bytecode's length `16 n`, a power of two (`compiledOf`). -/
def varsOf (c : CompiledV) : Nat := Nat.log2 (progOf c).nTable

/-- A Merkle path (`MerklePath`): its leaf index, its leaf's words, its siblings' bytes. -/
structure PathW where
  leafIndex : BitVec 64
  leaf : List (BitVec 64)
  siblings : List (List UInt8)

/-- A child's proof (`AggregateProof`): the deferred point and the stream, each element two words, and the phases. -/
structure ProofW where
  point : List (BitVec 64 × BitVec 64)
  stream : List (BitVec 64 × BitVec 64)
  openings : List (List PathW)

/-- `scalar`: the `u128` of 16 little-endian bytes, its low word, then its high word. -/
def scalarW (b : List UInt8) : BitVec 64 × BitVec 64 :=
  (BitVec.ofNat 64 (Nat.ofBytes b), BitVec.ofNat 64 (Nat.ofBytes b >>> 64))

/-- A path, as `Reader::proof` reads it. -/
def pathW : Rd PathW := do
  let leafIndex ← wordR
  let leaf := (← itemsR 8).map fun w => BitVec.ofNat 64 (Nat.ofBytes w)
  let siblings ← itemsR 32
  return ⟨leafIndex, leaf, siblings⟩

/-- The phases: a count, then each phase's paths, a count and the paths. -/
def openingsW : Rd (List (List PathW)) := do loopR (do loopR pathW (← lenR) []) (← lenR) []

/-- **`Reader::proof`**: the point, the stream, the phases; `None` unless the point is `vars` long. -/
def proofW (vars : Nat) : Rd ProofW := do
  let point := (← itemsR 16).map scalarW
  let stream := (← itemsR 16).map scalarW
  let openings ← openingsW
  if point.length = vars then return ⟨point, stream, openings⟩ else failR

/-- Claims (`AggregateClaims`): the leanXMSS and leanSPHINCS key and message bytes, the DA root's bytes. -/
structure ClaimsW where
  xmss : List (List UInt8 × List UInt8)
  sphincs : List (List UInt8 × List UInt8)
  da : Option (List UInt8)

/-- **`decode_claims`**: a `u64` count, then `count * 64` bytes at once (`checked_mul`), as key, message pairs. -/
def decodeClaimsW (bytes : List UInt8) : Option (List (List UInt8 × List UInt8) × List UInt8) := do
  let (count, rest) ← (takeR 8).run bytes
  let count := Nat.ofBytes count
  if count * 64 < 2 ^ 64 then
    let (pairs, rest) ← (takeR (count * 64)).run rest
    return ((chunks 64 count pairs).map fun p => (p.take 32, p.drop 32), rest)
  else none

/-- The DA root's bytes after the claims: `[0]`, or `1` and 32 bytes. -/
def daW (rest : List UInt8) : Option (Option (List UInt8)) :=
  match rest with
  | [0] => some none
  | 1 :: root => if root.length = 32 then some (some root) else none
  | _ => none

/-- **`AggregateClaims::from_bytes`**. -/
def claimsFromBytesW (bytes : List UInt8) : Option ClaimsW := do
  let (xmss, rest) ← decodeClaimsW bytes
  let (sphincs, rest) ← decodeClaimsW rest
  let da ← daW rest
  return ⟨xmss, sphincs, da⟩

/-- What `decode` returns: the inverse rate's log, the children, the signers' key, message and signature bytes. -/
structure InputW where
  logInvRate : Nat
  children : List (ClaimsW × ProofW)
  xmss : List (List UInt8 × List UInt8 × List UInt8)
  sphincs : List (List UInt8 × List UInt8 × List UInt8)

/-- A child: its claims' bytes decoded, then its proof. -/
def childW (vars : Nat) : Rd (ClaimsW × ProofW) := do
  let some claims := claimsFromBytesW (← bytesR) | failure
  return (claims, ← proofW vars)

/-- The children: a count, then each child. -/
def childrenW (vars : Nat) : Rd (List (ClaimsW × ProofW)) := do loopR (childW vars) (← lenR) []

/-- A signer: its 32-byte key, 32-byte message and `sigLen`-byte signature. -/
def signerW (sigLen : Nat) : Rd (List UInt8 × List UInt8 × List UInt8) := do
  let pk ← takeR 32
  return (pk, ← takeR 32, ← takeR sigLen)

/-- The signers: a count, then each signer. -/
def signersW (sigLen : Nat) : Rd (List (List UInt8 × List UInt8 × List UInt8)) := do
  loopR (signerW sigLen) (← lenR) []

/-- The reads of `decode`, children's points `vars` long. -/
def inputW (vars : Nat) : Rd InputW := do
  let logInvRate := ((← takeR 1).headD 0).toNat
  let children ← childrenW vars
  let xmss ← signersW 2404
  let sphincs ← signersW 7740
  return ⟨logInvRate, children, xmss, sphincs⟩

/-- **`decode`**: the input, `None` where a read fails, a child's point is not `vars` long, or bytes are left. -/
def decodeW (vars : Nat) (input : List UInt8) : Option InputW :=
  match (inputW vars).run input with
  | some (decoded, []) => some decoded
  | _ => none

/-! ## The node's input -/

/-- A claim: the key's bytes, then the message's. -/
def claimOf (c : List UInt8 × List UInt8) : Claim := c.1 ++ c.2

/-- A signer's claim: its key and message. -/
def signerClaim (s : List UInt8 × List UInt8 × List UInt8) : Claim := s.1 ++ s.2.1

/-- An element of two words, the low one first. -/
def toV (x : BitVec 64 × BitVec 64) : V := pair x.2 x.1

/-- A Merkle path as `to_bytes` reads it. -/
def pathT (q : PathW) : ToBytes.Path := ⟨q.leafIndex.toNat, q.leaf, q.siblings⟩

/-- A decoded proof as the node's model holds it. -/
def proofV (p : ProofW) : ProofV := ⟨p.stream, p.openings.map (·.map pathT)⟩

/-- **A raw leanXMSS signer's element** as the binary lays out `(pk, message, sig)` (2468 bytes): the key, the
message, each layer's signature (its path's 16 nodes, its 58 chain values, its randomizer: the wire's
randomizer, chain values, path reordered), the leaf index (`u32`) last. -/
def xElem (s : List UInt8 × List UInt8 × List UInt8) : List UInt8 :=
  let lay := fun l => (s.2.2.drop (4 + 1200 * l)).take 1200
  s.1 ++ s.2.1 ++ (List.range 2).flatMap (fun l => (lay l).drop 944 ++ ((lay l).drop 16).take 928 ++ (lay l).take 16) ++
    s.2.2.take 4

/-- A leanSPHINCS layer's height, its offset in the wire signature (after the randomizer and the FORS openings). -/
def sHt (l : Nat) : Nat := if l = 2 then 10 else 8
def sOff (l : Nat) : Nat := 4240 + 1156 * l

/-- **A raw leanSPHINCS signer's element** as the binary lays out `(pk, message, sig)` (7804 bytes): the key, the
message, the 24 FORS openings (path then secret), the layers' path nodes, the randomizer, each layer's WOTS values
then its counter (`u32`, the wire's big-endian bytes reversed). -/
def sElem (s : List UInt8 × List UInt8 × List UInt8) : List UInt8 :=
  let g := s.2.2
  let tree := fun c => (g.drop (16 + 176 * c)).take 176
  let lay := fun l => (g.drop (sOff l)).take (1028 + 16 * sHt l)
  s.1 ++ s.2.1 ++ (List.range 24).flatMap (fun c => (tree c).drop 16 ++ (tree c).take 16) ++
    (List.range 3).flatMap (fun l => (lay l).drop 1028) ++ g.take 16 ++
    (List.range 3).flatMap (fun l => ((lay l).drop 4).take 1024 ++ ((lay l).take 4).reverse)

/-- A child as the node reads it: its claims, its DA root, its proof's point. -/
def childV (c : ClaimsW × ProofW) : ChildV :=
  ⟨c.1.xmss.map claimOf, c.1.sphincs.map claimOf, c.1.da, c.2.point.map toV⟩

/-- **The node's input**: the rate, the guest's table, IV and instruction count, the children and their proofs, the
signers' claims and elements. -/
def nodeIn (p : ProgV) (i : InputW) : In where
  rate := i.logInvRate
  nTable := p.nTable
  iv := p.iv
  table := p.table
  nOps := p.nOps
  children := i.children.map childV
  proofs := i.children.map fun c => proofV c.2
  xmss := i.xmss.map signerClaim
  sphincs := i.sphincs.map signerClaim
  xmssEl := i.xmss.map xElem
  sphincsEl := i.sphincs.map sElem

/-! ## The output -/

/-- `u64::to_le_bytes` of a count. -/
def le8n (n : Nat) : List UInt8 := ByteVecKit.le8 (BitVec.ofNat 64 n)

/-- An element's sixteen little-endian bytes. -/
def le16 (v : V) : List UInt8 := ByteVecKit.le8 (ADModel.lo v) ++ ByteVecKit.le8 (ADModel.hi v)

/-- **`AggregateClaims::to_bytes`** of the result: each scheme's count and claims, then the DA root's tag and root. -/
def claimsBytes (o : Out) : List UInt8 :=
  le8n o.xmss.length ++ o.xmss.flatten ++ le8n o.sphincs.length ++ o.sphincs.flatten ++
    match o.da with
    | none => [0]
    | some r => 1 :: r

/-- **`AggregateProof::to_bytes`** of the result: the point's count and elements, then the proof's wire bytes. -/
def proofBytesO (o : Out) : List UInt8 :=
  le8n o.point.length ++ o.point.flatMap le16 ++ ToBytes.proofBytes o.proof.stream o.proof.phases

/-- Why `prove` wrote no proof (`fv_entry::Error`). -/
inductive Err where
  | guest
  | decode
  | prove
  | outputTooSmall
  deriving DecidableEq

/-- The code `leanvm_fv_prove` returns for an error. -/
def Err.code : Err → Int
  | .decode => -1
  | .prove => -2
  | .outputTooSmall => -3
  | .guest => -4

/-- The error's index in the binary's code table (`.Lswitch.75b5eb839daf`). -/
def Err.idx : Err → Nat
  | .guest => 0
  | .decode => 1
  | .prove => 2
  | .outputTooSmall => 3

/-- **The output**: the claims' length as a `u32`, the claims, the proof; `outputTooSmall` if it is longer than `cap`
bytes or the claims' length is not a `u32`. -/
def encodeOutput (c p : List UInt8) (cap : Nat) : Except Err (List UInt8) :=
  if cap < 4 + c.length + p.length then .error .outputTooSmall
  else if 2 ^ 32 ≤ c.length then .error .outputTooSmall
  else .ok (ToBytes.u32le c.length ++ c ++ p)

/-- The models of the unproved callees the function's value depends on: the node's (`Fns`). -/
structure Ms where
  F : Fns

/-- **`prove`**: the bytes written, or the error. -/
def fvModel (M : Ms) (guest input : List UInt8) (cap : Nat) : Except Err (List UInt8) :=
  match compiledOf guest with
  | none => .error .guest
  | some c =>
    match decodeW (varsOf c) input with
    | none => .error .decode
    | some i =>
      match run M.F (guestOfC c) (nodeIn (progOf c) i) with
      | none => .error .prove
      | some o => encodeOutput (claimsBytes o) (proofBytesO o) cap

/-- **What `leanvm_fv_prove` returns**: the bytes written, or the error's code. -/
def retW (r : Except Err (List UInt8)) : BitVec 64 :=
  match r with
  | .ok out => BitVec.ofNat 64 out.length
  | .error e => BitVec.ofInt 64 e.code

end

end X86.Pilot.FvPModel
