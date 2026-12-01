module

public import X86.Pilot.StackOpenModel
public import X86.Pilot.PushKit
public import X86.Pilot.MallocKit
public import X86.Pilot.New3Model
public import X86.Pilot.KeccakF
public import X86.Pilot.PermuteAvx2Walks
public import X86.Pilot.FieldMul
public import X86.Spec.CallFrame
public import X86.Code.Image
public import X86.Pilot.EqTableSerialModel

/-!
# `stack_open::open` (`Stack_open_open`): the arguments in memory, the contract

The entry (`crates/stable_prover/pcs/src/stack_open.rs`, System V, LTO's argument order): `ps` in RDI, `&committed` in
RSI, `&stack` (the moved `Vec<F64>`) in RDX, `point_claims` in RCX and R8, `&ring` in R9. Layouts (bytes):

- `ProverState`: the Fiat-Shamir state at 0 (the held challenge's tag byte at 0, its limbs at 8 and 16, the lanes from
  24, `n_pending` at 224), the stream (`Vec<E>`) at 232, the Merkle hints (`Vec<Vec<MerklePath>>`) at 256.
- `Committed` (112): `ProverData` at 0 (the codeword `Vec<F64>` at 0, the tree's levels `Vec<Vec<[u8; 32]>>` at 24,
  `row_words` at 48, `leaf_words` at 56), the OOD `StackClaim` at 64, `log_n` at 96, `log_inv_rate` at 104.
- `StackClaim` (32): `low_point` (`Vec<F128>`) at 0, `offset` at 24. `RingSwitchOpen` (32): `points`
  (`Vec<Vec<F128>>`, 24-byte elements) at 0, `offset` at 24. A `Vec` is capacity, pointer, length.
- `MerklePath` (56): the leaf (`Vec<K>`) at 0, the siblings (`Vec<[u8; 32]>`) at 24, `leaf_index` at 48.

The contract (`Pre`, `Post`) is over a `Callees` record `C`: the transcript after the call is a run (`Runs`) of the
model's `openM C` from the transcript before, with the configuration `derive_config` returns (`cfgOf`: `WdcModel`'s
closed form and the queries table), the committed oracle (`oracleAt`), the stack's words, the point claims then the
OOD claim, and the ring claims. `open` frees the stack, the committed codeword, tree and OOD point.
-/

namespace X86.Pilot.StackOpenDefs

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel

@[expose] public section

/-! ## Rust values in memory -/

/-- Element `i` of `E` values at `p`: the low limb at `16 i`, the high at `16 i + 8`. -/
def eAt (d : DataMem) (p : BitVec 64) (i : Nat) : V :=
  pair (word d (p + BitVec.ofNat 64 (16 * i + 8))) (word d (p + BitVec.ofNat 64 (16 * i)))

def esAt (d : DataMem) (p : BitVec 64) (n : Nat) : List V := (List.range n).map (eAt d p)
def wsAt (d : DataMem) (p : BitVec 64) (n : Nat) : List (BitVec 64) :=
  (List.range n).map fun i => word d (p + BitVec.ofNat 64 (8 * i))

/-- A `Vec<F128>`'s elements, the header at `v`. -/
def vecE (d : DataMem) (v : BitVec 64) : List V := esAt d (ptrAt d v) (lenAt d v)
/-- A `Vec<u64>`'s elements. -/
def vecW (d : DataMem) (v : BitVec 64) : List (BitVec 64) := wsAt d (ptrAt d v) (lenAt d v)

/-- The address `a + o`. -/
abbrev at' (a : BitVec 64) (o : Nat) : BitVec 64 := a + BitVec.ofNat 64 o

def claimAt (d : DataMem) (a : BitVec 64) : Claim := ⟨(word d (at' a 24)).toNat, vecE d a⟩

def pathAt (d : DataMem) (a : BitVec 64) : Path :=
  ⟨(word d (at' a 48)).toNat, vecW d a,
    (List.range (lenAt d (at' a 24))).map fun j => wsAt d (at' (ptrAt d (at' a 24)) (32 * j)) 4⟩

/-- A `Vec<MerklePath>`'s paths. -/
def pathsAt (d : DataMem) (v : BitVec 64) : List Path :=
  (List.range (lenAt d v)).map fun j => pathAt d (at' (ptrAt d v) (56 * j))

/-- **The prover state at `p`**: the 25 lanes (zero past them, as every move keeps them), the count, the held
challenge, the stream, the hints. -/
def psOf (d : DataMem) (p : BitVec 64) : PS where
  t := ⟨fun j => if j < 25 then word d (at' p (24 + 8 * j)) else 0, (word d (at' p 224)).toNat⟩
  ground := if ((d.get? p).getD 0).toNat % 2 = 1 then some (word d (at' p 8), word d (at' p 16)) else none
  stream := elems d (ptrAt d (at' p 232)) 2 (lenAt d (at' p 232))
  merkle := (List.range (lenAt d (at' p 256))).map fun i => pathsAt d (at' (ptrAt d (at' p 256)) (24 * i))

/-- **The bytes `psOf` reads**: the state's 280, the stream's elements, the hints' headers, each hint's paths, each
path's leaf and siblings. -/
def PsBytes (d : DataMem) (p : BitVec 64) (q : BitVec 64) : Prop :=
  InRange p 280 q ∨ InRange (ptrAt d (at' p 232)) (16 * lenAt d (at' p 232)) q ∨
    InRange (ptrAt d (at' p 256)) (24 * lenAt d (at' p 256)) q ∨
    ∃ i < lenAt d (at' p 256), let v := at' (ptrAt d (at' p 256)) (24 * i);
      InRange (ptrAt d v) (56 * lenAt d v) q ∨ ∃ j < lenAt d v, let a := at' (ptrAt d v) (56 * j);
        InRange (ptrAt d a) (8 * lenAt d a) q ∨ InRange (ptrAt d (at' a 24)) (32 * lenAt d (at' a 24)) q

/-- **The oracle of a `ProverData` at `a`**: row `q` the `row_words` words from `codeword + 8 row_words q`, node `i`
of level `l` the four words of `levels[l][i]`, the height `log2` of the leaves' count. -/
def oracleAt (d : DataMem) (a : BitVec 64) : Oracle :=
  let rw := (word d (at' a 48)).toNat
  { row := fun q => wsAt d (at' (ptrAt d a) (8 * rw * q)) rw
    node := fun l i => wsAt d (at' (ptrAt d (at' (ptrAt d (at' a 24)) (24 * l))) (32 * i)) 4
    height := Nat.log2 (lenAt d (ptrAt d (at' a 24)))
    rowWords := rw
    leafWords := (word d (at' a 56)).toNat
    blockLen := lenAt d a / rw }

end

end X86.Pilot.StackOpenDefs

namespace X86.Pilot.StackOpenHead

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.StackOpenDefs

@[expose] public section

/-- **The hints' bytes `psOf` reads**: their header at 256, its block, each hint's paths, each path's leaf and
siblings. -/
def MkBytes (d : DataMem) (p : BitVec 64) (q : BitVec 64) : Prop :=
  InRange (at' p 256) 24 q ∨ InRange (ptrAt d (at' p 256)) (24 * lenAt d (at' p 256)) q ∨
    ∃ i < lenAt d (at' p 256), let v := at' (ptrAt d (at' p 256)) (24 * i);
      InRange (ptrAt d v) (56 * lenAt d v) q ∨ ∃ j < lenAt d v, let a := at' (ptrAt d v) (56 * j);
        InRange (ptrAt d a) (8 * lenAt d a) q ∨ InRange (ptrAt d (at' a 24)) (32 * lenAt d (at' a 24)) q

/-- **The stream's bytes**: its header at 232 and its elements. -/
def StBytes (d : DataMem) (p : BitVec 64) (q : BitVec 64) : Prop :=
  InRange (at' p 232) 24 q ∨ InRange (ptrAt d (at' p 232)) (16 * lenAt d (at' p 232)) q

end

end X86.Pilot.StackOpenHead

namespace X86.Pilot.StackOpenDefs

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.StackOpenHead (MkBytes)

@[expose] public section

/-! ## The entry -/

def psP (m : MachineData) : BitVec 64 := reg m .rdi
def comP (m : MachineData) : BitVec 64 := reg m .rsi
def stkV (m : MachineData) : BitVec 64 := reg m .rdx
def clP (m : MachineData) : BitVec 64 := reg m .rcx
def clN (m : MachineData) : Nat := (reg m .r8).toNat
def rgP (m : MachineData) : BitVec 64 := reg m .r9

/-- The point claims, then the OOD claim. -/
def claimsOf (m : MachineData) : List Claim :=
  (List.range (clN m)).map (fun i => claimAt m.dmem (at' (clP m) (32 * i))) ++ [claimAt m.dmem (at' (comP m) 64)]

def ringOf (m : MachineData) : RingOpen :=
  ⟨(word m.dmem (at' (rgP m) 24)).toNat,
    (List.range (lenAt m.dmem (rgP m))).map fun i => vecE m.dmem (at' (ptrAt m.dmem (rgP m)) (24 * i))⟩

def stackOf (m : MachineData) : List (BitVec 64) := vecW m.dmem (stkV m)
def logN (m : MachineData) : Nat := (word m.dmem (at' (comP m) 96)).toNat
def rateOf (m : MachineData) : Nat := (word m.dmem (at' (comP m) 104)).toNat

section
variable [XHostV]

/-- `WHIR_QUERIES`' entry at `(log_n, rate)`: the slice's pointer, then its length (`WdcModel.ent`). -/
def qEnt (n r : Nat) : BitVec 64 := at' WdcModel.T (240 * (r - 1) + 16 * (n - 16))
def qPtr (d : DataMem) (n r : Nat) : BitVec 64 := word d (qEnt n r)
def qLen (d : DataMem) (n r : Nat) : Nat := (word d (at' (qEnt n r) 8)).toNat

/-- **`derive_config(log_n, rate)`**, `Ok` (`WdcModel.Post`): `rounds + 1` levels, `folds[i] = foldAt i`,
`log_inv_rates[i] = rateAt rate i`, the queries the table's slice. -/
def cfgOf (m : MachineData) : Cfg :=
  ⟨WdcModel.rounds (logN m) + 1, WdcModel.foldAt, WdcModel.rateAt (rateOf m),
    fun i => (word m.dmem (at' (qPtr m.dmem (logN m) (rateOf m)) (8 * i))).toNat⟩

/-- **The program the call runs**: `openM` on the entry's values. -/
def whole (C : Callees) (m : MachineData) : Mv Unit :=
  openM C (cfgOf m) (oracleAt m.dmem (comP m)) (logN m) (stackOf m) (claimsOf m) (ringOf m)

end

/-- The run of `rest` from `σ` ends, and each end is one of `whole`'s from `s0`: what a cut keeps of the transcript. -/
def Cont (whole : Mv Unit) (s0 : PS) (rest : Mv Unit) (σ : PS) : Prop :=
  (∃ s', Runs rest σ () s') ∧ ∀ s', Runs rest σ () s' → Runs whole s0 () s'

/-! ## BitFold tables -/

/-- Limb `l` of an `E` value. -/
def limb (x : V) (l : Nat) : BitVec 64 := if l = 0 then FieldPowers.lo x else FieldPowers.hi x

/-- **`BitFold::new(ws)`'s tables at `tb`** (`New3Model.sums`): table `t`'s entry `v`, limb `l`, at
`tb + 4096 t + 16 v + 8 l`, the subset sum of the weights `ws[8 t..8 t + 8]` over `v`'s bits. -/
def BitFoldAt (d : DataMem) (tb : BitVec 64) (ws : List V) : Prop :=
  ∀ t < ws.length / 8, ∀ l < 2, ∀ v < 256,
    word d (at' tb (4096 * t + 16 * v + 8 * l)) = New3Model.sums (fun b => limb (ws.getD (8 * t + b) 0) l) v

/-! ## The weight's terms and level 0's lanes in memory -/

/-- **`Terms` at `a`** (72 bytes): `claims` (`ClaimBlocks`, 40 bytes: `gamma` at 0, the range at 24 and 32) at 0,
`patterns` (`Pattern`, 1048 bytes: `claims` at 0, `pi` from 24) at 24, `rings` (`Ring`, 88 bytes: `fold`'s tables at
0, `e_hi` at 24, `point` at 48, `x_offset` at 72, `first` at 80) at 48, `lane_vars` at 72. -/
structure TermsAt (d : DataMem) (a : BitVec 64) (t : Terms) : Prop where
  lv : (word d (at' a 72)).toNat = t.laneVars
  nc : lenAt d a = t.claims.length
  np : lenAt d (at' a 24) = t.patterns.length
  nr : lenAt d (at' a 48) = t.rings.length
  claim : ∀ c < t.claims.length,
    let e := at' (ptrAt d a) (40 * c); let cb := t.claims.getD c ⟨[], 0, 0⟩
    vecE d e = cb.gamma ∧ (word d (at' e 24)).toNat = cb.rs ∧ (word d (at' e 32)).toNat = cb.re
  pat : ∀ p < t.patterns.length,
    let e := at' (ptrAt d (at' a 24)) (1048 * p); let pt := t.patterns.getD p ⟨[], []⟩
    (vecW d e).map BitVec.toNat = pt.claims ∧ esAt d (at' e 24) 64 = pt.pi
  ring : ∀ b < t.rings.length,
    let e := at' (ptrAt d (at' a 48)) (88 * b); let r := t.rings.getD b ⟨[], [], [], 0, 0⟩
    BitFoldAt d (ptrAt d e) r.eLo ∧ vecE d (at' e 24) = r.eHi ∧ vecE d (at' e 48) = r.point ∧
      (word d (at' e 72)).toNat = r.xOff ∧ (word d (at' e 80)).toNat = r.first

/-- **`Lanes` at `b`** (40 bytes): `Stack` when the word at 0 is the niche `-1` (the words' `Vec` at 8, `len` at 32),
else `Folded` (`coefs` at 0, `len` at 24, `stride` at 32). -/
def LanesAt (d : DataMem) (b : BitVec 64) : Lanes → Prop
  | .stack w len => word d b = BitVec.allOnes 64 ∧ vecW d (at' b 8) = w ∧ (word d (at' b 32)).toNat = len
  | .folded f => word d b ≠ BitVec.allOnes 64 ∧ vecE d b = f.coefs ∧ (word d (at' b 24)).toNat = f.len ∧
      (word d (at' b 32)).toNat = f.stride

/-- **`LaneRounds` at `a`** (192 bytes): `terms` at 0, `a` at 80, `p` at 104, `pxf` at 128, `lanes` at 152. -/
structure LRAt (d : DataMem) (a : BitVec 64) (lr : LR) : Prop where
  terms : TermsAt d a lr.terms
  tab : vecE d (at' a 80) = lr.a
  p : vecE d (at' a 104) = lr.p
  pxf : vecE d (at' a 128) = lr.pxf
  lanes : LanesAt d (at' a 152) lr.lanes

/-! ## The contract -/

section
variable [XHostV] [AllocModel]

/-- The prover state's vectors well formed: the stream and the hints. -/
structure PSOk (d : DataMem) (p : BitVec 64) : Prop where
  stream : VecAt d (at' p 232) 16
  merkle : VecAt d (at' p 256) 24

/-- The frame: 5416 bytes below the six pushes and the return address (`sub $4096` with a probe, `sub $1272`). -/
def FR : Nat := 5416
/-- RSP in the body. -/
def B (m : MachineData) : BitVec 64 := R FR m

/-- The caller's words: the pushes (RBX at 5368 up to RBP at 5408) and the return address at 5416. -/
def svWs (m : MachineData) : List (Nat × BitVec 64) :=
  [(5368, reg m .rbx), (5376, reg m .r12), (5384, reg m .r13), (5392, reg m .r14), (5400, reg m .r15),
    (5408, reg m .rbp), (5416, word m.dmem (rspOf m))]

/-- The objects `open` reads and never writes. -/
inductive Ob where
  | com | stkH | claims | claimPt (i : Nat) | ring | ringPts | ringPt (j : Nat) | oodPt | levels | level (l : Nat)
  | code | qtab | qs | ft | rc
  deriving DecidableEq

/-- An object that exists. -/
def Ob.ok (m : MachineData) : Ob → Prop
  | .claimPt i => i < clN m
  | .ringPt j => j < lenAt m.dmem (rgP m)
  | .level l => l < lenAt m.dmem (at' (comP m) 24)
  | _ => True

/-- An object `open` never frees (the codeword, the tree and the OOD point it frees). -/
def Ob.kept : Ob → Prop
  | .code | .levels | .level _ | .oodPt => False
  | _ => True

/-- An object's bytes. -/
def oAt (m : MachineData) : Ob → BitVec 64 × Nat
  | .com => (comP m, 112)
  | .stkH => (stkV m, 24)
  | .claims => (clP m, 32 * clN m)
  | .claimPt i => let a := at' (clP m) (32 * i); (ptrAt m.dmem a, 16 * lenAt m.dmem a)
  | .ring => (rgP m, 32)
  | .ringPts => (ptrAt m.dmem (rgP m), 24 * lenAt m.dmem (rgP m))
  | .ringPt j => let a := at' (ptrAt m.dmem (rgP m)) (24 * j); (ptrAt m.dmem a, 16 * lenAt m.dmem a)
  | .oodPt => (ptrAt m.dmem (at' (comP m) 64), 16 * lenAt m.dmem (at' (comP m) 64))
  | .levels => (ptrAt m.dmem (at' (comP m) 24), 24 * lenAt m.dmem (at' (comP m) 24))
  | .level l => let a := at' (ptrAt m.dmem (at' (comP m) 24)) (24 * l); (ptrAt m.dmem a, 32 * lenAt m.dmem a)
  | .code => (ptrAt m.dmem (comP m), 8 * lenAt m.dmem (comP m))
  | .qtab => (WdcModel.T, 960)
  | .qs => (qPtr m.dmem (logN m) (rateOf m), 8 * qLen m.dmem (logN m) (rateOf m))
  | .ft => (FieldMul.tableAddr, 16)
  | .rc => (KeccakF.tbl KeccakF.rcL, 192)

/-- The stack the body and its callees use: the frame, `K` bytes below it, and the window an allocator call may
write. -/
def Stack (K : Nat) (m : MachineData) : BitVec 64 × Nat := (W (FR + 48 + K) m, stack + FR + 48 + K + 8)

/-- Read-only: data memory at the entry, not wrapping, apart from the stack, the registry and the prover state. -/
def RO (K : Nat) (m : MachineData) (a : BitVec 64) (n : Nat) : Prop :=
  Mapped m.dmem a n ∧ NoWrap a n ∧ Apart a n (Stack K m).1 (Stack K m).2 ∧ Apart a n base size ∧
    Apart a n (psP m) 280

/-- The blocks `open` frees: the stack's, the codeword's, each tree level's and the levels', the OOD point's. -/
def Freed (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (ptrAt m.dmem (stkV m)) (8 * capAt m.dmem (stkV m)) q ∨
    InRange (ptrAt m.dmem (comP m)) (8 * capAt m.dmem (comP m)) q ∨
    InRange (ptrAt m.dmem (at' (comP m) 24)) (24 * capAt m.dmem (at' (comP m) 24)) q ∨
    (∃ l < lenAt m.dmem (at' (comP m) 24), let a := at' (ptrAt m.dmem (at' (comP m) 24)) (24 * l);
      InRange (ptrAt m.dmem a) (32 * capAt m.dmem a) q) ∨
    InRange (ptrAt m.dmem (at' (comP m) 64)) (16 * capAt m.dmem (at' (comP m) 64)) q

/-- The blocks of the prover state's vectors at the entry, which pushes may reallocate. -/
def PsBlocks (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (ptrAt m.dmem (at' (psP m) 232)) (16 * capAt m.dmem (at' (psP m) 232)) q ∨
    InRange (ptrAt m.dmem (at' (psP m) 256)) (24 * capAt m.dmem (at' (psP m) 256)) q

/-- **The precondition**, for a stack of `K` bytes below the frame for the callees: the stack, aligned as at a call;
the image loaded (the tables); the shapes `derive_config` accepts and its query ladder; `open`'s assertions; nothing
held and at most four scalars pending; the run of the model ends (every grind finds its nonce); the queries table's
label nonzero (`derive_config`'s `t0`); the transcript's bytes and the prover state's 280 bytes data memory, apart
from the stack and the registry, its vectors well formed; the read-only objects; the freed blocks owned. -/
structure Pre (C : Callees) (K : Nat) (m : MachineData) : Prop where
  stk : Stk (FR + 48 + K) m
  al : (rspOf m).toNat % 16 = 8
  img : X86.Code.ImageLoaded m
  sh : 1 ≤ rateOf m ∧ rateOf m ≤ 4 ∧ 16 ≤ logN m ∧ logN m ≤ 30
  ql : qLen m.dmem (logN m) (rateOf m) = WdcModel.rounds (logN m) + 1
  ck : Checks (logN m) (lenAt m.dmem (stkV m)) (claimsOf m) (ringOf m)
  ground : word m.dmem (psP m) = 0
  n4 : (ProverTr.tOf m.dmem (psP m)).n ≤ 4
  run : ∃ s', Runs (whole C m) (psOf m.dmem (psP m)) () s'
  tNz : WdcModel.T ≠ 0
  /-- The bytes the transcript's state reads: data memory, apart from the stack and the registry. -/
  psR : ∀ q, PsBytes m.dmem (psP m) q →
    (m.dmem.get? q).isSome ∧ ¬InRange (Stack K m).1 (Stack K m).2 q ∧ ¬InRange base size q
  psM : Mapped m.dmem (psP m) 280
  psN : NoWrap (psP m) 280
  psS : Apart (psP m) 280 (Stack K m).1 (Stack K m).2
  psG : Apart (psP m) 280 base size
  psOk : PSOk m.dmem (psP m)
  ro : ∀ o, Ob.ok m o → RO K m (oAt m o).1 (oAt m o).2
  ap : ∀ o o', Ob.ok m o → Ob.ok m o' → o ≠ o' → Apart (oAt m o).1 (oAt m o).2 (oAt m o').1 (oAt m o').2
  fS : Owned m (ptrAt m.dmem (stkV m)) (8 * capAt m.dmem (stkV m))
  fC : Owned m (ptrAt m.dmem (comP m)) (8 * capAt m.dmem (comP m))
  fL : Owned m (ptrAt m.dmem (at' (comP m) 24)) (24 * capAt m.dmem (at' (comP m) 24))
  fLl : ∀ l < lenAt m.dmem (at' (comP m) 24), let a := at' (ptrAt m.dmem (at' (comP m) 24)) (24 * l);
    Owned m (ptrAt m.dmem a) (32 * capAt m.dmem a)
  fO : Owned m (ptrAt m.dmem (at' (comP m) 64)) (16 * capAt m.dmem (at' (comP m) 64))
  /-- Keccak's round constants (image data) in no block the call frees or reallocates. -/
  rcB : ∀ q, InRange (KeccakF.tbl KeccakF.rcL) 192 q → ¬PsBlocks m q ∧ ¬Freed m q
  /-- `field::mul`'s table (image data) in no such block. -/
  ftB : ∀ q, InRange FieldMul.tableAddr 16 q → ¬PsBlocks m q ∧ ¬Freed m q
  /-- The objects `open` keeps, the stack and the prover state's bytes in no such block. -/
  roX : ∀ o, Ob.ok m o → Ob.kept o → ∀ q, InRange (oAt m o).1 (oAt m o).2 q → ¬Freed m q ∧ ¬PsBlocks m q
  stkX : ∀ q, InRange (Stack K m).1 (Stack K m).2 q → ¬Freed m q ∧ ¬PsBlocks m q
  psX : ∀ q, InRange (psP m) 280 q → ¬Freed m q ∧ ¬PsBlocks m q
  /-- The hints' bytes outside the state's first 256 and the stream's block; the hints' block apart from it. -/
  mkA : ∀ q, MkBytes m.dmem (psP m) q → ¬InRange (psP m) 256 q ∧
    ¬InRange (ptrAt m.dmem (at' (psP m) 232)) (capAt m.dmem (at' (psP m) 232) * 16) q
  sbH : capAt m.dmem (at' (psP m) 232) ≠ 0 → capAt m.dmem (at' (psP m) 256) ≠ 0 →
    Apart (ptrAt m.dmem (at' (psP m) 232)) (capAt m.dmem (at' (psP m) 232) * 16) (ptrAt m.dmem (at' (psP m) 256))
      (capAt m.dmem (at' (psP m) 256) * 24)
  /-- The first push's growth fits (`grind`'s `fit`). -/
  fit : lenAt m.dmem (at' (psP m) 232) = capAt m.dmem (at' (psP m) 232) →
    ncap 16 (capAt m.dmem (at' (psP m) 232)) * 16 ≤ 2 ^ 63 - 8
  /-- `grind(13)`'s passing nonce below `2 ^ 64 - 1` (`grind_from` never tries the last). -/
  exG : ∃ n, n + 1 < 2 ^ 64 ∧ GrindN.passes (psOf m.dmem (psP m)).t 13 n
  /-- The registry's invariant (`Alloc.RegInv`, what the end statement assumes; `grind`'s `reg0` is its `RegInv.r0`). -/
  reg0 : Alloc.RegInv m.dmem
  /-- `first_nonce`'s mask tables (image data): read-only, in no freed or reallocated block, apart from the round
  constants and each other. -/
  m0 : RO K m (KeccakF.tbl PermuteAvx2.m0L) 32
  m1 : RO K m (KeccakF.tbl PermuteAvx2.m1L) 32
  mB : ∀ q, InRange (KeccakF.tbl PermuteAvx2.m0L) 32 q ∨ InRange (KeccakF.tbl PermuteAvx2.m1L) 32 q →
    ¬PsBlocks m q ∧ ¬Freed m q
  rcM0 : Apart (KeccakF.tbl KeccakF.rcL) 192 (KeccakF.tbl PermuteAvx2.m0L) 32
  rcM1 : Apart (KeccakF.tbl KeccakF.rcL) 192 (KeccakF.tbl PermuteAvx2.m1L) 32
  m0M1 : Apart (KeccakF.tbl PermuteAvx2.m0L) 32 (KeccakF.tbl PermuteAvx2.m1L) 32
  /-- The OOD point (freed after the levels) in no block the prover state's pushes reallocate. -/
  oodX : ∀ q, InRange (oAt m .oodPt).1 (oAt m .oodPt).2 q → ¬PsBlocks m q
  /-- `eq_part`'s empty slice's address apart from the registry. -/
  e8 : Apart 8#64 0 base size
  /-- `lanes::x86::mul`'s table, which `eq_table_serial` reads (image data): read-only, aligned, its two words, in no
  freed or reallocated block. -/
  eT : RO K m FieldMul.tableAddr 16
  eTa : FieldMul.tableAddr.toNat % 16 = 0
  eT0 : word m.dmem FieldMul.tableAddr = BitVec.ofNat 64 X86.Pilot.VecLanes.G0
  eT1 : word m.dmem (FieldMul.tableAddr + BitVec.ofNat 64 8) = BitVec.ofNat 64 X86.Pilot.VecLanes.G1
  eTB : ∀ q, InRange FieldMul.tableAddr 16 q → ¬PsBlocks m q ∧ ¬Freed m q

/-- What the call may write: the prover state, the stack, the registry, bytes not data memory at the entry, the freed
blocks and the prover state's old blocks. -/
def Wr (K : Nat) (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (psP m) 280 q ∨ InRange (Stack K m).1 (Stack K m).2 q ∨ InRange base size q ∨ m.dmem.get? q = none ∨
    Freed m q ∨ PsBlocks m q

/-- **The postcondition**: the transcript after the call is the model's run from the one before; the prover state's
vectors well formed; every byte outside `Wr` as it was; the callee-saved registers, DF and every data byte outside
the freed and reallocated blocks kept. -/
def Post (C : Callees) (K : Nat) (m m' : MachineData) : Prop :=
  Runs (whole C m) (psOf m.dmem (psP m)) () (psOf m'.dmem (psP m)) ∧ PSOk m'.dmem (psP m) ∧
    SameOutside m.dmem m'.dmem (Wr K m) ∧ SavedOut m m' (fun q => Freed m q ∨ PsBlocks m q)

end

end

end X86.Pilot.StackOpenDefs
