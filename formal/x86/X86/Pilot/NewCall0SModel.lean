module

public import X86.Pilot.NewCall0XModel

/-!
# `__aggregate_with`'s witness task (`New_call`): a leanSPHINCS signature's slot

The model of `lean_sphincs_hints(pk, sig, message)` (`crates/aggregation/src/hints.rs`) over the signature's tuple
`(pk, message, sig)` (7804 bytes at `T`, `raw_lean_sphincs[raw_order[1][i - n_children - n_lean_xmss]]`), as the
binary lays it out: `PK.seed` at 0, `PK.root` at 16, the message's 32 bytes at 32, FORS tree `c`'s opening at
`64 + 176 c` (its path's 10 nodes at 0, its secret at 160), the layers' 26 path nodes at 4288, the randomizer at 4704,
layer `l`'s signature at `4720 + 1028 l` (its 64 chain values at 0, its counter, a `u32`, at 1024).

The hash `th(PK.seed, ADRS, M)` is Keccak-256 truncated to 16 bytes (`NewCall0XModel.thB`); `H_msg` is two whole
Keccak-256 outputs (`hmsgB`). FORS (`fors_recover` with `path_fold`), then per layer `wots_leaf` (the encoding, the
chains, the one-time key) and `tree_fold`, the streams in the order `lean_sphincs_hints` pushes them (`lsHs`).

The slot's meaning: as a leanXMSS slot's (`NewCall0XModel.RVx`), over `lsHs`; `PS` is what a leanSPHINCS slot needs of
the closure's inputs.
-/

namespace X86.Pilot.NewCall0SModel

open X86 X86.Sym X86.Model X86.Model.Keccak X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees
  X86.Pilot.NewCall0Model X86.Pilot.HasherModel X86.Pilot.NewCall0XModel

@[expose] public section

/-! ## Bytes and the hash -/

/-- `x.to_be_bytes()` of a `u32` (`x` taken modulo `2^32`). -/
def be32 (x : Nat) : List UInt8 :=
  [UInt8.ofNat (x / 2 ^ 24), UInt8.ofNat (x / 2 ^ 16), UInt8.ofNat (x / 2 ^ 8), UInt8.ofNat x]

/-- `x.to_be_bytes()` of a `u64`. -/
def be64 (x : Nat) : List UInt8 := be32 (x / 2 ^ 32) ++ be32 x

/-- `ADRS`: layer, tree, type, then the type's three words (key pair, chain or height, hash or index). -/
def adrs (layer tree t kp a b : Nat) : List UInt8 :=
  be32 layer ++ [0, 0, 0, 0] ++ be64 tree ++ be32 t ++ be32 kp ++ be32 a ++ be32 b

/-- `th(PK.seed, ADRS, M)`: the first 16 bytes of Keccak-256 of `PK.seed | ADRS | M`. -/
def thS (seed ad msg : List UInt8) : List UInt8 := thB (seed ++ ad ++ msg)

/-- A whole Keccak-256 output: its four lanes, little endian. -/
def k32 (inp : List UInt8) : List UInt8 :=
  (List.range 4).flatMap fun w => lo8 (lane (keccak256L inp) w).toBitVec

/-- `pack_16_bytes`: 16 bytes as a cell, little endian. -/
def v16 (b : List UInt8) : V := BitVec.ofNat 128 (b.foldr (fun x a => x.toNat + 256 * a) 0)

/-! ## The tuple's fields -/

def seedB (d : DataMem) (T : BitVec 64) : List UInt8 := bytesOf d T 16
def rootS (d : DataMem) (T : BitVec 64) : List UInt8 := bytesOf d (T + BitVec.ofNat 64 16) 16
def msgS (d : DataMem) (T : BitVec 64) : List UInt8 := bytesOf d (T + BitVec.ofNat 64 32) 32
/-- The randomizer's address. -/
def randA (T : BitVec 64) : BitVec 64 := T + BitVec.ofNat 64 4704
/-- FORS tree `c`'s secret and its path node `z`. -/
def secA (T : BitVec 64) (c : Nat) : BitVec 64 := T + BitVec.ofNat 64 (64 + 176 * c + 160)
def fpA (T : BitVec 64) (c z : Nat) : BitVec 64 := T + BitVec.ofNat 64 (64 + 176 * c + 16 * z)
/-- The layers' path node `n`. -/
def pnA (T : BitVec 64) (n : Nat) : BitVec 64 := T + BitVec.ofNat 64 (4288 + 16 * n)
/-- Layer `l`'s signature and its chain value `c`. -/
def lyA (T : BitVec 64) (l : Nat) : BitVec 64 := T + BitVec.ofNat 64 (4720 + 1028 * l)
def wA (T : BitVec 64) (l c : Nat) : BitVec 64 := T + BitVec.ofNat 64 (4720 + 1028 * l + 16 * c)
/-- Layer `l`'s counter. -/
def ctrN (d : DataMem) (T : BitVec 64) (l : Nat) : Nat := (wordN d (lyA T l + BitVec.ofNat 64 1024) 4).toNat

/-! ## `H_msg` and `digest_fields` -/

/-- `Z = R | PK.seed | PK.root | M`. -/
def zB (d : DataMem) (T : BitVec 64) : List UInt8 := bytesOf d (randA T) 16 ++ seedB d T ++ rootS d T ++ msgS d T

/-- `H_msg`: the calls `H(Z | BE_32(j))`, `j < 2`. -/
def hmsgB (d : DataMem) (T : BitVec 64) : List UInt8 := k32 (zB d T ++ be32 0) ++ k32 (zB d T ++ be32 1)

/-- Bit `p` of the digest, most significant first in each byte. -/
def dbit (dg : List UInt8) (p : Nat) : Nat := (dg.getD (p / 8) 0).toNat / 2 ^ (7 - p % 8) % 2

/-- FORS tree `c`'s leaf: ten bits from bit `10 c`. -/
def leafS (d : DataMem) (T : BitVec 64) (c : Nat) : Nat :=
  (List.range 10).foldl (fun v j => 2 * v + dbit (hmsgB d T) (10 * c + j)) 0

/-- The index: the tree (bytes 30 to 32, cut to 18 bits), then the leaf (byte 33). -/
def idxS (d : DataMem) (T : BitVec 64) : Nat :=
  let dg := hmsgB d T
  ((dg.getD 30 0).toNat * 65536 + (dg.getD 31 0).toNat * 256 + (dg.getD 32 0).toNat) % 2 ^ 18 * 256 +
    (dg.getD 33 0).toNat

/-! ## FORS -/

/-- The bottom key's tree and leaf. -/
def tr0 (d : DataMem) (T : BitVec 64) : Nat := idxS d T / 256
def lf0 (d : DataMem) (T : BitVec 64) : Nat := idxS d T % 256

/-- Node `j` at height `z` of tree `c`, from its children's bytes. -/
def fnode (d : DataMem) (T : BitVec 64) (c z j : Nat) (ch : List UInt8) : List UInt8 :=
  thS (seedB d T) (adrs 0 (tr0 d T) 3 (lf0 d T) z (c * 2 ^ (10 - z) + j)) ch

/-- Tree `c`'s leaf, from its secret. -/
def fleaf (d : DataMem) (T : BitVec 64) (c : Nat) : List UInt8 :=
  fnode d T c 0 (leafS d T c) (bytesOf d (secA T c) 16)

/-- The two children at height `z` of tree `c` over the node `cur`. -/
def fkids (d : DataMem) (T : BitVec 64) (c : Nat) (cur : List UInt8) (z : Nat) : List UInt8 × List UInt8 :=
  if leafS d T c / 2 ^ z % 2 = 0 then (cur, bytesOf d (fpA T c z) 16) else (bytesOf d (fpA T c z) 16, cur)

/-- Tree `c`'s node after `n` levels of `path_fold`. -/
def fcur (d : DataMem) (T : BitVec 64) (c n : Nat) : List UInt8 :=
  (List.range n).foldl (fun cur z => let ch := fkids d T c cur z
    fnode d T c (z + 1) (leafS d T c / 2 ^ (z + 1)) (ch.1 ++ ch.2)) (fleaf d T c)

/-- The FORS key, `T_k` over the roots. -/
def fkey (d : DataMem) (T : BitVec 64) : List UInt8 :=
  thS (seedB d T) (adrs 0 (tr0 d T) 4 (lf0 d T) 0 0) ((List.range 24).flatMap fun c => fcur d T c 10)

/-! ## The layers -/

/-- Layer `l`'s height and the heights below it. -/
def hL (l : Nat) : Nat := if l = 2 then 10 else 8
def sL (l : Nat) : Nat := 8 * l
/-- Layer `l`'s key: its tree and leaf. -/
def trL (d : DataMem) (T : BitVec 64) (l : Nat) : Nat := idxS d T / 2 ^ sL l / 2 ^ hL l
def lfL (d : DataMem) (T : BitVec 64) (l : Nat) : Nat := idxS d T / 2 ^ sL l % 2 ^ hL l

/-- `Enc`'s digest of the message `sg` under layer `l`'s counter. -/
def encD (d : DataMem) (T : BitVec 64) (l : Nat) (sg : List UInt8) : List UInt8 :=
  thS (seedB d T) (adrs l (trL d T l) 7 (lfL d T l) 0 0) (sg ++ be32 (ctrN d T l))

/-- Digit `i` of a 16-byte digest read big endian (`base_2b`, two bits). -/
def dgt (e : List UInt8) (i : Nat) : Nat := (e.getD (i / 4) 0).toNat / 2 ^ (6 - 2 * (i % 4)) % 4

/-- The digits' sum. -/
def dsum (e : List UInt8) : Nat := (List.range 64).foldl (fun a i => a + dgt e i) 0

/-- Chain `i`'s end from its value at digit `x` (`chain(.., x, 3 - x, value)`). -/
def chainS (d : DataMem) (T : BitVec 64) (l i x : Nat) : List UInt8 :=
  (List.range' x (3 - x)).foldl (fun v f => thS (seedB d T) (adrs l (trL d T l) 0 (lfL d T l) i f) v)
    (bytesOf d (wA T l i) 16)

/-- The one-time key's leaf from the codeword `e` (`wots_leaf_hash` over the chain ends). -/
def wleaf (d : DataMem) (T : BitVec 64) (l : Nat) (e : List UInt8) : List UInt8 :=
  thS (seedB d T) (adrs l (trL d T l) 1 (lfL d T l) 0 0) ((List.range 64).flatMap fun i => chainS d T l i (dgt e i))

/-- Node `j` at height `z` of layer `l`'s tree. -/
def tnode (d : DataMem) (T : BitVec 64) (l z j : Nat) (ch : List UInt8) : List UInt8 :=
  thS (seedB d T) (adrs l (trL d T l) 2 0 z j) ch

/-- The two children at height `z` of layer `l`'s tree over the node `cur`. -/
def tkids (d : DataMem) (T : BitVec 64) (l : Nat) (cur : List UInt8) (z : Nat) : List UInt8 × List UInt8 :=
  if lfL d T l / 2 ^ z % 2 = 0 then (cur, bytesOf d (pnA T (sL l + z)) 16) else (bytesOf d (pnA T (sL l + z)) 16, cur)

/-- Layer `l`'s node after `n` levels of `tree_fold` from the leaf `lf`. -/
def tcur (d : DataMem) (T : BitVec 64) (l : Nat) (lf : List UInt8) (n : Nat) : List UInt8 :=
  (List.range n).foldl (fun cur z => let ch := tkids d T l cur z
    tnode d T l (z + 1) (lfL d T l / 2 ^ (z + 1)) (ch.1 ++ ch.2)) lf

/-! ## The streams -/

section
variable [XHost]

/-- `exponent_bytes`. -/
def expB (d : DataMem) (bs : List UInt8) : List V := bs.map fun b => cnt d b.toNat

/-- The pushes before FORS's nodes: `sp_rand`, `sp_unused`, the first `n` secrets. -/
def hsSec (d : DataMem) (T : BitVec 64) (n : Nat) : List Strm :=
  (List.range n).foldl (fun hs c => hPush hs (nm "sp_fors_secrets") [word128 d (secA T c)])
    (hPush (hPush [] (nm "sp_rand") [word128 d (randA T)]) (nm "sp_unused") (expB d (((hmsgB d T).drop 34).take 6)))

/-- Tree `c`'s first `n` node pushes. -/
def hsNode (d : DataMem) (T : BitVec 64) (c n : Nat) (hs : List Strm) : List Strm :=
  (List.range n).foldl (fun hs z => let ch := fkids d T c (fcur d T c z) z
    hPush hs (nm "sp_fors_nodes") [v16 ch.1, v16 ch.2]) hs

/-- The pushes through FORS's first `c` trees. -/
def hsF (d : DataMem) (T : BitVec 64) (c : Nat) : List Strm :=
  (List.range c).foldl (fun hs c => hsNode d T c 10 hs) (hsSec d T 24)

/-- `digit_hints(x, 3)`: per group of three digits (the last of one), its index little endian in base 4. -/
def digS (d : DataMem) (e : List UInt8) : List V :=
  (List.range 22).map fun g => cnt d ((List.range (min 3 (64 - 3 * g))).foldr (fun j a => a * 4 + dgt e (3 * g + j)) 0)

/-- Layer `l`'s pushes before its siblings: its counter, its first `g` digits. -/
def hsDig (d : DataMem) (T : BitVec 64) (l : Nat) (e : List UInt8) (g : Nat) (hs : List Strm) : List Strm :=
  (List.range g).foldl (fun hs g => hPush hs (nm "digits") [(digS d e).getD g 0])
    (hPush hs (nm "sp_counter") (expB d (be32 (ctrN d T l))))

/-- Layer `l`'s first `c` chain values. -/
def hsCs (d : DataMem) (T : BitVec 64) (l c : Nat) (hs : List Strm) : List Strm :=
  (List.range c).foldl (fun hs c => hPush hs (nm "chain_starts") [word128 d (wA T l c)]) hs

/-- Layer `l`'s first `n` sibling pushes over the leaf `lf`. -/
def hsSib (d : DataMem) (T : BitVec 64) (l : Nat) (lf : List UInt8) (n : Nat) (hs : List Strm) : List Strm :=
  (List.range n).foldl (fun hs z => let ch := tkids d T l (tcur d T l lf z) z
    hPush hs (nm "siblings") [v16 ch.1, v16 ch.2]) hs

/-- Layer `l`'s pushes with codeword `e` and leaf `lf`. -/
def hsLay (d : DataMem) (T : BitVec 64) (l : Nat) (e lf : List UInt8) (hs : List Strm) : List Strm :=
  hsSib d T l lf (hL l) (hsCs d T l 64 (hsDig d T l e 22 hs))

/-- A layer: from the message it signs and the streams before it, the root it reaches and the streams after it, or
`none` (`InvalidSignature`) when the counter's digest is not a codeword. -/
def layS (d : DataMem) (T : BitVec 64) (l : Nat) : Option (List UInt8 × List Strm) → Option (List UInt8 × List Strm)
  | none => none
  | some (sg, hs) =>
    let e := encD d T l sg
    if dsum e = 128 then some (tcur d T l (wleaf d T l e) (hL l), hsLay d T l e (wleaf d T l e) hs) else none

/-- The state before layer `l`. -/
def stL (d : DataMem) (T : BitVec 64) (l : Nat) : Option (List UInt8 × List Strm) :=
  (List.range l).foldl (fun s l => layS d T l s) (some (fkey d T, hsF d T 24))

/-- **`lean_sphincs_hints`**: the streams, or `none` (`InvalidSignature`). -/
def lsHs (d : DataMem) (T : BitVec 64) : Option (List Strm) := (stL d T 3).map (·.2)

end

/-! ## The slot -/

/-- The raw order's leanSPHINCS indices (a `Vec<usize>`'s header) and the signatures (`Vec<(pk, message, sig)>`'s). -/
def roS (m : MachineData) : BitVec 64 := word m.dmem (cw m 64 + BitVec.ofNat 64 8)
def rsV (m : MachineData) : BitVec 64 := cw m 72
/-- Slot `i`'s place among the leanSPHINCS slots, its signature index and tuple. -/
def sI (m : MachineData) (i : Nat) : Nat := i - (nC m + nX m)
def sJ (m : MachineData) (i : Nat) : BitVec 64 := word m.dmem (ptrAt m.dmem (roS m) + BitVec.ofNat 64 (8 * sI m i))
def sT (m : MachineData) (i : Nat) : BitVec 64 := ptrAt m.dmem (rsV m) + BitVec.ofNat 64 (7804 * (sJ m i).toNat)

/-- The leanSPHINCS stream names' labels (`.Lanon...3`, `4`, `19`, `21` to `25`: `siblings`, `sp_fors_nodes`,
`chain_starts`, `sp_rand`, `sp_unused`, `sp_counter`, `digits`, `sp_fors_secrets`). -/
def anonS : Nat → Label
  | 3 => ".Lanon.d09385c813c708e36c6709a273464e33.3" | 4 => ".Lanon.d09385c813c708e36c6709a273464e33.4"
  | 19 => ".Lanon.d09385c813c708e36c6709a273464e33.19" | 21 => ".Lanon.d09385c813c708e36c6709a273464e33.21"
  | 22 => ".Lanon.d09385c813c708e36c6709a273464e33.22" | 23 => ".Lanon.d09385c813c708e36c6709a273464e33.23"
  | 24 => ".Lanon.d09385c813c708e36c6709a273464e33.24" | _ => ".Lanon.d09385c813c708e36c6709a273464e33.25"

section
variable [AllocModel] [XHost]

/-- **A leanSPHINCS slot's meaning**: `Ok((Vec::new(), hints))` with the hints `lsHs`, or `Err(InvalidSignature)`. -/
def RVs : SlotV := fun m i d ws =>
  match lsHs m.dmem (sT m i) with
  | some hs => ws.take 3 = [0, 8, 0] ∧ HintsW d (ws.getD 3 0) (ws.getD 4 0) (ws.getD 5 0) hs
  | none => ws.take 2 = [BitVec.ofNat 64 (2 ^ 64 - 1), 1]

/-- **A leanSPHINCS slot's blocks**: the hints'. -/
def BLs : SlotB := fun m i d ws =>
  match lsHs m.dmem (sT m i) with
  | some hs => hBlksW d (ws.getD 3 0) (ws.getD 4 0) hs.length fun j => (hs.getD j ([], [])).2.length
  | none => []

/-- **What a leanSPHINCS slot needs of the inputs**: the closure's raw order and signature words, for each slot its
raw-order entry and its tuple in range, the tuple data memory, not wrapping, apart from the stack window, the outputs
and the registry; the program's image loaded, apart from the stack window, the registry and the outputs; the tables
the hashes and `g_pow` read not wrapping, `g_pow`'s two apart; the stream names' labels below `2 ^ 32` (`movl`
immediates); the registry nonempty; `path_range`'s heights table not wrapping; the objects the head reads in place
(the raw orders' pair, the leanSPHINCS raw order's header and slot entries, the signatures' header) as at the
entry (`NewCall0XModel.RO`). -/
structure PS (m : MachineData) : Prop where
  img : X86.Code.ImageLoaded m
  cM : Mapped m.dmem (cw m 64 + BitVec.ofNat 64 8) 8 ∧ NoWrap (cw m 64 + BitVec.ofNat 64 8) 8
  roM : Mapped m.dmem (roS m) 24 ∧ NoWrap (roS m) 24
  rsM : Mapped m.dmem (rsV m) 24 ∧ NoWrap (rsV m) 24
  iLt : ∀ i, nC m + nX m ≤ i → i < eOf m → sI m i < lenAt m.dmem (roS m)
  roE : Mapped m.dmem (ptrAt m.dmem (roS m)) (8 * lenAt m.dmem (roS m)) ∧
    NoWrap (ptrAt m.dmem (roS m)) (8 * lenAt m.dmem (roS m))
  jLt : ∀ i, nC m + nX m ≤ i → i < eOf m → (sJ m i).toNat < lenAt m.dmem (rsV m)
  tM : ∀ i, nC m + nX m ≤ i → i < eOf m → Mapped m.dmem (sT m i) 7804 ∧ (sT m i).toNat + 7804 < 2 ^ 64 ∧
    Apart (sT m i) 7804 (Z m) (stack + KS + 8) ∧ Apart (sT m i) 7804 base size ∧
    Apart (sT m i) 7804 (outE m (sOf m)) (48 * (eOf m - sOf m))
  imgK : ImgApart [(Z m, stack + KS + 8), (base, size), (outE m (sOf m), 48 * (eOf m - sOf m))]
  rcNw : NoWrap (KeccakF.tbl KeccakF.rcL) 192
  gNw : NoWrap GPow.loT 524288 ∧ NoWrap GPow.hiT 524288 ∧ NoWrap GPow.mT 8
  gA : Apart GPow.loT 524288 GPow.hiT 524288
  lab : ∀ j ∈ [3, 4, 19, 21, 22, 23, 24, 25], (Labels.label (anonS j)).toBitVec.toNat < 2 ^ 32
  sz : 0 < size
  prNw : NoWrap (Labels.label ".Lanon.2a5b96b8005186808ee6a69cd09d91e1.1").toBitVec 24
  c64R : RO m (cw m 64) 16
  roR : RO m (roS m) 24
  roER : ∀ i, nC m + nX m ≤ i → i < eOf m → RO m (ptrAt m.dmem (roS m) + BitVec.ofNat 64 (8 * sI m i)) 8
  rsR : RO m (rsV m) 24

end

end

public section

theorem rvg_s [AllocModel] [XHost] {RVc : SlotV} {m : MachineData} {i : Nat} (h : nC m + nX m ≤ i) :
    RVg RVc RVs m i = RVs m i := by
  funext d ws
  simp only [RVg, show ¬i < nC m by omega, show ¬i < nC m + nX m by omega, ite_false]

theorem blg_s [AllocModel] [XHost] {BLc : SlotB} {m : MachineData} {i : Nat} (h : nC m + nX m ≤ i) :
    BLg BLc BLs m i = BLs m i := by
  funext d ws
  simp only [BLg, show ¬i < nC m by omega, show ¬i < nC m + nX m by omega, ite_false]

end

end X86.Pilot.NewCall0SModel
