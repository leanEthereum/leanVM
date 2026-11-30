module

public import X86.Pilot.NewCall0Model
public import X86.Pilot.ADCallees
public import X86.Pilot.DigHDefs
public import X86.Pilot.WotsCodeword
public import X86.Pilot.WotsMessageDigest

/-!
# `__aggregate_with`'s witness task (`New_call`): a leanXMSS signature's slot

The model of `lean_xmss_hints(pk, sig, message)` (`crates/aggregation/src/hints.rs`) over the signature's tuple
`(pk, message, sig)` (2468 bytes at `T`, `raw_lean_xmss[raw_order[0][i - n_children]]`), as the binary lays it out:
`pk`'s public parameter at 16, the message's 32 bytes at 32, layer `l`'s signature at `64 + 1200 l` (its path's 16
nodes at 0, its 58 chain values at 256, its randomizer at 1184), the leaf index (`u32`) at 2464.

The hash `Th(P, A, M)` is Keccak-256's first two lanes (`HasherModel.keccak256L`); a digest as a number is those
lanes, little endian (`thD`). `wots_leaf` (`codeword`, `chain_ends`, `wots_leaf_hash`), `path_fold` with `node`, the
top layer's `message_digest` and `codeword`, then the streams in the order `lean_xmss_hints` pushes them (`lxHs`).

The slot's meaning: `Ok((Vec::new(), hints))` is the words `[0, 8, 0]` and the hints' `{cap, ptr, len}` (`HintsW`, the
header-free form of `ADCallees.HintsAt`), owning the hints' blocks (`hBlksW`); `Err(InvalidSignature)` is
`[2^64 - 1, 1]`, owning nothing. `RVg`/`BLg` put the three arms together, the child's and the leanSPHINCS one's as
parameters; `PX` is what a leanXMSS slot needs of the closure's inputs.
-/

namespace X86.Pilot.NewCall0XModel

open X86 X86.Sym X86.Model X86.Model.Keccak X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees
  X86.Pilot.NewCall0Model X86.Pilot.HasherModel

@[expose] public section

/-! ## The hash -/

/-- A word's eight bytes, little endian. -/
def lo8 (x : BitVec 64) : List UInt8 := (List.range 8).map (byteOf x)

/-- `Th` over `inp`, truncated: the digest's 16 bytes. -/
def thB (inp : List UInt8) : List UInt8 :=
  lo8 (lane (keccak256L inp) 0).toBitVec ++ lo8 (lane (keccak256L inp) 1).toBitVec

/-- The digest of `inp` as a number (`u128::from_le_bytes`). -/
def thD (inp : List UInt8) : BitVec 128 := (lane (keccak256L inp) 1).toBitVec ++ (lane (keccak256L inp) 0).toBitVec

/-- `address(tw)` of a tweak of type and step byte `t` and fields `hi`, `lo`. -/
def addrT (t : UInt8) (hi lo : BitVec 64) : List UInt8 :=
  [byteOf lo 0, byteOf lo 1, byteOf lo 2, byteOf lo 3, byteOf hi 0, byteOf hi 1, byteOf hi 2, t, 0, 0, 0, 0, 0, 0, 0, 0]

/-- A chain index as bytes (`(i as u128).to_le_bytes()`, `i < 2^64`). -/
def u128B (i : Nat) : List UInt8 := lo8 (BitVec.ofNat 64 i) ++ lo8 0

/-! ## The signature's fields -/

/-- Layer `l`'s signature's offset in the tuple. -/
def lsO (l : Nat) : Nat := 64 + 1200 * l

def ppB (d : DataMem) (T : BitVec 64) : List UInt8 := bytesOf d (T + BitVec.ofNat 64 16) 16
def msgB (d : DataMem) (T : BitVec 64) : List UInt8 := bytesOf d (T + BitVec.ofNat 64 32) 32
/-- Layer `l`'s path node `k`, chain value `c`, randomizer: their addresses. -/
def sibA (T : BitVec 64) (l k : Nat) : BitVec 64 := T + BitVec.ofNat 64 (lsO l + 16 * k)
def cvA (T : BitVec 64) (l c : Nat) : BitVec 64 := T + BitVec.ofNat 64 (lsO l + 256 + 16 * c)
def rdA (T : BitVec 64) (l : Nat) : BitVec 64 := T + BitVec.ofNat 64 (lsO l + 1184)
/-- The leaf index. -/
def idxN (d : DataMem) (T : BitVec 64) : Nat := (wordN d (T + BitVec.ofNat 64 2464) 4).toNat % 2 ^ 32

/-! ## `layer_root` and the top digest -/

/-- `message_digest(pp, l, e, randomizer, message)` as a number. -/
def mdD (d : DataMem) (T : BitVec 64) (l e : Nat) (msg : List UInt8) : BitVec 128 :=
  thD (ppB d T ++ WotsMessageDigest.addrMsg (WotsMessageDigest.layerHi (BitVec.ofNat 64 l)) (BitVec.ofNat 64 e) ++
    msg ++ bytesOf d (rdA T l) 16)

/-- The chain step of chain `i` of key `e` on layer `l` leaving position `f` (`chain_input`, `th_digests`). -/
def chStep (d : DataMem) (T : BitVec 64) (l e i f : Nat) (v : List UInt8) : List UInt8 :=
  thB (ppB d T ++ addrT (UInt8.ofNat (1 + 32 * f)) (WotsMessageDigest.layerHi (BitVec.ofNat 64 l))
    (BitVec.ofNat 64 e) ++ v ++ u128B i)

/-- Chain `i`'s end from its value at digit `x` (`chain(.., x, 3 - x, value)`). -/
def chEnd (d : DataMem) (T : BitVec 64) (l e i x : Nat) : List UInt8 :=
  (List.range' x (3 - x)).foldl (fun v f => chStep d T l e i f v) (bytesOf d (cvA T l i) 16)

/-- The key's leaf from the codeword `x` (`wots_leaf_hash` over the chain ends). -/
def leafB (d : DataMem) (T : BitVec 64) (l e : Nat) (x : BitVec 128) : List UInt8 :=
  thB (ppB d T ++ addrT 2 (WotsMessageDigest.layerHi (BitVec.ofNat 64 l)) (BitVec.ofNat 64 e) ++
    (List.range 58).flatMap fun i => chEnd d T l e i (WotsCodeword.digit x i))

/-- The bottom tree's node at `level` (1 to 16) over the node `cur` and its sibling (`path_fold`, `node`). -/
def nodeB (d : DataMem) (T : BitVec 64) (e level : Nat) (cur : List UInt8) : List UInt8 :=
  let sib := bytesOf d (sibA T 0 (level - 1)) 16
  thB (ppB d T ++ addrT 3 (BitVec.ofNat 64 level) (BitVec.ofNat 64 (e >>> level % 2 ^ 32)) ++
    (if (e >>> (level - 1)) % 2 = 0 then cur ++ sib else sib ++ cur))

/-- The bottom tree's root over its first `n` levels. -/
def rootN (d : DataMem) (T : BitVec 64) (e : Nat) (leaf : List UInt8) (n : Nat) : List UInt8 :=
  (List.range n).foldl (fun cur lv => nodeB d T e (lv + 1) cur) leaf

/-- The bottom layer's digest. -/
def dgB (d : DataMem) (T : BitVec 64) : BitVec 128 := mdD d T 0 (idxN d T) (msgB d T)
/-- The bottom tree's root. -/
def rootB (d : DataMem) (T : BitVec 64) : List UInt8 :=
  rootN d T (idxN d T) (leafB d T 0 (idxN d T) (dgB d T)) 16
/-- The top layer's digest, over the bottom root. -/
def dgT (d : DataMem) (T : BitVec 64) : BitVec 128 := mdD d T 1 (idxN d T >>> 16) (rootB d T)

/-! ## The streams -/

/-- A stream's name. -/
def nm (s : String) : List UInt8 := s.toUTF8.toList

section
variable [XHost]

/-- `count(n)`: `F128::from(g_pow(n))` over the tables in `d`. -/
def cnt (d : DataMem) (n : Nat) : V := 0#64 ++ DigH.gpE d (BitVec.ofNat 64 n)

/-- `lx_index`: the leaf index shifted by each multiple of 8. -/
def lxIdx (d : DataMem) (T : BitVec 64) : List V :=
  [0, 8, 16, 24].map fun s => 0#64 ++ BitVec.ofNat 64 (idxN d T >>> s)

/-- `lx_windows`: those shifts' low bytes, in the exponent. -/
def lxWin (d : DataMem) (T : BitVec 64) : List V :=
  [0, 8, 16, 24].map fun s => cnt d (idxN d T >>> s % 256)

/-- `digit_hints(x, 4)`: per group of four digits (the last of two), its index little endian in base 4. -/
def digHs (d : DataMem) (x : BitVec 128) : List V :=
  (List.range 15).map fun g =>
    cnt d ((List.range (min 4 (58 - 4 * g))).foldr (fun j a => a * 4 + WotsCodeword.digit x (4 * g + j)) 0)

/-- Layer `l`'s pushes with codeword `x`: its path, its randomizer, its digits, its chain values. -/
def layerHs (d : DataMem) (T : BitVec 64) (l : Nat) (x : BitVec 128) (hs : List Strm) : List Strm :=
  let hs := (List.range 16).foldl (fun hs k => hPush hs (nm "lx_path") [word128 d (sibA T l k)]) hs
  let hs := hPush hs (nm "randomizer") [word128 d (rdA T l)]
  let hs := hPush hs (nm "lx_digits") (digHs d x)
  (List.range 58).foldl (fun hs c => hPush hs (nm "chain_starts") [word128 d (cvA T l c)]) hs

/-- The streams after `lx_index` and `lx_windows`. -/
def hs0 (d : DataMem) (T : BitVec 64) : List Strm :=
  hPush (hPush [] (nm "lx_index") (lxIdx d T)) (nm "lx_windows") (lxWin d T)

/-- **`lean_xmss_hints`**: the streams, or `none` (`InvalidSignature`) when a layer's digest is not a codeword. -/
def lxHs (d : DataMem) (T : BitVec 64) : Option (List Strm) :=
  if WotsCodeword.isCodeword (dgB d T) && WotsCodeword.isCodeword (dgT d T) then
    some (layerHs d T 1 (dgT d T) (layerHs d T 0 (dgB d T) (hs0 d T)))
  else none

end

/-! ## The slot -/

/-- Stream `i`'s entry in the hints' block at `p`. -/
def hE (p : BitVec 64) (i : Nat) : BitVec 64 := p + BitVec.ofNat 64 (48 * i)
/-- Entry `j` of the stream whose entry is at `e`. -/
def sE (d : DataMem) (e : BitVec 64) (j : Nat) : BitVec 64 :=
  ptrAt d (e + BitVec.ofNat 64 24) + BitVec.ofNat 64 (24 * j)

variable [AllocModel]

/-- **The stream at `e` is `s`**: its name a byte vector holding `s`'s name, its entries a vector of vectors holding
`s`'s entries. -/
def StrmAt (d : DataMem) (e : BitVec 64) (s : Strm) : Prop :=
  VecAt d e 1 ∧ bytesAt d (ptrAt d e) (lenAt d e) = s.1 ∧ VecAt d (e + BitVec.ofNat 64 24) 24 ∧
    lenAt d (e + BitVec.ofNat 64 24) = s.2.length ∧
    ∀ j (hj : j < s.2.length), VecAt d (sE d e j) 16 ∧ vecV d (sE d e j) = s.2[j]

/-- **The hints with words `{cap, ptr, len}` are `hs`** (`HintsAt` without a header): a block of `cap` 48-byte
entries, `len` of them streams. -/
def HintsW (d : DataMem) (cap p len : BitVec 64) (hs : List Strm) : Prop :=
  len.toNat ≤ cap.toNat ∧ cap.toNat * 48 < 2 ^ 63 ∧
    (cap.toNat ≠ 0 → p ≠ 0 ∧ live d p = some (cap.toNat * 48) ∧ Mapped d p (cap.toNat * 48) ∧
      NoWrap p (cap.toNat * 48) ∧ Apart p (cap.toNat * 48) base size) ∧
    len.toNat = hs.length ∧ ∀ i (hi : i < hs.length), StrmAt d (hE p i) hs[i]

/-- The blocks of the hints with words `{cap, ptr, len}` (`ns` streams, `es i` entries in stream `i`), the empty
ones left out. -/
def hBlksW (d : DataMem) (cap p : BitVec 64) (ns : Nat) (es : Nat → Nat) : List (BitVec 64 × Nat) :=
  ((p, cap.toNat * 48) :: (List.range ns).flatMap fun i =>
    blkR d (hE p i) 1 :: blkR d (hE p i + BitVec.ofNat 64 24) 24 ::
      (List.range (es i)).map fun j => blkR d (sE d (hE p i) j) 16).filter (·.2 ≠ 0)

/-- The raw order's leanXMSS indices (a `Vec<usize>`'s header) and the signatures (`Vec<(pk, message, sig)>`'s). -/
def roX (m : MachineData) : BitVec 64 := word m.dmem (cw m 64)
def rxV (m : MachineData) : BitVec 64 := cw m 56
/-- Slot `i`'s signature index and tuple. -/
def xJ (m : MachineData) (i : Nat) : BitVec 64 := word m.dmem (ptrAt m.dmem (roX m) + BitVec.ofNat 64 (8 * (i - nC m)))
def xT (m : MachineData) (i : Nat) : BitVec 64 := ptrAt m.dmem (rxV m) + BitVec.ofNat 64 (2468 * (xJ m i).toNat)

section
variable [XHost]

/-- **A leanXMSS slot's meaning**: `Ok((Vec::new(), hints))` with the hints `lxHs`, or `Err(InvalidSignature)`. -/
def RVx : SlotV := fun m i d ws =>
  match lxHs m.dmem (xT m i) with
  | some hs => ws.take 3 = [0, 8, 0] ∧ HintsW d (ws.getD 3 0) (ws.getD 4 0) (ws.getD 5 0) hs
  | none => ws.take 2 = [BitVec.ofNat 64 (2 ^ 64 - 1), 1]

/-- **A leanXMSS slot's blocks**: the hints'. -/
def BLx : SlotB := fun m i d ws =>
  match lxHs m.dmem (xT m i) with
  | some hs => hBlksW d (ws.getD 3 0) (ws.getD 4 0) hs.length fun j => (hs.getD j ([], [])).2.length
  | none => []

/-- The slots' meaning: a child's (`RVc`), a leanXMSS signature's, a leanSPHINCS one's (`RVs`). -/
def RVg (RVc RVs : SlotV) : SlotV := fun m i d ws =>
  if i < nC m then RVc m i d ws else if i < nC m + nX m then RVx m i d ws else RVs m i d ws

/-- The slots' blocks. -/
def BLg (BLc BLs : SlotB) : SlotB := fun m i d ws =>
  if i < nC m then BLc m i d ws else if i < nC m + nX m then BLx m i d ws else BLs m i d ws

end

/-- The stream names' labels (`.Lanon...15` to `20`: `lx_index`, `lx_windows`, `randomizer`, `lx_digits`,
`chain_starts`, `lx_path`). -/
def anonL : Nat → Label
  | 15 => ".Lanon.d09385c813c708e36c6709a273464e33.15" | 16 => ".Lanon.d09385c813c708e36c6709a273464e33.16"
  | 17 => ".Lanon.d09385c813c708e36c6709a273464e33.17" | 18 => ".Lanon.d09385c813c708e36c6709a273464e33.18"
  | 19 => ".Lanon.d09385c813c708e36c6709a273464e33.19" | _ => ".Lanon.d09385c813c708e36c6709a273464e33.20"

/-- **An input range read in place**: data memory at the entry, not wrapping, apart from the stack window, the registry
and the outputs. -/
def RO (m : MachineData) (p : BitVec 64) (n : Nat) : Prop :=
  Mapped m.dmem p n ∧ NoWrap p n ∧ Apart p n (Z m) (stack + KS + 8) ∧ Apart p n base size ∧
    Apart p n (outE m (sOf m)) (48 * (eOf m - sOf m))

variable [XHost]

/-- **What a leanXMSS slot needs of the inputs**: for each, its raw-order entry and its tuple in range, the tuple
data memory, not wrapping, apart from the stack window, the outputs and the registry; the loaded image apart from
the outputs, the registry and the stack window; the stream names' labels below `2 ^ 32` (`movl` immediates); `g_pow`'s
tables not wrapping, its two tables apart; Keccak's round constants not wrapping. -/
structure PX (m : MachineData) : Prop where
  img : X86.Code.ImageLoaded m
  roM : Mapped m.dmem (roX m) 24 ∧ NoWrap (roX m) 24
  rxM : Mapped m.dmem (rxV m) 24 ∧ NoWrap (rxV m) 24
  nXl : nX m ≤ lenAt m.dmem (roX m)
  roE : Mapped m.dmem (ptrAt m.dmem (roX m)) (8 * lenAt m.dmem (roX m)) ∧
    NoWrap (ptrAt m.dmem (roX m)) (8 * lenAt m.dmem (roX m))
  jLt : ∀ i, nC m ≤ i → i < nC m + nX m → (xJ m i).toNat < lenAt m.dmem (rxV m)
  tM : ∀ i, nC m ≤ i → i < nC m + nX m → Mapped m.dmem (xT m i) 2468 ∧ NoWrap (xT m i) 2468 ∧
    Apart (xT m i) 2468 (Z m) (stack + KS + 8) ∧ Apart (xT m i) 2468 base size ∧
    Apart (xT m i) 2468 (outE m (sOf m)) (48 * (eOf m - sOf m))
  imgA : ImgApart [(outE m (sOf m), 48 * (eOf m - sOf m)), (base, size), (Z m, stack + KS + 8)]
  lab : ∀ j ∈ [15, 16, 17, 18, 19, 20], (Labels.label (anonL j)).toBitVec.toNat < 2 ^ 32
  gT : NoWrap GPow.loT 524288 ∧ NoWrap GPow.hiT 524288 ∧ NoWrap GPow.mT 8 ∧ Apart GPow.loT 524288 GPow.hiT 524288
  rcN : NoWrap (KeccakF.tbl KeccakF.rcL) 192
  c0R : RO m (cw m 0) 8
  c48R : RO m (cw m 48) 8
  c64R : RO m (cw m 64) 8
  roR : RO m (roX m) 24
  roER : ∀ i, nC m ≤ i → i < nC m + nX m → RO m (ptrAt m.dmem (roX m) + BitVec.ofNat 64 (8 * (i - nC m))) 8
  rxR : RO m (rxV m) 24
  nCX : nC m + nX m < 2 ^ 64

/-- The extra precondition: the child's (`Pc`), the leanXMSS slots', the leanSPHINCS ones' (`Ps`). -/
def Pg (Pc Ps : MachineData → Prop) (m : MachineData) : Prop := Pc m ∧ PX m ∧ Ps m

end

public section

theorem rvg_x [AllocModel] [XHost] {RVc RVs : SlotV} {m : MachineData} {i : Nat} (h : nC m ≤ i ∧ i < nC m + nX m) :
    RVg RVc RVs m i = RVx m i := by
  funext d ws
  simp only [RVg, show ¬i < nC m by omega, h.2, ite_false, ite_true]

theorem blg_x [AllocModel] [XHost] {BLc BLs : SlotB} {m : MachineData} {i : Nat} (h : nC m ≤ i ∧ i < nC m + nX m) :
    BLg BLc BLs m i = BLx m i := by
  funext d ws
  simp only [BLg, show ¬i < nC m by omega, h.2, ite_false, ite_true]

end

end X86.Pilot.NewCall0XModel
