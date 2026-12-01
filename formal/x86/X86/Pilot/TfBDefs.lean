module

public import X86.Pilot.TfBModel
public import X86.Pilot.TfBWalks
public import X86.Pilot.TransformCacheSpec
public import X86.Pilot.LeafHashShim
public import X86.Pilot.RustAllocKit
public import X86.Cfg.Tac2Kit

/-!
# `AdditiveNttF64::transform_block::<[u8; 32]>`: the contract

`transform_block(self, block, out, num_ntts, layer, index, done)` (`crates/stable_prover/pcs/src/ntt.rs`): `self` in
RDI, `block` in RSI:RDX, `out` in RCX:R8, `num_ntts` in R9; `layer`, `index` and `done`'s data and vtable on the
stack at 8, 16, 24, 32. A block of at most `CHUNK` words or one row goes through `transform_in_cache`, then a tail
jump to `done`'s `call`; a larger one through `layers` on its `2^g` chunks (`g = min(ilog2 rows, 3)`, a `Vec` of the
chunks allocated and freed around the call), then `transform_block` on each chunk at `layer + g`, index
`index << g | c`, with `out`'s matching run.

`done` is `commit_words`' closure (`LeafHashShim`), the only one this instance (`O = [u8; 32]`) is called with: the
vtable's `call` entry its label. It hashes each row of a finished block into `out`. The contract: the block becomes
`tic` of the layers `layer..layer + r` (`r = log2 rows`), and `out`'s digest `i` is `LeafHasher::hash` of row `i` of
the final block.

The block is `num_ntts * 2^r` words and `out` one digest per row, as every caller has it; the row is `row_bytes`
(`8 num_ntts`, the hasher's). The stack: `176 r + stack + 8192` bytes below the return address (each level's frame
with the recursive call's arguments is 176 bytes; `done`'s and `layers`' windows fit in the rest), and the caller's
arguments above it.

`layers`' contract is `Lay.Pre`, `Lay.Post` (`LayDefs`), a hypothesis until it is proved.
-/

namespace X86.Pilot.TfB

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.TransformCache X86.Pilot.LeafHash
open X86.Pilot.HashManyCall

@[expose] public section

/-! ## The contract -/

def selfOf (m : MachineData) : BitVec 64 := reg m .rdi
def blkOf (m : MachineData) : BitVec 64 := reg m .rsi
def lenOf (m : MachineData) : Nat := (reg m .rdx).toNat
def outOf (m : MachineData) : BitVec 64 := reg m .rcx
def olOf (m : MachineData) : Nat := (reg m .r8).toNat
def nnOf (m : MachineData) : Nat := (reg m .r9).toNat
def layOf (m : MachineData) : Nat := (word m.dmem (rspOf m + 8#64)).toNat
def idxOf (m : MachineData) : BitVec 64 := word m.dmem (rspOf m + 16#64)
def cloOf (m : MachineData) : BitVec 64 := word m.dmem (rspOf m + 24#64)
def vtOf (m : MachineData) : BitVec 64 := word m.dmem (rspOf m + 32#64)
/-- The `LeafHasher` the closure holds. -/
def hsOf (m : MachineData) : BitVec 64 := word m.dmem (cloOf m)
/-- The depth: the block is `num_ntts * 2^r` words. -/
def rOf (m : MachineData) : Nat := Nat.log2 (lenOf m / nnOf m)
def blkAt (m : MachineData) (i : Nat) : BitVec 64 := blkOf m + BitVec.ofNat 64 (8 * i)
/-- `out`'s bytes: one 32-byte digest per row. -/
def oN (m : MachineData) : Nat := 32 * 2 ^ rOf m

variable [AllocModel] [XHostV]

/-- The stack below the return address. -/
def wsz (m : MachineData) : Nat := 176 * rOf m + stack + 8192
def W (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 (wsz m)
/-- The stack mapped: the window, the return address and the caller's four arguments. -/
def wN (m : MachineData) : Nat := wsz m + 40

/-- The twiddles. -/
def tw (m : MachineData) : Nat → BitVec 64 → BitVec 64 := twv m.dmem (selfOf m)
/-- The block's words at the end. -/
def T (m : MachineData) : Nat → BitVec 64 :=
  tic (tw m) (nnOf m) (rOf m) (layOf m) (idxOf m) (fun i => word m.dmem (blkAt m i))

/-- A range apart from everything the function writes: the block, `out`, the stack and the registry. -/
structure Ap (m : MachineData) (a : BitVec 64) (n : Nat) : Prop where
  map : Mapped m.dmem a n
  nw : NoWrap a n
  b : Apart a n (blkOf m) (8 * lenOf m)
  o : Apart a n (outOf m) (oN m)
  w : Apart a n (W m) (wN m)
  g : Apart a n base size

/-- The precondition: the block `num_ntts * 2^r` words below `2^60` and `out` one digest per row, data memory, not
wrapping, apart from each other, the stack and the registry; the stack (aligned as at a call) data memory, not
wrapping, apart from the registry; DF clear; every live block ending below `2^64`; `self`, the twiddle
rows of layers `layer..layer + r`, `butterfly`'s table, `done`'s data and vtable, the hasher and `hash_many`'s tables
apart from everything the function writes (`Ap`); the vtable's `call` entry `commit_words`' closure; the hasher's
rows `8 num_ntts` bytes (`row_bytes`), at most `image`, the images and `out` below `2^63` bytes. -/
structure Pre (m : MachineData) : Prop where
  nn1 : 1 ≤ nnOf m
  shape : lenOf m = nnOf m * 2 ^ rOf m
  lenLt : lenOf m < 2 ^ 60
  ol : olOf m = 2 ^ rOf m
  bMap : Mapped m.dmem (blkOf m) (8 * lenOf m)
  bNw : NoWrap (blkOf m) (8 * lenOf m)
  oMap : Mapped m.dmem (outOf m) (oN m)
  oNw : NoWrap (outOf m) (oN m)
  bo : Apart (blkOf m) (8 * lenOf m) (outOf m) (oN m)
  sp : wsz m ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  wMap : Mapped m.dmem (W m) (wN m)
  wNw : NoWrap (W m) (wN m)
  wG : Apart (W m) (wN m) base size
  bW : Apart (blkOf m) (8 * lenOf m) (W m) (wN m)
  oW : Apart (outOf m) (oN m) (W m) (wN m)
  bG : Apart (blkOf m) (8 * lenOf m) base size
  oG : Apart (outOf m) (oN m) base size
  top : ∀ d p n, live d p = some n → p.toNat + n < 2 ^ 64
  df : m.df = false
  self : Ap m (selfOf m) 32
  rows : ∀ j < rOf m, Ap m (rowAt m.dmem (selfOf m) (layOf m + j)) (8 * (layOf m + j))
  rowSt : ∀ j < rOf m, (startAt m.dmem (selfOf m) (layOf m + j)).toNat ≤
    (word m.dmem (selfOf m + BitVec.ofNat 64 16)).toNat
  rowLy : ∀ j < rOf m, layOf m + j ≤
    (word m.dmem (selfOf m + BitVec.ofNat 64 16) - startAt m.dmem (selfOf m) (layOf m + j)).toNat
  tb : Ap m tbl 16
  g0 : word m.dmem tbl = BitVec.ofNat 64 VecLanes.G0
  g1 : word m.dmem (tbl + BitVec.ofNat 64 8) = BitVec.ofNat 64 VecLanes.G1
  clo : Ap m (cloOf m) 8
  vt : Ap m (vtOf m) 48
  vcl : word m.dmem (vtOf m + 40#64) = (Labels.label clL).toBitVec
  hs : Ap m (hsOf m) 216
  rb : rbOf m.dmem (hsOf m) = 8 * nnOf m
  rbI : rbOf m.dmem (hsOf m) ≤ imOf m.dmem (hsOf m)
  l63 : imOf m.dmem (hsOf m) * 2 ^ rOf m < 2 ^ 63
  o63 : oN m < 2 ^ 63
  tabs : Tabs m.dmem
  tW : TabsAp (W m) (wN m)
  tO : TabsAp (outOf m) (oN m)
  tB : TabsAp (blkOf m) (8 * lenOf m)
  tG : TabsAp base size

/-- What the function may change: the block, `out`, the stack below the return address, the registry, bytes not data
memory at the entry. -/
def Fr (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (blkOf m) (8 * lenOf m) q ∨ InRange (outOf m) (oN m) q ∨ InRange (W m) (wsz m) q ∨
    InRange base size q ∨ m.dmem.get? q = none

/-- The postcondition: the block is `tic`'s output; digest `i` of `out` the first four lanes of `LeafHasher::hash`
of row `i` of the final block; every byte outside `Fr` as it was; the registry's entries at data memory kept or gone
(as `layers`' contract allows); the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (∀ i < lenOf m, word m'.dmem (blkAt m i) = T m i) ∧
  (∀ i < 2 ^ rOf m, ∀ j < 4, word m'.dmem (outOf m + BitVec.ofNat 64 (32 * i + 8 * j)) =
    (X86.Model.Keccak.lane (leafH m'.dmem (hsOf m) (blkOf m) i) j).toBitVec) ∧
  SameOutside m.dmem m'.dmem (Fr m) ∧
  (∀ q, (m.dmem.get? q).isSome → live m'.dmem q = live m.dmem q ∨ live m'.dmem q = none) ∧ Saved m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

end

end X86.Pilot.TfB
