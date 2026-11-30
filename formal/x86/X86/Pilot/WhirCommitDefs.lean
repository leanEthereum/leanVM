module

public import X86.Pilot.WhirCommitModel
public import X86.Pilot.HashManyCall
public import X86.Spec.CallStep
public import X86.Spec.Alloc
public import X86.Code.Image
public import X86.Pilot.Reg0Inv

/-!
# `stable_pcs::whir::commit_words`: the contract

`commit_words(message, row_words, leaf_words, log_domain, log_inv_rate, lane_major)` returns `ProverData` through
RDI (`out`, 64 bytes): the codeword's capacity, pointer and length at 0, 8, 16, the tree's levels (`Vec<Vec<Hash>>`:
capacity, pointer, length) at 24, 32, 40, `row_words` at 48, `leaf_words` at 56. The arguments: RSI and RDX the
message (pointer, length in words), RCX `row_words`, R8 `leaf_words`, R9 `log_domain`, the stack words above the
return address `log_inv_rate` (RSP + 8) and `lane_major` (the byte at RSP + 16).

The frame: six pushes and 1080 bytes, the body's RSP `G m = RSP - 1128`; the saved registers and the return address
from `G + 1080` (`ws`); the window `W` the callees use: `SX` bytes below `G`, the frame, the return address and the
two stack arguments.

The precondition rules out every trap of the binary: `0 < row_words <= leaf_words` (`LeafHasher::new`'s assert),
the message whole rows of a power of two count with `rows << log_inv_rate = 2^log_domain` (`encode`'s and
`transform`'s asserts), and sizes far from overflow (`bnd`, which also gives `log_domain <= 56`). The tables the
callees read (`Tabs`: Keccak's round constants and `hash_many`'s vectors; `F64::inv`'s steps; `hash_many`'s zero
state) are data memory, apart from what is written and from the allocator's registry. The loaded image is apart from
the window, the registry and `out` (`ImgSep`), and `1 <= log_inv_rate` (`whir::commit`'s assert).
-/

namespace X86.Pilot.WhirCommit

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.HashManyCall
open X86.Pilot.KeccakF (tbl)

@[expose] public section

/-! ## The arguments -/

def outOf (m : MachineData) : BitVec 64 := reg m .rdi
def msgP (m : MachineData) : BitVec 64 := reg m .rsi
def mlOf (m : MachineData) : Nat := (reg m .rdx).toNat

/-- The arguments as values. -/
def argsOf (m : MachineData) : Args where
  rw := (reg m .rcx).toNat
  lw := (reg m .r8).toNat
  ld := (reg m .r9).toNat
  lir := (word m.dmem (rspOf m + BitVec.ofNat 64 8)).toNat
  ml := mlOf m
  msg := fun i => word m.dmem (msgP m + BitVec.ofNat 64 (8 * i))
  lm := (m.dmem.get? (rspOf m + BitVec.ofNat 64 16)).getD 0 != 0

/-! ## The frame -/

/-- The body's RSP. -/
def G (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 1128

/-- The window: `SX` bytes of the callees' stack below `G`, the frame, the return address, the stack arguments. -/
def W (SX : Nat) (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 (1128 + SX)

/-- The caller's words from `G`: the pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(1080, reg m .rbx), (1088, reg m .r12), (1096, reg m .r13), (1104, reg m .r14), (1112, reg m .r15),
    (1120, reg m .rbp), (1128, word m.dmem (rspOf m))]

/-- The arguments the entry stores in the frame: `log_domain` (8), the message (56, 72), `row_words` (192), `out`
(280). -/
def etbl (m : MachineData) : List (Nat × BitVec 64) :=
  [(8, reg m .r9), (56, msgP m), (72, reg m .rdx), (192, reg m .rcx), (280, outOf m)]

/-- A frame word. -/
def fw (m : MachineData) (d : DataMem) (o : Nat) : BitVec 64 := word d (G m + BitVec.ofNat 64 o)

/-- `hash_many`'s zero state. -/
def zsL : Label := ".Lanon.d12256a0162cfca439d7922472b72cd2.1"

section
variable [XHost] [AllocModel]

/-- What the call writes that the loaded image misses: the window, the registry, `out`. -/
def ImgR (SX : Nat) (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (W SX m) (SX + 1152) q ∨ InRange base size q ∨ InRange (outOf m) 64 q

/-- No byte of the loaded image in `ImgR`. -/
def ImgSep (SX : Nat) (m : MachineData) : Prop :=
  X86.Code.image.All fun l ds _ => ∀ i < usizes ds, ¬ImgR SX m ((Labels.label l).toBitVec + BitVec.ofNat 64 i)

/-! ## The contract -/

/-- **The precondition**: the window, `out`, the message and the tables data memory, not wrapping, apart where one
is written; DF clear and the stack aligned, as at a call; the arguments' bounds; the image loaded, apart from what is
written. -/
structure Pre (SX : Nat) (m : MachineData) : Prop where
  sp : SX + 1128 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  wMap : Mapped m.dmem (W SX m) (SX + 1152)
  wNw : NoWrap (W SX m) (SX + 1152)
  wG : Apart (W SX m) (SX + 1152) base size
  df : m.df = false
  oMap : Mapped m.dmem (outOf m) 64
  oNw : NoWrap (outOf m) 64
  oW : Apart (outOf m) 64 (W SX m) (SX + 1152)
  oG : Apart (outOf m) 64 base size
  mMap : Mapped m.dmem (msgP m) (8 * mlOf m)
  mNw : NoWrap (msgP m) (8 * mlOf m)
  mW : Apart (msgP m) (8 * mlOf m) (W SX m) (SX + 1152)
  mG : Apart (msgP m) (8 * mlOf m) base size
  mO : Apart (msgP m) (8 * mlOf m) (outOf m) 64
  rw0 : 0 < (argsOf m).rw
  rwl : (argsOf m).rw ≤ (argsOf m).lw
  lirl : (argsOf m).lir ≤ (argsOf m).ld
  ml : (argsOf m).ml = (argsOf m).rw * 2 ^ ((argsOf m).ld - (argsOf m).lir)
  bnd : 64 * (argsOf m).lw * 2 ^ (argsOf m).ld < 2 ^ 63
  tabs : Tabs m.dmem
  tW : TabsAp (W SX m) (SX + 1152)
  tO : TabsAp (outOf m) 64
  tG : TabsAp base size
  ivAt : BytesAt m.dmem F64Inv.T F64Inv.stepBytes
  ivNw : NoWrap F64Inv.T 128
  ivW : Apart F64Inv.T 128 (W SX m) (SX + 1152)
  ivO : Apart F64Inv.T 128 (outOf m) 64
  ivG : Apart F64Inv.T 128 base size
  zAt : BytesAt m.dmem (tbl zsL) (List.replicate 200 0)
  zNw : NoWrap (tbl zsL) 200
  zW : Apart (tbl zsL) 200 (W SX m) (SX + 1152)
  zO : Apart (tbl zsL) 200 (outOf m) 64
  zG : Apart (tbl zsL) 200 base size
  img : X86.Code.ImageLoaded m
  imgSep : ImgSep SX m
  lir1 : 1 ≤ (argsOf m).lir

/-- A block the call allocated: not data memory in `d0`, nonnull, data memory in `d`, not wrapping, apart from the
registry, live with its size. -/
structure Blk (d0 d : DataMem) (p : BitVec 64) (n : Nat) : Prop where
  ne : p ≠ 0
  nw : NoWrap p n
  map : Mapped d p n
  rg : Apart p n base size
  fresh : ∀ i < n, d0.get? (p + BitVec.ofNat 64 i) = none
  lv : live d p = some n

end

/-- The codeword's capacity: whole items of 4096 words (`collect_chunks`). -/
def Args.cwCap (a : Args) : Nat := 4096 * ((a.cwLen + 4095) / 4096)

section
variable [XHost] [AllocModel]

/-- Level `k`'s header in the levels at `lp`: capacity and length `2^(log_domain - k)`, its block, its nodes. -/
structure LevelAt (a : Args) (d0 d : DataMem) (lp : BitVec 64) (k : Nat) : Prop where
  cap : word d (lp + BitVec.ofNat 64 (24 * k)) = BitVec.ofNat 64 (2 ^ (a.ld - k))
  len : word d (lp + BitVec.ofNat 64 (24 * k + 16)) = BitVec.ofNat 64 (2 ^ (a.ld - k))
  blk : Blk d0 d (word d (lp + BitVec.ofNat 64 (24 * k + 8))) (32 * 2 ^ (a.ld - k))
  nodes : ∀ t < 2 ^ (a.ld - k), ∀ j < 4,
    word d (word d (lp + BitVec.ofNat 64 (24 * k + 8)) + BitVec.ofNat 64 (32 * t + 8 * j)) = a.nodeW k t j

/-- `out`'s words at `o` (pointer `p`, capacity `c` of the levels). -/
structure Res (m : MachineData) (d : DataMem) : Prop where
  cap : word d (outOf m) = BitVec.ofNat 64 (argsOf m).cwCap
  len : word d (outOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (argsOf m).cwLen
  nlv : word d (outOf m + BitVec.ofNat 64 40) = BitVec.ofNat 64 ((argsOf m).ld + 1)
  rw : word d (outOf m + BitVec.ofNat 64 48) = reg m .rcx
  lw : word d (outOf m + BitVec.ofNat 64 56) = reg m .r8
  cwB : Blk m.dmem d (word d (outOf m + BitVec.ofNat 64 8)) (8 * (argsOf m).cwCap)
  cw : ∀ i < (argsOf m).cwLen,
    word d (word d (outOf m + BitVec.ofNat 64 8) + BitVec.ofNat 64 (8 * i)) = (argsOf m).cwM i
  lcap : (argsOf m).ld + 1 ≤ (word d (outOf m + BitVec.ofNat 64 24)).toNat
  lvB : Blk m.dmem d (word d (outOf m + BitVec.ofNat 64 32)) (24 * (word d (outOf m + BitVec.ofNat 64 24)).toNat)
  lv : ∀ k ≤ (argsOf m).ld, LevelAt (argsOf m) m.dmem d (word d (outOf m + BitVec.ofNat 64 32)) k

/-- **The postcondition**: `out` the prover data; every byte outside `out`, the window below the return address,
the registry and the bytes that were not data memory as at the entry; the callee-saved registers kept. -/
def Post (SX : Nat) (m m' : MachineData) : Prop :=
  Res m m'.dmem ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (outOf m) 64 q ∨ InRange (W SX m) (SX + 1136) q ∨
      InRange base size q ∨ m.dmem.get? q = none) ∧ Saved m m'

/-! ## What every cut keeps -/

/-- What may change before the return. -/
def Xf (SX : Nat) (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (W SX m) (SX + 1136) q ∨ InRange base size q ∨ m.dmem.get? q = none

/-- **Every cut**: the caller's words, the arguments stored in the frame, every byte outside `Xf`, the entry's live
blocks. -/
structure Fx (SX : Nat) (m : MachineData) (d : MachineData) : Prop where
  cf : CallFrame m (G m) (ws m) d
  ew : WordsAt d.dmem (G m) (etbl m)
  fr : SameOutside m.dmem d.dmem (Xf SX m)
  lv : ∀ q, (m.dmem.get? q).isSome → live d.dmem q = live m.dmem q
  rg : RegInv m.dmem → RegInv d.dmem

omit [XHost] in
/-- `RegInv` through a change that keeps the registry and data memory. -/
theorem rg_same {m d d' : MachineData} (h : RegInv m.dmem → RegInv d.dmem) (hl : ∀ q, live d'.dmem q = live d.dmem q)
    (hk : Kept d.dmem d'.dmem) : RegInv m.dmem → RegInv d'.dmem :=
  fun r => Reg0Alloc.regInv_same (h r) hl hk

omit [XHost] in
/-- `RegInv` through a change that keeps the registry and data memory. -/
theorem rgOf {d d' : MachineData} (hl : ∀ q, live d'.dmem q = live d.dmem q) (hk : Kept d.dmem d'.dmem) :
    RegInv d.dmem → RegInv d'.dmem :=
  fun r => Reg0Alloc.regInv_same r hl hk

omit [XHost] [AllocModel] in
/-- Data memory kept by a change outside `X`, every byte of `X` data memory after it. -/
theorem kept_of_so {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ q, X q → (d'.get? q).isSome) : Kept d d' := fun q hq => by
  by_cases hx : X q
  · exact hX q hx
  · rw [hf q hx]; exact hq

end

end

end X86.Pilot.WhirCommit
