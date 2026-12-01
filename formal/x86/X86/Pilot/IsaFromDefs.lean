module

public import X86.Pilot.ByteVecKit
public import X86.Pilot.GPow
public import X86.Pilot.KeccakHash
public import X86.Pilot.HasherModel
public import X86.Pilot.ImageFacts

/-!
# `impl From<CompiledProgram> for Program`: the contract

`Program::from(compiled)` (`crates/isa/src/program.rs`): `n = compiled.prog.len()` a power of two (a `ud2`
otherwise), `stacked = vec![0u64; 16 n]`, and for each instruction `pc` the thirteen words of `encode(op)` stored at
`stacked[(3 + i) n + pc]`; then `fiat_shamir_iv(&stacked)` (`crates/verifier/src/bytecode.rs`): `TAG` (`malloc(9)`)
extended by each word's eight little-endian bytes (`spec_extend`), hashed by `keccak_hash`, the buffer freed. The
result in `out` (RDI): `compiled`'s 104 bytes at 0, `stacked` at 104, the IV at 128, the `OnceLock`'s state `3` (u32)
at 224. `compiled` in RSI; `prog` its first vector (ptr at 8, len at 16), each `Op` 40 bytes (the tag byte at 0).

`encode` is the Rust's: `g_pow` of the opcode and the operands as exponents, the four words, zeros. `gpD d e` is
`g_pow(e)` as `isa::program::g_pow` reads its tables `G_LOW` and `G_HIGH` (`GPow.gpowM`).

Frame (`ByteVecKit.Geo` `⟨440, 264⟩`): six pushes and 392 bytes; region 0 from 456 below the entry RSP; the stack
`K` below it covers `keccak_hash`'s 1352 bytes and the allocator's.
-/

namespace X86.Pilot.IsaFrom

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Model.Keccak
open X86.Pilot.HasherModel (keccak256L)
open X86.Pilot.KeccakF (rcL rhoL piL rcBytes rhoBytes piBytes tbl)

@[expose] public section

/-! ## The instruction set -/

/-- `isa::DerefMode`. -/
inductive DerefMode where
  | cell
  | pc
  | fp

/-- `isa::OutCells`. -/
inductive OutCells where
  | one
  | two
  | all

/-- `isa::Op`, offsets as numbers below `2 ^ 32`, the `SET` immediate as its two limbs. -/
inductive Op where
  | xor (a b c : Nat)
  | mul (a b c : Nat)
  | set (o : Nat) (c0 c1 : BitVec 64)
  | deref (o1 o2 o3 : Nat) (mode : DerefMode)
  | jump (oc od of : Nat)
  | keccak (m0 m1 m2 m3 tail b8 cap out : Nat) (inOdd outOdd : Bool) (outCells : OutCells)

def DerefMode.fPc : DerefMode → Bool
  | .pc => true
  | _ => false

def DerefMode.fFp : DerefMode → Bool
  | .fp => true
  | _ => false

/-- `OutCells::flags`: `(out_two, out_all)`. -/
def OutCells.flags : OutCells → Bool × Bool
  | .one => (false, false)
  | .two => (true, false)
  | .all => (true, true)

/-- `u64::from(bool)`. -/
def flag (b : Bool) : BitVec 64 := if b then 1 else 0

/-- `encode`'s match: the nine exponents, how many are used, the four words (`OP_XOR` 0 to `OP_KECCAK` 5). -/
def parts : Op → List Nat × Nat × List (BitVec 64)
  | .xor a b c => ([0, a, b, c, 0, 0, 0, 0, 0], 4, [0, 0, 0, 0])
  | .mul a b c => ([1, a, b, c, 0, 0, 0, 0, 0], 4, [0, 0, 0, 0])
  | .set o k0 k1 => ([2, o, 0, 0, 0, 0, 0, 0, 0], 2, [k0, k1, 0, 0])
  | .deref o1 o2 o3 md => ([3, o1, o2, o3, 0, 0, 0, 0, 0], 4, [flag md.fPc, flag md.fFp, 0, 0])
  | .jump oc od of => ([4, oc, od, of, 0, 0, 0, 0, 0], 4, [0, 0, 0, 0])
  | .keccak m0 m1 m2 m3 tl b8 cp ot io oo oc =>
    ([5, m0, m1, m2, m3, tl, b8, cp, ot], 9, [flag io, flag oo, flag oc.flags.1, flag oc.flags.2])

/-- `encode(op)`: the tuple after the pc, `g_pow` of the first `n` exponents, the four words, zeros. -/
def encode (gp : Nat → BitVec 64) (op : Op) : List (BitVec 64) :=
  ((parts op).1.take (parts op).2.1).map gp ++ (parts op).2.2 ++ List.replicate (9 - (parts op).2.1) 0

/-! ## The instructions in memory -/

/-- Byte `o` of the value at `a`. -/
def byteAt (d : DataMem) (a : BitVec 64) (o : Nat) : Nat := (wordN d (a + BitVec.ofNat 64 o) 1).toNat
/-- The `u32` at `a + o`. -/
def u32At (d : DataMem) (a : BitVec 64) (o : Nat) : Nat := (wordN d (a + BitVec.ofNat 64 o) 4).toNat

/-- The `Op` at `a` (rustc's layout: the tag at 0, the mode or `out_cells` at 1, `in_odd` and `out_odd` at 2 and 3,
the offsets from 4, the immediate's limbs at 8 and 16). -/
def opAt (d : DataMem) (a : BitVec 64) : Op :=
  let u := u32At d a
  match byteAt d a 0 with
  | 0 => .xor (u 4) (u 8) (u 12)
  | 1 => .mul (u 4) (u 8) (u 12)
  | 2 => .set (u 4) (word d (a + BitVec.ofNat 64 8)) (word d (a + BitVec.ofNat 64 16))
  | 3 => .deref (u 4) (u 8) (u 12) (match byteAt d a 1 with
    | 0 => .cell
    | 1 => .pc
    | _ => .fp)
  | 4 => .jump (u 4) (u 8) (u 12)
  | _ => .keccak (u 4) (u 8) (u 12) (u 16) (u 20) (u 24) (u 28) (u 32) (byteAt d a 2 = 1) (byteAt d a 3 = 1)
    (match byteAt d a 1 with
    | 0 => .one
    | 1 => .two
    | _ => .all)

/-- A valid `Op` at `a`: its tag and enum bytes in range, its bools 0 or 1. -/
structure OpOk (d : DataMem) (a : BitVec 64) : Prop where
  tag : byteAt d a 0 < 6
  deref : byteAt d a 0 = 3 → byteAt d a 1 < 3
  keccak : byteAt d a 0 = 5 → byteAt d a 1 < 3 ∧ byteAt d a 2 < 2 ∧ byteAt d a 3 < 2

/-- Instruction `pc`'s tuple. -/
def tupleAt (d : DataMem) (gp : Nat → BitVec 64) (p : BitVec 64) (pc : Nat) : List (BitVec 64) :=
  encode gp (opAt d (p + BitVec.ofNat 64 (40 * pc)))

/-- `stacked[i]`: slot `i / n` of instruction `i % n`, its tuple from slot 3 to 15, else zero. -/
def stv (d : DataMem) (gp : Nat → BitVec 64) (p : BitVec 64) (n i : Nat) : BitVec 64 :=
  if 3 ≤ i / n ∧ i / n < 16 then (tupleAt d gp p (i % n)).getD (i / n - 3) 0 else 0

/-- The stacked bytecode, `16 n` words. -/
def stackedL (d : DataMem) (gp : Nat → BitVec 64) (p : BitVec 64) (n : Nat) : List (BitVec 64) :=
  (List.range (16 * n)).map (stv d gp p n)

/-- `verifier::layout::TAG`, `b"leanvm-v1"`. -/
def tagB : List UInt8 := [108, 101, 97, 110, 118, 109, 45, 118, 49]

/-- `fiat_shamir_iv`'s state: Keccak-256 of the tag and the words' bytes. -/
def ivS (d : DataMem) (gp : Nat → BitVec 64) (p : BitVec 64) (n : Nat) : KeccakState :=
  keccak256L (tagB ++ (stackedL d gp p n).flatMap le8)

/-! ## The arguments -/

def outOf (m : MachineData) : BitVec 64 := reg m .rdi
def compOf (m : MachineData) : BitVec 64 := reg m .rsi
/-- `prog`'s pointer and length. -/
def progP (m : MachineData) : BitVec 64 := word m.dmem (compOf m + BitVec.ofNat 64 8)
def nOf (m : MachineData) : Nat := (word m.dmem (compOf m + BitVec.ofNat 64 16)).toNat
/-- Instruction `pc`'s address. -/
def opA (m : MachineData) (pc : Nat) : BitVec 64 := progP m + BitVec.ofNat 64 (40 * pc)

/-- The frame. -/
def G : Geo := ⟨440, 264⟩

/-- The returned `stacked`'s pointer. -/
def stP (m m' : MachineData) : BitVec 64 := word m'.dmem (outOf m + BitVec.ofNat 64 112)

section
variable [XHostV]

/-- `g_pow(e)` from the tables in `d`: `G_LOW[e]`, or `G_LOW[e & 0xFFFF] * G_HIGH[e >> 16]` in `K`. -/
def gpD (d : DataMem) (e : Nat) : BitVec 64 :=
  if e / 65536 = 0 then word d (GPow.loT + BitVec.ofNat 64 (8 * e))
  else XmulXAt.mulF64 (word d (GPow.loT + BitVec.ofNat 64 (8 * (e % 65536))))
    (word d (GPow.hiT + BitVec.ofNat 64 (8 * (e / 65536))))

/-- The program's stacked bytecode and IV, from the entry's memory. -/
def stk (m : MachineData) : List (BitVec 64) := stackedL m.dmem (gpD m.dmem) (progP m) (nOf m)
def iv (m : MachineData) : KeccakState := ivS m.dmem (gpD m.dmem) (progP m) (nOf m)

/-- `.LJTI86_0`, the dispatch on the tag. -/
def jtL : Label := ".LJTI86_0"
def jtT : BitVec 64 := (Labels.label jtL).toBitVec

end

section
variable [AllocModel]

/-- The stack: the callees' (`keccak_hash`'s 1352 bytes, the allocator's), the frame, the return address. -/
def K (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 (stack + 1800)

variable [XHostV]

/-- Bytes the function only reads: data memory, not wrapping, apart from the stack and the registry. -/
structure Src (m : MachineData) (a : BitVec 64) (n : Nat) : Prop where
  map : Mapped m.dmem a n
  nw : NoWrap a n
  k : Apart a n (K m) (stack + 1808)
  g : Apart a n base size

/-- The precondition: the program's image loaded; the stack `K` data memory, not wrapping, apart from the registry,
aligned as at a call; DF clear; `out`'s 228 bytes data memory, not wrapping, apart from the stack, the registry and
`compiled`; `compiled`, `prog`'s instructions, `g_pow`'s tables and matrix, the dispatch table and `keccak_f`'s tables
readable, `prog`'s instructions apart from the dispatch table; `n` a power of two (the Rust asserts), each instruction
valid, the IV's bytes below `2 ^ 60`. -/
structure Pre (m : MachineData) : Prop where
  img : X86.Code.ImageLoaded m
  sp : stack + 1800 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  kMap : Mapped m.dmem (K m) (stack + 1808)
  kNw : NoWrap (K m) (stack + 1808)
  kG : Apart (K m) (stack + 1808) base size
  oMap : Mapped m.dmem (outOf m) 228
  oNw : NoWrap (outOf m) 228
  oK : Apart (outOf m) 228 (K m) (stack + 1808)
  oG : Apart (outOf m) 228 base size
  comp : Src m (compOf m) 104
  cO : Apart (compOf m) 104 (outOf m) 228
  prog : Src m (progP m) (40 * nOf m)
  pow2 : ∃ k, nOf m = 2 ^ k
  nLe : 128 * nOf m + 9 ≤ 2 ^ 60
  ops : ∀ pc < nOf m, OpOk m.dmem (opA m pc)
  lo : Src m GPow.loT 524288
  hi : Src m GPow.hiT 524288
  mt : Src m GPow.mT 8
  lh : Apart GPow.loT 524288 GPow.hiT 524288
  jt : Src m jtT 48
  rc : Src m (tbl rcL) 192
  rcLo : (tbl rcL).toNat < 2 ^ 32
  rho : Src m (tbl rhoL) 100
  pi : Src m (tbl piL) 200
  rhoPi : Apart (tbl rhoL) 100 (tbl piL) 200
  jP : Apart (progP m) (40 * nOf m) jtT 48

/-- The postcondition: `out` holds `compiled`'s 104 bytes, `stacked` (`Vec { cap: 16 n, ptr, len: 16 n }`, its
buffer fresh, in the registry, holding `stk m`), the IV (`iv m`'s first four lanes) and the `OnceLock`'s state `3`;
the registry's entries at the entry's data memory kept; every byte outside `out`'s written bytes, the stack, the
registry and the bytes that were not data memory as it was; the callee-saved registers, data memory and DF kept. -/
def Post (m m' : MachineData) : Prop :=
  (∀ j < 13, word m'.dmem (outOf m + BitVec.ofNat 64 (8 * j)) = word m.dmem (compOf m + BitVec.ofNat 64 (8 * j))) ∧
  word m'.dmem (outOf m + BitVec.ofNat 64 104) = BitVec.ofNat 64 (16 * nOf m) ∧
  word m'.dmem (outOf m + BitVec.ofNat 64 120) = BitVec.ofNat 64 (16 * nOf m) ∧
  stP m m' ≠ 0 ∧ Fresh m.dmem m'.dmem (stP m m') (128 * nOf m) ∧ live m'.dmem (stP m m') = some (128 * nOf m) ∧
  (∀ i < 16 * nOf m, word m'.dmem (stP m m' + BitVec.ofNat 64 (8 * i)) = (stk m).getD i 0) ∧
  (∀ j < 4, word m'.dmem (outOf m + BitVec.ofNat 64 (128 + 8 * j)) = (lane (iv m) j).toBitVec) ∧
  wordN m'.dmem (outOf m + BitVec.ofNat 64 224) 4 = 3 ∧
  (∀ q, (m.dmem.get? q).isSome → live m'.dmem q = live m.dmem q) ∧
  SameOutside m.dmem m'.dmem (fun q => InRange (outOf m) 160 q ∨ InRange (outOf m + BitVec.ofNat 64 224) 4 q ∨
    InRange (K m) (stack + 1800) q ∨ InRange base size q ∨ m.dmem.get? q = none) ∧ Saved m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- What the precondition gives as numbers. -/
structure Geo (m : MachineData) : Prop where
  hK : (K m).toNat = (rspOf m).toNat - (stack + 1800)
  hB : (B G m).toNat = (rspOf m).toNat - 456
  h0 : stack + 1800 ≤ (rspOf m).toNat
  k0 : (K m).toNat + (stack + 1808) ≤ 2 ^ 64
  e0 : (rspOf m).toNat + 8 ≤ 2 ^ 64
  b16 : (B G m).toNat % 16 = 0

omit [XHostV] in
theorem geo {m : MachineData} (sp : stack + 1800 ≤ (rspOf m).toNat) (al : (rspOf m).toNat % 16 = 8)
    (kNw : NoWrap (K m) (stack + 1808)) : Geo m := by
  have hK : (K m).toNat = (rspOf m).toNat - (stack + 1800) := toNat_below sp
  have hB : (B G m).toNat = (rspOf m).toNat - 456 := toNat_below (by simp only [G]; omega)
  unfold NoWrap at kNw
  exact ⟨hK, hB, sp, by omega, by omega, by omega⟩

end

end

end X86.Pilot.IsaFrom
