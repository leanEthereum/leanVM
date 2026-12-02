module

public import NativeRustcArm.Code.Common.Finalize.Names
public import NativeRustcArm.Code.Common.KeccakF.Names
public import NativeRustcArm.Code.Common.Memcpy.Names
public import NativeRustcArm.Code.Common.Memset.Names
public import NativeRustcArm.Code.Common.Update.Names

public import NativeRustcArm.Spec.WotsLeaf
public import NativeRustcArm.Code.Xmss.WotsLeaf

/-!
# `wots_leaf` on AArch64: its map, its frame, its regions

rustc compiles `lean_xmss::wots::wots_leaf` (blocks `b0` to `b51` of `NativeRustcArm.Xmss.WotsLeaf`,
assembly `rustc/asm/signatures-aarch64.s`) with `message_digest`, `codeword`, `chain_ends`,
`chain` and `wots_leaf_hash` inlined, and in each chain step `th`'s hasher (`memset`, `PK` buffered, the
address by `update`'s loop, the clone, the payload by the loop, `finalize`'s final block and
`keccak_f`) inlined too; it calls `memset`, `memcpy`, `Hasher::update`, `Hasher::finalize` and
`keccak_f`.

## The frame

The prologue stores X29, X30, X28 ... X19 at `SP₀ - 96` (`savedBytes`) and allocates `3248` more
bytes: the frame is the `frameSize = 3344` bytes from `base = SP₀ - 3344`, SP stays `base`, X29 is
`base + 3248`. The callees use at most `finalizeStack` bytes below `base` (`wotsLeafStack`).
Offsets from `base`:

- `8`: `out` (from the codeword on); `16`: the chain values' address; `28`: `(layer << 23) >> 16`;
  `32`: `e`; `36`: `layer << 23` (the address's `hi`).
- `40`: hasher A (a step's hasher; buffer `240`, `buf_len` `376`); then the copy of the 58 chain
  ends the leaf's hash reads (928 bytes, `chain_ends`' result moved by `memcpy`).
- `968`: the message digest's hasher (344 bytes).
- `1316`: the codeword's 58 digits.
- `1376`: the message digest's address and digest (32 bytes); then the 58 chain ends as the chains
  store them (928 bytes); then the leaf's address and the result's scratch.
- `2328`: the chain's current value (16 bytes); `2344`: a step's payload (the value, then the
  chain index as a `u128`).
- `2376`: hasher B (the clone of a step's hasher; buffer at `2576`, `buf_len` at `2712`).
- `2720`: the leaf's digest (32 bytes). `2752`: the leaf's hasher (344 bytes).
- `3096`: a step's address (16 bytes), then its final block (136 bytes, `x29 - 152`).
- `3248`: the saved registers.

## The regions (blocks, directives of the function)

1. **Digest** `b0 .. b5` (directives `0 .. 48`): prologue, `memset` of the hasher at `968`, `update`
   with `P`, the address at `1376`, the message and the randomizer, `finalize` into `1376`.
   Exit: `AtCheck` at `b6` (directive 48).
2. **Codeword** `b6 .. b10`, `b11`, `b12`: the digest's top bits (`b6`), the bit counts (`b7`),
   not a codeword: tag 0 and return (`b11`, `b12`); the digits (loop `b9`, `b10`). Exit:
   `AtChain 0 []` at `b14` (directive 184).
3. **Chains**: chain `i` (`b14`, `b13`, `b41`), each step from its digit to 3 (`b15 .. b40`).
   Exit: `AtLeaf` at `b44` (directive 538).
4. **Leaf** `b44 .. b50`, `b12`: the ends copied to `40`, the leaf's hasher, `finalize` into
   `2720`, the result written to `out`, the epilogue.
5. **Panics** `b42`, `b43`, `b51`: `slice_index_fail`, unreachable; so are `b17`, `b18`, `b25`,
   `b26`, `b34`, `b35` (a full buffer in an inlined `update`).
-/

namespace NativeRustcArm.WotsLeafProof

open NativeRustc NativeRustc.Keccak NativeRustc.Xmss LeanVM.Protocol.KeccakHash Native.Keccak

@[expose] public section

/-! ## The frame -/

/-- The frame: the 96 bytes of saved registers and `3248`. -/
def frameSize : Nat := 3344

theorem wotsLeafStack_eq : wotsLeafStack = frameSize + finalizeStack := rfl

/-- The bytes the prologue saves at `SP₀ - 96`: X29, X30, X28, X27, ..., X19. -/
def savedBytes (m : MachineData) : List UInt8 :=
  wordsBytes ([XReg.X29, .X30, .X28, .X27, .X26, .X25, .X24, .X23, .X22, .X21, .X20, .X19].map
    m.regs.getXReg)

/-! ## A run -/

/-- A run of `wots_leaf`: the machine at its entry, the function's section and offset
placement. -/
structure Run where
  m0 : MachineData
  sec : Nat
  k : Nat

namespace Run

variable (r : Run)

/-- The frame's base, SP inside the function. -/
def base : BitVec 64 := r.m0.regs.SP.toBitVec - BitVec.ofNat 64 frameSize

/-- The frame's byte `off`. -/
def off (off : Nat) : BitVec 64 := r.base + BitVec.ofNat 64 off

/-- The stack area: the frame and the callees' stack below it. -/
def StackArea : BitVec 64 → Prop := InRange (stackBelow r.m0 wotsLeafStack) wotsLeafStack

/-- `out`. -/
def out : BitVec 64 := r.m0.regs.X0.toBitVec
/-- The public parameter. -/
def pp : List UInt8 := WotsLeafPre.pp r.m0
/-- The layer. -/
def layer : Nat := r.m0.regs.X2.toNat
/-- The key index. -/
def e : UInt32 := r.m0.regs.X3.toUInt32
/-- The message. -/
def msg : List UInt8 := WotsLeafPre.message r.m0
/-- The randomizer. -/
def rnd : List UInt8 := WotsLeafPre.randomizer r.m0
/-- The chain values. -/
def values : List (List UInt8) := WotsLeafPre.values r.m0
/-- The address's `hi`, `layer_hi(layer, 0)`. -/
def hi : UInt32 := layerHi r.layer 0

/-- The address of the hash of type `t` at chain step `step`. -/
def addr (t : UInt8) (step : Nat) : List UInt8 := address ((tweak t r.hi r.e).withStep step)

/-- The message digest's 32 bytes. -/
def digest32 : List UInt8 := hashBytes (r.pp ++ r.addr 12 0 ++ r.msg ++ r.rnd)

/-- The result. -/
def result : Option (List UInt8 × List UInt8) := wotsLeaf r.pp r.layer r.e r.msg r.rnd r.values

/-- **The precondition**: the contract's. -/
def Pre [Labels] : Prop := WotsLeafPre r.m0

/-- **The frame's invariant**: SP and X29, the saved registers in place, no byte changed outside
the stack area, every mapped byte still mapped. -/
def Frame (m : MachineData) : Prop :=
  m.regs.SP.toBitVec = r.base ∧ (m.regs.getXReg .X29).toBitVec = r.off 3248 ∧
    BytesAt m.dmem (r.off 3248) (savedBytes r.m0) ∧ SameOutside r.m0.dmem m.dmem r.StackArea ∧
    Kept r.m0.dmem m.dmem

/-- Register `x` holds `v`. -/
def RegIs (m : MachineData) (x : XReg) (v : BitVec 64) : Prop := (m.regs.getXReg x).toBitVec = v

/-- **Done**: returned to the caller with the result at `out`, its registers kept, memory changed
only at `out` and in the stack. -/
def Done [Labels] (st : MachineState) : Prop := st.pc = retOf r.m0 ∧ WotsLeafPost r.m0 st.data

/-- The pc of the function's directive `j`. -/
def pc [ElfHost] (j : Nat) : Int64 := ElfHost.addrOf r.sec (r.k + j)

end Run

/-! ## The callees and the regions -/

section
variable [ElfHost]


/-- **The callees' contracts.** -/
def Callees : Prop :=
  ElfSpec (label NativeRustcArm.Common.Memcpy.entryLabel) MemcpyPre MemcpyPost ∧ ElfSpec (label NativeRustcArm.Common.Memset.entryLabel) MemsetPre MemsetPost ∧
    ElfSpec (label NativeRustcArm.Common.Update.entryLabel) UpdatePre UpdatePost ∧
    ElfSpec (label NativeRustcArm.Common.Finalize.entryLabel) FinalizePre FinalizePost ∧
    ElfSpec (label NativeRustcArm.Common.KeccakF.entryLabel) KeccakFPre KeccakFPost

/-- **A region**: placed at `r.k`, given the callees' contracts and the run's precondition, from
directive `j` of the function in a state `P r` the machine inevitably reaches `Q r`. -/
def RegionSpec (P : Run → MachineData → Prop) (j : Nat) (Q : Run → MachineState → Prop) : Prop :=
  ∀ r : Run, PlacedIn Xmss.WotsLeaf.code r.sec r.k → Callees → r.Pre → ∀ m, P r m →
    Eventually (elfStep1 ElfHost.exe) (Q r) ⟨m, ElfHost.addrOf r.sec (r.k + j)⟩

end

end

end NativeRustcArm.WotsLeafProof
