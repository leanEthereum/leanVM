/-
  Rv64mcFaithful.ProofF.Hash.KeccakHash.Defs

  The cut points of `keccak_hash(out, data, n)`'s proof on the faithful image
  (`Rv64mc.GenF.Verifier.Hash.KeccakHash`, 665 instructions at `0x8001ca64`, a frame of `0x1f0` bytes, `xor_block`
  inlined). Label `N` is the instruction at `0x8001ca64 + 4N`, the executor's program counter `2N`. `top` is the
  entry's stack pointer, `sp = top - 0x1f0` the function's; `out`, `data`, `n` the entry's `a0`, `a1`, `a2`, the
  data's bytes `bs = bytesOf m data n` in the entry's memory, `q = n / 136` the full blocks.

  **The frame.** The prologue saves `ra`, `s0` to `s11` at `top - 8` to `top - 0x68` (`Kept`'s `Saved`, as
  `keccak_f`'s). The state's `25` lanes are at `sp + 0x38` (`top - 0x1b8`, `laneA`), the last block's buffer at
  `sp + 0x100` (`top - 0xf0`), the tail's length `n % 136` at `sp + 0x30`; the last block's part keeps lanes `9` to
  `14` at `sp` to `sp + 0x28` (`TRegs`). Between cuts the body writes below the saved registers only (`BodyW`,
  `Kept.body`); the digest's `32` bytes are written last.

  **The cuts**: the absorb loop's head (label 51, `Head`: `j` blocks absorbed, the state `St bs j`); three cuts
  within block `j` (labels 173, 273, 373, `Mid`: its first `g` words XORed in, `xl`, the next word's two halves'
  OR and one byte in registers); the block XORed in (label 476, `Absorbed`); the join after the full blocks
  (label 496, `Join`: the state `St bs q` in memory, its first fifteen lanes in registers); the tail copied into the
  zeroed buffer (label 517, `Buf`); the padded block XORed in (label 583, `PadIn`: `padSt`); after the last
  permutation (label 586, `Fin`); the digest written (label 650, `Done`).

  ## Main definitions

  * `FRAME`, `bytesOf`, `outW`, `Ctx`, `Kept`, `Fix`, `laneA`, `wd`, `xl`, `Lanes`, `BodyW`, `padSt`
  * `Head`, `Mid`, `Absorbed`, `JRegs`, `Join`, `TRegs`, `Buf`, `PadIn`, `Fin`, `Done`

  ## Main results

  * `data_byte`, `blk_byte`, `blk_win`, `next_blk`: the data through the parts' frames
  * `Kept.body`, `bodyW_off`, `lanes_zero`, `xl_keep`, `getMem_setMem_lane`
  * `wordsAt_of_lanes`: block `j` XORed in is `Model.xorBlockRust`'s state; `pad_words`: the padded last block's
    words, `Model.padBlockRust`'s; `digest_getElem`: the digest's bytes
-/

import Rv64mcFaithful.ProofF.Shared.Contracts.Hash
import Rv64mcFaithful.ProofF.RingSwitch.Help
import Rv64mc.Proof.Hash.KeccakHashP.Tail2
import Rv64mc.Proof.Hash.DigestWords
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Hash.KeccakHash

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.GenF.Verifier.Hash.KeccakHash (Link tmpl)
open Rv64mc.ProofF.Shared (ReadOk)
open Rv64mc.Proof.Runtime.SavedT (Saved)
open Rv64mc.ProofF.RingSwitch (slotOffs slotVals)
open Rv64mc.Proof.Hash.KeccakHashP (St)

/-- The frame the prologue allocates. -/
abbrev FRAME : Nat := 0x1f0

/-- The `n` bytes from `a` in `m`. -/
def bytesOf (m : MachineState) (a : Word) (n : Nat) : List (BitVec 8) :=
  (List.range n).map fun k => m.getByte (a + BitVec.ofNat 64 k)

/-- The digest's `32` bytes at `a0`, as a write set. -/
def outW (regs : Reg → Word) (a : Word) : Prop :=
  (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + 32

/-- **The entry's facts every part reads**, as numbers: the windows, the frame's room, the digest's slot, the data
readable and apart from the slot. -/
structure Ctx (env : EnvH) (top : Word) (regs : Reg → Word) (m : MachineState) : Prop where
  win : WindowsH env top m
  room : env.stackLimit.toNat + FRAME ≤ top.toNat
  al : top.toNat % 16 = 0
  oal : (regs .x10).toNat % 8 = 0
  olo : top.toNat ≤ (regs .x10).toNat
  ohi : (regs .x10).toNat + 32 ≤ 0xc0000000
  rd : ReadOk env top (regs .x11) (regs .x12).toNat
  apart : (regs .x10).toNat + 32 ≤ (regs .x11).toNat ∨ (regs .x11).toNat + (regs .x12).toNat ≤ (regs .x10).toNat

/-- **What every cut keeps since the entry**: the saved registers' slots, the frame over the contract's write set,
the static data and the code map. -/
def Kept (env : EnvH) (ret top : Word) (regs : Reg → Word) (m M : MachineState) : Prop :=
  Saved top slotOffs (slotVals ret regs) M ∧ FrameW (StackW env top (outW regs)) m M ∧ env.Static M ∧
    M.code = m.code

/-- The registers every cut of the absorb loop keeps: `sp`, `out` in `s0`, the full blocks' end in `s2`, the tail's
length at `sp + 0x30`. -/
def Fix (top : Word) (regs : Reg → Word) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 0xfffffffffffffe10#64 ∧ R .x8 = regs .x10 ∧
    R .x18 = regs .x11 + BitVec.ofNat 64 (136 * ((regs .x12).toNat / 136)) ∧
    M.getMem (top + 0xfffffffffffffe40#64) = BitVec.ofNat 64 ((regs .x12).toNat % 136)

/-- The state's lane `l`, at `sp + 0x38 + 8 l`. -/
def laneA (top : Word) (l : Nat) : Word := top + BitVec.ofNat 64 (18446744073709551176 + 8 * l)

/-- **Word `l` of block `j`** of the bytes, little-endian. -/
def wd (bs : List (BitVec 8)) (j l : Nat) : Word :=
  Model.fromLeBytes ((List.range 8).map fun k => bs.getD (136 * j + (8 * l + k)) 0)

/-- Lane `l` of the state after `j` blocks with block `j`'s first `g` words XORed in. -/
def xl (bs : List (BitVec 8)) (j g l : Nat) : Word :=
  if l < g then (St bs j).getD l 0 ^^^ wd bs j l else (St bs j).getD l 0

/-- The state's lanes `xl bs j g`. -/
def Lanes (top : Word) (bs : List (BitVec 8)) (j g : Nat) (M : MachineState) : Prop :=
  ∀ l < 25, M.getMem (laneA top l) = xl bs j g l

/-- **The absorb loop's head** (label 51): `j` blocks absorbed, `j` below the full blocks' count, block `j` at
`s3`, the state `St bs j` at `sp + 0x38`. -/
def Head (env : EnvH) (ret top : Word) (regs : Reg → Word) (m : MachineState) (j : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  Kept env ret top regs m M ∧ Fix top regs R M ∧ j < (regs .x12).toNat / 136 ∧
    R .x19 = regs .x11 + BitVec.ofNat 64 (136 * j) ∧ Lanes top (bytesOf m (regs .x11) (regs .x12).toNat) j 0 M

/-- **Within block `j`** (labels 173, 273, 373, `g = 4, 8, 12`): the first `g` words XORed in, the next word's two
halves in `a5` and `a4` (their OR), the byte `8 g + 9` of the block in `r`. -/
def Mid (env : EnvH) (ret top : Word) (regs : Reg → Word) (m : MachineState) (j g : Nat) (r : Reg) (R : Reg → Word)
    (M : MachineState) : Prop :=
  Kept env ret top regs m M ∧ Fix top regs R M ∧ j < (regs .x12).toNat / 136 ∧
    R .x19 = regs .x11 + BitVec.ofNat 64 (136 * j) ∧ Lanes top (bytesOf m (regs .x11) (regs .x12).toNat) j g M ∧
    R .x15 ||| R .x14 = wd (bytesOf m (regs .x11) (regs .x12).toNat) j g ∧
    R r = BitVec.zeroExtend 64 ((bytesOf m (regs .x11) (regs .x12).toNat).getD (136 * j + (8 * g + 9)) 0)

/-- **Block `j` XORed in** (label 476): all `17` words, before `keccak_f`. -/
def Absorbed (env : EnvH) (ret top : Word) (regs : Reg → Word) (m : MachineState) (j : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  Kept env ret top regs m M ∧ Fix top regs R M ∧ j < (regs .x12).toNat / 136 ∧
    R .x19 = regs .x11 + BitVec.ofNat 64 (136 * j) ∧ Lanes top (bytesOf m (regs .x11) (regs .x12).toNat) j 17 M

/-- The lanes `0` to `14` of `st` in the registers the join holds them in. -/
def JRegs (st : List Word) (R : Reg → Word) : Prop :=
  R .x22 = st.getD 0 0 ∧ R .x23 = st.getD 1 0 ∧ R .x30 = st.getD 2 0 ∧ R .x29 = st.getD 3 0 ∧
    R .x24 = st.getD 4 0 ∧ R .x27 = st.getD 5 0 ∧ R .x26 = st.getD 6 0 ∧ R .x5 = st.getD 7 0 ∧
    R .x25 = st.getD 8 0 ∧ R .x16 = st.getD 9 0 ∧ R .x15 = st.getD 10 0 ∧ R .x14 = st.getD 11 0 ∧
    R .x21 = st.getD 12 0 ∧ R .x9 = st.getD 13 0 ∧ R .x13 = st.getD 14 0

/-- **After the full blocks** (label 496): the state `St bs q` at `sp + 0x38`, its lanes `0` to `14` in registers
too. -/
def Join (env : EnvH) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  Kept env ret top regs m M ∧ Fix top regs R M ∧
    Lanes top (bytesOf m (regs .x11) (regs .x12).toNat) ((regs .x12).toNat / 136) 0 M ∧
    JRegs (St (bytesOf m (regs .x11) (regs .x12).toNat) ((regs .x12).toNat / 136)) R

/-- The tail's lanes `0` to `14` of `st` where the tail's part keeps them: nine in callee-saved registers, six in
the frame's first slots. -/
def TRegs (top : Word) (st : List Word) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x22 = st.getD 0 0 ∧ R .x23 = st.getD 1 0 ∧ R .x21 = st.getD 2 0 ∧ R .x9 = st.getD 3 0 ∧
    R .x24 = st.getD 4 0 ∧ R .x27 = st.getD 5 0 ∧ R .x26 = st.getD 6 0 ∧ R .x20 = st.getD 7 0 ∧
    R .x25 = st.getD 8 0 ∧ M.getMem (top + 18446744073709551120#64) = st.getD 9 0 ∧
    M.getMem (top + 18446744073709551128#64) = st.getD 10 0 ∧
    M.getMem (top + 18446744073709551136#64) = st.getD 11 0 ∧
    M.getMem (top + 18446744073709551144#64) = st.getD 12 0 ∧
    M.getMem (top + 18446744073709551152#64) = st.getD 13 0 ∧
    M.getMem (top + 18446744073709551160#64) = st.getD 14 0

/-- **The last block's buffer filled** (label 517): the tail `bs.drop (136 q)` and zeros at `sp + 0x100`, its
length `n % 136` in `s2`, the buffer in `s3`, the state `St bs q` in memory and in `TRegs`. -/
def Buf (env : EnvH) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  Kept env ret top regs m M ∧ R .x2 = top + 0xfffffffffffffe10#64 ∧ R .x8 = regs .x10 ∧
    R .x18 = BitVec.ofNat 64 ((regs .x12).toNat % 136) ∧ R .x19 = top + 18446744073709551376#64 ∧
    TRegs top (St (bytesOf m (regs .x11) (regs .x12).toNat) ((regs .x12).toNat / 136)) R M ∧
    Lanes top (bytesOf m (regs .x11) (regs .x12).toNat) ((regs .x12).toNat / 136) 0 M ∧
    BytesAt M (top + 18446744073709551376#64) ((bytesOf m (regs .x11) (regs .x12).toNat).drop
      (136 * ((regs .x12).toNat / 136)) ++ (List.replicate 136 0).drop ((regs .x12).toNat % 136))

/-- The state the last block leaves before `keccak_f`: the padded tail XORed into `St bs q`. -/
def padSt (bs : List (BitVec 8)) (n : Nat) : List Word :=
  Model.xorBlockRust (St bs (n / 136)) (Model.padBlockRust (bs.drop (136 * (n / 136))))

/-- **The last block XORed in** (label 583): the state `padSt bs n` at `sp + 0x38`. -/
def PadIn (env : EnvH) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  Kept env ret top regs m M ∧ R .x2 = top + 0xfffffffffffffe10#64 ∧ R .x8 = regs .x10 ∧
    ∀ l < 25, M.getMem (laneA top l) = (padSt (bytesOf m (regs .x11) (regs .x12).toNat) (regs .x12).toNat).getD l 0

/-- **After the last permutation** (label 586): the final state at `sp + 0x38`. -/
def Fin (env : EnvH) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  Kept env ret top regs m M ∧ R .x2 = top + 0xfffffffffffffe10#64 ∧ R .x8 = regs .x10 ∧
    ∀ l < 25, M.getMem (laneA top l) =
      (Model.keccakFRust (padSt (bytesOf m (regs .x11) (regs .x12).toNat) (regs .x12).toNat)).getD l 0

/-- **The digest written** (label 650): the hash's `32` bytes at `out`, before the epilogue. -/
def Done (env : EnvH) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  Kept env ret top regs m M ∧ R .x2 = top + 0xfffffffffffffe10#64 ∧
    DigestAt M (regs .x10) (Model.keccakHashRust (bytesOf m (regs .x11) (regs .x12).toNat))

/-! ## The data -/

theorem bytesOf_getD {m : MachineState} {a : Word} {n k : Nat} (hk : k < n) :
    (bytesOf m a n).getD k 0 = m.getByte (a + BitVec.ofNat 64 k) := by
  simp [bytesOf, List.getD_eq_getElem?_getD, hk]

theorem length_bytesOf (m : MachineState) (a : Word) (n : Nat) : (bytesOf m a n).length = n := by
  simp [bytesOf]

/-- The data's bytes, in a window, apart from the frame and the digest's slot, as numbers. -/
theorem Ctx.data {env : EnvH} {top : Word} {regs : Reg → Word} {m : MachineState} (C : Ctx env top regs m)
    (hn : (regs .x12).toNat ≠ 0) :
    ((0x10000000 ≤ (regs .x11).toNat ∧ (regs .x11).toNat + (regs .x12).toNat ≤ 0x78000000) ∨
      (0xa0000000 ≤ (regs .x11).toNat ∧ (regs .x11).toNat + (regs .x12).toNat ≤ 0xc0000000)) ∧
    ((regs .x11).toNat + (regs .x12).toNat ≤ env.stackLimit.toNat ∨ top.toNat ≤ (regs .x11).toNat) := by
  rcases C.rd with h | ⟨h, h'⟩
  · exact absurd h hn
  rw [inWindow_iff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := (regs .x11).isLt; omega)] at h
  have := C.al
  omega

/-- The data's doublewords, as `ReadOk` gives them: in a window, and below the stack limit or at or above `top`. -/
theorem Ctx.raw {env : EnvH} {top : Word} {regs : Reg → Word} {m : MachineState} (C : Ctx env top regs m)
    (hn : (regs .x12).toNat ≠ 0) :
    ((0x10000000 ≤ (regs .x11).toNat / 8 * 8 ∧
        ((regs .x11).toNat + (regs .x12).toNat + 7) / 8 * 8 ≤ 0x78000000) ∨
      (0xa0000000 ≤ (regs .x11).toNat / 8 * 8 ∧
        ((regs .x11).toNat + (regs .x12).toNat + 7) / 8 * 8 ≤ 0xc0000000)) ∧
    (((regs .x11).toNat + (regs .x12).toNat + 7) / 8 * 8 ≤ env.stackLimit.toNat ∨
      top.toNat ≤ (regs .x11).toNat / 8 * 8) := by
  rcases C.rd with h | ⟨h, h'⟩
  · exact absurd h hn
  rw [inWindow_iff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := (regs .x11).isLt; omega)] at h
  omega

/-- **A byte of the data is as at the entry**, through a frame over the contract's write set. -/
theorem data_byte {env : EnvH} {top : Word} {regs : Reg → Word} {m M : MachineState} (C : Ctx env top regs m)
    (hF : FrameW (StackW env top (outW regs)) m M) {k : Nat} (hk : k < (regs .x12).toNat) :
    M.getByte (regs .x11 + BitVec.ofNat 64 k) = m.getByte (regs .x11 + BitVec.ofNat 64 k) := by
  obtain ⟨hw, hs⟩ := C.data (by omega)
  have ha := C.apart
  have hoal := C.oal
  have hwf := C.win.winFacts
  have hal := C.al
  unfold WinFacts at hwf
  refine getByte_congr (hF _ fun hW => ?_)
  have e := toNat_alignToDword (regs .x11 + BitVec.ofNat 64 k)
  rw [toNat_add_ofNat (by omega)] at e
  unfold StackW outW at hW
  rw [e] at hW
  omega

/-- **Block `j`'s bytes** at `s3`, from the entry's. -/
theorem blk_byte {env : EnvH} {top : Word} {regs : Reg → Word} {m M : MachineState} (C : Ctx env top regs m)
    (hF : FrameW (StackW env top (outW regs)) m M) {j : Nat} (hj : j < (regs .x12).toNat / 136) :
    ∀ c < 136, M.getByte (regs .x11 + BitVec.ofNat 64 (136 * j) + BitVec.ofNat 64 c) =
      (bytesOf m (regs .x11) (regs .x12).toNat).getD (136 * j + c) 0 := by
  intro c hc
  have hk : 136 * j + c < (regs .x12).toNat := by omega
  rw [bytesOf_getD hk, BitVec.add_assoc, ← BitVec.ofNat_add, data_byte C hF hk]

/-- Block `j` at `s3`, as numbers: in a window, apart from the stack. -/
theorem blk_win {env : EnvH} {top : Word} {regs : Reg → Word} {m : MachineState} (C : Ctx env top regs m) {j : Nat}
    (hj : j < (regs .x12).toNat / 136) :
    (regs .x11 + BitVec.ofNat 64 (136 * j)).toNat = (regs .x11).toNat + 136 * j ∧
    ((0x10000000 ≤ (regs .x11 + BitVec.ofNat 64 (136 * j)).toNat ∧
        (regs .x11 + BitVec.ofNat 64 (136 * j)).toNat + 136 ≤ 0x78000000) ∨
      (0xa0000000 ≤ (regs .x11 + BitVec.ofNat 64 (136 * j)).toNat ∧
        (regs .x11 + BitVec.ofNat 64 (136 * j)).toNat + 136 ≤ 0xc0000000)) ∧
    ((regs .x11 + BitVec.ofNat 64 (136 * j)).toNat + 136 ≤ env.stackLimit.toNat ∨
      top.toNat ≤ (regs .x11 + BitVec.ofNat 64 (136 * j)).toNat) := by
  obtain ⟨hw, hs⟩ := C.data (by omega)
  have e : (regs .x11 + BitVec.ofNat 64 (136 * j)).toNat = (regs .x11).toNat + 136 * j := toNat_add_ofNat (by omega)
  rw [e]
  omega

/-- A negative offset `c = 2^64 - k` from `t`, as a number. -/
theorem off_toNat {t c : Word} {k : Nat} (hc : c.toNat + k = 2 ^ 64) (hk : k ≤ t.toNat) :
    (t + c).toNat = t.toNat - k := by
  rw [BitVec.toNat_add]; have := t.isLt; omega

/-- **The next block's address**, and the last block's end reached exactly after the last full block. -/
theorem next_blk {env : EnvH} {top : Word} {regs : Reg → Word} {m : MachineState} (C : Ctx env top regs m) {j : Nat}
    (hj : j < (regs .x12).toNat / 136) :
    regs .x11 + BitVec.ofNat 64 (136 * j) + 136#64 = regs .x11 + BitVec.ofNat 64 (136 * (j + 1)) ∧
      (regs .x11 + BitVec.ofNat 64 (136 * (j + 1)) = regs .x11 + BitVec.ofNat 64 (136 * ((regs .x12).toNat / 136)) ↔
        j + 1 = (regs .x12).toNat / 136) := by
  obtain ⟨hw, -⟩ := C.data (by omega)
  refine ⟨by rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ], ⟨fun h => ?_, fun h => by rw [h]⟩⟩
  have := congrArg BitVec.toNat h
  rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)] at this
  omega

/-! ## The body's writes -/

/-- **What the body writes between cuts**: the stack below the saved registers' slots, callees' stacks included. -/
def BodyW (env : EnvH) (top a : Word) : Prop := env.stackLimit.toNat ≤ a.toNat ∧ a.toNat + 0x68 < top.toNat

/-- **`Kept` through a frame over `BodyW`.** -/
theorem Kept.body {env : EnvH} {ret top : Word} {regs : Reg → Word} {m M M' : MachineState}
    (hr : env.stackLimit.toNat + FRAME ≤ top.toNat) (hK : Kept env ret top regs m M)
    (hf : FrameW (BodyW env top) M M')
    (hs : env.Static M') (hc : M'.code = M.code) : Kept env ret top regs m M' :=
  have hr : env.stackLimit.toNat + 0x1f0 ≤ top.toNat := hr
  ⟨Rv64mc.ProofF.RingSwitch.saved_frame hK.1 hf fun c hc' h => by
      have := Rv64mc.ProofF.RingSwitch.slot_toNat (top := top) (by omega) hc'; unfold BodyW at h; omega,
    hK.2.1.trans hf fun _ h => .inl ⟨h.1, by have := h.2; omega⟩, hs, hc.trans hK.2.2.2⟩

/-- A frame slot `top - k`, `0x68 < k ≤ 0x1f0`, is in `BodyW`. -/
theorem bodyW_off {env : EnvH} {top : Word} (hr : env.stackLimit.toNat + FRAME ≤ top.toNat) {c : Nat}
    (hc : decide (c < 2 ^ 64 ∧ 0x68 < 2 ^ 64 - c ∧ 2 ^ 64 - c ≤ 0x1f0) = true) :
    BodyW env top (top + BitVec.ofNat 64 c) := by
  simp only [decide_eq_true_eq] at hc
  simp only [FRAME] at hr
  unfold BodyW
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-! ## The lanes -/

/-- Block `j`'s word `l` as `u64::from_le_bytes` of its eight bytes. -/
theorem wd_list (bs : List (BitVec 8)) (j l : Nat) :
    wd bs j l = Model.fromLeBytes [bs.getD (136 * j + (8 * l + 0)) 0, bs.getD (136 * j + (8 * l + 1)) 0,
      bs.getD (136 * j + (8 * l + 2)) 0, bs.getD (136 * j + (8 * l + 3)) 0, bs.getD (136 * j + (8 * l + 4)) 0,
      bs.getD (136 * j + (8 * l + 5)) 0, bs.getD (136 * j + (8 * l + 6)) 0, bs.getD (136 * j + (8 * l + 7)) 0] := rfl

/-- The state's lane `l`'s address as a number. -/
theorem laneA_toNat {top : Word} (ht : 0x1b8 ≤ top.toNat) {l : Nat} (hl : l < 25) :
    (laneA top l).toNat = top.toNat - 0x1b8 + 8 * l := by
  unfold laneA; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- No block absorbed: the state is zero. -/
theorem St_zero_getD (bs : List (BitVec 8)) (l : Nat) : (St bs 0).getD l 0 = 0 := by
  show (List.replicate 25 0).getD l 0 = 0
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

/-- A lane outside the words a part XORs in is as before it. -/
theorem xl_keep {bs : List (BitVec 8)} {j g g' l : Nat} (h : l < g ∨ g' ≤ l) (hg : g ≤ g') :
    xl bs j g' l = xl bs j g l := by
  unfold xl; split_ifs <;> first | rfl | omega

/-- **The state zeroed** by `memset(sp + 0x38, 0, 200)`. -/
theorem lanes_zero {top : Word} {M : MachineState} (ht : top.toNat % 8 = 0) (h0 : 0x1b8 ≤ top.toNat)
    (h : ∀ k < 200, M.getByte (top + 18446744073709551176#64 + BitVec.ofNat 64 k) = BitVec.truncate 8 0#64) :
    ∀ l < 25, M.getMem (laneA top l) = 0 := by
  have e : (top + 18446744073709551176#64).toNat = top.toNat - 0x1b8 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hb : BytesAt M (top + 18446744073709551176#64) (List.replicate 200 0) :=
    ⟨by rw [e, List.length_replicate]; omega, fun k hk => by
      rw [List.length_replicate] at hk; rw [h k hk, List.getElem_replicate]; rfl⟩
  intro l hl
  have := getMem_of_bytes hb (by rw [e]; omega) (j := l) (by rw [List.length_replicate]; omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at this
  rw [laneA, this, List.drop_replicate, List.take_replicate, show min 8 (200 - 8 * l) = 8 by omega]
  rfl

/-- A lane's address from the state's base. -/
theorem laneA_eq (top : Word) (l : Nat) :
    top + 18446744073709551176#64 + BitVec.ofNat 64 (8 * l) = laneA top l := by
  rw [laneA, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **Block `j`'s word `l`** in `xor_block`'s terms: eight bytes of the block from `8 l`. -/
theorem blk_take {bs : List (BitVec 8)} {j l : Nat} (hj : 136 * j + 136 ≤ bs.length) (hl : l < 17) :
    Model.fromLeBytes ((((bs.drop (136 * j)).take 136).drop (8 * l)).take 8) = wd bs j l := by
  unfold wd
  congr 1
  apply List.ext_getElem (by simp; omega)
  intro k h1 h2
  simp only [List.length_map, List.length_range] at h2
  simp only [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 136 * j + (8 * l + k) < bs.length by omega),
    Option.getD_some]

/-- **The state as `xor_block` leaves it**: the lanes `xl bs j 17` are the words of `xorBlockRust` of block `j`. -/
theorem wordsAt_of_lanes {top : Word} {bs : List (BitVec 8)} {j : Nat} {M : MachineState} (ht : 0x1b8 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hj : 136 * j + 136 ≤ bs.length) (h : Lanes top bs j 17 M) :
    WordsAt M (top + 18446744073709551176#64)
      (Model.xorBlockRust (St bs j) ((bs.drop (136 * j)).take 136)) := by
  have hl := Proof.Hash.KeccakHashP.length_St bs j
  refine ⟨by rw [Proof.Hash.XorBlockLanes.length_xorBlockRust, hl, BitVec.toNat_add, BitVec.toNat_ofNat]; omega,
    fun k hk => ?_⟩
  rw [Proof.Hash.XorBlockLanes.length_xorBlockRust, hl] at hk
  rw [laneA_eq, h k hk, Proof.Hash.XorBlockLanes.getElem_xorBlockRust _ _ (by omega), xl]
  split_ifs with h17
  · rw [blk_take hj h17, List.getD_eq_getElem]
  · rw [List.getD_eq_getElem]

/-- The lanes from `WordsAt` at the state's base. -/
theorem lanes_of_words {top : Word} {ws : List Word} {M : MachineState}
    (h : WordsAt M (top + 18446744073709551176#64) ws)
    (hl : ws.length = 25) : ∀ l < 25, M.getMem (laneA top l) = ws.getD l 0 := fun l hl' => by
  rw [← laneA_eq, h.2 l (by omega), List.getD_eq_getElem]

/-- Lane `l` of `xor_block`'s result, by `getD`. -/
theorem xor_getD {ws : List Word} {blk : List (BitVec 8)} {l : Nat} (hl : l < ws.length) :
    (Model.xorBlockRust ws blk).getD l 0 =
      if l < 17 then ws.getD l 0 ^^^ Model.fromLeBytes ((blk.drop (8 * l)).take 8) else ws.getD l 0 := by
  rw [List.getD_eq_getElem _ _ (by rw [Proof.Hash.XorBlockLanes.length_xorBlockRust]; exact hl),
    Proof.Hash.XorBlockLanes.getElem_xorBlockRust _ _ hl, List.getD_eq_getElem _ _ hl]

/-- **The padded block's words** in the buffer at `b`, from the tail `tl` and zeros there: `0x01` XORed into the
byte after the tail (memory `M1`), then `0x80` into the last byte, as the code does it (the last word as the byte
store's `replaceByte`). -/
theorem pad_words {M : MachineState} {b r : Word} {tl : List (BitVec 8)} (htl : tl.length < 136)
    (hr : r = BitVec.ofNat 64 tl.length) (hb8 : b.toNat % 8 = 0) (hfit : b.toNat + 136 < 2 ^ 64)
    (hB : BytesAt M b (tl ++ (List.replicate 136 0).drop tl.length)) {M1 : MachineState}
    (hM1 : M1 = M.setByte (b + r) (BitVec.truncate 8 (BitVec.zeroExtend 64 (M.getByte (b + r)) ^^^ 1#64))) :
    (∀ k < 16, M1.getMem (b + BitVec.ofNat 64 (8 * k)) =
      Model.fromLeBytes (((Model.padBlockRust tl).drop (8 * k)).take 8)) ∧
    replaceByte (M1.getMem (b + 128#64)) (byteOffset (b + 135#64))
      (BitVec.truncate 8 (BitVec.zeroExtend 64 (M1.getByte (b + 135#64)) ^^^ 128#64)) =
      Model.fromLeBytes (((Model.padBlockRust tl).drop 128).take 8) := by
  open Proof.Hash.KeccakHashP in
  generalize hB' : tl ++ (List.replicate 136 0).drop tl.length = B at hB
  have hBl : B.length = 136 := by
    rw [← hB']; simp only [List.length_append, List.length_drop, List.length_replicate]; omega
  have v1 : BitVec.truncate 8 (BitVec.zeroExtend 64 (M.getByte (b + r)) ^^^ 1#64) =
      B.getD tl.length 0 ^^^ 0x01#8 := by
    rw [truncate_xor, hr, hB.2 _ (by omega), List.getD_eq_getElem _ _ (by omega)]; rfl
  rw [v1, hr] at hM1
  have hb1 := BytesAt.setByte_set hB (i := tl.length) (by omega) (B.getD tl.length 0 ^^^ 0x01#8)
  rw [← hM1] at hb1
  have e135 : b + 135#64 = b + BitVec.ofNat 64 135 := rfl
  have v2 : BitVec.truncate 8 (BitVec.zeroExtend 64 (M1.getByte (b + 135#64)) ^^^ 128#64) =
      (B.set tl.length (B.getD tl.length 0 ^^^ 0x01#8)).getD 135 0 ^^^ 0x80#8 := by
    rw [truncate_xor, e135, hb1.2 _ (by simp; omega),
      List.getD_eq_getElem (B.set tl.length (B.getD tl.length 0 ^^^ 0x01#8)) 0 (by simp; omega)]; rfl
  have hb2 := BytesAt.setByte_set hb1 (i := 135) (by simp; omega)
    ((B.set tl.length (B.getD tl.length 0 ^^^ 0x01#8)).getD 135 0 ^^^ 0x80#8)
  have hpad : Model.padBlockRust tl = (B.set tl.length (B.getD tl.length 0 ^^^ 0x01#8)).set 135
      ((B.set tl.length (B.getD tl.length 0 ^^^ 0x01#8)).getD 135 0 ^^^ 0x80#8) := by
    rw [← hB']; rfl
  rw [← hpad] at hb2
  have hpl := length_padBlockRust htl
  have word : ∀ k < 17, (M1.setByte (b + BitVec.ofNat 64 135)
      ((B.set tl.length (B.getD tl.length 0 ^^^ 0x01#8)).getD 135 0 ^^^ 0x80#8)).getMem
      (b + BitVec.ofNat 64 (8 * k)) = Model.fromLeBytes (((Model.padBlockRust tl).drop (8 * k)).take 8) := by
    intro k hk
    rw [getMem_of_bytes hb2 hb8 (by omega), Proof.Hash.DigestWords.fromLeBytes_eq_packBytes (by simp; omega)]
  have a135 : alignToDword (b + BitVec.ofNat 64 135) = b + 128#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_alignToDword, toNat_add_ofNat (by omega), show (128#64 : Word) = BitVec.ofNat 64 128 from rfl,
      toNat_add_ofNat (by omega)]; omega
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [← word k (by omega), getMem_setByte_ne fun he => ?_]
    have := congrArg BitVec.toNat (he.trans a135)
    rw [toNat_add_ofNat (by omega), show (128#64 : Word) = BitVec.ofNat 64 128 from rfl,
      toNat_add_ofNat (by omega)] at this
    omega
  · rw [v2, e135, ← getMem_setByte_eq a135, ← word 16 (by decide)]

/-- A byte store at `t + d` keeps the byte at `t + c` elsewhere. -/
theorem getByte_setByte_off {M : MachineState} {t c d : Word} {v : BitVec 8} (h : c ≠ d) :
    (M.setByte (t + d) v).getByte (t + c) = M.getByte (t + c) :=
  getByte_setByte_ne fun he => h ((BitVec.add_right_inj t).1 he)

/-- A byte store at `t` keeps the byte at `t + c` elsewhere. -/
theorem getByte_setByte_base {M : MachineState} {t c : Word} {v : BitVec 8} (h : c ≠ 0#64) :
    (M.setByte t v).getByte (t + c) = M.getByte (t + c) := by
  have := getByte_setByte_off (M := M) (t := t) (c := c) (d := 0#64) (v := v) h
  rwa [BitVec.add_zero] at this

/-- A byte store at `t + d` keeps the byte at `t`. -/
theorem getByte_setByte_base' {M : MachineState} {t d : Word} {v : BitVec 8} (h : 0#64 ≠ d) :
    (M.setByte (t + d) v).getByte t = M.getByte t := by
  have := getByte_setByte_off (M := M) (t := t) (c := 0#64) (d := d) (v := v) h
  rwa [BitVec.add_zero] at this

/-- Byte `k` of the digest of four lanes. -/
theorem digest_getElem (F : List Word) {k : Nat} (hk : k < 32) :
    ((List.range 4).flatMap fun i => Model.toLeBytes (F.getD i 0))[k]'(by simp [Model.toLeBytes]; omega) =
      (F.getD (k / 8) 0 >>> (8 * (k % 8))).setWidth 8 := by
  interval_cases k <;> rfl

/-- A store at `top + c` keeps a lane elsewhere. -/
theorem getMem_setMem_lane {top : Word} {M : MachineState} {c : Nat} {v : Word} {l : Nat}
    (h : c % 2 ^ 64 ≠ (18446744073709551176 + 8 * l) % 2 ^ 64) :
    (M.setMem (top + BitVec.ofNat 64 c) v).getMem (laneA top l) = M.getMem (laneA top l) := by
  refine MachineState.getMem_setMem_ne fun he => h ?_
  have := congrArg BitVec.toNat ((BitVec.add_right_inj top).1 he)
  simpa [BitVec.toNat_ofNat] using this.symm

end Rv64mc.ProofF.Hash.KeccakHash

/-- **`kh_frame C`**: `FrameW (BodyW env top) M X` through the stores of `X` into the frame. -/
macro "kh_frame " r:term : tactic => `(tactic| (
  repeat' (first | with_reducible refine Rv64mc.FrameW.setMem ?_ ?_ | with_reducible exact Rv64mc.FrameW.refl _ _)
  all_goals with_reducible exact Rv64mc.ProofF.Hash.KeccakHash.bodyW_off $r (by decide)))
