module

public import ProverAsm.Keccak.X64.HashMany.Cover
public meta import ProverAsm.Keccak.X64.HashMany.Prologue
public import ProverAsm.Model.Keccak.Sponge.Many

/-!
# The head of `hash_many_from_state_uninit`'s groups

After the prologue the function checks `out.len() % 32 == 0` and `data.len() == n * len` (`n` the
digests), then stores what every group uses in its frame: the state's lanes splatted (`splat_all`),
the block count `len / 136` (a multiply by `0xF0F0F0F0F0F0F0F1`, the high half shifted by 7), the
tail's words and bytes, the padding lane, the inputs' pointers. Then the groups of four inputs
(`.LBB203_4`, `groupC`), then the remainder (`.LBB203_7`, `remC`).

- `groupC`: a group's head, ghosts 30 (the group), 31 to 39 and 41 (the inputs' pointers, RSI and
  R11), 32 (R14, the groups' bytes left), 33 (`out`'s group), 100 to 124 (the state's lanes);
- `remC`: the remainder's head;
- `prologue_spec`: from the entry, with `HashManyPre`, the machine reaches `frameC` (the cut
  after the prologue, `Prologue`);
- `head_spec`: from `frameC`, with `HashManyPre`, the machine reaches `groupC` or `remC`.

Each step runs under any `tr` with `Run S m0 tr`, the cuts' regions within `hash_many`'s accesses
(`Cover`).
-/

namespace ProverAsm.Keccak.X64.HashMany

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Statement ProverAsm.Statement.Keccak
open ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-! ## The values the head computes from `len` (ghost 3) -/

/-- The high half of `len * 0xF0F0F0F0F0F0F0F1`: `len / 136` is it shifted by 7. -/
def mhS : Sym := .bin .mulhi .W64 (.lit 17361641481138401521) (.var 3)

/-- The whole blocks' bytes, `136 * (len / 136)`. -/
def blkS : Sym :=
  .bin .add .W64 (.bin .and .W64 mhS (.lit 18446744073709551488)) (.bin .mul .W64 (.bin .shr .W64 mhS (.lit 7)) (.lit 8))

/-- The tail's bytes, `len % 136`. -/
def tailS : Sym := .bin .sub .W64 (.var 3) blkS

/-- The padding lane: `1 << 8 * (tail % 8)`. -/
def padS : Sym :=
  .bin .shl .W64 (.lit 1) (.un .trunc .W32 (.bin .mul .W64 (.bin .and .W32 (.un .trunc .W32 tailS) (.lit 7)) (.lit 8)))

/-- Where the frame holds lane `i` of the state, splatted. -/
def splatOff : List Nat :=
  [3072, 3040, 3008, 2976, 2944, 2912, 2880, 2848, 2816, 2784, 2752, 2720, 2688, 2656,
    2592, 2560, 2528, 2496, 2464, 2432, 2400, 2368, 2624, 2336, 2304]

/-- The state's lanes splatted (ghosts 100 to 124) and the padding lane. -/
def splatWords : List Write :=
  ((List.range 25).flatMap fun i => (List.range 4).map fun c =>
    ⟨9, splatOff.getD i 0 + 8 * c, 8, .var (100 + i)⟩) ++
  (List.range 4).map fun c => ⟨9, 2272 + 8 * c, 8, padS⟩

/-- The frame's words every group reads. -/
def slotWords : List Write := [
  ⟨9, 112, 8, (.var 9)⟩,
  ⟨9, 120, 8, (.var 5)⟩,
  ⟨9, 424, 8, (.var 33)⟩,
  ⟨9, 432, 8, (.var 4)⟩,
  ⟨9, 440, 8, (.var 3)⟩,
  ⟨9, 632, 8, (.bin .sub .W64 (.bin .mul .W64 (.var 3) (.lit 4)) (.bin .add .W64 (.bin .add .W64 blkS (.bin .and .W32 tailS (.lit 248))) (.bin .add .W64 (.var 3) (.bin .mul .W64 (.var 3) (.lit 2)))))⟩,
  ⟨9, 640, 8, (.bin .sub .W64 (.bin .mul .W64 (.var 3) (.lit 4)) (.bin .add .W64 (.bin .add .W64 blkS (.bin .and .W32 tailS (.lit 248))) (.bin .mul .W64 (.var 3) (.lit 2))))⟩,
  ⟨9, 648, 8, (.bin .sub .W64 (.bin .mul .W64 (.var 3) (.lit 4)) (.bin .add .W64 (.bin .add .W64 blkS (.bin .and .W32 tailS (.lit 248))) (.var 3)))⟩,
  ⟨9, 656, 8, (.bin .add .W64 (.var 3) (.var 3))⟩,
  ⟨9, 672, 8, (.var 34)⟩,
  ⟨9, 680, 8, (.var 35)⟩,
  ⟨9, 688, 8, (.var 36)⟩,
  ⟨9, 696, 8, (.var 37)⟩,
  ⟨9, 712, 8, (.bin .shr .W64 (.var 9) (.lit 5))⟩,
  ⟨9, 720, 8, (.ptr 1 0)⟩,
  ⟨9, 728, 8, (.var 8)⟩,
  ⟨9, 736, 8, (.var 38)⟩,
  ⟨9, 744, 8, (.var 39)⟩,
  ⟨9, 752, 8, (.var 41)⟩,
  ⟨9, 1056, 8, (.bin .add .W64 (.bin .add .W64 blkS (.bin .and .W32 tailS (.lit 248))) (.bin .add .W64 (.var 3) (.bin .mul .W64 (.var 3) (.lit 2))))⟩,
  ⟨9, 1064, 8, (.bin .add .W64 (.bin .add .W64 blkS (.bin .and .W32 tailS (.lit 248))) (.bin .mul .W64 (.var 3) (.lit 2)))⟩,
  ⟨9, 1072, 8, (.bin .add .W64 (.bin .add .W64 blkS (.bin .and .W32 tailS (.lit 248))) (.var 3))⟩,
  ⟨9, 1080, 8, (.bin .sub .W64 (.bin .mul .W64 (.var 3) (.lit 4)) (.bin .add .W64 blkS (.bin .and .W32 tailS (.lit 248))))⟩,
  ⟨9, 1088, 8, (.bin .add .W64 blkS (.bin .and .W32 tailS (.lit 248)))⟩,
  ⟨9, 1096, 8, (.bin .sub .W64 (.bin .mul .W64 (.var 3) (.lit 4)) blkS)⟩,
  ⟨9, 1104, 8, (.bin .sub .W64 (.bin .add .W64 (.var 3) (.bin .mul .W64 (.var 3) (.lit 2))) blkS)⟩,
  ⟨9, 1112, 8, (.bin .sub .W64 (.bin .add .W64 (.var 3) (.var 3)) blkS)⟩,
  ⟨9, 1120, 8, tailS⟩,
  ⟨9, 1128, 8, (.bin .add .W64 (.var 3) (.bin .mul .W64 (.var 3) (.lit 2)))⟩,
  ⟨9, 1136, 8, (.bin .and .W32 (.un .trunc .W32 tailS) (.lit 7))⟩,
  ⟨9, 1144, 8, (.bin .add .W64 blkS (.bin .add .W64 (.var 3) (.bin .mul .W64 (.var 3) (.lit 2))))⟩,
  ⟨9, 1152, 8, (.bin .and .W32 (.un .trunc .W32 (.bin .mul .W64 tailS (.lit 4))) (.lit 992))⟩,
  ⟨9, 1160, 8, blkS⟩,
  ⟨9, 1184, 8, (.bin .shr .W64 mhS (.lit 7))⟩,
  ⟨9, 1232, 8, (.bin .add .W64 blkS (.bin .mul .W64 (.var 3) (.lit 2)))⟩,
  ⟨9, 1240, 8, (.bin .add .W64 (.var 3) blkS)⟩]

/-! ## The cuts -/

/-- **A group's head** (`.LBB203_4`). -/
def groupC : Cut2 where
  i := 167
  rs := frameC.rs
  regs := [(.rsp, .ptr 9 0), (.rbp, .ptr 0 40), (.rdi, .var 30), (.r8, .var 3), (.rsi, .var 4),
    (.rbx, .bin .mul .W64 (.var 3) (.lit 4)), (.r11, .var 31), (.r14, .var 32)]
  words := frameC.words ++ slotWords ++ splatWords
  bounds := frameC.bounds
  dirty := [(0, 0, 48), (9, 0, 3136)]
  labels := frameC.labels
  ro := frameC.ro

/-- **The remainder's head** (`.LBB203_7`). -/
def remC : Cut2 where
  i := 1840
  rs := frameC.rs
  regs := [(.rsp, .ptr 9 0), (.rbp, .ptr 0 40), (.r8, .var 3), (.rsi, .var 4)]
  words := frameC.words ++ [⟨9, 112, 8, .var 9⟩, ⟨9, 120, 8, .var 5⟩, ⟨9, 432, 8, .var 4⟩,
    ⟨9, 440, 8, .var 3⟩, ⟨9, 712, 8, .bin .shr .W64 (.var 9) (.lit 5)⟩, ⟨9, 720, 8, .ptr 1 0⟩,
    ⟨9, 728, 8, .var 8⟩]
  bounds := frameC.bounds
  dirty := [(0, 0, 48), (9, 0, 3136)]
  labels := frameC.labels
  ro := frameC.ro

/-- The first group's ghosts. -/
def σg : List (Nat × Sym) := [
  (30, .lit 0),
  (31, (.bin .add .W64 (.var 5) (.bin .add .W64 blkS (.bin .add .W64 (.var 3) (.bin .mul .W64 (.var 3) (.lit 2)))))),
  (32, (.bin .and .W64 (.lit 9223372036854775680) (.var 9))),
  (33, (.var 8)),
  (34, (.var 5)),
  (35, (.bin .add .W64 (.var 5) (.var 3))),
  (36, (.bin .add .W64 (.var 5) (.bin .mul .W64 (.var 3) (.lit 2)))),
  (37, (.bin .add .W64 (.var 5) (.bin .add .W64 (.var 3) (.bin .mul .W64 (.var 3) (.lit 2))))),
  (38, (.bin .add .W64 (.var 5) blkS)),
  (39, (.bin .add .W64 (.var 5) (.bin .add .W64 (.var 3) blkS))),
  (41, (.bin .add .W64 (.var 5) (.bin .add .W64 blkS (.bin .mul .W64 (.var 3) (.lit 2)))))] ++ (List.range 25).map fun i => (100 + i, .load 1 (8 * i) 8)

/-! ## The arithmetic of the head -/

/-- `len / 136` from the high half of the product by `0xF0F0F0F0F0F0F0F1`, shifted by 7. -/
theorem magic_div (x : Nat) (hx : x < 2 ^ 64) :
    17361641481138401521 * x / 2 ^ 64 / 2 ^ 7 = x / 136 := by
  rw [Nat.div_div_eq_div_mul]
  have h1 := Nat.div_add_mod x 136
  have h2 := Nat.mod_lt x (show 136 > 0 by decide)
  refine (Nat.div_eq_of_lt_le ?_ ?_).symm <;> omega

section
variable [Kraken.Labels]

theorem mh_eval (env : Env) : (mhS.eval env).toNat = 17361641481138401521 * (env.vars 3).toNat / 2 ^ 64 := by
  have hx := (env.vars 3).isLt
  have hlt : 17361641481138401521 * (env.vars 3).toNat / 2 ^ 64 < 2 ^ 64 := by omega
  simp only [mhS, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.unsigned]
  change (BitVec.ofInt 64 ((((17361641481138401521 : Nat) : Int) * ((env.vars 3).toNat : Int)) >>> 64)).toNat = _
  rw [Int.shiftRight_eq_div_pow,
    ← Int.natCast_mul, ← Int.natCast_ediv,
    BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

omit [Kraken.Labels] in
/-- `x` is the sum of its bits under two complementary masks. -/
theorem and_split (x M L : BitVec 64) (hor : M ||| L = BitVec.allOnes 64) (hz : M &&& L = 0#64) :
    (x &&& M).toNat + (x &&& L).toNat = x.toNat := by
  have hsplit : (x &&& M) + (x &&& L) = x := by
    rw [BitVec.add_eq_or_of_and_eq_zero _ _ (by
      rw [BitVec.and_assoc, BitVec.and_comm M, BitVec.and_assoc, ← BitVec.and_assoc x x,
        BitVec.and_self, BitVec.and_comm L, hz, BitVec.and_zero]),
      ← BitVec.and_or_distrib_left, hor, BitVec.and_allOnes]
  have h := congrArg BitVec.toNat hsplit
  rw [BitVec.toNat_add] at h
  have h1 : (x &&& M).toNat ≤ x.toNat := by rw [BitVec.toNat_and]; exact Nat.and_le_left
  have h2 : (x &&& L).toNat ≤ x.toNat := by rw [BitVec.toNat_and]; exact Nat.and_le_left
  have := x.isLt
  omega

omit [Kraken.Labels] in
/-- Clearing the low 7 bits. -/
theorem and_m128 (x : BitVec 64) : (x &&& 18446744073709551488#64).toNat = x.toNat - x.toNat % 128 := by
  have h := and_split x 18446744073709551488#64 127#64 (by decide) (by decide)
  rw [BitVec.toNat_and x 127#64, show (127#64).toNat = 2 ^ 7 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod] at h
  omega

omit [Kraken.Labels] in
/-- Clearing the low 5 bits. -/
theorem and_m32 (x : BitVec 64) : (x &&& 18446744073709551584#64).toNat = x.toNat - x.toNat % 32 := by
  have h := and_split x 18446744073709551584#64 31#64 (by decide) (by decide)
  rw [BitVec.toNat_and x 31#64, show (31#64).toNat = 2 ^ 5 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod] at h
  omega

omit [Kraken.Labels] in
/-- Below `2 ^ 63`, a mask's top bit does not matter. -/
theorem and_top {x M : BitVec 64} (hx : x.toNat < 2 ^ 63) :
    x &&& (9223372036854775807#64 &&& M) = x &&& M := by
  have : x &&& 9223372036854775807#64 = x := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (9223372036854775807#64).toNat = 2 ^ 63 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]
  rw [← BitVec.and_assoc, this]

omit [Kraken.Labels] in
theorem blk_of (m : BitVec 64) :
    (m &&& 18446744073709551488#64) + m.ushiftRight 7 * 8#64 = BitVec.ofNat 64 (136 * (m.toNat / 128)) := by
  apply BitVec.eq_of_toNat_eq
  have hm := m.isLt
  have hsh : (m.ushiftRight 7).toNat = m.toNat / 128 := by
    rw [show m.ushiftRight 7 = m >>> 7 from rfl, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [BitVec.toNat_add, and_m128, BitVec.toNat_mul, hsh, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem blk_eval (env : Env) : blkS.eval env = BitVec.ofNat 64 (136 * ((env.vars 3).toNat / 136)) := by
  have hm := mh_eval env
  have hx := (env.vars 3).isLt
  simp only [blkS, Sym.eval, BinOp.apply, low_W64, ext_W64, shiftCount]
  rw [show (BitVec.toNat (low Width.W8 7#64) &&& shiftMask Width.W64) = 7 from rfl, blk_of, hm,
    show (128 : Nat) = 2 ^ 7 from rfl, magic_div _ hx]

end

end

set_option maxHeartbeats 0 in
sym_walk wHead := run code (jumpTable code) [167, 1840] frameC.i frameC.S

@[expose] public section

/-! ## The facts at the cuts -/

section
variable [Kraken.Labels]

/-- The `n` bytes from `off` above `a`, little-endian (`Env.load`). -/
def ldOff (d : DataMem) (a : BitVec 64) (off n : Nat) : BitVec 64 :=
  BitVec.ofInt 64 (Int.ofBytes ((List.range n).map fun i => (d.get? (a + BitVec.ofNat 64 (off + i))).getD 0))

/-- Each input's length (RDX). -/
def lenN (m0 : MachineData) : Nat := (reg m0 .rdx).toNat

/-- `out`'s length (R9). -/
def outLenN (m0 : MachineData) : Nat := (reg m0 .r9).toNat

/-- The inputs' bytes. -/
def dataB (m0 : MachineData) : List UInt8 := bytesOf m0.dmem (reg m0 .rdi) (reg m0 .rsi).toNat

/-- The state. -/
def stateK (m0 : MachineData) : LeanVM.Semantics.KeccakState := lanesOf (bytesOf m0.dmem (reg m0 .rcx) 200)

/-- The digests of the first `G` groups of four inputs. -/
def groupsOut (m0 : MachineData) (G : Nat) : List UInt8 :=
  (List.range G).flatMap fun j => ProverAsm.Model.Keccak.Sponge.hashGroup (w := 4)
    (((dataB m0).drop (j * 4 * lenN m0)).take (4 * lenN m0)) (lenN m0) (stateK m0)

/-- The heap part of the frame: `out`. -/
def outH (m0 : MachineData) : (Nat → BitVec 64) → BitVec 64 → Prop :=
  fun _ a => InRange (reg m0 .r8) (outLenN m0) a

/-- Group `G`'s ghosts: its index, its digests' place, its inputs' pointers (`p` the first input,
`blk` the whole blocks' bytes) and the groups' bytes left. -/
def GroupAt (m0 : MachineData) (g : Nat → BitVec 64) (G : Nat) : Prop :=
  let len := lenN m0
  let blk := 136 * (len / 136)
  let p := reg m0 .rdi + BitVec.ofNat 64 (4 * len * G)
  g 30 = BitVec.ofNat 64 G ∧ g 33 = reg m0 .r8 + BitVec.ofNat 64 (128 * G) ∧
    g 34 = p ∧ g 35 = p + BitVec.ofNat 64 len ∧ g 36 = p + BitVec.ofNat 64 (2 * len) ∧
    g 37 = p + BitVec.ofNat 64 (3 * len) ∧ g 38 = p + BitVec.ofNat 64 blk ∧
    g 39 = p + BitVec.ofNat 64 (len + blk) ∧ g 41 = p + BitVec.ofNat 64 (2 * len + blk) ∧
    g 31 = p + BitVec.ofNat 64 (3 * len + blk) ∧
    g 32 = BitVec.ofNat 64 (128 * (outLenN m0 / 128 - G))

/-- **At a group's head**: the aligned frame, the state's lanes, group `G` of the groups, the
digests of the groups before it in `out`. -/
def GroupP (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ g 40 = alignedBase m0 ∧
    (∀ i < 25, g (100 + i) = ldOff m0.dmem (reg m0 .rcx) (8 * i) 8) ∧
    ∃ G, G < outLenN m0 / 128 ∧ GroupAt m0 g G ∧ BytesAt d.dmem (reg m0 .r8) (groupsOut m0 G)

/-- **At the remainder's head**: the aligned frame, every group's digests in `out`. -/
def RemP (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ g 40 = alignedBase m0 ∧
    BytesAt d.dmem (reg m0 .r8) (groupsOut m0 (outLenN m0 / 128))

/-- A ghost `σ` keeps: the step theorems' counters (`hash_many_spec`'s measure). -/
theorem gOf_var {σ : List (Nat × Sym)} {E : Env} {j : Nat} (h : sv σ j = .var j) :
    gOf σ E j = E.vars j := by
  simp only [gOf, h]; rfl

end

/-! ## The masks of the head -/

/-- `out.len()` a multiple of 32 below `2 ^ 63`: the mask of the check keeps it. -/
theorem mask_e0 {x : BitVec 64} (hx : x.toNat < 2 ^ 63) (h32 : x.toNat % 32 = 0) :
    9223372036854775776#64 &&& x = x := by
  rw [BitVec.and_comm, show 9223372036854775776#64 = 9223372036854775807#64 &&& 18446744073709551584#64
    by decide, and_top hx]
  apply BitVec.eq_of_toNat_eq
  rw [and_m32]
  omega

/-- The groups' bytes: `out.len()` cleared of its low 7 bits. -/
theorem mask_80 {x : BitVec 64} (hx : x.toNat < 2 ^ 63) :
    (9223372036854775680#64 &&& x).toNat = 128 * (x.toNat / 128) := by
  rw [BitVec.and_comm, show 9223372036854775680#64 = 9223372036854775807#64 &&& 18446744073709551488#64
    by decide, and_top hx, and_m128]
  omega

/-! ## The first group's pointers, as the head computes them -/

theorem first35 (a b : BitVec 64) : a + b = a + BitVec.ofNat 64 (4 * b.toNat * 0) + BitVec.ofNat 64 b.toNat := by bv_omega
theorem first36 (a b : BitVec 64) : a + b * BitVec.ofNat 64 2 = a + BitVec.ofNat 64 (4 * b.toNat * 0) + BitVec.ofNat 64 (2 * b.toNat) := by bv_omega
theorem first37 (a b : BitVec 64) : a + (b + b * BitVec.ofNat 64 2) = a + BitVec.ofNat 64 (4 * b.toNat * 0) + BitVec.ofNat 64 (3 * b.toNat) := by bv_omega
theorem first38 (a b : BitVec 64) : a + BitVec.ofNat 64 (136 * (b.toNat / 136)) = a + BitVec.ofNat 64 (4 * b.toNat * 0) + BitVec.ofNat 64 (136 * (b.toNat / 136)) := by bv_omega
theorem first39 (a b : BitVec 64) : a + (b + BitVec.ofNat 64 (136 * (b.toNat / 136))) = a + BitVec.ofNat 64 (4 * b.toNat * 0) + BitVec.ofNat 64 (b.toNat + 136 * (b.toNat / 136)) := by bv_omega
theorem first41 (a b : BitVec 64) : a + (BitVec.ofNat 64 (136 * (b.toNat / 136)) + b * BitVec.ofNat 64 2) = a + BitVec.ofNat 64 (4 * b.toNat * 0) + BitVec.ofNat 64 (2 * b.toNat + 136 * (b.toNat / 136)) := by bv_omega
theorem first31 (a b : BitVec 64) : a + (BitVec.ofNat 64 (136 * (b.toNat / 136)) + (b + b * BitVec.ofNat 64 2)) = a + BitVec.ofNat 64 (4 * b.toNat * 0) + BitVec.ofNat 64 (3 * b.toNat + 136 * (b.toNat / 136)) := by bv_omega

/-! ## The head -/

section
variable [Host] {k S : Nat} {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}

/-- A byte of a cut's region no dirty range, heap part or outer memory reaches is the entry's. -/
theorem At2.get_eq {fsz : Nat} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k m0 fsz Out H c P g st) {r : Nat} {b : BitVec 64} {n : Nat}
    (hb : (c.regions g)[r]? = some (b, n)) (hr : r ∉ c.born)
    (hdr : ∀ q ∈ c.dirty, q.1 ≠ r ∧ q.1 ∉ c.ro ∧ q.2.2 ≤ sizeAt c.toCut q.1)
    {i : Nat} (hi : i < n) (hH : ¬H g (b + BitVec.ofNat 64 i))
    (h0 : (m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome) :
    st.data.dmem.get? (b + BitVec.ofNat 64 i) = m0.dmem.get? (b + BitVec.ofNat 64 i) := by
  refine hA.frame _ fun h => ?_
  rcases h with ⟨q, hq, b', sz, hb', h1, h2⟩ | h | h | h
  · obtain ⟨hne, hro, hsz⟩ := hdr q hq
    have hsz' := sizeAt_of (c := c.toCut) hb'
    have hnw := hA.wf.noWrap r b n hb
    have := hA.wf.disjointOf q.1 r b' b sz n hro hne hb' hb
    have : (b + BitVec.ofNat 64 i).toNat = b.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    omega
  · exact hH h
  · exact hA.outer r b n hb hr i hi h
  · unfold Unm at h
    rw [Option.isNone_iff_eq_none] at h
    rw [h] at h0
    cases h0

/-- An alignment fact of a cut holds wherever its regions are. -/
theorem At2.bounds_align {fsz : Nat} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k m0 fsz Out H A P g st) {r a : Nat} (hq : alignFact r a ∈ A.bounds) {E : Env}
    (hE : E.regions = (A.envAt k g st.data).regions) :
    ((alignFact r a).1.eval E).toNat < (alignFact r a).2 := by
  have h := hA.m.bounds _ _ hq
  have he : (alignFact r a).1.eval E = (alignFact r a).1.eval (A.envAt k g st.data) := by
    simp only [alignFact, Sym.eval, Env.base, hE]
  rwa [he]

omit [Host] in
theorem inLim_of_regions {E E' : Env} {lim : List (Nat × Nat × Nat)} {a : BitVec 64}
    (h : E'.regions = E.regions) (hl : InLim E lim a) : InLim E' lim a := by
  unfold InLim at *
  rwa [h]

open LeanVM.Parameters LeanVM.Protocol.KeccakHash in
/-- **The prologue**: from the entry, with `HashManyPre`, the machine reaches the cut after the
prologue, the aligned frame's base its ghost 40. -/
theorem prologue_spec {tr : MachineState → (MachineState → Prop) → Prop} (hR : Run S m0 tr)
    (hp : Placed code k) (hpre : HashManyPre S m0) :
    Eventually tr (fun st => ∃ g, At2 k m0 48 (Out S m0) noH frameC (Pf m0) g st ∧
      NoNew m0 st.data) ⟨m0, Host.addrOf k⟩ := by
  have hpre0 := hpre
  obtain ⟨hdf0, hst, htab, -, -, -, -, hbs, -, -, -, -, hgot⟩ := hpre
  have hst' := hst
  obtain ⟨hnR, hR8, hmap⟩ := hst'
  have hn := hashManyStack_eq S
  have hK : 280 ≤ max keccakFStack S := Nat.le_max_left _ _
  have hR48 : (rspOf m0 - BitVec.ofNat 64 48).toNat = (rspOf m0).toNat - 48 := by bv_omega
  have hRn : (rspOf m0 - BitVec.ofNat 64 (hashManyStack S)).toNat =
      (rspOf m0).toNat - hashManyStack S := by bv_omega
  have hRn' : (rspOf m0).toNat - hashManyStack S + hashManyStack S = (rspOf m0).toNat := by omega
  have hbuf : ∀ (r : Nat) (b : BitVec 64) (sz : Nat), r ≠ 0 →
      (entryC.regions (entryG m0 48 labsE))[r]? = some (b, sz) → BufAt m0 (hashManyStack S) b sz :=
    fun r b sz hr h => entry_buf htab hbs hgot hr h
  -- The frame's bytes are the top of the stack `StackOk` maps.
  have hfmap : ∀ i < 56, (m0.dmem.get? (rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofNat 64 i)).isSome := by
    intro i hi
    have := hmap (hashManyStack S - 48 + i) (by omega)
    rwa [show rspOf m0 - BitVec.ofNat 64 (hashManyStack S) +
      BitVec.ofNat 64 (hashManyStack S - 48 + i) = rspOf m0 - BitVec.ofNat 64 48 +
      BitVec.ofNat 64 i by bv_omega] at this
  have hwf : (entryC.envAt k (entryG m0 48 labsE) m0).WFRo := by
    refine ⟨fun r b sz h => ?_, fun r b sz h i hi => ?_, fun r r' b b' sz sz' hro hne h h' => ?_⟩
    · by_cases hr : r = 0
      · obtain ⟨rfl, rfl⟩ := entry_frame h hr
        omega
      · exact (hbuf _ _ _ hr h).2.1
    · by_cases hr : r = 0
      · obtain ⟨rfl, rfl⟩ := entry_frame h hr
        exact hfmap i hi
      · exact (hbuf _ _ _ hr h).1 i hi
    · have hr0 : r = 0 := by
        refine Classical.byContradiction fun hr0 => ?_
        obtain ⟨q, hq, -, -⟩ := region_of h
        rw [entryC_rs] at hq
        apply hro
        show r ∈ roE
        match r, hq with
        | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => decide
        | 0, _ => exact absurd rfl hr0
        | r + 9, hq => simp [rsE] at hq
      obtain ⟨rfl, rfl⟩ := entry_frame h hr0
      have := bufAt_apart (hbuf _ _ _ (hr0 ▸ hne.symm) h') hnR (a := rspOf m0 - BitVec.ofNat 64 48)
        (sz := 56) (by omega) (by omega)
      exact this
  have hout : ∀ (r : Nat) (b : BitVec 64) (sz : Nat),
      (entryC.regions (entryG m0 48 labsE))[r]? = some (b, sz) →
      ∀ i < sz, ¬Out S m0 (b + BitVec.ofNat 64 i) := by
    intro r b sz h i hi hout
    rw [out_iff hnR] at hout
    obtain ⟨hb1, hb2, -⟩ := aligned_bounds (m0 := m0) (hashManyStack_eq S) hnR
    have hs : (rspOf m0 - BitVec.ofNat 64 (hashManyStack S)).toNat =
        (rspOf m0).toNat - hashManyStack S := by bv_omega
    by_cases hr : r = 0
    · obtain ⟨rfl, rfl⟩ := entry_frame h hr
      have : (rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - 48 + i := by
        bv_omega
      omega
    · obtain ⟨-, hnw, hap⟩ := hbuf _ _ _ hr h
      unfold Apart stackOf NoWrap at *
      have : (b + BitVec.ofNat 64 i).toNat = b.toNat + i := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [hs] at hap
      omega
  have hkw : ∀ w ∈ lwE, ∀ i < w.n,
      m0.dmem.get? ((entryC.envAt k (entryG m0 48 labsE) m0).base w.r +
        BitVec.ofNat 64 (w.off + i)) =
      some (byteOf (w.v.eval (entryC.envAt k (entryG m0 48 labsE) m0)) i) := by
    have hb : ∀ (j : Nat) (hj : j < labsE.length),
        (entryC.envAt k (entryG m0 48 labsE) m0).base (2 + j) =
          (Kraken.Labels.label! labsE[j].1).toBitVec := fun j hj =>
      entry_label_base (rest := [(2, 200)]) (lw := lwE) (ret := 0) (ro := roE) hj
    have tb : ∀ (l : Label) (bs : List UInt8), (l, bs) ∈ hashManyTables →
        BytesAt m0.dmem (Kraken.Labels.label! l).toBitVec bs := fun l bs hm => (htab _ hm).1.1
    intro w hw
    simp only [lwE, List.mem_append, List.mem_singleton] at hw
    rcases hw with (((((h | h) | h) | h) | h) | h) | rfl
    · exact table_words (tb rcLabel rcBytes (by simp [hashManyTables])) words_rc
        (hb 0 (by decide)) w h
    · exact table_words (tb ".LCPI203_0" rot8Shuffle (by simp [hashManyTables])) words_rot8
        (hb 1 (by decide)) w h
    · exact table_words (tb ".LCPI203_1" rot56Shuffle (by simp [hashManyTables])) words_rot56
        (hb 2 (by decide)) w h
    · exact table_words (tb ".LCPI203_2" (wordsBytes [0x8000000000000000])
        (by simp [hashManyTables])) words_end (hb 3 (by decide)) w h
    · exact table_words (tb ".LCPI203_3" (wordsBytes [keccakRC.getD 22 0])
        (by simp [hashManyTables])) words_rc22 (hb 4 (by decide)) w h
    · exact table_words (tb ".LCPI203_4" (wordsBytes [keccakRC.getD 23 0])
        (by simp [hashManyTables])) words_rc23 (hb 5 (by decide)) w h
    · intro i hi
      show m0.dmem.get? ((entryC.envAt k (entryG m0 48 labsE) m0).base (2 + 6) +
        BitVec.ofNat 64 (0 + i)) = _
      rw [hb 6 (by decide), Nat.zero_add]
      exact GotAt.byte hgot (by simp) hi
  have hA := At2.entry2 (k := k) (Out := Out S m0) (H := noH) (P := fun _ _ => True)
    (rest := [(2, 200)]) (labs := labsE) (lw := lwE) (ret := 0) (ro := roE) hwf hkw hout trivial
  refine At2.walkR hR.lift hp hA (cut_inE hpre0 hA (X := []) (by rw [List.append_nil]; exact entryC_rs) rfl
    (by decide) fun _ _ h => by simp at h) (cuts := [10]) (jt := jumpTable code) wEntry
    ⟨trivial, trivial⟩ ?_
  refine ⟨?_, trivial⟩
  intro st' ⟨hm, hc, hpc⟩
  have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hg17 : entryG m0 48 labsE 17 = rspOf m0 - BitVec.ofNat 64 48 := by
    rw [entryG_low (by decide)]
    rfl
  have hval : gOf σf (entryC.envAt k (entryG m0 48 labsE) m0) 40 = alignedBase m0 := by
    show BinOp.apply .sub .W64 (BinOp.apply .and .W64 (entryG m0 48 labsE 17 + BitVec.ofInt 64 0)
      (BitVec.ofNat 64 18446744073709551584)) (BitVec.ofNat 64 3136) = _
    rw [hg17]
    simp [BinOp.apply, ext, low, alignedBase]
  obtain ⟨hb1, hb2, hb3⟩ := aligned_bounds (m0 := m0) hn hnR
  -- The ghosts after the edge: the entry's, and the aligned frame's base.
  have hgv : ∀ j, j ≠ 40 → gOf σf (entryC.envAt k (entryG m0 48 labsE) m0) j = entryG m0 48 labsE j := by
    intro j hj
    have hl : σf.lookup j = none := by
      simp only [σf, List.lookup_cons, List.lookup_nil]
      split
      · rename_i h; exact absurd (beq_iff_eq.mp h) hj
      · rfl
    simp only [gOf, sv, hl, Option.getD_none]
    rfl
  -- The regions of `frameC` after the edge: the entry's, and the aligned frame.
  have hfr9 : ∀ (r : Nat) (b : BitVec 64) (sz : Nat),
      (frameC.regions (gOf σf (entryC.envAt k (entryG m0 48 labsE) m0)))[r]? = some (b, sz) →
      (r = 9 ∧ b = alignedBase m0 ∧ sz = 3136) ∨
        (r < 9 ∧ (entryC.regions (entryG m0 48 labsE))[r]? = some (b, sz)) := by
    intro r b sz h
    obtain ⟨q, hq, rfl, rfl⟩ := region_of h
    rw [frameC_rs] at hq
    rcases Nat.lt_or_ge r 9 with hr | hr
    · rw [List.getElem?_append_left (by simp [rsE]; omega)] at hq
      refine .inr ⟨hr, ?_⟩
      rw [Cut.regions_get, entryC_rs, hq]
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
      have hq1 : q.1 ≠ 40 := by
        match r, hq with
        | 0, hq | 1, hq | 2, hq | 3, hq | 4, hq | 5, hq | 6, hq | 7, hq | 8, hq =>
          simp [rsE] at hq; rw [← hq]; decide
      exact (hgv q.1 hq1).symm
    · rw [List.getElem?_append_right (by simp [rsE]; omega)] at hq
      have : r = 9 := by
        rcases Nat.lt_or_ge r 10 with h' | h'
        · omega
        · have hn' : ([(40, 3136)] : List (Nat × Nat))[r - rsE.length]? = none :=
            List.getElem?_eq_none (by simp [rsE]; omega)
          rw [hn'] at hq
          cases hq
      subst this
      simp [rsE] at hq
      subst hq
      exact .inl ⟨rfl, hval, rfl⟩
  refine .done _ ⟨_, hA.next (B := frameC) hm hpc (σ := σf) (p := 9) (lim := [(0, 0, 48)])
    frame_ok ?_ (fun q hq => by cases hq) ?_ ?_ ⟨hm.df.trans hdf0, hval⟩,
    (NoNew.refl m0).of_match hA.wf rfl hm⟩
  · intro r hr b sz h
    rcases hfr9 r b sz h with ⟨rfl, rfl, rfl⟩ | ⟨hr', -⟩
    · refine ⟨fun i hi => ?_, by unfold NoWrap; omega, fun r2 b2 n2 hne h2 _ => ?_,
        fun _ i hi hout => ?_, fun hb => by simp [frameC] at hb⟩
      · have := hmap ((alignedBase m0).toNat -
          (rspOf m0 - BitVec.ofNat 64 (hashManyStack S)).toNat + i) (by omega)
        refine hk _ ?_
        rwa [show rspOf m0 - BitVec.ofNat 64 (hashManyStack S) +
          BitVec.ofNat 64 ((alignedBase m0).toNat -
            (rspOf m0 - BitVec.ofNat 64 (hashManyStack S)).toNat + i) =
          alignedBase m0 + BitVec.ofNat 64 i by bv_omega] at this
      · rcases hfr9 r2 b2 n2 h2 with ⟨rfl, -, -⟩ | ⟨-, h2e⟩
        · exact absurd rfl hne
        · by_cases hr0 : r2 = 0
          · obtain ⟨rfl, rfl⟩ := entry_frame h2e hr0
            unfold Apart
            omega
          · have := bufAt_apart (hbuf _ _ _ hr0 h2e) hnR (a := alignedBase m0) (sz := 3136)
              (by omega) (by omega)
            exact this
      · rw [out_iff hnR] at hout
        have : (alignedBase m0 + BitVec.ofNat 64 i).toNat = (alignedBase m0).toNat + i := by
          bv_omega
        omega
    · omega
  · intro q hq
    simp only [frameC, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · show ((BinOp.apply .and .W64 ((frameC.envAt k (gOf σf (entryC.envAt k (entryG m0 48 labsE) m0))
        st'.data).base 9 + BitVec.ofInt 64 0) (BitVec.ofNat 64 31))).toNat < 1
      rw [Env.base_eq (env := frameC.envAt k (gOf σf (entryC.envAt k (entryG m0 48 labsE) m0)) st'.data)
        (b := gOf σf (entryC.envAt k (entryG m0 48 labsE) m0) 40) (n := 3136) (by
          show (frameC.regions _)[9]? = _; rw [Cut.regions_get, frameC_rs]; rfl), hval]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, and31]
      omega
    · refine align_of (b := gOf σf (entryC.envAt k (entryG m0 48 labsE) m0) 19) (n := 32)
        (by show (frameC.regions _)[3]? = _; rw [Cut.regions_get, frameC_rs]; rfl) ?_
      rw [hgv 19 (by decide), show (19 : Nat) = 18 + 1 from rfl, entryG_lab (by decide)]
      have := (htab (".LCPI203_0", rot8Shuffle) (by simp [hashManyTables])).1.2
      rwa [show tableAlign ".LCPI203_0" = 32 by decide] at this
    · refine align_of (b := gOf σf (entryC.envAt k (entryG m0 48 labsE) m0) 20) (n := 32)
        (by show (frameC.regions _)[4]? = _; rw [Cut.regions_get, frameC_rs]; rfl) ?_
      rw [hgv 20 (by decide), show (20 : Nat) = 18 + 2 from rfl, entryG_lab (by decide)]
      have := (htab (".LCPI203_1", rot56Shuffle) (by simp [hashManyTables])).1.2
      rwa [show tableAlign ".LCPI203_1" = 32 by decide] at this
  · rintro a (⟨q, hq, b, sz, hb, h1, h2⟩ | h)
    · have hq' : q = (0, 0, 48) := by simpa [entryC, Cut2.entry, Cut.entry] using hq
      subst hq'
      obtain ⟨rfl, rfl⟩ := entry_frame hb rfl
      refine .inl ⟨(0, 0, 48), by simp [frameC], rspOf m0 - BitVec.ofNat 64 48, 56, ?_, h1, h2⟩
      show (frameC.regions _)[0]? = _
      rw [Cut.regions_get, frameC_rs]
      simp only [rsE, List.cons_append, List.getElem?_cons_zero, Option.map_some]
      have h17' : gOf σf ((Cut2.entry 48 [(2, 200)] labsE lwE 0 roE).envAt k (entryG m0 48 labsE) m0)
          17 = rspOf m0 - BitVec.ofNat 64 48 :=
        (hgv 17 (by decide)).trans (by rw [entryG_low (by decide)]; rfl)
      rw [h17']
    · exact h.elim

/-- **The head**: from `frameC`, with `HashManyPre`, the first group's head, or the remainder's
when there is no group. -/
theorem head_spec {tr : MachineState → (MachineState → Prop) → Prop} (hR : Run S m0 tr)
    (hp : Placed code k) (hpre : HashManyPre S m0)
    (hA : At2 k m0 48 (Out S m0) noH frameC (Pf m0) g st) (hn : NoNew m0 st.data) :
    Eventually tr (fun st' =>
      (∃ g', At2 k m0 48 (Out S m0) (outH m0) groupC (GroupP m0) g' st' ∧ NoNew m0 st'.data) ∨
        ∃ g', At2 k m0 48 (Out S m0) (outH m0) remC (RemP m0) g' st' ∧ NoNew m0 st'.data) st := by
  have hin := cut_in0 hpre hA rfl rfl (by decide) hA.p.2
  obtain ⟨-, -, -, h32, h63, hdl, -, hbs, -⟩ := hpre
  have hv : ∀ r : Reg64, g r.idx = m0.regs.get64 r := hA.fixed.regs
  have h9 : g 9 = reg m0 .r9 := hv .r9
  have h3 : g 3 = reg m0 .rdx := hv .rdx
  have h4 : g 4 = reg m0 .rsi := hv .rsi
  have h5 : g 5 = reg m0 .rdi := hv .rdi
  have h8 : g 8 = reg m0 .r8 := hv .r8
  have h2 : g 2 = reg m0 .rcx := hv .rcx
  refine At2.walkR hR.lift hp hA hin wHead ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_, ?_, ?_, ?_, trivial⟩
  · rintro st' ⟨-, hc, -⟩
    exfalso
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
      Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, and_true] at hc
    exact hc (by rw [show (frameC.envAt k g st.data).vars = g from rfl, h9, mask_e0 h63 h32])
  · rintro st' ⟨-, hc, -⟩
    exfalso
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
      Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, and_true] at hc
    refine hc.1 ?_
    rw [show (frameC.envAt k g st.data).vars = g from rfl, h9, h4, h3,
      show shiftCount .W64 (BitVec.ofNat 64 5) = 5 from rfl]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, show (reg m0 .r9).ushiftRight 5 = reg m0 .r9 >>> 5 from rfl,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ← hdl]
    exact (Nat.mod_eq_of_lt (reg m0 .rsi).isLt).symm
  · rintro st' ⟨hm, hc, hpc⟩
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
      beq_iff_eq, and_true] at hc
    have hz : outLenN m0 / 128 = 0 := by
      have := mask_80 h63
      rw [show (frameC.envAt k g st.data).vars = g from rfl, h9] at hc
      rw [hc.1] at this
      unfold outLenN
      simp at this
      omega
    have hreg : (remC.envAt k (gOf [] (frameC.envAt k g st.data)) st'.data).regions =
        (frameC.envAt k g st.data).regions := rfl
    refine .done _ (.inr ⟨_, hA.next (B := remC) hm hpc (σ := []) (p := 10) (lim := [(9, 0, 3136)])
      (by decide +kernel) (fresh2_none (by decide)) (fun q hq => by cases hq) ?_ ?_ ?_,
      hn.of_match hA.wf rfl hm⟩)
    · intro q hq
      simp only [remC, frameC, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> exact At2.bounds_align hA (by simp [frameC]) hreg
    · rintro a (h | h)
      · exact .inl (inLim_of_regions hreg h)
      · exact h.elim
    · exact ⟨hm.df.trans hA.p.1, hA.p.2, by rw [hz]; intro i hi; simp [groupsOut] at hi⟩
  · rintro st' ⟨hm, hc, hpc⟩
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
      and_true] at hc
    have hEv : (frameC.envAt k g st.data).vars = g := rfl
    have hpos : 0 < outLenN m0 / 128 := by
      have := mask_80 h63
      rw [hEv, h9] at hc
      have h1 := hc.1
      unfold outLenN
      refine Nat.pos_of_ne_zero fun h0 => ?_
      have hz : 9223372036854775680#64 &&& reg m0 .r9 = 0#64 :=
        BitVec.eq_of_toNat_eq (by rw [this, h0]; rfl)
      rw [hz] at h1
      exact absurd h1 (by decide)
    have hreg : (groupC.envAt k (gOf σg (frameC.envAt k g st.data)) st'.data).regions =
        (frameC.envAt k g st.data).regions := rfl
    refine .done _ (.inl ⟨_, hA.next (B := groupC) hm hpc (σ := σg) (p := 10) (lim := [(9, 0, 3136)])
      (by decide +kernel) (fresh2_none (by decide)) (fun q hq => by cases hq) ?_ ?_ ?_,
      hn.of_match hA.wf rfl hm⟩)
    · intro q hq
      simp only [groupC, frameC, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> exact At2.bounds_align hA (by simp [frameC]) hreg
    · rintro a (h | h)
      · exact .inl (inLim_of_regions hreg h)
      · exact h.elim
    · have hb1 : (frameC.regions g)[1]? = some (g 2, 200) := by rw [Cut.regions_get, frameC_rs]; rfl
      refine ⟨hm.df.trans hA.p.1, hA.p.2, fun i hi => ?_, 0, hpos, ?_,
        fun i hi => by simp [groupsOut] at hi⟩
      · have hs : ∀ i < 25, sv σg (100 + i) = .load 1 (8 * i) 8 := by decide
        show (sv σg (100 + i)).eval (frameC.envAt k g st.data) = _
        rw [hs i hi]
        show (frameC.envAt k g st.data).load 1 (8 * i) 8 = _
        unfold Env.load ldOff
        rw [show (frameC.envAt k g st.data).base 1 = reg m0 .rcx from
          (Env.base_eq (env := frameC.envAt k g st.data) hb1).trans h2]
        congr 2
        refine List.map_congr_left fun j hj => ?_
        rw [List.mem_range] at hj
        have := At2.get_eq hA hb1 (by decide) (by decide) (i := 8 * i + j) (by omega) id
          (by rw [h2]; exact hbs.1 _ (by omega))
        rw [← h2, ← this]
        rfl
      · have hb := blk_eval (frameC.envAt k g st.data)
        rw [hEv, h3] at hb
        have hm8 := mask_80 h63
        refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · show g 8 = _
          rw [h8]
          simp
        · show g 5 = _
          rw [h5]
          simp
        · show BinOp.apply .add .W64 (g 5) (g 3) = _
          simp only [BinOp.apply, low_W64, ext_W64, h5, h3]
          exact first35 _ _
        · show BinOp.apply .add .W64 (g 5) (BinOp.apply .mul .W64 (g 3) (BitVec.ofNat 64 2)) = _
          simp only [BinOp.apply, low_W64, ext_W64, h5, h3]
          exact first36 _ _
        · show BinOp.apply .add .W64 (g 5) (BinOp.apply .add .W64 (g 3)
            (BinOp.apply .mul .W64 (g 3) (BitVec.ofNat 64 2))) = _
          simp only [BinOp.apply, low_W64, ext_W64, h5, h3]
          exact first37 _ _
        · show BinOp.apply .add .W64 (g 5) (blkS.eval (frameC.envAt k g st.data)) = _
          simp only [BinOp.apply, low_W64, ext_W64, h5, hb]
          exact first38 _ _
        · show BinOp.apply .add .W64 (g 5) (BinOp.apply .add .W64 (g 3)
            (blkS.eval (frameC.envAt k g st.data))) = _
          simp only [BinOp.apply, low_W64, ext_W64, h5, h3, hb]
          exact first39 _ _
        · show BinOp.apply .add .W64 (g 5) (BinOp.apply .add .W64
            (blkS.eval (frameC.envAt k g st.data)) (BinOp.apply .mul .W64 (g 3) (BitVec.ofNat 64 2))) = _
          simp only [BinOp.apply, low_W64, ext_W64, h5, h3, hb]
          exact first41 _ _
        · show BinOp.apply .add .W64 (g 5) (BinOp.apply .add .W64
            (blkS.eval (frameC.envAt k g st.data)) (BinOp.apply .add .W64 (g 3)
              (BinOp.apply .mul .W64 (g 3) (BitVec.ofNat 64 2)))) = _
          simp only [BinOp.apply, low_W64, ext_W64, h5, h3, hb]
          exact first31 _ _
        · show BinOp.apply .and .W64 (BitVec.ofNat 64 9223372036854775680) (g 9) = _
          simp only [BinOp.apply, low_W64, ext_W64, h9]
          apply BitVec.eq_of_toNat_eq
          rw [show BitVec.ofNat 64 9223372036854775680 = 9223372036854775680#64 from rfl, hm8]
          change _ = (BitVec.ofNat 64 _).toNat
          rw [BitVec.toNat_ofNat]
          unfold outLenN
          omega

end

end

end ProverAsm.Keccak.X64.HashMany
