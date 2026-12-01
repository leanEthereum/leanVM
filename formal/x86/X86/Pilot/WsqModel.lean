module

public import X86.Pilot.WsqWalks
public import X86.Pilot.SpongeModel
public import X86.Pilot.RustAlloc
public import X86.Pilot.MallocKit
public import X86.Cfg.Tac
public import X86.Cfg.Div8

/-!
# `verifier::whir::sample_queries`: the Rust, the contract, the loop's points

`sample_queries(transcript, block_length, count)` (`crates/verifier/src/whir.rs`): `depth = log2_strict(block_length)`
(an error unless a power of two), `per_word = 128 / depth`, then while fewer than `count` queries, a sample
`word = c0 | c1 << 64` and `per_word.min(count - len)` chunks `(word >> (chunk * depth)) as u64 & (block_length - 1)`
pushed. Out pointer RDI, the sponge RSI, `block_length` RDX, `count` RCX. The binary assumes `block_length` nonzero
(the link-time optimizer's narrowing: `blsr` passes 0); `block_length = 1` divides by zero and `8 count` past
`isize::MAX` traps, as the Rust panics. The capacity is `count`, so `grow_one` is never called.
-/

namespace X86.Pilot.WsqModel

open X86.Sym X86.Model.Keccak X86.Model.Sponge X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Cfg
open X86.Pilot.KeccakF (rcL rhoL piL rcBytes rhoBytes piBytes tbl)
open X86.Pilot.SpongeModel (spongeOf)

@[expose] public section

/-! ## The Rust -/

/-- Chunk `ch` of the sample `word = c0 | c1 << 64`: `(word >> (ch * depth)) as u64 & (block_length - 1)`. -/
def chunk (bl depth : Nat) (v : BitVec 64 × BitVec 64) (ch : Nat) : BitVec 64 :=
  BitVec.ofNat 64 ((v.1.toNat + 2 ^ 64 * v.2.toNat) >>> (ch * depth)) &&& BitVec.ofNat 64 (bl - 1)

/-- One sample's queries: `per_word.min(count - len)` chunks. -/
def round (bl depth count len : Nat) (v : BitVec 64 × BitVec 64) : List (BitVec 64) :=
  (List.range (min (128 / depth) (count - len))).map (chunk bl depth v)

/-- The `while` loop, at most `fuel` samples: the queries and the sponge. -/
def go (bl depth count : Nat) : Nat → Sponge → List (BitVec 64) → List (BitVec 64) × Sponge
  | 0, s, acc => (acc, s)
  | fuel + 1, s, acc =>
    if acc.length < count then
      go bl depth count fuel (sample s).1 (acc ++ round bl depth count acc.length (sample s).2)
    else (acc, s)

/-- `sample_queries` for `block_length = 2 ^ depth`: the queries and the sponge after. -/
def queries (bl depth count : Nat) (s : Sponge) : List (BitVec 64) × Sponge := go bl depth count count s []

theorem go_done {bl depth count : Nat} (f : Nat) (s : Sponge) {acc : List (BitVec 64)} (h : count ≤ acc.length) :
    go bl depth count f s acc = (acc, s) := by
  cases f with
  | zero => rfl
  | succ f => simp only [go, show ¬acc.length < count by omega, ↓reduceIte]

theorem go_step {bl depth count : Nat} (f : Nat) (s : Sponge) {acc : List (BitVec 64)} (h : acc.length < count) :
    go bl depth count (f + 1) s acc =
      go bl depth count f (sample s).1 (acc ++ round bl depth count acc.length (sample s).2) := by
  simp only [go, h, ↓reduceIte]

/-! ## Powers of two, as the binary tests them -/

theorem div_pow_one {y e : Nat} (h1 : 2 ^ e ≤ y) (h2 : y < 2 ^ (e + 1)) : y / 2 ^ e = 1 := by
  rw [Nat.pow_succ] at h2
  exact Nat.le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by omega)))
    ((Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by omega))

theorem pow_of_blsr {x : Nat} (h0 : x ≠ 0) (h : x &&& (x - 1) = 0) : x = 2 ^ x.log2 := by
  have h1 := Nat.log2_self_le h0
  have h2 := Nat.lt_log2_self (n := x)
  apply Nat.le_antisymm _ h1
  apply Nat.le_of_not_lt
  intro hlt
  have t1 : x.testBit x.log2 = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, div_pow_one h1 h2]
  have t2 : (x - 1).testBit x.log2 = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, div_pow_one (by omega) (by omega)]
  have := congrArg (fun y => y.testBit x.log2) h
  simp only [Nat.testBit_and, t1, t2, Bool.and_self, Nat.zero_testBit] at this
  exact absurd this (by decide)

/-- `tzcnt` and `blsr` of `2 ^ d`. -/
theorem pow_facts : ∀ d : Fin 64, UnOp.apply .tzcnt .W64 (BitVec.ofNat 64 (2 ^ d.val)) = BitVec.ofNat 64 d.val ∧
    BinOp.apply .and .W64 (BitVec.ofNat 64 (2 ^ d.val)) (BinOp.apply .sub .W64 (BitVec.ofNat 64 (2 ^ d.val))
      (BitVec.ofNat 64 1)) = 0 := by
  decide +kernel

/-! ## The contract -/

section
variable [AllocModel] [XHostV]

def outOf (m : MachineData) : BitVec 64 := reg m .rdi
def selfOf (m : MachineData) : BitVec 64 := reg m .rsi
def blOf (m : MachineData) : Nat := (reg m .rdx).toNat
def cntOf (m : MachineData) : Nat := (reg m .rcx).toNat
/-- The vector's pointer, as `out` holds it at the return. -/
def blk (m m' : MachineData) : BitVec 64 := word m'.dmem (outOf m + BitVec.ofNat 64 8)
/-- The frame's base (region 0): `sample`'s return slot, 144 bytes below the entry's. -/
def B (m : MachineData) : BitVec 64 := R 144 m

/-- The answer for `block_length = 2 ^ d`. -/
def res (m : MachineData) (d : Nat) : List (BitVec 64) × Sponge :=
  queries (blOf m) d (cntOf m) (spongeOf m.dmem (selfOf m))

/-- The precondition: `2 ≤ block_length` (the binary assumes it nonzero; 1 panics), `8 count ≤ isize::MAX - 7` (the
Rust panics otherwise), at most four scalars pending; the stack the callees use (`Stk 1080`), aligned as at a call;
`out`, the sponge and `keccak_f`'s tables data memory, not wrapping, apart from the stack, the registry and each
other. -/
structure Pre (m : MachineData) : Prop where
  stk : Stk 1080 m
  al : (rspOf m).toNat % 16 = 8
  bl2 : 2 ≤ blOf m
  c8 : 8 * cntOf m ≤ 9223372036854775800
  n4 : (word m.dmem (selfOf m + BitVec.ofNat 64 320)).toNat ≤ 4
  oMap : Mapped m.dmem (outOf m) 24
  oNw : NoWrap (outOf m) 24
  oW : Apart (outOf m) 24 (W 1080 m) (stack + 1088)
  oG : Apart (outOf m) 24 base size
  sMap : Mapped m.dmem (selfOf m) 328
  sNw : NoWrap (selfOf m) 328
  sW : Apart (selfOf m) 328 (W 1080 m) (stack + 1088)
  sG : Apart (selfOf m) 328 base size
  sO : Apart (selfOf m) 328 (outOf m) 24
  rcAt : BytesAt m.dmem (tbl rcL) rcBytes
  rcNw : NoWrap (tbl rcL) 192
  rcLo : (tbl rcL).toNat < 2 ^ 32
  rcW : Apart (tbl rcL) 192 (W 1080 m) (stack + 1088)
  rcG : Apart (tbl rcL) 192 base size
  rcS : Apart (tbl rcL) 192 (selfOf m) 328
  rhoAt : BytesAt m.dmem (tbl rhoL) rhoBytes
  rhoNw : NoWrap (tbl rhoL) 100
  rhoW : Apart (tbl rhoL) 100 (W 1080 m) (stack + 1088)
  rhoG : Apart (tbl rhoL) 100 base size
  rhoS : Apart (tbl rhoL) 100 (selfOf m) 328
  piAt : BytesAt m.dmem (tbl piL) piBytes
  piNw : NoWrap (tbl piL) 200
  piW : Apart (tbl piL) 200 (W 1080 m) (stack + 1088)
  piG : Apart (tbl piL) 200 base size
  piS : Apart (tbl piL) 200 (selfOf m) 328
  rhoPi : Apart (tbl rhoL) 100 (tbl piL) 200

/-- What the function may write: `out`, the sponge, the vector's block, the registry, the stack below the return
address. -/
def Wr (m : MachineData) (q : BitVec 64) (a : BitVec 64) : Prop :=
  InRange (outOf m) 24 a ∨ InRange (selfOf m) 328 a ∨ InRange q (8 * cntOf m) a ∨ InRange base size a ∨
    InRange (W 1080 m) (stack + 1080) a

/-- The postcondition: `Err(NotPowerOfTwo)` (words `-1, 1`) unless `block_length` is a power of two; else
`Ok(Vec { cap: count, ptr, len: count })` holding `queries`, `ptr` dangling (8) for `count = 0`, else a fresh block in
the registry, and the sponge `queries`' after; every byte outside `Wr` as it was; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  ((∀ d, blOf m ≠ 2 ^ d) → word m'.dmem (outOf m) = BitVec.allOnes 64 ∧
    word m'.dmem (outOf m + BitVec.ofNat 64 8) = 1) ∧
  (∀ d, blOf m = 2 ^ d → word m'.dmem (outOf m) = reg m .rcx ∧
    word m'.dmem (outOf m + BitVec.ofNat 64 16) = reg m .rcx ∧ (res m d).1.length = cntOf m ∧
    (cntOf m = 0 → blk m m' = BitVec.ofNat 64 8 ∧ Same m.dmem m'.dmem) ∧
    (cntOf m ≠ 0 → blk m m' ≠ 0 ∧ (blk m m').toNat % 8 = 0 ∧ Fresh m.dmem m'.dmem (blk m m') (8 * cntOf m) ∧
      Adds m.dmem m'.dmem (blk m m') (8 * cntOf m) ∧
      ∀ t < cntOf m, word m'.dmem (blk m m' + BitVec.ofNat 64 (8 * t)) = (res m d).1.getD t 0) ∧
    spongeOf m'.dmem (selfOf m) = (res m d).2) ∧
  SameOutside m.dmem m'.dmem (Wr m (blk m m')) ∧ Saved m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-! ## The loop's points -/

/-- The caller's words: the pushes and the return address. -/
def ws0 (m : MachineData) : List (Nat × BitVec 64) :=
  [(96, reg m .rbx), (104, reg m .r12), (112, reg m .r13), (120, reg m .r14), (128, reg m .r15), (136, reg m .rbp),
    (144, word m.dmem (rspOf m))]

/-- With the loop's constants: the capacity, the mask, `depth`, `out`, `count`, `per_word`, the sponge. -/
def ws (m : MachineData) (d : Nat) : List (Nat × BitVec 64) :=
  ws0 m ++ [(16, reg m .rcx), (40, reg m .rdx - 1#64), (48, BitVec.ofNat 64 d), (56, reg m .rdi), (64, reg m .rcx),
    (72, BitVec.ofNat 64 (128 / d)), (80, reg m .rsi)]

/-- The queries so far, in the block. -/
def Done (dm : DataMem) (q : BitVec 64) (L : List (BitVec 64)) : Prop :=
  ∀ t < L.length, word dm (q + BitVec.ofNat 64 (8 * t)) = L.getD t 0

/-- What every point of the loop keeps, `L` pushed. -/
structure Fix (m : MachineData) (d : Nat) (q : BitVec 64) (L : List (BitVec 64)) (st : MachineState) : Prop where
  rdi : reg st.data .rdi = q
  r8 : reg st.data .r8 = reg m .rcx
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  cf : CallFrame m (B m) (ws m d) st.data
  s24 : word st.data.dmem (B m + BitVec.ofNat 64 24) = q
  s32 : word st.data.dmem (B m + BitVec.ofNat 64 32) = BitVec.ofNat 64 L.length
  lt : L.length < cntOf m
  q0 : q ≠ 0
  al : q.toNat % 8 = 0
  fresh : Fresh m.dmem st.data.dmem q (8 * cntOf m)
  adds : Adds m.dmem st.data.dmem q (8 * cntOf m)
  done : Done st.data.dmem q L
  frame : SameOutside m.dmem st.data.dmem (fun a => InRange (selfOf m) 328 a ∨ InRange q (8 * cntOf m) a ∨
    InRange base size a ∨ InRange (W 1080 m) (stack + 1080) a)
  n4 : (word st.data.dmem (selfOf m + BitVec.ofNat 64 320)).toNat ≤ 4

/-- The outer loop's head (directive 63), `acc` pushed. -/
structure Outer (k : Nat) (m : MachineData) (d : Nat) (q : BitVec 64) (acc : List (BitVec 64)) (st : MachineState) :
    Prop where
  fix : Fix m d q acc st
  pc : st.pc = Host.addrOf (k + 63)
  rbp : reg st.data .rbp = BitVec.ofNat 64 acc.length
  r14 : reg st.data .r14 = reg m .rcx
  go : ∃ f, go (blOf m) d (cntOf m) f (spongeOf st.data.dmem (selfOf m)) acc = res m d ∧ cntOf m - acc.length ≤ f

/-- The inner loop's head (directive 84): the sample `v`, chunk `j` next. -/
structure Inner (k : Nat) (m : MachineData) (d : Nat) (q : BitVec 64) (acc : List (BitVec 64))
    (v : BitVec 64 × BitVec 64) (j : Nat) (st : MachineState) : Prop where
  fix : Fix m d q (acc ++ (List.range j).map (chunk (blOf m) d v)) st
  pc : st.pc = Host.addrOf (k + 84)
  hj : j < min (128 / d) (cntOf m - acc.length)
  rbp : reg st.data .rbp = BitVec.ofNat 64 (acc.length + j)
  r15 : reg st.data .r15 = BitVec.ofNat 64 j
  r14 : reg st.data .r14 = BitVec.ofNat 64 (j * d)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (min (128 / d) (cntOf m - acc.length))
  r13 : reg st.data .r13 = v.1
  r11 : reg st.data .r11 = v.2
  rdx : reg st.data .rdx = reg m .rdx - 1#64
  rsi : reg st.data .rsi = BitVec.ofNat 64 d
  go : ∃ f, go (blOf m) d (cntOf m) f (spongeOf st.data.dmem (selfOf m))
    (acc ++ round (blOf m) d (cntOf m) acc.length v) = res m d ∧ cntOf m - (acc.length + 1) ≤ f

end

end

end X86.Pilot.WsqModel
