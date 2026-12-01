module

public import X86.Pilot.Block
public import X86.Pilot.FirstNonceSpec
public import X86.Code.F.New_call_6d209e4f
public meta import X86.Code.F.New_call_6d209e4f
public meta import X86.Sym

/-!
# Pilot: the pool task of the prover's grind search

`find_first(window, |i| batch(w + i).is_some())` in `FiatShamirState::grind_from` (`crates/fiat_shamir_prover/src/lib.rs`;
`find_first`, `fold_reduce`, `map_collect`, `block` in `crates/stable_prover/parallel/src/lib.rs`), the pool task over
its range `s..e` of blocks: block `b` folds its indices `block(b, n, blocks)` in order to its first hit, the index whose
batch, `keccak256::first_nonce` over `max(64 (w + i), from)..(64 (w + i)).saturating_add(64)`, finds a nonce; `out[b]`
the `Option<usize>`. The closure holds `&n`, `&blocks`, the predicate's captures and `out`; the predicate's captures
reach `batch`'s (`&base`, `&lane`, `&from`, `&bits`) and `&w`. Walks: the entry, the outer head to `block`, back from
it, the inner head (a hit skips the call) to `first_nonce`, back from it. `block`'s and `first_nonce`'s contracts are
hypotheses.
-/

namespace X86.Pilot.GrindTask

open X86.Sym X86.Code.F.New_call_6d209e4f

@[expose] public section

/-- At the entry: the frame (region 0, from RSP - 2928: `first_nonce`'s stack, the call's return address, the locals,
the pushes, the return address), the closure (1). -/
def SA : SState := init [2936, 40] [(.rsp, .ptr 0 2928), (.rdi, .ptr 1 0)]
/-- At the outer head: `n` (1) and `blocks` (2), at the locals' pointers. -/
def SO : SState := ((init [2936, 8, 8] [(.rsp, .ptr 0 2840)]).withAlias (.load 0 2856 8) 1 0).withAlias (.load 0 2848 8) 2 0
/-- `out[b]`'s address. -/
def outS : Sym := .bin .add .W64 (.load 0 2864 8) (.bin .shl .W64 (.reg .r14) (.lit 4))
/-- Back from `block`, back from `first_nonce`: `out[b]` (1). -/
def SP : SState := (init [2936, 16] [(.rsp, .ptr 0 2840)]).withAlias outS 1 0
/-- At the inner head: `out[b]` (1), the predicate's captures (2), their first word's target (3), `batch`'s captures
(4), `w` (5), `lane` (6), `from` (7), `bits` (8). -/
def SI : SState := (((((((((init [2936, 16, 8, 16, 32, 8, 8, 8, 1] [(.rsp, .ptr 0 2840)]).withAlias outS 1 0).withAlias
  (.reg .rbp) 2 0).withAlias (.load 2 0 8) 3 0).withAlias (.load 3 0 8) 4 0).withAlias (.load 3 8 8) 5 0).withAlias
  (.load 4 8 8) 6 0).withAlias (.load 4 16 8) 7 0).withAlias (.load 4 24 8) 8 0)

sym_walk wA := run code jumps [20] 0 SA
sym_walk wO := run code jumps [] 20 SO
sym_walk wP := run code jumps [32, 20] 27 SP
sym_walk wI := run code jumps [32, 20] 32 SI
sym_walk wR := run code jumps [32, 20] 56 SP

/-- The registers `l` as given. -/
def regsAre (S : SState) (l : List (Reg64 × Sym)) : Bool := l.all fun p => S.reg p.1 == some p.2

/-- The pushes' slots, from 2880. -/
def pushL : List (Reg64 × Nat) := [(.rbx, 2880), (.r12, 2888), (.r13, 2896), (.r14, 2904), (.r15, 2912), (.rbp, 2920)]

/-- An exit: the pushed registers back, RSP above the return address. -/
def exitOk (S : SState) : Bool :=
  S.reg .rsp == some (.ptr 0 2936) && pushL.all fun p => S.reg p.1 == some (.load 0 p.2 8)

/-- `out[b]` written: its tag and its index. -/
def outOk (S : SState) (tag idx : Sym) : Bool :=
  loadSym S.mem 1 0 8 == tag && loadSym S.mem 1 8 8 == idx && writesWithin S [(1, 0, 16)] && S.regions[1]? == some 16

/-- The next block's head: `b + 1`, the loop registers kept. -/
def nextOk (S : SState) : Bool :=
  regsAre S [(.r14, .bin .add .W64 (.reg .r14) (.lit 1)), (.rbx, .reg .rbx), (.rbp, .reg .rbp),
    (.rsp, .ptr 0 2840)]

/-- A hit's index, the flag set by `first_nonce`'s RAX. -/
def hitS : SBool := .cmp .eq .W64 (.reg .rax) (.lit 1)
def flagS : Sym := .bin .merge .W8 (.lit 0) (.ite hitS (.lit 1) (.lit 0))
def idxS : Sym := .ite hitS (.reg .r15) (.reg .r13)

/-- `first_nonce`'s arguments. -/
def bbS : Sym := .bin .shl .W64 (.bin .add .W64 (.reg .r15) (.load 5 0 8)) (.lit 6)
def startS : Sym := .ite ((SBool.cmp .ult .W64 bbS (.load 7 0 8)).not.and (SBool.cmp .eq .W64 bbS (.load 7 0 8)).not) bbS
  (.load 7 0 8)
def endS : Sym := .ite (.cmp .addC .W64 (.lit 64) bbS) (.reg .rbx) (.bin .add .W64 (.lit 64) bbS)
def cntS : Sym := .bin .merge .W8 (.load 4 24 8) (.un .trunc .W8 (.load 8 0 1))
def maskS : Sym := .un .not .W64 (.bin .shl .W64 (.reg .rbx) cntS)

theorem wA_ok : (wA.S0.reg .rsp == some (.ptr 0 2936) && csOk wA.S0 && writesWithin wA.S0 [(0, 2872, 2928)] &&
    wA.S0.regions == [2936, 40] &&
    regsAre wA.S1 [(.rbx, .lit 18446744073709551615), (.rbp, .load 1 24 8), (.r14, .reg .rsi), (.rsp, .ptr 0 2840)] &&
    loadSym wA.S1.mem 0 2848 8 == .load 1 16 8 && loadSym wA.S1.mem 0 2856 8 == .load 1 8 8 &&
    loadSym wA.S1.mem 0 2864 8 == .load 1 32 8 && loadSym wA.S1.mem 0 2872 8 == .reg .rdx &&
    pushL.all (fun p => loadSym wA.S1.mem 0 p.2 8 == .reg p.1) && writesWithin wA.S1 [(0, 2848, 2928)] &&
    wA.S1.regions == [2936, 40]) = true := by decide +kernel

theorem wO_ok : (regsAre wO.S0 [(.rdi, .reg .r14), (.rsi, .load 1 0 8), (.rdx, .load 2 0 8), (.rsp, .ptr 0 2832),
      (.r14, .reg .r14), (.rbx, .reg .rbx), (.rbp, .reg .rbp)] && csOk wO.S0 &&
    writesWithin wO.S0 [(0, 2832, 2840)] && wO.S0.regions == [2936, 8, 8]) = true := by decide +kernel

theorem wP_ok : (nextOk wP.S0 && outOk wP.S0 (.lit 0) (.reg .r13) && exitOk wP.S1 && outOk wP.S1 (.lit 0) (.reg .r13) &&
    regsAre wP.S2 [(.rax, .lit 0), (.r15, .reg .rax), (.r12, .reg .rdx), (.r14, .reg .r14), (.rbx, .reg .rbx),
      (.rbp, .reg .rbp), (.rsp, .ptr 0 2840)] && wP.S2.mem == []) = true := by decide +kernel

theorem wI_ok : (regsAre wI.S0 [(.rax, .lit 1), (.r15, .bin .add .W64 (.reg .r15) (.lit 1)), (.r12, .reg .r12),
      (.r13, .reg .r13), (.r14, .reg .r14), (.rbx, .reg .rbx), (.rbp, .reg .rbp), (.rsp, .ptr 0 2840)] &&
    wI.S0.mem == [] &&
    nextOk wI.S1 && outOk wI.S1 (.lit 1) (.reg .r13) && exitOk wI.S2 && outOk wI.S2 (.lit 1) (.reg .r13) &&
    regsAre wI.S3 [(.rdi, .load 4 0 8), (.rsi, .load 6 0 8), (.rdx, startS), (.rcx, endS), (.r8, maskS),
      (.rsp, .ptr 0 2832), (.r15, .reg .r15), (.r12, .reg .r12), (.r13, .reg .r13), (.r14, .reg .r14),
      (.rbx, .reg .rbx), (.rbp, .reg .rbp)] && csOk wI.S3 && writesWithin wI.S3 [(0, 2832, 2840)] &&
    wI.S3.regions[0]? == some 2936) = true := by decide +kernel

theorem wR_ok : (regsAre wR.S0 [(.rax, flagS), (.r13, idxS), (.r15, .bin .add .W64 (.reg .r15) (.lit 1)),
      (.r12, .reg .r12), (.r14, .reg .r14), (.rbx, .reg .rbx), (.rbp, .reg .rbp), (.rsp, .ptr 0 2840)] &&
    wR.S0.mem == [] &&
    nextOk wR.S1 && outOk wR.S1 flagS idxS && exitOk wR.S2 && outOk wR.S2 flagS idxS) = true := by decide +kernel

/-! ## The model -/

open X86.Pilot.KeccakF (rcL rcBytes tbl lanesAt)
open X86.Pilot.PermuteAvx2 (m0L m1L maskBytes)

/-- The frame's base, RSP - 2928. -/
def G (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 2928
def clOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def sOf (m : MachineData) : Nat := (m.regs.get64 .rsi).toNat
def eOf (m : MachineData) : Nat := (m.regs.get64 .rdx).toNat
/-- The closure's words: `&n`, `&blocks`, the predicate's captures, `out`. -/
def nPOf (m : MachineData) : BitVec 64 := word m.dmem (clOf m + BitVec.ofNat 64 8)
def bPOf (m : MachineData) : BitVec 64 := word m.dmem (clOf m + BitVec.ofNat 64 16)
def r1Of (m : MachineData) : BitVec 64 := word m.dmem (clOf m + BitVec.ofNat 64 24)
def outBOf (m : MachineData) : BitVec 64 := word m.dmem (clOf m + BitVec.ofNat 64 32)
def nOf (m : MachineData) : BitVec 64 := word m.dmem (nPOf m)
def nbOf (m : MachineData) : BitVec 64 := word m.dmem (bPOf m)
/-- The predicate's captures: `batch`'s captures and `&w`. -/
def p1Of (m : MachineData) : BitVec 64 := word m.dmem (r1Of m)
def bcOf (m : MachineData) : BitVec 64 := word m.dmem (p1Of m)
def wPOf (m : MachineData) : BitVec 64 := word m.dmem (p1Of m + BitVec.ofNat 64 8)
def wOf (m : MachineData) : BitVec 64 := word m.dmem (wPOf m)
/-- `batch`'s captures: `&base` (the template), `&lane`, `&from`, `&bits`. -/
def tplOf (m : MachineData) : BitVec 64 := word m.dmem (bcOf m)
def lanePOf (m : MachineData) : BitVec 64 := word m.dmem (bcOf m + BitVec.ofNat 64 8)
def laneOf (m : MachineData) : BitVec 64 := word m.dmem (lanePOf m)
def fromPOf (m : MachineData) : BitVec 64 := word m.dmem (bcOf m + BitVec.ofNat 64 16)
def fromOf (m : MachineData) : BitVec 64 := word m.dmem (fromPOf m)
def bitsPOf (m : MachineData) : BitVec 64 := word m.dmem (bcOf m + BitVec.ofNat 64 24)
/-- `bits`, its low byte. -/
def bitsOf (m : MachineData) : Nat := (wordN m.dmem (bitsPOf m) 1).toNat
/-- Block `b`'s indices, `b * n / blocks..(b + 1) * n / blocks`, the products wrapping. -/
def loOf (m : MachineData) (b : Nat) : BitVec 64 := nOf m * BitVec.ofNat 64 b / nbOf m
def hiOf (m : MachineData) (b : Nat) : BitVec 64 := nOf m * (BitVec.ofNat 64 b + 1) / nbOf m
/-- Batch `w + i`'s nonces: `max(64 (w + i), from)..(64 (w + i)).saturating_add(64)`. -/
def bbOf (m : MachineData) (i : Nat) : BitVec 64 := (BitVec.ofNat 64 i + wOf m) <<< 6
def startOf (m : MachineData) (i : Nat) : BitVec 64 :=
  if (fromOf m).toNat < (bbOf m i).toNat then bbOf m i else fromOf m
def endOf (m : MachineData) (i : Nat) : BitVec 64 :=
  if (bbOf m i).toNat + 64 < 2 ^ 64 then bbOf m i + 64 else BitVec.allOnes 64
/-- `(1 << bits) - 1`. -/
def maskOf (m : MachineData) : BitVec 64 := (1 <<< bitsOf m) - 1
/-- `batch(w + i).is_some()`: a nonce of the batch passes. -/
def predOf (m : MachineData) (i : Nat) : Prop :=
  ∃ g, (startOf m i).toNat ≤ g ∧ g < (endOf m i).toNat ∧
    FirstNonce.good (lanesAt m.dmem (tplOf m)) (laneOf m).toNat (maskOf m) g
/-- Index `i` of block `b` hits; it is the block's first hit. -/
def hitOf (m : MachineData) (b i : Nat) : Prop := (loOf m b).toNat ≤ i ∧ i < (hiOf m b).toNat ∧ predOf m i
def firstOf (m : MachineData) (b i : Nat) : Prop := hitOf m b i ∧ ∀ j, (loOf m b).toNat ≤ j → j < i → ¬predOf m j
/-- `out[b]`. -/
def outAt (m : MachineData) (b : Nat) : BitVec 64 := outBOf m + BitVec.ofNat 64 (16 * b)
/-- The range's slots of `out`. -/
def outR (m : MachineData) : BitVec 64 := outAt m (sOf m)

/-- The regions of the inner walk: the frame, the range's slots, the predicate's captures. -/
def capsT (m : MachineData) : List (BitVec 64 × Nat) :=
  [(r1Of m, 8), (p1Of m, 16), (bcOf m, 32), (wPOf m, 8), (lanePOf m, 8), (fromPOf m, 8), (bitsPOf m, 1)]
def capsOf (m : MachineData) : List (BitVec 64 × Nat) := (G m, 2936) :: (outR m, 16 * (eOf m - sOf m)) :: capsT m

section
variable [XHostV]

/-- The precondition: `blocks` nonzero (`block`'s divisor); `bits` below 64 (`grind_from` asserts it), lane `lane`
in the state; the frame, the closure, `n`, `blocks`, the range's slots, the captures, the template and `first_nonce`'s
tables data memory, apart, not wrapping; RSP and the direction flag as the ABI has them. -/
structure Pre (m : MachineData) : Prop where
  nb0 : nbOf m ≠ 0
  bits64 : bitsOf m < 64
  at25 : (laneOf m).toNat < 25
  kLo : 2928 ≤ (rspOf m).toNat
  df : m.df = false
  kMap : Mapped m.dmem (G m) 2936
  kNw : NoWrap (G m) 2936
  cMap : Mapped m.dmem (clOf m) 40
  cNw : NoWrap (clOf m) 40
  kc : Apart (G m) 2936 (clOf m) 40
  nMap : Mapped m.dmem (nPOf m) 8
  nNw : NoWrap (nPOf m) 8
  bMap : Mapped m.dmem (bPOf m) 8
  bNw : NoWrap (bPOf m) 8
  kn : Apart (G m) 2936 (nPOf m) 8
  kb : Apart (G m) 2936 (bPOf m) 8
  nb : Apart (nPOf m) 8 (bPOf m) 8
  on : Apart (outR m) (16 * (eOf m - sOf m)) (nPOf m) 8
  ob : Apart (outR m) (16 * (eOf m - sOf m)) (bPOf m) 8
  caps : (capsOf m).Pairwise fun x y => Apart x.1 x.2 y.1 y.2
  capsMap : AllOf (fun x : BitVec 64 × Nat => Mapped m.dmem x.1 x.2 ∧ NoWrap x.1 x.2) (capsOf m)
  tMap : Mapped m.dmem (tplOf m) 200
  tNw : NoWrap (tplOf m) 200
  kt : Apart (G m) 2936 (tplOf m) 200
  ot : Apart (outR m) (16 * (eOf m - sOf m)) (tplOf m) 200
  rcAt : BytesAt m.dmem (tbl rcL) rcBytes
  rcNw : NoWrap (tbl rcL) 192
  m0At : BytesAt m.dmem (tbl m0L) (maskBytes 1)
  m0Nw : NoWrap (tbl m0L) 32
  m0Al : (tbl m0L).toNat % 2 ^ 5 = 0
  m1At : BytesAt m.dmem (tbl m1L) (maskBytes 7)
  m1Nw : NoWrap (tbl m1L) 32
  m1Al : (tbl m1L).toNat % 2 ^ 5 = 0
  kRc : Apart (G m) 2936 (tbl rcL) 192
  kM0 : Apart (G m) 2936 (tbl m0L) 32
  kM1 : Apart (G m) 2936 (tbl m1L) 32
  oRc : Apart (outR m) (16 * (eOf m - sOf m)) (tbl rcL) 192
  oM0 : Apart (outR m) (16 * (eOf m - sOf m)) (tbl m0L) 32
  oM1 : Apart (outR m) (16 * (eOf m - sOf m)) (tbl m1L) 32
  rcM0 : Apart (tbl rcL) 192 (tbl m0L) 32
  rcM1 : Apart (tbl rcL) 192 (tbl m1L) 32
  m0M1 : Apart (tbl m0L) 32 (tbl m1L) 32

/-- The postcondition: each block of the range has its `Option<usize>`, the tag whether an index hits, the index the
first hit; nothing else written but the range's slots and the frame; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (∀ b, sOf m ≤ b → b < eOf m →
    ((∃ i, hitOf m b i) → word m'.dmem (outAt m b) = 1) ∧
    ((¬∃ i, hitOf m b i) → word m'.dmem (outAt m b) = 0) ∧
    (∀ i, firstOf m b i → word m'.dmem (outAt m b + BitVec.ofNat 64 8) = BitVec.ofNat 64 i)) ∧
  SameOutside m.dmem m'.dmem (fun p => InRange (outR m) (16 * (eOf m - sOf m)) p ∨ InRange (G m) 2928 p) ∧
  Saved m m'

/-- What every point keeps: the locals, the pushes, the return address, memory's domain, the direction flag. -/
structure Fix (m d : MachineData) : Prop where
  s48 : word d.dmem (G m + BitVec.ofNat 64 2848) = bPOf m
  s56 : word d.dmem (G m + BitVec.ofNat 64 2856) = nPOf m
  s64 : word d.dmem (G m + BitVec.ofNat 64 2864) = outBOf m
  s72 : word d.dmem (G m + BitVec.ofNat 64 2872) = m.regs.get64 .rdx
  push : ∀ p ∈ pushL, word d.dmem (G m + BitVec.ofNat 64 p.2) = m.regs.get64 p.1
  retS : word d.dmem (G m + BitVec.ofNat 64 2928) = word m.dmem (rspOf m)
  kept : Kept m.dmem d.dmem
  df : d.df = m.df

/-- Blocks `s..b` written, nothing else but the frame. -/
structure Prog (m : MachineData) (d : DataMem) (b : Nat) : Prop where
  done : ∀ b', sOf m ≤ b' → b' < b →
    ((∃ i, hitOf m b' i) → word d (outAt m b') = 1) ∧ ((¬∃ i, hitOf m b' i) → word d (outAt m b') = 0) ∧
    (∀ i, firstOf m b' i → word d (outAt m b' + BitVec.ofNat 64 8) = BitVec.ofNat 64 i)
  frame : SameOutside m.dmem d (fun p => InRange (outR m) (16 * (b - sOf m)) p ∨ InRange (G m) 2928 p)

/-- The loop registers: block `b`, `rbx = -1`, the predicate's captures, RSP. -/
structure Regs (m d : MachineData) (b : Nat) (sp : Nat) : Prop where
  r14 : d.regs.get64 .r14 = BitVec.ofNat 64 b
  rbx : d.regs.get64 .rbx = BitVec.allOnes 64
  rbp : d.regs.get64 .rbp = r1Of m
  rsp : rspOf d = G m + BitVec.ofNat 64 sp

/-- At the outer head, block `b`. -/
structure OHead (k : Nat) (m : MachineData) (b : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 20)
  ge : sOf m ≤ b
  lt : b < eOf m
  regs : Regs m st.data b 2840
  fix : Fix m st.data
  prog : Prog m st.data.dmem b

/-- At `block`'s entry for block `b`. -/
structure AtBlk (k : Nat) (m : MachineData) (b : Nat) (st : MachineState) : Prop where
  pc : st.pc = Labels.label "_RNvCs6Asrera4wPK_15stable_parallel5block"
  ret : retOf st.data = Host.addrOf (k + 27)
  ge : sOf m ≤ b
  lt : b < eOf m
  rdi : st.data.regs.get64 .rdi = BitVec.ofNat 64 b
  rsi : st.data.regs.get64 .rsi = nOf m
  rdx : st.data.regs.get64 .rdx = nbOf m
  regs : Regs m st.data b 2832
  fix : Fix m st.data
  prog : Prog m st.data.dmem b

/-- Back from `block`: the block's indices. -/
structure A27 (k : Nat) (m : MachineData) (b : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 27)
  ge : sOf m ≤ b
  lt : b < eOf m
  rax : st.data.regs.get64 .rax = loOf m b
  rdx : st.data.regs.get64 .rdx = hiOf m b
  regs : Regs m st.data b 2840
  fix : Fix m st.data
  prog : Prog m st.data.dmem b

/-- The fold's accumulator over indices `lo..i`: the first hit in RAX 1 and R13, or RAX 0 and none. -/
def Acc (m : MachineData) (b i : Nat) (d : MachineData) : Prop :=
  (d.regs.get64 .rax = 1 ∧ ∃ j, (loOf m b).toNat ≤ j ∧ j < i ∧ predOf m j ∧
      (∀ j', (loOf m b).toNat ≤ j' → j' < j → ¬predOf m j') ∧ d.regs.get64 .r13 = BitVec.ofNat 64 j) ∨
    (d.regs.get64 .rax = 0 ∧ ∀ j, (loOf m b).toNat ≤ j → j < i → ¬predOf m j)

/-- At the inner head: index `i` of block `b`. -/
structure IHead (k : Nat) (m : MachineData) (b i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 32)
  ge : sOf m ≤ b
  lt : b < eOf m
  lo : (loOf m b).toNat ≤ i
  hi : i < (hiOf m b).toNat
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 i
  r12 : st.data.regs.get64 .r12 = hiOf m b
  acc : Acc m b i st.data
  regs : Regs m st.data b 2840
  fix : Fix m st.data
  prog : Prog m st.data.dmem b

/-- At `first_nonce`'s entry for index `i` of block `b`, no hit before it. -/
structure AtFN (k : Nat) (m : MachineData) (b i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Labels.label "_RNvNtCsdMKr2rK1sPb_9keccak2565lanes11first_nonce"
  ret : retOf st.data = Host.addrOf (k + 56)
  ge : sOf m ≤ b
  lt : b < eOf m
  lo : (loOf m b).toNat ≤ i
  hi : i < (hiOf m b).toNat
  none : ∀ j, (loOf m b).toNat ≤ j → j < i → ¬predOf m j
  rdi : st.data.regs.get64 .rdi = tplOf m
  rsi : st.data.regs.get64 .rsi = laneOf m
  rdx : st.data.regs.get64 .rdx = startOf m i
  rcx : st.data.regs.get64 .rcx = endOf m i
  r8 : st.data.regs.get64 .r8 = maskOf m
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 i
  r12 : st.data.regs.get64 .r12 = hiOf m b
  regs : Regs m st.data b 2832
  fix : Fix m st.data
  prog : Prog m st.data.dmem b

/-- Back from `first_nonce`: RAX whether index `i` hits. -/
structure A56 (k : Nat) (m : MachineData) (b i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 56)
  ge : sOf m ≤ b
  lt : b < eOf m
  lo : (loOf m b).toNat ≤ i
  hi : i < (hiOf m b).toNat
  none : ∀ j, (loOf m b).toNat ≤ j → j < i → ¬predOf m j
  rax : (st.data.regs.get64 .rax = 1 ∧ predOf m i) ∨ (st.data.regs.get64 .rax = 0 ∧ ¬predOf m i)
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 i
  r12 : st.data.regs.get64 .r12 = hiOf m b
  regs : Regs m st.data b 2840
  fix : Fix m st.data
  prog : Prog m st.data.dmem b

/-- The return. -/
def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

end

section
variable [XHostV]

/-! ## Helpers -/

omit [XHostV] in
theorem gk_add (m : MachineData) : G m + BitVec.ofNat 64 2928 = rspOf m := BitVec.sub_add_cancel _ _

omit [XHostV] in
theorem gk_nat {m : MachineData} (h : 2928 ≤ (rspOf m).toNat) : (G m).toNat + 2928 = (rspOf m).toNat := by
  unfold G
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

omit [XHostV] in
theorem notIn {a b : BitVec 64} {N n n' : Nat} (h : Apart a N b n') (ha : NoWrap a N) (hb : NoWrap b n') {o w j : Nat}
    (hn : n ≤ N) (hw : o + w ≤ n') (hj : j < w) : ¬InRange a n (b + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
  unfold Apart NoWrap at *
  range_omega

omit [XHostV] in
/-- A part of a range apart from another is apart from it. -/
theorem Apart.sub {a b c : BitVec 64} {n m k : Nat} (h : Apart a n b m) (hc : a.toNat ≤ c.toNat)
    (hck : c.toNat + k ≤ a.toNat + n) : Apart c k b m := by
  unfold Apart at *
  omega

omit [XHostV] in
theorem allOf_imp {α : Type} {P Q : α → Prop} (hPQ : ∀ x, P x → Q x) : ∀ {l : List α}, AllOf P l → AllOf Q l
  | [], _ => trivial
  | _ :: _, ⟨h1, h2⟩ => ⟨hPQ _ h1, allOf_imp hPQ h2⟩

/-- `out[b]` in the range's slots. -/
theorem outAt_nat {m : MachineData} (hpre : Pre m) {b : Nat} (h1 : sOf m ≤ b) (h2 : b < eOf m) :
    (outAt m b).toNat = (outR m).toNat + 16 * (b - sOf m) ∧ (outR m).toNat + 16 * (eOf m - sOf m) ≤ 2 ^ 64 := by
  have h := hpre.capsMap
  simp only [capsOf, capsT, AllOf] at h
  have hn := h.2.1.2
  unfold NoWrap at hn
  refine ⟨?_, hn⟩
  unfold outR outAt at *
  rw [show 16 * b = 16 * sOf m + 16 * (b - sOf m) by omega, BitVec.ofNat_add, ← BitVec.add_assoc,
    toNat_add_ofNat _ _ (by omega)]

/-- The range's slots' and the frame's apartness and maps. -/
theorem caps0 {m : MachineData} (hpre : Pre m) :
    Apart (G m) 2936 (outR m) (16 * (eOf m - sOf m)) ∧ Mapped m.dmem (outR m) (16 * (eOf m - sOf m)) ∧
      NoWrap (outR m) (16 * (eOf m - sOf m)) := by
  have h := hpre.caps
  have h' := hpre.capsMap
  simp only [capsOf, capsT, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp] at h
  simp only [capsOf, capsT, AllOf] at h'
  exact ⟨h.1.1, h'.2.1.1, h'.2.1.2⟩

/-- Writes in the frame below the locals keep what every point keeps. -/
theorem fix_of {m d d' : MachineData} (hpre : Pre m) (h : Fix m d) {lo w : Nat} (hw : lo + w ≤ 2848)
    (hf : SameOutside d.dmem d'.dmem (InRange (G m + BitVec.ofNat 64 lo) w)) (hk : Kept d.dmem d'.dmem)
    (hdf : d'.df = d.df) : Fix m d' := by
  have k0 := hpre.kNw
  unfold NoWrap at k0
  have hs : ∀ o, 2848 ≤ o → o + 8 ≤ 2936 →
      word d'.dmem (G m + BitVec.ofNat 64 o) = word d.dmem (G m + BitVec.ofNat 64 o) :=
    fun o h1 h2 => hf.word fun j hj => by range_omega
  refine ⟨(hs _ (by decide) (by decide)).trans h.s48, (hs _ (by decide) (by decide)).trans h.s56,
    (hs _ (by decide) (by decide)).trans h.s64, (hs _ (by decide) (by decide)).trans h.s72, fun p hp => ?_,
    (hs _ (by decide) (by decide)).trans h.retS, h.kept.trans hk, hdf.trans h.df⟩
  have hb : 2848 ≤ p.2 ∧ p.2 + 8 ≤ 2936 := by
    simp only [pushL, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact (hs p.2 hb.1 hb.2).trans (h.push p hp)

/-- Writes in the frame keep the blocks written. -/
theorem prog_of {m : MachineData} {d d' : DataMem} (hpre : Pre m) {b : Nat} (h : Prog m d b) (hb : b ≤ eOf m)
    {lo w : Nat} (hw : lo + w ≤ 2928) (hw0 : 0 < w)
    (hf : SameOutside d d' (InRange (G m + BitVec.ofNat 64 lo) w)) : Prog m d' b := by
  obtain ⟨hko, -, hon⟩ := caps0 hpre
  have k0 := hpre.kNw
  unfold NoWrap at k0 hon
  unfold Apart at hko
  have hwo : ∀ b', sOf m ≤ b' → b' < b → ∀ o, o + 8 ≤ 16 →
      word d' (outAt m b' + BitVec.ofNat 64 o) = word d (outAt m b' + BitVec.ofNat 64 o) := fun b' h1 h2 o ho => by
    obtain ⟨he, -⟩ := outAt_nat hpre h1 (by omega)
    exact hf.word fun j hj => by range_omega
  refine ⟨fun b' h1 h2 => ?_, (h.frame.trans hf).mono fun p hp => ?_⟩
  · obtain ⟨d1, d2, d3⟩ := h.done b' h1 h2
    have e0 := hwo b' h1 h2 0 (by decide)
    rw [BitVec.add_zero] at e0
    exact ⟨fun hx => e0.trans (d1 hx), fun hx => e0.trans (d2 hx), fun i hi => (hwo b' h1 h2 8 (by decide)).trans (d3 i hi)⟩
  · rcases hp with (hp | hp) | hp
    · exact .inl hp
    · exact .inr hp
    · exact .inr (hp.widen hw (hpre.kNw.mono (by omega)) hw0)

/-! ## The entry and the outer head -/

/-- **The entry**: an empty range returns; else the outer head at `s`. -/
theorem entry {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (stepX) (fun st => Ret m st ∨ OHead k m (sOf m) st) ⟨m, Host.addrOf k⟩ := by
  have k0 := hpre.kNw
  unfold NoWrap at k0
  let E := Env.ofMachine m [(G m, 2936), (clOf m, 40)] (fun _ => 0) 0
  have hwf : E.WF := by
    refine Env.wf_of ?_ (by simp [E, hpre.kc])
    exact ⟨⟨hpre.kMap, hpre.kNw⟩, ⟨hpre.cMap, hpre.cNw⟩, trivial⟩
  have hm : Match E SA m :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 2928).trans (gk_add m)).symm,
      ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
  have hl1 : ∀ o, o + 8 ≤ 40 → E.load 1 o 8 = word m.dmem (clOf m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 1) rfl hpre.cMap ho
  have hok := wA_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsp0, hcs0⟩, hww0⟩, hr0⟩, hrg⟩, h48⟩, h56⟩, h64⟩, h72⟩, hpush⟩, hww1⟩, hr1⟩ := hok
  simp only [regsAre, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hrg
  obtain ⟨hbx, hbp, h14, hsp1⟩ := hrg
  have hcond : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 (.reg .rsi) (.reg .rdx))).eval E = b →
      (b = true ↔ eOf m ≤ sOf m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult] at hb
    rw [← hb]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
    rfl
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have hes := (hcond _ hc.1).mp rfl
    have hf := hm'.sameOutside_range hwf hww0 (r := 0) (sz := 2936) (lo := 2872) (hi := 2928) rfl
      (hpre.kNw.mono (by decide)) (by decide)
    refine ⟨?_, ?_, fun b h1 h2 => absurd h2 (by omega), hf.mono fun p h => .inr (h.widen (by decide)
      (hpre.kNw.mono (by decide)) (by decide)), hm'.calleeSaved hcs0, hm'.kept hwf, hm'.df⟩
    · rw [hpc', show (Sym.load 0 2928 8).eval E = E.load 0 2928 8 from rfl,
        load_eq (r := 0) rfl hpre.kMap (by decide), gk_add]
      rfl
    · rw [show rspOf st'.data = _ from hm'.regs .rsp _ hsp0]
      refine (eval_ptr (env := E) (sz := 2936) rfl 2936).trans ?_
      rw [← gk_add m, BitVec.add_assoc, ← BitVec.ofNat_add]
  · have hlt : sOf m < eOf m := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff, Nat.not_le] at this
      exact this
    have hw0 : ∀ o, o + 8 ≤ 2936 → word st'.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wA.S1.mem 0 o 8).eval E :=
      fun o ho => hm'.word hwf (r := 0) (sz := 2936) (by rw [hr1]; rfl) rfl ho
    have hf := hm'.sameOutside_range hwf hww1 (r := 0) (sz := 2936) (lo := 2848) (hi := 2928) rfl
      (hpre.kNw.mono (by decide)) (by decide)
    refine ⟨hpc', Nat.le_refl _, hlt, ⟨(hm'.regs .r14 _ h14).trans (BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (m.regs.get64 .rsi).isLt).symm)),
      (hm'.regs .rbx _ hbx).trans (show BitVec.ofNat 64 18446744073709551615 = BitVec.allOnes 64 by decide),
      (hm'.regs .rbp _ hbp).trans (hl1 24 (by decide)),
      (hm'.regs .rsp _ hsp1).trans (eval_ptr rfl 2840)⟩,
      ⟨?_, ?_, ?_, ?_, fun p hp => ?_, ?_, hm'.kept hwf, hm'.df⟩,
      ⟨fun b' h1 h2 => absurd h2 (by omega), hf.mono fun p h => .inr (h.widen (by decide)
        (hpre.kNw.mono (by decide)) (by decide))⟩⟩
    · rw [hw0 2848 (by decide), h48]; exact hl1 16 (by decide)
    · rw [hw0 2856 (by decide), h56]; exact hl1 8 (by decide)
    · rw [hw0 2864 (by decide), h64]; exact hl1 32 (by decide)
    · rw [hw0 2872 (by decide), h72]; rfl
    · have hb : p.2 + 8 ≤ 2936 := by
        simp only [pushL, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hw0 _ hb, beq_iff_eq.mp (List.all_eq_true.mp hpush p hp)]
      rfl
    · rw [hf.word fun j hj => by range_omega, gk_add]
      rfl

/-- **The outer head**: `block`'s arguments, the call. -/
theorem toBlk {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {b : Nat} (st : MachineState)
    (hH : OHead k m b st) : Eventually (stepX) (AtBlk k m b) st := by
  have hkd := hH.fix.kept
  have hge := hH.ge
  have hlt := hH.lt
  have k0 := hpre.kNw
  unfold NoWrap at k0
  obtain ⟨-, -, hon⟩ := caps0 hpre
  let E := Env.ofMachine st.data [(G m, 2936), (nPOf m, 8), (bPOf m, 8)] (fun _ => 0) (Host.addrOf (k + 27)).toBitVec
  have hwf : E.WF := by
    refine Env.wf_of ?_ (by simp [E, hpre.kn, hpre.kb, hpre.nb])
    exact ⟨⟨hpre.kMap.of_kept hkd, hpre.kNw⟩, ⟨hpre.nMap.of_kept hkd, hpre.nNw⟩, ⟨hpre.bMap.of_kept hkd, hpre.bNw⟩,
      trivial⟩
  have hl0 : ∀ o, o + 8 ≤ 2936 → E.load 0 o 8 = word st.data.dmem (G m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 0) rfl (hpre.kMap.of_kept hkd) ho
  have hrd : ∀ {a : BitVec 64}, Apart (G m) 2936 a 8 → Apart (outR m) (16 * (eOf m - sOf m)) a 8 → NoWrap a 8 →
      word st.data.dmem a = word m.dmem a := fun h1 h2 h3 => hH.prog.frame.word fun j hj => not_or.mpr
    ⟨fun h => by
      have := notIn (o := 0) h2 hon h3 (n := 16 * (b - sOf m)) (by omega) (by decide) hj
      rw [BitVec.add_zero] at this
      exact this h,
     fun h => by
      have := notIn (o := 0) h1 hpre.kNw h3 (n := 2928) (by decide) (by decide) hj
      rw [BitVec.add_zero] at this
      exact this h⟩
  have hm : Match E SO st.data := by
    have h0 : Match E (init [2936, 8, 8] [(.rsp, .ptr 0 2840)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hH.regs.rsp.trans (eval_ptr rfl 2840).symm, trivial⟩ trivial trivial
        trivial
    refine (h0.withAlias ?_).withAlias ?_
    · show E.load 0 2856 8 = E.base 1 + BitVec.ofInt 64 0
      rw [hl0 2856 (by decide), hH.fix.s56, Env.base_eq (b := nPOf m) (n := 8) rfl]
      exact (BitVec.add_zero _).symm
    · show E.load 0 2848 8 = E.base 2 + BitVec.ofInt 64 0
      rw [hl0 2848 (by decide), hH.fix.s48, Env.base_eq (b := bPOf m) (n := 8) rfl]
      exact (BitVec.add_zero _).symm
  have hok := wO_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨hrg, hcs⟩, hww⟩, hr⟩ := hok
  simp only [regsAre, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hrg
  obtain ⟨hdi, hsi, hdx, hsp, h14, hbx, hbp⟩ := hrg
  refine walk_then hp wO hwf (by walk_ret) hH.pc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hpc'' : st'.pc = Labels.label "_RNvCs6Asrera4wPK_15stable_parallel5block" ∧
    retOf st'.data = Host.addrOf (k + 27) := hpc'
  have hf := hm'.sameOutside_range hwf hww (r := 0) (sz := 2936) (lo := 2832) (hi := 2840) rfl
    (hpre.kNw.mono (by decide)) (by decide)
  simp only [Nat.reduceSub] at hf
  refine ⟨hpc''.1, hpc''.2, hge, hlt, (hm'.regs .rdi _ hdi).trans hH.regs.r14,
    (hm'.regs .rsi _ hsi).trans ((load_eq (r := 1) rfl (hpre.nMap.of_kept hkd) (by decide)).trans
      (by rw [BitVec.add_zero]; exact hrd hpre.kn hpre.on hpre.nNw)),
    (hm'.regs .rdx _ hdx).trans ((load_eq (r := 2) rfl (hpre.bMap.of_kept hkd) (by decide)).trans
      (by rw [BitVec.add_zero]; exact hrd hpre.kb hpre.ob hpre.bNw)),
    ⟨(hm'.regs .r14 _ h14).trans hH.regs.r14, (hm'.regs .rbx _ hbx).trans hH.regs.rbx,
      (hm'.regs .rbp _ hbp).trans hH.regs.rbp, (hm'.regs .rsp _ hsp).trans (eval_ptr rfl 2832)⟩,
    fix_of hpre hH.fix (by decide) hf (hm'.kept hwf) hm'.df,
    prog_of hpre hH.prog (by omega) (by decide) (by decide) hf⟩

/-- **`block`'s precondition**. -/
theorem blkPre {k : Nat} {m : MachineData} (hpre : Pre m) {b : Nat} {st : MachineState} (hH : AtBlk k m b st) :
    Block.Pre st.data := by
  have k0 := hpre.kNw
  unfold NoWrap at k0
  refine ⟨by rw [hH.rdx]; exact hpre.nb0, ?_, ?_⟩
  · rw [hH.regs.rsp]
    exact (hpre.kMap.shift (by decide)).of_kept hH.fix.kept
  · rw [hH.regs.rsp]
    exact hpre.kNw.shift (by decide) (by decide)

/-- **Back from `block`**. -/
theorem a27_of {k : Nat} {m : MachineData} {b : Nat} {st1 st2 : MachineState} (hH : AtBlk k m b st1)
    (hpc2 : st2.pc = Host.addrOf (k + 27)) (hsp2 : rspOf st2.data = rspOf st1.data + 8#64)
    (hQ : Block.Post st1.data st2.data) : A27 k m b st2 := by
  obtain ⟨hax, hdx, hd, hcs, hk, hdf⟩ := hQ
  refine ⟨hpc2, hH.ge, hH.lt, by rw [hax, hH.rsi, hH.rdi, hH.rdx]; rfl, by rw [hdx, hH.rsi, hH.rdi, hH.rdx]; rfl,
    ⟨(hcs .r14 rfl).trans hH.regs.r14, (hcs .rbx rfl).trans hH.regs.rbx, (hcs .rbp rfl).trans hH.regs.rbp,
      hsp2.trans (by rw [hH.regs.rsp, BitVec.add_assoc]; rfl)⟩, ?_, by rw [hd]; exact hH.prog⟩
  have hf := hH.fix
  exact ⟨by rw [hd]; exact hf.s48, by rw [hd]; exact hf.s56, by rw [hd]; exact hf.s64, by rw [hd]; exact hf.s72,
    fun p hp => by rw [hd]; exact hf.push p hp, by rw [hd]; exact hf.retS, by rw [hd]; exact hf.kept, hdf.trans hf.df⟩

end

section
variable [XHostV]

/-! ## A block's slot -/

/-- `out[b]`'s maps and apartness, and its place in the range. -/
theorem outEnv {m : MachineData} (hpre : Pre m) {b : Nat} (h1 : sOf m ≤ b) (h2 : b < eOf m) :
    Mapped m.dmem (outAt m b) 16 ∧ NoWrap (outAt m b) 16 ∧ Apart (G m) 2936 (outAt m b) 16 ∧
      outAt m b = outR m + BitVec.ofNat 64 (16 * (b - sOf m)) := by
  obtain ⟨hko, hom, hon⟩ := caps0 hpre
  have he : outAt m b = outR m + BitVec.ofNat 64 (16 * (b - sOf m)) := by
    unfold outR outAt
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 16 * sOf m + 16 * (b - sOf m) = 16 * b by omega]
  obtain ⟨hn, hon'⟩ := outAt_nat hpre h1 h2
  refine ⟨he ▸ hom.shift (by omega), he ▸ hon.shift (by omega) (by decide), Apart.symm (Apart.sub (c := outAt m b) (k := 16) (Apart.symm hko) (by omega) (by omega)), he⟩

/-- `out[b]`'s write keeps what every point keeps. -/
theorem fix_out {m d d' : MachineData} (hpre : Pre m) (h : Fix m d) {b : Nat} (h1 : sOf m ≤ b) (h2 : b < eOf m)
    (hf : SameOutside d.dmem d'.dmem (InRange (outAt m b) 16)) (hk : Kept d.dmem d'.dmem) (hdf : d'.df = d.df) :
    Fix m d' := by
  obtain ⟨-, hon, hko, -⟩ := outEnv hpre h1 h2
  have hs : ∀ o, o + 8 ≤ 2936 → word d'.dmem (G m + BitVec.ofNat 64 o) = word d.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => hf.word fun j hj => notIn hko.symm hon hpre.kNw (by decide) ho hj
  refine ⟨(hs _ (by decide)).trans h.s48, (hs _ (by decide)).trans h.s56, (hs _ (by decide)).trans h.s64,
    (hs _ (by decide)).trans h.s72, fun p hp => ?_, (hs _ (by decide)).trans h.retS, h.kept.trans hk, hdf.trans h.df⟩
  have hb : p.2 + 8 ≤ 2936 := by
    simp only [pushL, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact (hs p.2 hb).trans (h.push p hp)

omit [XHostV] in
theorem first_unique {m : MachineData} {b i j : Nat} (hi : firstOf m b i) (hj : firstOf m b j) : i = j := by
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact absurd hi.1.2.2 (hj.2 i hi.1.1 h)
  · exact h
  · exact absurd hj.1.2.2 (hi.2 j hj.1.1 h)

omit [XHostV] in
/-- A block's `Option<usize>` from its fold's accumulator. -/
theorem blockOut {m : MachineData} {b : Nat} {t x : BitVec 64}
    (hA : (t = 1 ∧ ∃ j, firstOf m b j ∧ x = BitVec.ofNat 64 j) ∨ (t = 0 ∧ ¬∃ i, hitOf m b i)) :
    ((∃ i, hitOf m b i) → t = 1) ∧ ((¬∃ i, hitOf m b i) → t = 0) ∧ (∀ i, firstOf m b i → x = BitVec.ofNat 64 i) := by
  rcases hA with ⟨ht, j, hj, hx⟩ | ⟨ht, hn⟩
  · exact ⟨fun _ => ht, fun hn => absurd ⟨j, hj.1⟩ hn, fun i hi => by rw [hx, first_unique hj hi]⟩
  · exact ⟨fun h => absurd h hn, fun _ => ht, fun i hi => absurd ⟨i, hi.1⟩ hn⟩

/-- **A block done**: its slot written, the blocks to `b + 1`. -/
theorem prog_next {m : MachineData} (hpre : Pre m) {d d' : DataMem} {b : Nat} (h : Prog m d b) (h1 : sOf m ≤ b)
    (h2 : b < eOf m) (hf : SameOutside d d' (InRange (outAt m b) 16))
    (hA : (word d' (outAt m b) = 1 ∧ ∃ j, firstOf m b j ∧ word d' (outAt m b + BitVec.ofNat 64 8) = BitVec.ofNat 64 j) ∨
      (word d' (outAt m b) = 0 ∧ ¬∃ i, hitOf m b i)) : Prog m d' (b + 1) := by
  obtain ⟨-, hon, -, he⟩ := outEnv hpre h1 h2
  obtain ⟨-, -, hrn⟩ := caps0 hpre
  have hrn' := hrn
  unfold NoWrap at hrn' hon
  have hold : ∀ b', sOf m ≤ b' → b' < b → ∀ o, o + 8 ≤ 16 →
      word d' (outAt m b' + BitVec.ofNat 64 o) = word d (outAt m b' + BitVec.ofNat 64 o) := fun b' h1' h2' o ho => by
    obtain ⟨hb', -⟩ := outAt_nat hpre h1' (by omega)
    obtain ⟨hb, -⟩ := outAt_nat hpre h1 h2
    exact hf.word fun j hj => by range_omega
  refine ⟨fun b' h1' h2' => ?_, (h.frame.trans hf).mono fun p hp => ?_⟩
  · rcases Nat.lt_or_ge b' b with hlt | hge
    · obtain ⟨d1, d2, d3⟩ := h.done b' h1' hlt
      have e0 := hold b' h1' hlt 0 (by decide)
      rw [BitVec.add_zero] at e0
      exact ⟨fun hx => e0.trans (d1 hx), fun hx => e0.trans (d2 hx),
        fun i hi => (hold b' h1' hlt 8 (by decide)).trans (d3 i hi)⟩
    · obtain rfl : b' = b := by omega
      exact blockOut hA
  · rcases hp with (hp | hp) | hp
    · exact .inl (hp.mono (by omega))
    · exact .inr hp
    · rw [he] at hp
      exact .inl (hp.widen (by omega) (hrn.mono (by omega)) (by decide))

/-- **An exit through the pops**: the return, RSP, the callee-saved registers. -/
theorem exitG {m d : MachineData} (hpre : Pre m) (hF : Fix m d) {R' : List (BitVec 64 × Nat)} {ret : BitVec 64}
    {S : SState} {st : MachineState} (hm : Match (Env.ofMachine d ((G m, 2936) :: R') (fun _ => 0) ret) S st.data)
    (hex : exitOk S = true)
    (hpc : st.pc = Int64.ofBitVec ((Sym.load 0 2928 8).eval (Env.ofMachine d ((G m, 2936) :: R') (fun _ => 0) ret))) :
    st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      ∀ r, calleeSaved r = true → st.data.regs.get64 r = m.regs.get64 r := by
  let E := Env.ofMachine d ((G m, 2936) :: R') (fun _ => 0) ret
  have hl0 : ∀ o, o + 8 ≤ 2936 → E.load 0 o 8 = word d.dmem (G m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 0) rfl (hpre.kMap.of_kept hF.kept) ho
  simp only [exitOk, Bool.and_eq_true, beq_iff_eq] at hex
  obtain ⟨hsp, hpush⟩ := hex
  refine ⟨?_, ?_, fun r hr => ?_⟩
  · rw [hpc, show (Sym.load 0 2928 8).eval E = E.load 0 2928 8 from rfl, hl0 2928 (by decide), hF.retS]
    rfl
  · rw [show rspOf st.data = _ from hm.regs .rsp _ hsp]
    refine (eval_ptr (env := E) (sz := 2936) rfl 2936).trans ?_
    rw [← gk_add m, BitVec.add_assoc, ← BitVec.ofNat_add]
  · have hmem : ∃ o, (r, o) ∈ pushL := by cases r <;> simp_all [calleeSaved, pushL]
    obtain ⟨o, ho⟩ := hmem
    have hob : o + 8 ≤ 2936 := by
      simp only [pushL, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at ho
      rcases ho with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
    rw [hm.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hpush _ ho)),
      show (Sym.load 0 o 8).eval E = E.load 0 o 8 from rfl, hl0 o hob]
    exact hF.push _ ho

omit [XHostV] in
theorem bv_beq_ofNat {x : Nat} (hx : x < 2 ^ 64) (y : BitVec 64) : (BitVec.ofNat 64 x == y) = decide (x = y.toNat) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · rintro rfl
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
  · intro h
    rw [h]
    exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt y.isLt])

/-- The test of the next block. -/
theorem next_eval {m d : MachineData} (hpre : Pre m) (hF : Fix m d) {R' : List (BitVec 64 × Nat)} {ret : BitVec 64}
    {b : Nat} (hr14 : d.regs.get64 .r14 = BitVec.ofNat 64 b) (hb : b < eOf m) :
    (SBool.not (SBool.cmp .eq .W64 (.bin .add .W64 (.reg .r14) (.lit 1)) (.load 0 2872 8))).eval
      (Env.ofMachine d ((G m, 2936) :: R') (fun _ => 0) ret) = !decide (b + 1 = eOf m) := by
  have he : eOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  show (!(CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (d.regs.get64 .r14) (BitVec.ofNat 64 1))
    ((Env.ofMachine d ((G m, 2936) :: R') (fun _ => 0) ret).load 0 2872 8))) = _
  rw [load_eq (r := 0) rfl (hpre.kMap.of_kept hF.kept) (by decide), hF.s72, hr14]
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
  rw [bv_beq_ofNat (by omega)]
  rfl

/-! ## Back from `block` -/

/-- **Back from `block`**: an empty block written and the next, or the inner head at its first index. -/
theorem postBlk {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {b : Nat} (st : MachineState)
    (hH : A27 k m b st) :
    Eventually (stepX) (fun st' => Ret m st' ∨ OHead k m (b + 1) st' ∨
      IHead k m b (loOf m b).toNat st') st := by
  have hge := hH.ge
  have hlt := hH.lt
  have hkd := hH.fix.kept
  obtain ⟨hom, hon, hko, -⟩ := outEnv hpre hge hlt
  let E := Env.ofMachine st.data [(G m, 2936), (outAt m b, 16)] (fun _ => 0) 0
  have hwf : E.WF := by
    refine Env.wf_of ?_ (by simp [E, hko])
    exact ⟨⟨hpre.kMap.of_kept hkd, hpre.kNw⟩, ⟨hom.of_kept hkd, hon⟩, trivial⟩
  have hm : Match E SP st.data := by
    have h0 : Match E (init [2936, 16] [(.rsp, .ptr 0 2840)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hH.regs.rsp.trans (eval_ptr rfl 2840).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlias ?_
    show BinOp.apply .add .W64 (E.load 0 2864 8) (BinOp.apply .shl .W64 (st.data.regs.get64 .r14) (BitVec.ofNat 64 4)) =
      E.base 1 + BitVec.ofInt 64 0
    rw [load_eq (r := 0) rfl (hpre.kMap.of_kept hkd) (by decide), hH.fix.s64, hH.regs.r14,
      Env.base_eq (b := outAt m b) (n := 16) rfl]
    unfold outAt
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofInt, Nat.shiftLeft_eq,
      Width.bits]
    omega
  have hult : (SBool.not (SBool.cmp .ult .W64 (.reg .rax) (.reg .rdx))).eval E =
      !decide ((loOf m b).toNat < (hiOf m b).toNat) := by
    show (!(CmpOp.apply .ult .W64 (st.data.regs.get64 .rax) (st.data.regs.get64 .rdx))) = _
    rw [hH.rax, hH.rdx]
    rfl
  have hnx := next_eval (R' := [(outAt m b, 16)]) (ret := 0) hpre hH.fix hH.regs.r14 hlt
  have hok := wP_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨hn0, ho0⟩, hx1⟩, ho1⟩, hrg2⟩, hm2⟩ := hok
  -- An empty block: its slot.
  have empty : ∀ {S : SState} {st' : MachineState}, Match E S st'.data → outOk S (.lit 0) (.reg .r13) = true →
      ¬(loOf m b).toNat < (hiOf m b).toNat →
      SameOutside st.data.dmem st'.data.dmem (InRange (outAt m b) 16) ∧ Prog m st'.data.dmem (b + 1) := by
    intro S st' hm' ho hne
    simp only [outOk, Bool.and_eq_true, beq_iff_eq] at ho
    obtain ⟨⟨⟨h0, -⟩, hww⟩, hr⟩ := ho
    have hf : SameOutside st.data.dmem st'.data.dmem (InRange (outAt m b) 16) := by
      have h := hm'.sameOutside_range hwf hww (r := 1) (sz := 16) (lo := 0) (hi := 16) rfl hon (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    refine ⟨hf, prog_next hpre hH.prog hge hlt hf (.inr ⟨?_, fun ⟨i, hi⟩ => hne (by have := hi.1; have := hi.2.1; omega)⟩)⟩
    have := hm'.word hwf (r := 1) (sz := 16) hr rfl (o := 0) (by decide)
    rw [BitVec.add_zero] at this
    rw [this, h0]
    rfl
  refine walk_then hp wP hwf (by walk_ret) hH.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inl ?_)),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inr ?_)), trivial⟩
  · have hb1 : b + 1 ≠ eOf m := by
      have h : _ = true := hc.1; rw [hnx] at h; simpa using h
    have hne : ¬(loOf m b).toNat < (hiOf m b).toNat := by
      have h : _ = true := hc.2.1; rw [hult] at h; simpa using h
    obtain ⟨hf, hP⟩ := empty hm' ho0 hne
    simp only [nextOk, regsAre, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hn0
    obtain ⟨h14, hbx, hbp, hsp⟩ := hn0
    refine ⟨hpc', by omega, by omega, ⟨?_, (hm'.regs .rbx _ hbx).trans hH.regs.rbx,
      (hm'.regs .rbp _ hbp).trans hH.regs.rbp, (hm'.regs .rsp _ hsp).trans (eval_ptr rfl 2840)⟩,
      fix_out hpre hH.fix hge hlt hf (hm'.kept hwf) hm'.df, hP⟩
    rw [hm'.regs .r14 _ h14]
    show BinOp.apply .add .W64 (st.data.regs.get64 .r14) (BitVec.ofNat 64 1) = _
    rw [hH.regs.r14]
    simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
  · have hb1 : b + 1 = eOf m := by
      have h : _ = false := hc.1; rw [hnx] at h; simpa using h
    have hne : ¬(loOf m b).toNat < (hiOf m b).toNat := by
      have h : _ = true := hc.2.1; rw [hult] at h; simpa using h
    obtain ⟨hf, hP⟩ := empty hm' ho1 hne
    obtain ⟨hpcR, hspR, hcs⟩ := exitG (R' := [(outAt m b, 16)]) hpre hH.fix hm' hx1 hpc'
    have hfx := fix_out hpre hH.fix hge hlt hf (hm'.kept hwf) hm'.df
    exact ⟨hpcR, hspR, fun b' h1 h2 => hP.done b' h1 (by omega), by rw [← hb1]; exact hP.frame, hcs, hfx.kept, hfx.df⟩
  · have hlh : (loOf m b).toNat < (hiOf m b).toNat := by
      have h : _ = false := hc.1; rw [hult] at h; simpa using h
    simp only [regsAre, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hrg2
    obtain ⟨hax, h15, h12, h14, hbx, hbp, hsp⟩ := hrg2
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hm2
    refine ⟨hpc', hge, hlt, Nat.le_refl _, hlh, (hm'.regs .r15 _ h15).trans (hH.rax.trans
      (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]))),
      (hm'.regs .r12 _ h12).trans hH.rdx, .inr ⟨(hm'.regs .rax _ hax).trans rfl, fun j h1 h2 => absurd h2 (by omega)⟩,
      ⟨(hm'.regs .r14 _ h14).trans hH.regs.r14, (hm'.regs .rbx _ hbx).trans hH.regs.rbx,
        (hm'.regs .rbp _ hbp).trans hH.regs.rbp, (hm'.regs .rsp _ hsp).trans (eval_ptr rfl 2840)⟩,
      ?_, by rw [hd]; exact hH.prog⟩
    have hf := hH.fix
    exact ⟨by rw [hd]; exact hf.s48, by rw [hd]; exact hf.s56, by rw [hd]; exact hf.s64, by rw [hd]; exact hf.s72,
      fun p hp => by rw [hd]; exact hf.push p hp, by rw [hd]; exact hf.retS, by rw [hd]; exact hf.kept,
      hm'.df.trans hf.df⟩

end

section
variable [XHostV]

/-! ## The predicate's captures -/

/-- A capture's region: apart from the frame and the range's slots, data memory, not wrapping. -/
theorem cap_ok {m : MachineData} (hpre : Pre m) {x : BitVec 64 × Nat} (hx : x ∈ capsT m) :
    Apart (G m) 2936 x.1 x.2 ∧ Apart (outR m) (16 * (eOf m - sOf m)) x.1 x.2 ∧ Mapped m.dmem x.1 x.2 ∧
      NoWrap x.1 x.2 := by
  have h := hpre.caps
  rw [capsOf, List.pairwise_cons, List.pairwise_cons] at h
  have hm := mem_of_allOf hpre.capsMap (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
  exact ⟨h.1 x (List.mem_cons_of_mem _ hx), h.2.1 x hx, hm.1, hm.2⟩

/-- A capture's word through the writes so far. -/
theorem cap_word {m : MachineData} (hpre : Pre m) {d : DataMem} {X : Nat} (hX : X ≤ 16 * (eOf m - sOf m))
    (hf : SameOutside m.dmem d (fun p => InRange (outR m) X p ∨ InRange (G m) 2928 p)) {a : BitVec 64} {n o : Nat}
    (hx : (a, n) ∈ capsT m) (ho : o + 8 ≤ n) : word d (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) := by
  obtain ⟨hk, hor, -, hnw⟩ := cap_ok hpre hx
  obtain ⟨-, -, hon⟩ := caps0 hpre
  exact hf.word fun j hj => not_or.mpr ⟨notIn hor hon hnw hX ho hj, notIn hk hpre.kNw hnw (by decide) ho hj⟩

omit [XHostV] in
theorem mask_eq : ∀ k < 64, ~~~(BitVec.allOnes 64 <<< k) = (1 <<< k : BitVec 64) - 1 := by decide +kernel

omit [XHostV] in
theorem cnt_eq (x : BitVec 64) : ∀ v < 256,
    shiftCount .W64 (BinOp.apply .merge .W8 x (UnOp.apply .trunc .W8 (BitVec.ofNat 64 v))) = v % 64 := by
  simp only [shiftCount, BinOp.apply, Gf2.low8_replaceLow]
  decide +kernel

omit [XHostV] in
theorem start_eq (bb fr : BitVec 64) :
    (if ((!(bb.ult fr)) && !(bb == fr)) = true then bb else fr) = if fr.toNat < bb.toNat then bb else fr := by
  by_cases h : fr.toNat < bb.toNat
  · have h1 : ((!(bb.ult fr)) && !(bb == fr)) = true := by
      simp only [BitVec.ult, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_eq_false_iff_ne]
      exact ⟨by omega, fun he => by rw [he] at h; omega⟩
    simp only [h1, h, ↓reduceIte]
  · have h1 : ((!(bb.ult fr)) && !(bb == fr)) = false := by
      simp only [BitVec.ult, Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, beq_iff_eq]
      rcases Nat.lt_or_ge bb.toNat fr.toNat with h' | h'
      · exact .inl h'
      · exact .inr (BitVec.eq_of_toNat_eq (by omega))
    simp only [h1, h, ↓reduceIte, Bool.false_eq_true]

omit [XHostV] in
theorem end_eq (bb : BitVec 64) :
    (if CmpOp.apply .addC .W64 (BitVec.ofNat 64 64) bb = true then BitVec.allOnes 64 else
      BinOp.apply .add .W64 (BitVec.ofNat 64 64) bb) =
    if bb.toNat + 64 < 2 ^ 64 then bb + 64 else BitVec.allOnes 64 := by
  have hb := bb.isLt
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.unsigned]
  have e : (BitVec.ofNat 64 64 + bb).toNat = (64 + bb.toNat) % 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have e64 : (BitVec.ofNat 64 64).toNat = 64 := rfl
  by_cases h : bb.toNat + 64 < 2 ^ 64
  · have h1 : (((BitVec.ofNat 64 64 + bb).toNat : Int) != ((BitVec.ofNat 64 64).toNat : Int) + (bb.toNat : Int)) =
        false := by
      rw [bne_eq_false_iff_eq, e, e64]; omega
    rw [h1]
    simp only [Bool.false_eq_true, ↓reduceIte, h, BitVec.add_comm]
    rfl
  · have h1 : (((BitVec.ofNat 64 64 + bb).toNat : Int) != ((BitVec.ofNat 64 64).toNat : Int) + (bb.toNat : Int)) =
        true := by
      rw [bne_iff_ne, e, e64]; omega
    rw [h1]
    simp only [↓reduceIte, h]

/-! ## The inner head -/

omit [XHostV] in
theorem cap_mem {m : MachineData} :
    (r1Of m, 8) ∈ capsT m ∧ (p1Of m, 16) ∈ capsT m ∧ (bcOf m, 32) ∈ capsT m ∧ (wPOf m, 8) ∈ capsT m ∧
      (lanePOf m, 8) ∈ capsT m ∧ (fromPOf m, 8) ∈ capsT m ∧ (bitsPOf m, 1) ∈ capsT m := by
  simp [capsT]

/-- **The inner head**: a hit skips the call (the next index, or the slot written and the next block or the
return); else `first_nonce`'s arguments and the call. -/
theorem inner {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {b i : Nat} (st : MachineState)
    (hH : IHead k m b i st) :
    Eventually (stepX) (fun st' => Ret m st' ∨ OHead k m (b + 1) st' ∨ IHead k m b (i + 1) st' ∨
      AtFN k m b i st') st := by
  have hge := hH.ge
  have hlt := hH.lt
  have hlo := hH.lo
  have hhi := hH.hi
  have hkd := hH.fix.kept
  have hhi64 : (hiOf m b).toNat < 2 ^ 64 := (hiOf m b).isLt
  obtain ⟨hom, hon, hko, -⟩ := outEnv hpre hge hlt
  obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := cap_mem (m := m)
  have hX : 16 * (b - sOf m) ≤ 16 * (eOf m - sOf m) := by omega
  have hcw := fun {a n o} (hx : (a, n) ∈ capsT m) (ho : o + 8 ≤ n) => cap_word hpre hX hH.prog.frame hx ho
  have hcap := hpre.caps
  rw [capsOf, List.pairwise_cons, List.pairwise_cons] at hcap
  obtain ⟨-, ⟨hoc, hcc⟩⟩ := hcap
  obtain ⟨hn', hon'⟩ := outAt_nat hpre hge hlt
  let E := Env.ofMachine st.data ((G m, 2936) :: (outAt m b, 16) :: capsT m) (fun _ => 0) (Host.addrOf (k + 56)).toBitVec
  have hwf : E.WF := by
    refine Env.wf_of ⟨⟨hpre.kMap.of_kept hkd, hpre.kNw⟩, ⟨hom.of_kept hkd, hon⟩, ?_⟩ ?_
    · have h := hpre.capsMap
      rw [capsOf] at h
      exact allOf_imp (fun x hx => ⟨hx.1.of_kept hkd, hx.2⟩) h.2.2
    · refine List.Pairwise.cons (fun x hx => ?_) (List.Pairwise.cons (fun x hx => ?_) hcc)
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact hko
        · exact (cap_ok hpre hx).1
      · have h := hoc x hx
        dsimp only at h
        exact Apart.sub (c := outAt m b) (k := 16) h (by omega) (by omega)
  have hl : ∀ {r : Nat} {a : BitVec 64} {n : Nat}, ((G m, 2936) :: (outAt m b, 16) :: capsT m)[r]? = some (a, n) →
      (a, n) ∈ capsT m → ∀ o, o + 8 ≤ n → E.load r o 8 = word m.dmem (a + BitVec.ofNat 64 o) := fun hr hx o ho => by
    rw [load_eq hr ((cap_ok hpre hx).2.2.1.of_kept hkd) ho, hcw hx ho]
  have hm : Match E SI st.data := by
    have h0 : Match E (init [2936, 16, 8, 16, 32, 8, 8, 8, 1] [(.rsp, .ptr 0 2840)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
        ⟨hH.regs.rsp.trans (eval_ptr rfl 2840).symm, trivial⟩ trivial trivial trivial
    refine (((((((h0.withAlias ?_).withAlias ?_).withAlias ?_).withAlias ?_).withAlias ?_).withAlias ?_).withAlias
      ?_).withAlias ?_
    · show BinOp.apply .add .W64 (E.load 0 2864 8) (BinOp.apply .shl .W64 (st.data.regs.get64 .r14)
        (BitVec.ofNat 64 4)) = E.base 1 + BitVec.ofInt 64 0
      rw [load_eq (r := 0) rfl (hpre.kMap.of_kept hkd) (by decide), hH.fix.s64, hH.regs.r14,
        Env.base_eq (b := outAt m b) (n := 16) rfl]
      unfold outAt
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofInt, Nat.shiftLeft_eq,
        Width.bits]
      omega
    · rw [Env.base_eq (b := r1Of m) (n := 8) rfl]
      exact hH.regs.rbp.trans (BitVec.add_zero _).symm
    · show E.load 2 0 8 = E.base 3 + BitVec.ofInt 64 0
      rw [hl rfl m1 0 (by decide), BitVec.add_zero, Env.base_eq (b := p1Of m) (n := 16) rfl]
      exact (BitVec.add_zero _).symm
    · show E.load 3 0 8 = E.base 4 + BitVec.ofInt 64 0
      rw [hl rfl m2 0 (by decide), BitVec.add_zero, Env.base_eq (b := bcOf m) (n := 32) rfl]
      exact (BitVec.add_zero _).symm
    · show E.load 3 8 8 = E.base 5 + BitVec.ofInt 64 0
      rw [hl rfl m2 8 (by decide), Env.base_eq (b := wPOf m) (n := 8) rfl]
      exact (BitVec.add_zero _).symm
    · show E.load 4 8 8 = E.base 6 + BitVec.ofInt 64 0
      rw [hl rfl m3 8 (by decide), Env.base_eq (b := lanePOf m) (n := 8) rfl]
      exact (BitVec.add_zero _).symm
    · show E.load 4 16 8 = E.base 7 + BitVec.ofInt 64 0
      rw [hl rfl m3 16 (by decide), Env.base_eq (b := fromPOf m) (n := 8) rfl]
      exact (BitVec.add_zero _).symm
    · show E.load 4 24 8 = E.base 8 + BitVec.ofInt 64 0
      rw [hl rfl m3 24 (by decide), Env.base_eq (b := bitsPOf m) (n := 1) rfl]
      exact (BitVec.add_zero _).symm
  have hnz : (SBool.not (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0))).eval E =
      decide (st.data.regs.get64 .rax ≠ 0) := by
    show (!(CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (st.data.regs.get64 .rax) (st.data.regs.get64 .rax))
      (BitVec.ofNat 64 0))) = _
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
    rw [Bool.eq_iff_iff, Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_iff]
    rfl
  have hlast : (SBool.not (SBool.cmp .eq .W64 (.reg .r12) (.bin .add .W64 (.reg .r15) (.lit 1)))).eval E =
      !decide (i + 1 = (hiOf m b).toNat) := by
    show (!(CmpOp.apply .eq .W64 (st.data.regs.get64 .r12) (BinOp.apply .add .W64 (st.data.regs.get64 .r15)
      (BitVec.ofNat 64 1)))) = _
    rw [hH.r12, hH.r15]
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
    rw [Bool.beq_comm, bv_beq_ofNat (by omega)]
  have hnx := next_eval (R' := (outAt m b, 16) :: capsT m) (ret := (Host.addrOf (k + 56)).toBitVec) hpre hH.fix
    hH.regs.r14 hlt
  have hok := wI_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hrg0, hm0⟩, hn1⟩, ho1⟩, hx2⟩, ho2⟩, hrg3⟩, -⟩, hww3⟩, -⟩ := hok
  -- The found case of the accumulator.
  have found : st.data.regs.get64 .rax ≠ 0 → ∃ j, (loOf m b).toNat ≤ j ∧ j < i ∧ predOf m j ∧
      (∀ j', (loOf m b).toNat ≤ j' → j' < j → ¬predOf m j') ∧ st.data.regs.get64 .r13 = BitVec.ofNat 64 j := by
    intro h
    rcases hH.acc with ⟨-, hj⟩ | ⟨h0, -⟩
    · exact hj
    · exact absurd h0 h
  -- The slot of a block whose hit was found.
  have slot : ∀ {S : SState} {st' : MachineState}, Match E S st'.data → outOk S (.lit 1) (.reg .r13) = true →
      st.data.regs.get64 .rax ≠ 0 → i + 1 = (hiOf m b).toNat →
      SameOutside st.data.dmem st'.data.dmem (InRange (outAt m b) 16) ∧ Prog m st'.data.dmem (b + 1) := by
    intro S st' hm' ho hax hend
    simp only [outOk, Bool.and_eq_true, beq_iff_eq] at ho
    obtain ⟨⟨⟨h0, h8⟩, hww⟩, hr⟩ := ho
    have hf : SameOutside st.data.dmem st'.data.dmem (InRange (outAt m b) 16) := by
      have h := hm'.sameOutside_range hwf hww (r := 1) (sz := 16) (lo := 0) (hi := 16) rfl hon (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    obtain ⟨j, hj1, hj2, hj3, hj4, hj5⟩ := found hax
    refine ⟨hf, prog_next hpre hH.prog hge hlt hf (.inl ⟨?_, j, ⟨⟨hj1, by omega, hj3⟩, hj4⟩, ?_⟩)⟩
    · have := hm'.word hwf (r := 1) (sz := 16) hr rfl (o := 0) (by decide)
      rw [BitVec.add_zero] at this
      rw [this, h0]
      rfl
    · rw [hm'.word hwf (r := 1) (sz := 16) hr rfl (o := 8) (by decide), h8]
      exact hj5
  refine walk_then hp wI hwf (by walk_ret) hH.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inr (.inl ?_))),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inl ?_)), fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inr (.inr ?_))), trivial⟩
  · -- A hit found: the next index.
    have hax : st.data.regs.get64 .rax ≠ 0 := by have h : _ = true := hc.2.1; rw [hnz] at h; simpa using h
    have hne : i + 1 ≠ (hiOf m b).toNat := by have h : _ = true := hc.1; rw [hlast] at h; simpa using h
    simp only [regsAre, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hrg0
    obtain ⟨h0, h15, h12, h13, h14, hbx, hbp, hsp⟩ := hrg0
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hm0
    obtain ⟨j, hj1, hj2, hj3, hj4, hj5⟩ := found hax
    refine ⟨hpc', hge, hlt, by omega, by omega, ?_, (hm'.regs .r12 _ h12).trans hH.r12,
      .inl ⟨(hm'.regs .rax _ h0).trans rfl, j, hj1, by omega, hj3, hj4, (hm'.regs .r13 _ h13).trans hj5⟩,
      ⟨(hm'.regs .r14 _ h14).trans hH.regs.r14, (hm'.regs .rbx _ hbx).trans hH.regs.rbx,
        (hm'.regs .rbp _ hbp).trans hH.regs.rbp, (hm'.regs .rsp _ hsp).trans (eval_ptr rfl 2840)⟩, ?_,
      by rw [hd]; exact hH.prog⟩
    · rw [hm'.regs .r15 _ h15]
      show BinOp.apply .add .W64 (st.data.regs.get64 .r15) (BitVec.ofNat 64 1) = _
      rw [hH.r15]
      simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
    · have hf := hH.fix
      exact ⟨by rw [hd]; exact hf.s48, by rw [hd]; exact hf.s56, by rw [hd]; exact hf.s64, by rw [hd]; exact hf.s72,
        fun p hp => by rw [hd]; exact hf.push p hp, by rw [hd]; exact hf.retS, by rw [hd]; exact hf.kept,
        hm'.df.trans hf.df⟩
  · -- A hit found, the block done: the next block.
    have hax : st.data.regs.get64 .rax ≠ 0 := by have h : _ = true := hc.2.2.1; rw [hnz] at h; simpa using h
    have hend : i + 1 = (hiOf m b).toNat := by have h : _ = false := hc.2.1; rw [hlast] at h; simpa using h
    have hb1 : b + 1 ≠ eOf m := by have h : _ = true := hc.1; rw [hnx] at h; simpa using h
    obtain ⟨hf, hP⟩ := slot hm' ho1 hax hend
    simp only [nextOk, regsAre, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hn1
    obtain ⟨h14, hbx, hbp, hsp⟩ := hn1
    refine ⟨hpc', by omega, by omega, ⟨?_, (hm'.regs .rbx _ hbx).trans hH.regs.rbx,
      (hm'.regs .rbp _ hbp).trans hH.regs.rbp, (hm'.regs .rsp _ hsp).trans (eval_ptr rfl 2840)⟩,
      fix_out hpre hH.fix hge hlt hf (hm'.kept hwf) hm'.df, hP⟩
    rw [hm'.regs .r14 _ h14]
    show BinOp.apply .add .W64 (st.data.regs.get64 .r14) (BitVec.ofNat 64 1) = _
    rw [hH.regs.r14]
    simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
  · -- A hit found, the last block done: the return.
    have hax : st.data.regs.get64 .rax ≠ 0 := by have h : _ = true := hc.2.2.1; rw [hnz] at h; simpa using h
    have hend : i + 1 = (hiOf m b).toNat := by have h : _ = false := hc.2.1; rw [hlast] at h; simpa using h
    have hb1 : b + 1 = eOf m := by have h : _ = false := hc.1; rw [hnx] at h; simpa using h
    obtain ⟨hf, hP⟩ := slot hm' ho2 hax hend
    obtain ⟨hpcR, hspR, hcs⟩ := exitG hpre hH.fix hm' hx2 hpc'
    have hfx := fix_out hpre hH.fix hge hlt hf (hm'.kept hwf) hm'.df
    exact ⟨hpcR, hspR, fun b' h1 h2 => hP.done b' h1 (by omega), by rw [← hb1]; exact hP.frame, hcs, hfx.kept, hfx.df⟩
  · -- No hit yet: `first_nonce`.
    have hax : st.data.regs.get64 .rax = 0 := by
      have h : _ = false := hc.1; rw [hnz] at h; simpa using h
    have hnone : ∀ j, (loOf m b).toNat ≤ j → j < i → ¬predOf m j := by
      rcases hH.acc with ⟨h1, -⟩ | ⟨-, hn⟩
      · rw [hax] at h1; exact absurd h1 (by decide)
      · exact hn
    have hpc'' : st'.pc = Labels.label "_RNvNtCsdMKr2rK1sPb_9keccak2565lanes11first_nonce" ∧
      retOf st'.data = Host.addrOf (k + 56) := hpc'
    simp only [regsAre, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hrg3
    obtain ⟨hdi, hsi, hdx, hcx, h8, hsp, h15, h12, -, h14, hbx, hbp⟩ := hrg3
    have hf := hm'.sameOutside_range hwf hww3 (r := 0) (sz := 2936) (lo := 2832) (hi := 2840) rfl
      (hpre.kNw.mono (by decide)) (by decide)
    simp only [Nat.reduceSub] at hf
    have hw5 : E.load 5 0 8 = wOf m := by rw [hl rfl m4 0 (by decide), BitVec.add_zero]; rfl
    have hw7 : E.load 7 0 8 = fromOf m := by rw [hl rfl m6 0 (by decide), BitVec.add_zero]; rfl
    have hbb : bbS.eval E = bbOf m i := by
      show BinOp.apply .shl .W64 (BinOp.apply .add .W64 (st.data.regs.get64 .r15) (E.load 5 0 8)) (BitVec.ofNat 64 6) = _
      rw [hH.r15, hw5]
      simp only [BinOp.apply, low_W64, ext_W64]
      rfl
    have hb256 : bitsOf m < 256 := by have := hpre.bits64; omega
    have hbits : E.load 8 0 1 = BitVec.ofNat 64 (bitsOf m) := by
      rw [load_eqN (r := 8) rfl ((cap_ok hpre m7).2.2.1.of_kept hkd) (Nat.le_refl 1), BitVec.add_zero]
      have e1 : wordN st.data.dmem (bitsPOf m) 1 = wordN m.dmem (bitsPOf m) 1 := by
        obtain ⟨hk, hor, -, hnw⟩ := cap_ok hpre m7
        obtain ⟨-, -, hrn⟩ := caps0 hpre
        refine hH.prog.frame.wordN fun j hj => ?_
        have h1 := notIn (o := 0) hor hrn hnw hX (Nat.le_refl 1) hj
        have h2 := notIn (o := 0) hk hpre.kNw hnw (n := 2928) (by decide) (Nat.le_refl 1) hj
        rw [BitVec.add_zero] at h1 h2
        exact not_or.mpr ⟨h1, h2⟩
      rw [e1]
      exact (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show bitsOf m < 2 ^ 64 by omega)]; rfl))
    refine ⟨hpc''.1, hpc''.2, hge, hlt, hlo, hhi, hnone,
      (hm'.regs .rdi _ hdi).trans ((hl rfl m3 0 (by decide)).trans (by rw [BitVec.add_zero]; rfl)),
      (hm'.regs .rsi _ hsi).trans ((hl rfl m5 0 (by decide)).trans (by rw [BitVec.add_zero]; rfl)), ?_, ?_, ?_,
      (hm'.regs .r15 _ h15).trans hH.r15, (hm'.regs .r12 _ h12).trans hH.r12,
      ⟨(hm'.regs .r14 _ h14).trans hH.regs.r14, (hm'.regs .rbx _ hbx).trans hH.regs.rbx,
        (hm'.regs .rbp _ hbp).trans hH.regs.rbp, (hm'.regs .rsp _ hsp).trans (eval_ptr rfl 2832)⟩,
      fix_of hpre hH.fix (by decide) hf (hm'.kept hwf) hm'.df, prog_of hpre hH.prog (by omega) (by decide) (by decide) hf⟩
    · rw [hm'.regs .rdx _ hdx]
      show (if ((!(CmpOp.apply .ult .W64 (bbS.eval E) (E.load 7 0 8))) && !(CmpOp.apply .eq .W64 (bbS.eval E)
        (E.load 7 0 8))) = true then bbS.eval E else E.load 7 0 8) = _
      rw [hbb, hw7]
      simp only [CmpOp.apply, low_W64]
      exact start_eq _ _
    · rw [hm'.regs .rcx _ hcx]
      show (if CmpOp.apply .addC .W64 (BitVec.ofNat 64 64) (bbS.eval E) = true then st.data.regs.get64 .rbx else
        BinOp.apply .add .W64 (BitVec.ofNat 64 64) (bbS.eval E)) = _
      rw [hbb, hH.regs.rbx]
      exact end_eq _
    · rw [hm'.regs .r8 _ h8]
      show UnOp.apply .not .W64 (BinOp.apply .shl .W64 (st.data.regs.get64 .rbx) (BinOp.apply .merge .W8 (E.load 4 24 8)
        (UnOp.apply .trunc .W8 (E.load 8 0 1)))) = _
      rw [hH.regs.rbx, hbits]
      simp only [UnOp.apply, BinOp.apply, low_W64, ext_W64]
      rw [show shiftCount .W64 ((E.load 4 24 8).replaceLow (low .W8 (ext .W8 (low .W8 (BitVec.ofNat 64 (bitsOf m)))))) =
          bitsOf m by
        have := cnt_eq (E.load 4 24 8) (bitsOf m) hb256
        simp only [BinOp.apply, UnOp.apply] at this
        rw [this, Nat.mod_eq_of_lt hpre.bits64]]
      exact mask_eq _ hpre.bits64

end

section
variable [XHostV]

/-! ## `first_nonce` -/

/-- A region apart from the frame and the range's slots keeps its bytes through the writes so far. -/
theorem outside {m : MachineData} (hpre : Pre m) {X : Nat} (hX : X ≤ 16 * (eOf m - sOf m)) {t : BitVec 64} {n : Nat}
    (hk : Apart (G m) 2936 t n) (ho : Apart (outR m) (16 * (eOf m - sOf m)) t n) (hn : NoWrap t n) :
    ∀ i < n, ¬(InRange (outR m) X (t + BitVec.ofNat 64 i) ∨ InRange (G m) 2928 (t + BitVec.ofNat 64 i)) := by
  intro i hi
  obtain ⟨-, -, hon⟩ := caps0 hpre
  have h1 := notIn (o := 0) (w := n) ho hon hn hX (by omega) hi
  have h2 := notIn (o := 0) (w := n) hk hpre.kNw hn (n := 2928) (by decide) (by omega) hi
  rw [BitVec.add_zero] at h1 h2
  exact not_or.mpr ⟨h1, h2⟩

omit [XHostV] in
theorem lanesAt_congr {d d' : DataMem} {p : BitVec 64}
    (h : ∀ j < 25, word d' (p + BitVec.ofNat 64 (8 * j)) = word d (p + BitVec.ofNat 64 (8 * j))) :
    lanesAt d' p = lanesAt d p :=
  congrArg Vector.ofFn (funext fun j => by rw [h j.val j.isLt])

omit [XHostV] in
theorem mask_len1 : (maskBytes 1).length = 32 := by decide +kernel

omit [XHostV] in
theorem mask_len7 : (maskBytes 7).length = 32 := by decide +kernel

/-- **`first_nonce`'s precondition**. -/
theorem fnPre {k : Nat} {m : MachineData} (hpre : Pre m) {b i : Nat} {st : MachineState} (hH : AtFN k m b i st) :
    FirstNonce.Pre st.data := by
  have hkd := hH.fix.kept
  have hge := hH.ge
  have hlt := hH.lt
  have hX : 16 * (b - sOf m) ≤ 16 * (eOf m - sOf m) := by omega
  have hT : FirstNonce.TOf st.data = G m := by
    unfold FirstNonce.TOf
    rw [hH.regs.rsp, BitVec.add_sub_cancel]
  have htp : FirstNonce.tplOf st.data = tplOf m := hH.rdi
  have k0 := hpre.kNw
  unfold NoWrap at k0
  have hf := hH.prog.frame
  refine ⟨by rw [htp]; exact hpre.tMap.of_kept hkd, by rw [htp]; exact hpre.tNw,
    by unfold FirstNonce.atOf; rw [hH.rsi]; exact hpre.at25, ?_, by rw [hT]; exact (hpre.kMap.mono (by decide)).of_kept hkd,
    by rw [hT]; exact hpre.kNw.mono (by decide), hH.fix.df.trans hpre.df,
    by rw [htp, hT]; exact Apart.mono (Apart.symm hpre.kt) (Nat.le_refl _) (by decide),
    hpre.rcAt.of_sameOutside hf fun j hj => outside hpre hX hpre.kRc hpre.oRc hpre.rcNw j
      (by rw [X86.Pilot.KeccakF.rcBytes_length] at hj; exact hj), hpre.rcNw,
    hpre.m0At.of_sameOutside hf fun j hj => outside hpre hX hpre.kM0 hpre.oM0 hpre.m0Nw j
      (by rw [mask_len1] at hj; exact hj), hpre.m0Nw, hpre.m0Al,
    hpre.m1At.of_sameOutside hf fun j hj => outside hpre hX hpre.kM1 hpre.oM1 hpre.m1Nw j
      (by rw [mask_len7] at hj; exact hj), hpre.m1Nw, hpre.m1Al,
    by rw [hT]; exact Apart.mono hpre.kRc (by decide) (Nat.le_refl _),
    by rw [hT]; exact Apart.mono hpre.kM0 (by decide) (Nat.le_refl _),
    by rw [hT]; exact Apart.mono hpre.kM1 (by decide) (Nat.le_refl _), hpre.rcM0, hpre.rcM1, hpre.m0M1⟩
  rw [hH.regs.rsp, toNat_add_ofNat _ _ (by omega)]
  omega

/-- **Back from `first_nonce`**: RAX whether index `i`'s batch finds a nonce. -/
theorem a56_of {k : Nat} {m : MachineData} (hpre : Pre m) {b i : Nat} {st1 st2 : MachineState}
    (hH : AtFN k m b i st1) (hpc2 : st2.pc = Host.addrOf (k + 56)) (hsp2 : rspOf st2.data = rspOf st1.data + 8#64)
    (hQ : FirstNonce.Post st1.data st2.data) : A56 k m b i st2 := by
  have hkd := hH.fix.kept
  have hge := hH.ge
  have hlt := hH.lt
  have hX : 16 * (b - sOf m) ≤ 16 * (eOf m - sOf m) := by omega
  have hT : FirstNonce.TOf st1.data = G m := by
    unfold FirstNonce.TOf
    rw [hH.regs.rsp, BitVec.add_sub_cancel]
  obtain ⟨hres, hfC, hsvC⟩ := hQ
  rw [hT] at hfC
  have hst : FirstNonce.tplState st1.data = lanesAt m.dmem (tplOf m) := by
    unfold FirstNonce.tplState
    rw [show FirstNonce.tplOf st1.data = tplOf m from hH.rdi]
    refine lanesAt_congr fun j hj => hH.prog.frame.word fun i hi => ?_
    have := outside hpre hX hpre.kt hpre.ot hpre.tNw (8 * j + i) (by omega)
    rwa [add_ofNat_add] at this
  have ha : FirstNonce.atOf st1.data = (laneOf m).toNat := by unfold FirstNonce.atOf; rw [hH.rsi]
  have hmk : FirstNonce.maskOf st1.data = maskOf m := hH.r8
  have hs : FirstNonce.sOf st1.data = (startOf m i).toNat := by unfold FirstNonce.sOf; rw [hH.rdx]
  have he : FirstNonce.eOf st1.data = (endOf m i).toNat := by unfold FirstNonce.eOf; rw [hH.rcx]
  rw [hst, ha, hmk, hs, he] at hres
  have hcs : ∀ q, calleeSaved q = true → st2.data.regs.get64 q = st1.data.regs.get64 q := hsvC.1
  have hf : SameOutside st1.data.dmem st2.data.dmem (InRange (G m + BitVec.ofNat 64 0) 2832) := by
    rw [BitVec.add_zero]; exact hfC
  refine ⟨hpc2, hge, hlt, hH.lo, hH.hi, hH.none, ?_, (hcs .r15 rfl).trans hH.r15, (hcs .r12 rfl).trans hH.r12,
    ⟨(hcs .r14 rfl).trans hH.regs.r14, (hcs .rbx rfl).trans hH.regs.rbx, (hcs .rbp rfl).trans hH.regs.rbp,
      hsp2.trans (by rw [hH.regs.rsp, BitVec.add_assoc]; rfl)⟩,
    fix_of hpre hH.fix (by decide) hf hsvC.2.1 hsvC.2.2, prog_of hpre hH.prog (by omega) (by decide) (by decide) hf⟩
  rcases hres with ⟨h1, g, -, hg1, hg2, hg3, -⟩ | ⟨h0, hn⟩
  · exact .inl ⟨h1, g, hg1, hg2, hg3⟩
  · exact .inr ⟨h0, fun ⟨g, hg1, hg2, hg3⟩ => hn g hg1 hg2 hg3⟩

omit [XHostV] in
theorem flag_eq (c : Bool) : BinOp.apply .merge .W8 (BitVec.ofNat 64 0) (if c then BitVec.ofNat 64 1 else
    BitVec.ofNat 64 0) = if c then 1 else 0 := by
  cases c <;> decide

open Classical in
/-- **Back from `first_nonce`**: the accumulator updated; the next index, or the slot written and the next block or
the return. -/
theorem postFN {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {b i : Nat} (st : MachineState)
    (hH : A56 k m b i st) :
    Eventually (stepX) (fun st' => Ret m st' ∨ OHead k m (b + 1) st' ∨ IHead k m b (i + 1) st') st := by
  have hge := hH.ge
  have hlt := hH.lt
  have hlo := hH.lo
  have hhi := hH.hi
  have hkd := hH.fix.kept
  obtain ⟨hom, hon, hko, -⟩ := outEnv hpre hge hlt
  let E := Env.ofMachine st.data [(G m, 2936), (outAt m b, 16)] (fun _ => 0) 0
  have hwf : E.WF := by
    refine Env.wf_of ?_ (by simp [E, hko])
    exact ⟨⟨hpre.kMap.of_kept hkd, hpre.kNw⟩, ⟨hom.of_kept hkd, hon⟩, trivial⟩
  have hm : Match E SP st.data := by
    have h0 : Match E (init [2936, 16] [(.rsp, .ptr 0 2840)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hH.regs.rsp.trans (eval_ptr rfl 2840).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlias ?_
    show BinOp.apply .add .W64 (E.load 0 2864 8) (BinOp.apply .shl .W64 (st.data.regs.get64 .r14) (BitVec.ofNat 64 4)) =
      E.base 1 + BitVec.ofInt 64 0
    rw [load_eq (r := 0) rfl (hpre.kMap.of_kept hkd) (by decide), hH.fix.s64, hH.regs.r14,
      Env.base_eq (b := outAt m b) (n := 16) rfl]
    unfold outAt
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofInt, Nat.shiftLeft_eq,
      Width.bits]
    omega
  have hhit : hitS.eval E = decide (predOf m i) := by
    show CmpOp.apply .eq .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 1) = _
    simp only [CmpOp.apply, low_W64]
    rcases hH.rax with ⟨h1, hp1⟩ | ⟨h0, hp0⟩
    · rw [h1, decide_eq_true hp1]; rfl
    · rw [h0, decide_eq_false hp0]; rfl
  have hflag : flagS.eval E = if predOf m i then 1 else 0 := by
    show BinOp.apply .merge .W8 (BitVec.ofNat 64 0) (if hitS.eval E then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = _
    rw [hhit, flag_eq]
    simp only [decide_eq_true_eq]
  have hidx : idxS.eval E = if predOf m i then BitVec.ofNat 64 i else st.data.regs.get64 .r13 := by
    show (if hitS.eval E then st.data.regs.get64 .r15 else st.data.regs.get64 .r13) = _
    rw [hhit, hH.r15]
    simp only [decide_eq_true_eq]
  have hhi64 : (hiOf m b).toNat < 2 ^ 64 := (hiOf m b).isLt
  have hlast : (SBool.not (SBool.cmp .eq .W64 (.reg .r12) (.bin .add .W64 (.reg .r15) (.lit 1)))).eval E =
      !decide (i + 1 = (hiOf m b).toNat) := by
    show (!(CmpOp.apply .eq .W64 (st.data.regs.get64 .r12) (BinOp.apply .add .W64 (st.data.regs.get64 .r15)
      (BitVec.ofNat 64 1)))) = _
    rw [hH.r12, hH.r15]
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
    rw [Bool.beq_comm, bv_beq_ofNat (by omega)]
  have hnx := next_eval (R' := [(outAt m b, 16)]) (ret := 0) hpre hH.fix hH.regs.r14 hlt
  have hok := wR_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨hrg0, hm0⟩, hn1⟩, ho1⟩, hx2⟩, ho2⟩ := hok
  -- The slot when the block ends at `i + 1`.
  have slot : ∀ {S : SState} {st' : MachineState}, Match E S st'.data → outOk S flagS idxS = true →
      i + 1 = (hiOf m b).toNat →
      SameOutside st.data.dmem st'.data.dmem (InRange (outAt m b) 16) ∧ Prog m st'.data.dmem (b + 1) := by
    intro S st' hm' ho hend
    simp only [outOk, Bool.and_eq_true, beq_iff_eq] at ho
    obtain ⟨⟨⟨h0, h8⟩, hww⟩, hr⟩ := ho
    have hf : SameOutside st.data.dmem st'.data.dmem (InRange (outAt m b) 16) := by
      have h := hm'.sameOutside_range hwf hww (r := 1) (sz := 16) (lo := 0) (hi := 16) rfl hon (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hw0 : word st'.data.dmem (outAt m b) = if predOf m i then 1 else 0 := by
      have := hm'.word hwf (r := 1) (sz := 16) hr rfl (o := 0) (by decide)
      rw [BitVec.add_zero] at this
      rw [this, h0, hflag]
    have hw8 : word st'.data.dmem (outAt m b + BitVec.ofNat 64 8) =
        if predOf m i then BitVec.ofNat 64 i else st.data.regs.get64 .r13 := by
      rw [hm'.word hwf (r := 1) (sz := 16) hr rfl (o := 8) (by decide), h8, hidx]
    refine ⟨hf, prog_next hpre hH.prog hge hlt hf ?_⟩
    by_cases hpi : predOf m i
    · refine .inl ⟨by rw [hw0]; simp only [hpi, ↓reduceIte], i, ⟨⟨hlo, hhi, hpi⟩, hH.none⟩,
        by rw [hw8]; simp only [hpi, ↓reduceIte]⟩
    · refine .inr ⟨by rw [hw0]; simp only [hpi, ↓reduceIte], fun ⟨j, hj1, hj2, hj3⟩ => ?_⟩
      rcases Nat.lt_or_ge j i with h | h
      · exact hH.none j hj1 h hj3
      · obtain rfl : j = i := by omega
        exact hpi hj3
  refine walk_then hp wR hwf (by walk_ret) hH.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inr ?_)),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inl ?_)), fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · -- The next index.
    have hne : i + 1 ≠ (hiOf m b).toNat := by have h : _ = true := hc.1; rw [hlast] at h; simpa using h
    simp only [regsAre, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hrg0
    obtain ⟨hax, h13, h15, h12, h14, hbx, hbp, hsp⟩ := hrg0
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hm0
    refine ⟨hpc', hge, hlt, by omega, by omega, ?_, (hm'.regs .r12 _ h12).trans hH.r12, ?_,
      ⟨(hm'.regs .r14 _ h14).trans hH.regs.r14, (hm'.regs .rbx _ hbx).trans hH.regs.rbx,
        (hm'.regs .rbp _ hbp).trans hH.regs.rbp, (hm'.regs .rsp _ hsp).trans (eval_ptr rfl 2840)⟩, ?_,
      by rw [hd]; exact hH.prog⟩
    · rw [hm'.regs .r15 _ h15]
      show BinOp.apply .add .W64 (st.data.regs.get64 .r15) (BitVec.ofNat 64 1) = _
      rw [hH.r15]
      simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
    · have hax' := (hm'.regs .rax _ hax).trans hflag
      have h13' := (hm'.regs .r13 _ h13).trans hidx
      by_cases hpi : predOf m i
      · simp only [hpi, ↓reduceIte] at hax' h13'
        exact .inl ⟨hax', i, hlo, by omega, hpi, hH.none, h13'⟩
      · simp only [hpi, ↓reduceIte] at hax'
        refine .inr ⟨hax', fun j hj1 hj2 hj3 => ?_⟩
        rcases Nat.lt_or_ge j i with h | h
        · exact hH.none j hj1 h hj3
        · obtain rfl : j = i := by omega
          exact hpi hj3
    · have hf := hH.fix
      exact ⟨by rw [hd]; exact hf.s48, by rw [hd]; exact hf.s56, by rw [hd]; exact hf.s64, by rw [hd]; exact hf.s72,
        fun p hp => by rw [hd]; exact hf.push p hp, by rw [hd]; exact hf.retS, by rw [hd]; exact hf.kept,
        hm'.df.trans hf.df⟩
  · -- The block done: the next block.
    have hend : i + 1 = (hiOf m b).toNat := by have h : _ = false := hc.2.1; rw [hlast] at h; simpa using h
    have hb1 : b + 1 ≠ eOf m := by have h : _ = true := hc.1; rw [hnx] at h; simpa using h
    obtain ⟨hf, hP⟩ := slot hm' ho1 hend
    simp only [nextOk, regsAre, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hn1
    obtain ⟨h14, hbx, hbp, hsp⟩ := hn1
    refine ⟨hpc', by omega, by omega, ⟨?_, (hm'.regs .rbx _ hbx).trans hH.regs.rbx,
      (hm'.regs .rbp _ hbp).trans hH.regs.rbp, (hm'.regs .rsp _ hsp).trans (eval_ptr rfl 2840)⟩,
      fix_out hpre hH.fix hge hlt hf (hm'.kept hwf) hm'.df, hP⟩
    rw [hm'.regs .r14 _ h14]
    show BinOp.apply .add .W64 (st.data.regs.get64 .r14) (BitVec.ofNat 64 1) = _
    rw [hH.regs.r14]
    simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
  · -- The last block done: the return.
    have hend : i + 1 = (hiOf m b).toNat := by have h : _ = false := hc.2.1; rw [hlast] at h; simpa using h
    have hb1 : b + 1 = eOf m := by have h : _ = false := hc.1; rw [hnx] at h; simpa using h
    obtain ⟨hf, hP⟩ := slot hm' ho2 hend
    obtain ⟨hpcR, hspR, hcs⟩ := exitG hpre hH.fix hm' hx2 hpc'
    have hfx := fix_out hpre hH.fix hge hlt hf (hm'.kept hwf) hm'.df
    exact ⟨hpcR, hspR, fun b' h1 h2 => hP.done b' h1 (by omega), by rw [← hb1]; exact hP.frame, hcs, hfx.kept, hfx.df⟩

/-! ## The contract -/

/-- **The contract**: placed anywhere, the task writes each block's first hit, `block`'s and `first_nonce`'s
contracts hypotheses. -/
theorem spec {k : Nat} (hp : Placed code k)
    (hblk : Spec (Labels.label "_RNvCs6Asrera4wPK_15stable_parallel5block") Block.Pre Block.Post)
    (hfn : Spec (Labels.label "_RNvNtCsdMKr2rK1sPb_9keccak2565lanes11first_nonce") FirstNonce.Pre FirstNonce.Post) :
    Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine Eventually.bind (entry hp hpre) fun st h => ?_
  rcases h with hR | hO
  · exact .done _ hR
  have hW : ∀ b, b < eOf m → (eOf m - b) * 2 ^ 65 = (eOf m - (b + 1)) * 2 ^ 65 + 2 ^ 65 := fun b hb => by
    rw [show eOf m - b = (eOf m - (b + 1)) + 1 by omega, Nat.succ_mul]
  exact Sym.loop (Q := Ret m)
    (fun n st => (∃ b, n = (eOf m - b) * 2 ^ 65 ∧ OHead k m b st) ∨
      (∃ b i, n = (eOf m - b) * 2 ^ 65 - 1 - i ∧ IHead k m b i st))
    (fun _ st hI => by
      rcases hI with ⟨b, hn, hO⟩ | ⟨b, i, hn, hH⟩
      · have hw := hW b hO.lt
        exact Eventually.bind (toBlk hp hpre st hO) fun st2 hB =>
          call_leaf (env := Env.ofMachine st2.data [] (fun _ => 0) 0) (k := k) (i := 27) ⟨hB.pc, hB.ret⟩ hblk
            (blkPre hpre hB) fun st3 hpc3 hsp3 hQ =>
            Eventually.mono (postBlk hp hpre st3 (a27_of hB hpc3 hsp3 hQ)) fun st4 h4 => by
              rcases h4 with hR | hO' | hI'
              · exact .inl hR
              · exact .inr ⟨_, by omega, .inl ⟨b + 1, rfl, hO'⟩⟩
              · have := hI'.hi
                exact .inr ⟨_, by omega, .inr ⟨b, _, rfl, hI'⟩⟩
      · have hw := hW b hH.lt
        have hi64 : i < 2 ^ 64 := Nat.lt_trans hH.hi (BitVec.isLt _)
        exact Eventually.bind (inner hp hpre st hH) fun st2 h2 => by
          rcases h2 with hR | hO' | hI' | hF
          · exact .done _ (.inl hR)
          · exact .done _ (.inr ⟨_, by omega, .inl ⟨b + 1, rfl, hO'⟩⟩)
          · exact .done _ (.inr ⟨_, by omega, .inr ⟨b, i + 1, rfl, hI'⟩⟩)
          · exact call_leaf (env := Env.ofMachine st2.data [] (fun _ => 0) 0) (k := k) (i := 56) ⟨hF.pc, hF.ret⟩ hfn
              (fnPre hpre hF) fun st3 hpc3 hsp3 hQ =>
              Eventually.mono (postFN hp hpre st3 (a56_of hpre hF hpc3 hsp3 hQ)) fun st4 h4 => by
                rcases h4 with hR | hO' | hI'
                · exact .inl hR
                · exact .inr ⟨_, by omega, .inl ⟨b + 1, rfl, hO'⟩⟩
                · exact .inr ⟨_, by omega, .inr ⟨b, i + 1, rfl, hI'⟩⟩)
    (.inl ⟨sOf m, rfl, hO⟩)

end

end

end X86.Pilot.GrindTask
