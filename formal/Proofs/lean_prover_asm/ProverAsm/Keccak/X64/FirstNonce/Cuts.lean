module

public import Elf.X64.Sym.Cfg.At2
public import Bridge.ProverAsm.Statement.Keccak.Contracts
public import ProverAsm.Keccak.X64.Norm

/-!
# The cuts of `first_nonce` of the `x86v3clmul` tier

`keccak256_x86v3clmul::lanes::first_nonce` (`Bridge.ProverX64V3Clmul.Code.Keccak.LanesFirstNonce`)
splats the template's 25 lanes into its 32-aligned frame, then scans the nonces four at a time: a
batch (`.LLanesFirstNonce_4`, directive 73) copies the template, XORs the four nonces into lane
`at`, runs 22 rounds of the 4-way Keccak-f two a turn (`.LLanesFirstNonce_5`, directive 183, the
second round from directive 376), then round 22 and the first row of round 23 (from directive 626),
and tests lane 3 of each state against the mask (`.LLanesFirstNonce_7`, directive 890).

The tables and the template are read-only regions (`Cut.ro`), which may share bytes: the contract
places them apart from the stack only.

The regions: the pushes and the return address (0), the template (1), the tables of
`firstNonceTables` at their labels (2 to 6: the round constants, `.LCPI202_0` to `.LCPI202_3`), the
32-aligned frame (7, ghost 23), new after the prologue. The ghosts: the template's lanes
`tG i`, the batch's first nonce `firstG`, R9 `r9G`, lane `i` of state `l` `laneG i l`, column
`x`'s parity of state `l` `parG x l`, the test's count `rdiG` and tested lanes `testG l`.
-/

namespace ProverAsm.Keccak.X64.FirstNonce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Statement.Keccak

@[expose] public section

/-! ## Ghosts -/

/-- Lane `i` of the template. -/
def tG (i : Nat) : Nat := 30 + i
/-- The batch's first nonce. -/
def firstG : Nat := 60
/-- The address of lane `at` of the batch's state: R9. -/
def r9G : Nat := 61
/-- The count of lanes left to test, times 8: RDI at the test's loop. -/
def rdiG : Nat := 62
/-- Lane 3 of state `l` after the last round, which the test reads. -/
def testG (l : Nat) : Nat := 70 + l
/-- Lane `i` of state `l`. -/
def laneG (i l : Nat) : Nat := 100 + 4 * i + l
/-- Column `x`'s parity of state `l`. -/
def parG (x l : Nat) : Nat := 200 + 4 * x + l

/-! ## The tables and the prologue -/

/-- The little-endian number of bytes. -/
def leWord (bs : List UInt8) : Nat := (bs.zipIdx.map fun (b, i) => b.toNat * 256 ^ i).sum

/-- A table's words, at region `r`. -/
def tableWords (r : Nat) (bs : List UInt8) : List Write :=
  (List.range (bs.length / 8)).map fun k => ⟨r, 8 * k, 8, .lit (leWord ((bs.drop (8 * k)).take 8))⟩

/-- The tables' regions: each table's label and byte count. -/
def labs : List (Label × Nat) := firstNonceTables.map fun t => (t.1, t.2.length)

/-- The tables' words, table `j` region `2 + j`. -/
def lw : List Write := (firstNonceTables.zipIdx.map fun (t, j) => tableWords (2 + j) t.2).flatten

/-- The read-only regions: the template and the tables. -/
def roR : List Nat := [1, 2, 3, 4, 5, 6]

/-- The entry: the three pushes below the return address (region 0), the template (region 1), the
tables. -/
def entry : Cut2 := Cut2.entry 24 [(5, 200)] labs lw (ro := roR)

/-- The return address and the pushed RBP, R14 and RBX. -/
def pushWords : List Write :=
  [⟨0, 24, 8, .var 16⟩, ⟨0, 16, 8, .var 7⟩, ⟨0, 8, 8, .var 14⟩, ⟨0, 0, 8, .var 1⟩]

/-- The regions after the prologue: the entry's and the aligned frame (ghost 23). -/
def rsM : List (Nat × Nat) := entry.rs ++ [(23, 2624)]

/-- The frame and the tables read with an aligned move are 32-aligned. -/
def boundsM : List (Sym × Nat) := [alignFact 7 32, alignFact 3 32, alignFact 4 32, alignFact 5 32]

/-- The ranges the function writes: the pushes and the aligned frame. -/
def dirtyM : List (Nat × Nat × Nat) := [(0, 0, 24), (7, 0, 2624)]

/-- After the prologue (directive 7): RSP the aligned frame's base, RBP the pushed RBP's slot. -/
def frameC : Cut2 where
  i := 7
  rs := rsM
  regs := allRegs.map fun r => (r, if r == .rsp then .ptr 7 0 else if r == .rbp then .ptr 0 16
    else if r == .rdi then .ptr 1 0 else .var r.idx)
  words := pushWords ++ lw
  bounds := boundsM
  dirty := [(0, 0, 24)]
  labels := entry.labels
  ro := roR

/-! ## The batches -/

/-- The four words of a 32-byte slot of the frame, each `v`. -/
def splat (o : Nat) (v : Sym) : List Write := (List.range 4).map fun j => ⟨7, o + 8 * j, 8, v⟩

/-- Where the template's lanes are splatted in the frame: the lane and its slot. -/
def splatSlots : List (Nat × Nat) :=
  [(0, 2496), (1, 2464), (2, 2432), (3, 2400), (4, 2368), (6, 2336), (8, 2304), (10, 2272),
    (12, 2240), (14, 2208), (22, 2176), (5, 2112), (7, 2080), (9, 2048), (11, 2016), (13, 1984),
    (15, 1952), (16, 1920), (17, 1888), (18, 1856), (19, 1824), (20, 1792), (21, 1760), (23, 1728),
    (24, 1696)]

/-- The vector registers that hold a template lane at the batch's head. -/
def splatRegs : List (Nat × RegMm) :=
  [(5, .mm6), (7, .mm8), (9, .mm10), (11, .mm12), (13, .mm14), (15, .mm15), (16, .mm0), (17, .mm1),
    (18, .mm2), (19, .mm3), (20, .mm4), (21, .mm5), (23, .mm7), (24, .mm9)]

/-- Round constant 22, splatted at 2144. -/
def rc22 : Nat := (LeanVM.Parameters.keccakRC.getD 22 0).toNat

/-- What every cut after the splat knows of memory: the pushes, the tables, the splatted
lanes, round constant 22. -/
def outerWords : List Write :=
  pushWords ++ lw ++
    (splatSlots.map fun p => splat p.2 (.var (tG p.1))).flatten ++ splat 2144 (.lit rc22)

/-- The registers every cut of the main layout knows: RSP, RBP, RAX `0`, RBX `4`, the stop (RCX),
the first nonce (RDX), the mask (R8), R9, the zeros' slot (R10), the round constants (R11), R12,
R13, R14 `u64::MAX`, R15. -/
def outerRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 7 0), (.rbp, .ptr 0 16), (.rax, .lit 0), (.rbx, .lit 4), (.rcx, .var 2),
    (.rdx, .var firstG), (.r8, .var 8), (.r9, .var r9G), (.r10, .ptr 7 2592),
    (.r11, .label rcLabel), (.r12, .var 12), (.r13, .var 13), (.r14, .lit 18446744073709551615),
    (.r15, .var 15)]

/-- A cut of the main layout at directive `i`, with its registers, vector registers and the words
beyond `outerWords`. -/
def mkCut (i : Nat) (regs : List (Reg64 × Sym)) (vregs : List (RegMm × List Sym))
    (words : List Write) (aliases : List (Sym × Nat × Int) := []) : Cut2 where
  i := i
  rs := rsM
  regs := regs
  vregs := vregs
  words := outerWords ++ words
  bounds := boundsM
  aliases := aliases
  dirty := dirtyM
  labels := entry.labels
  ro := roR

/-- **The batch's head**, lane `at` the `p`th: R9 is lane `p`'s slot of the state's copy. -/
def batch (p : Nat) : Cut2 :=
  mkCut 73 outerRegs
    ((.mm11, (List.range 4).map fun j => .lit j) ::
      splatRegs.map fun q => (q.2, List.replicate 4 (.var (tG q.1)))) []
    [(.var r9G, 7, 896 + 32 * p)]

/-! ## The rounds -/

/-- Where four lanes are: a vector register or a 32-byte slot of the frame. -/
inductive VLoc where
  | v (r : RegMm)
  | s (o : Nat)
  deriving DecidableEq, Repr

/-- The cut of the rounds at directive `i` with the counter RSI at `ctr`: lane `i` of the four
states at each of its locations `L`, column `x`'s parities in `P[x]`. -/
def roundCut (i : Nat) (L : List (VLoc × Nat)) (P : List RegMm) (ctr : Nat) : Cut2 :=
  mkCut i ((.rsi, .lit ctr) :: outerRegs)
    ((L.filterMap fun q => match q.1 with
        | .v r => some (r, (List.range 4).map fun l => .var (laneG q.2 l))
        | .s _ => none) ++
      P.zipIdx.map fun q => (q.1, (List.range 4).map fun l => .var (parG q.2 l)))
    (L.flatMap fun q => match q.1 with
      | .s o => (List.range 4).map fun l => ⟨7, o + 8 * l, 8, .var (laneG q.2 l)⟩
      | .v _ => [])

/-- Where the lanes are at the rounds' loop head (`.LLanesFirstNonce_5`, directive 183). -/
def headLoc : List (VLoc × Nat) :=
  [(.v .mm12, 0), (.s 384, 1), (.s 512, 2), (.s 64, 3), (.s 416, 4), (.s 288, 5), (.v .mm15, 6),
    (.s 320, 7), (.s 352, 8), (.s 32, 9), (.s 0, 10), (.s 96, 11), (.s 256, 12), (.s 448, 13),
    (.s 672, 14), (.s 704, 15), (.s 160, 16), (.s 480, 17), (.s 224, 18), (.s 192, 19),
    (.s 128, 20), (.v .mm5, 21), (.v .mm2, 22), (.s 640, 23), (.v .mm4, 24)]

/-- The registers of the column parities at the rounds' loop head. -/
def headPar : List RegMm := [.mm11, .mm1, .mm6, .mm0, .mm9]

/-- Where the lanes are at the second round's start (directive 376). -/
def midLoc : List (VLoc × Nat) :=
  [(.s 576, 0), (.s 224, 1), (.s 736, 2), (.s 608, 3), (.s 256, 4), (.s 160, 5), (.s 64, 6),
    (.s 0, 7), (.s 768, 8), (.s 32, 9), (.v .mm11, 10), (.s 320, 10), (.s 128, 11), (.s 384, 12),
    (.s 192, 13), (.v .mm15, 14), (.s 864, 14), (.v .mm10, 15), (.s 640, 15), (.v .mm7, 16),
    (.s 288, 16), (.v .mm13, 17), (.s 480, 17), (.s 416, 18), (.s 96, 19), (.v .mm14, 20),
    (.s 448, 20), (.v .mm8, 21), (.s 704, 21), (.v .mm4, 22), (.s 352, 22), (.v .mm9, 23),
    (.s 672, 23), (.v .mm12, 24)]

/-- The rounds' loop head in turn `k < 11`, RSI `8 + 16 k`. -/
def head (k : Nat) : Cut2 := roundCut 183 headLoc headPar (8 + 16 * k)

/-- The second round's start in turn `k`. -/
def mid (k : Nat) : Cut2 := roundCut 376 midLoc [] (8 + 16 * k)

/-- The rounds' end (directive 626), after 22 rounds: as a head, RSI 184. -/
def post : Cut2 := roundCut 626 headLoc headPar 184

/-- A location's four lanes in a leaf. -/
def locLanes (S : SState) : VLoc → List Sym
  | .v r => (List.range 4).map fun l => vlaneAt ((S.vreg r).getD []) l
  | .s o => (List.range 4).map fun l => loadSym (S.mem ++ S.known) 7 (o + 8 * l) 8

/-- The substitution to a round cut whose lanes are at `L` and parities in `P`: each ghost its
(first) location's lane in the leaf. -/
def sigmaOf (S : SState) (L : List (VLoc × Nat)) (P : List RegMm) : List (Nat × Sym) :=
  ((List.range 25).flatMap fun i =>
      let loc := ((L.find? (·.2 == i)).map (·.1)).getD (.v .mm0)
      (List.range 4).map fun l => (laneG i l, (locLanes S loc).getD l (.lit 0))) ++
    P.zipIdx.flatMap fun q => (List.range 4).map fun l => (parG q.2 l, (locLanes S (.v q.1)).getD l (.lit 0))

/-! ## The test -/

/-- The test's loop (`.LLanesFirstNonce_7`, directive 890) at lane `j`: RSI `j`, RDI the count
left, the four tested lanes at 2560. -/
def test (j : Nat) : Cut2 :=
  mkCut 890 ((.rsi, .lit j) :: (.rdi, .var rdiG) :: outerRegs) []
    ((List.range 4).map fun l => ⟨7, 2560 + 8 * l, 8, .var (testG l)⟩)

/-- The substitution from the rounds' end to the test: the count and the tested lanes. -/
def σT (S : SState) : List (Nat × Sym) :=
  (rdiG, (S.reg .rdi).getD (.lit 0)) :: (List.range 4).map fun l => (testG l, loadSym S.mem 7 (2560 + 8 * l) 8)

/-- Where the walks stop. -/
def cuts : List Nat := [73, 183, 376, 626, 890]

/-! ## The edges' substitutions -/

/-- The entry to the prologue's end: the aligned frame's base, as the walk computes it. -/
def σf : List (Nat × Sym) :=
  [(23, .bin .sub .W64 (.bin .and .W64 (.ptr 0 0) (.lit 18446744073709551584)) (.lit 2624))]

/-- The prologue's end to the first batch: the template's lanes, the first nonce, R9. -/
def σB (S : SState) : List (Nat × Sym) :=
  ((List.range 25).map fun i => (tG i, .load 1 (8 * i) 8)) ++
    [(firstG, .var 3), (r9G, (S.reg .r9).getD (.lit 0))]

/-- The test to its next lane: the count. -/
def σN (S : SState) : List (Nat × Sym) := [(rdiG, (S.reg .rdi).getD (.lit 0))]

/-- The test to the next batch: its first nonce. -/
def σX (S : SState) : List (Nat × Sym) := [(firstG, (S.reg .rdx).getD (.lit 0))]

end

end ProverAsm.Keccak.X64.FirstNonce
