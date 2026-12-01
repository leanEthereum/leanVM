module

public import X86.Sym.Facts
public import X86.Spec.Word
public import X86.Spec.Frame
public import X86.Code.F.Merkle_paths_ccc77754
public meta import X86.Code.F.Merkle_paths_ccc77754
public meta import X86.Sym

/-!
# Pilot: `verifier::transcript::Transcript::merkle_paths`

`merkle_paths(&mut self, block_length, queries, leaf_words)` (`crates/verifier/src/transcript.rs`, `log2_strict` in
`crates/verifier/src/multilinear.rs`): the next phase's paths, their shapes and positions checked. LTO passes the
result's address in RDI, `self` in RSI, `block_length` in RDX, `queries` in RCX and R8, `leaf_words` in R9. The result
is `Result<&[MerklePath], VerifierError>`: its tag at 0, the slice at 8 and 16, or the error's discriminant at 8.
`self` holds `&proof` at 328 and the opening offset at 344; `proof.merkle_openings` is at 24 (pointer 32, length 40),
each opening a `Vec<MerklePath>` of 24 bytes, a path 56 bytes (its leaf's length at 16, its siblings' length at 40,
its leaf index at 48). Walks: the entry to the opening's read (owned only when the offset is in range), the read to the
shape loop, its head and its element, the position loop's head and element; every exit runs the shared tail.
-/

namespace X86.Pilot.MerklePaths

open X86.Sym X86.Code.F.Merkle_paths_ccc77754

@[expose] public section

/-- At the entry: the pushes and the return address (region 0, from RSP - 24), the result (1), `self`'s words from 328
(2), `proof.merkle_openings`' pointer and length (3, from `proof + 32`). -/
def SA : SState := (init [32, 24, 24, 16] [(.rsp, .ptr 0 24), (.rdi, .ptr 1 0), (.rsi, .ptr 2 (-328))]).withAlias
  (.load 2 0 8) 3 (-32)
/-- The opening's address, `openings + 24 offset`. -/
def vecS : Sym := .bin .add .W64 (.load 2 0 8) (.bin .mul .W64 (.bin .add .W64 (.reg .rbx) (.bin .mul .W64 (.reg .rbx)
  (.lit 2))) (.lit 8))
/-- At the opening's read: the frame, `self`'s words (1), the openings' pointer (2), the opening (3). -/
def SB : SState := ((init [32, 24, 16, 24] [(.rsp, .ptr 0 0), (.rsi, .ptr 1 (-328))]).withAlias (.reg .r14) 2 (-32)).withAlias
  vecS 3 0
/-- At a loop's head: the frame, the result. -/
def SH : SState := init [32, 24] [(.rsp, .ptr 0 0), (.rdi, .ptr 1 0), (.rax, .lit 1), (.r10, .lit 8)]
/-- At a path's shape: the path (region 2). -/
def SE : SState := (init [32, 24, 48] [(.rsp, .ptr 0 0), (.rdi, .ptr 1 0), (.rax, .lit 1), (.r10, .lit 8)]).withAlias
  (.reg .r14) 2 0
/-- At a path's position: the path (2), the query (3). -/
def SQ : SState := ((init [32, 24, 56, 8] [(.rsp, .ptr 0 0), (.rdi, .ptr 1 0), (.rax, .lit 1), (.r10, .lit 8)]).withAlias
  (.reg .rbx) 2 0).withAlias (.bin .add .W64 (.reg .rcx) (.reg .r11)) 3 0

sym_walk wA := run code jumps [12] 0 SA
sym_walk wB := run code jumps [21] 12 SB
sym_walk wH := run code jumps [24, 48] 21 SH
sym_walk wE := run code jumps [21] 24 SE
sym_walk wP := run code jumps [53] 48 SH
sym_walk wQ := run code jumps [48] 53 SQ

def kept3 : List Reg64 := [.rbp, .r12, .r13]

/-- An exit through the pops: the pushed registers back, RSP above the return address, the result's words. -/
def exitOk (S : SState) (w0 w8 : Sym) : Bool :=
  S.reg .rsp == some (.ptr 0 32) && S.reg .rbx == some (.load 0 0 8) && S.reg .r14 == some (.load 0 8 8) &&
    S.reg .r15 == some (.load 0 16 8) && kept3.all (fun q => S.reg q == some (.reg q)) &&
    loadSym S.mem 1 0 8 == w0 && loadSym S.mem 1 8 8 == w8

/-- A loop walk keeps a loop point's registers. -/
def keepOk (S : SState) : Bool :=
  S.reg .rax == some (.lit 1) && S.reg .r10 == some (.lit 8) && S.reg .rcx == some (.reg .rcx) &&
    S.reg .rdx == some (.reg .rdx) && S.reg .rdi == some (.ptr 1 0) && S.reg .r8 == some (.reg .r8) &&
    kept3.all (fun q => S.reg q == some (.reg q))

/-- The registers `rs` as they were. -/
def regsKept (S : SState) (rs : List Reg64) : Bool := rs.all fun q => S.reg q == some (.reg q)

theorem wA_ok : (wA.S0.reg .rsp == some (.ptr 0 32) && csOk wA.S0 && loadSym wA.S0.mem 1 0 8 == .lit 1 &&
    loadSym wA.S0.mem 1 8 8 == .lit 1 && writesWithin wA.S0 [(1, 0, 16)] && wA.S0.regions == [32, 24, 24, 16] &&
    wA.S1.reg .rsp == some (.ptr 0 32) && csOk wA.S1 && loadSym wA.S1.mem 1 0 8 == .lit 1 &&
    loadSym wA.S1.mem 1 8 8 == .lit 4 && loadSym wA.S1.mem 1 16 8 == .lit 0 &&
    writesWithin wA.S1 [(1, 0, 24), (0, 0, 24)] && wA.S1.regions == [32, 24, 24, 16] &&
    wA.S2.reg .rax == some (.lit 1) && wA.S2.reg .r10 == some (.lit 8) && wA.S2.reg .rcx == some (.reg .rcx) &&
    wA.S2.reg .rdx == some (.reg .rdx) && wA.S2.reg .rsi == some (.ptr 2 (-328)) &&
    wA.S2.reg .rdi == some (.ptr 1 0) && wA.S2.reg .r8 == some (.reg .r8) && wA.S2.reg .r9 == some (.reg .r9) &&
    wA.S2.reg .rbx == some (.load 2 16 8) && wA.S2.reg .r14 == some (.load 2 0 8) &&
    wA.S2.reg .rsp == some (.ptr 0 0) && kept3.all (fun q => wA.S2.reg q == some (.reg q)) &&
    loadSym wA.S2.mem 0 0 8 == .reg .rbx && loadSym wA.S2.mem 0 8 8 == .reg .r14 &&
    loadSym wA.S2.mem 0 16 8 == .reg .r15 && writesWithin wA.S2 [(0, 0, 24)] &&
    wA.S2.regions == [32, 24, 24, 16]) = true := by decide +kernel

theorem wB_ok : (wB.S0.reg .rax == some (.reg .rax) && wB.S0.reg .r10 == some (.reg .r10) &&
    wB.S0.reg .rcx == some (.reg .rcx) && wB.S0.reg .rdx == some (.load 3 8 8) &&
    wB.S0.reg .rsi == some (.bin .mul .W64 (.load 3 16 8) (.lit 56)) && wB.S0.reg .rdi == some (.reg .rdi) &&
    wB.S0.reg .rbx == some (.load 3 16 8) && wB.S0.reg .r8 == some (.reg .r8) && wB.S0.reg .r9 == some (.reg .r9) &&
    wB.S0.reg .r11 == some (.un .tzcnt .W64 (.reg .rdx)) && wB.S0.reg .r14 == some (.load 3 8 8) &&
    wB.S0.reg .rsp == some (.ptr 0 0) && kept3.all (fun q => wB.S0.reg q == some (.reg q)) &&
    loadSym wB.S0.mem 1 16 8 == .bin .add .W64 (.reg .rbx) (.lit 1) && writesWithin wB.S0 [(1, 16, 24)] &&
    wB.S0.regions == [32, 24, 16, 24]) = true := by decide +kernel

theorem wH_ok : (exitOk wH.S0 (.lit 1) (.lit 6) && writesWithin wH.S0 [(1, 0, 16)] && wH.S0.regions == [32, 24] &&
    wH.S1.reg .rsi == some (.bin .mul .W64 (.reg .r8) (.lit 8)) && wH.S1.reg .rbx == some (.reg .rdx) &&
    wH.S1.reg .r9 == some (.bin .mul .W64 (.reg .rbx) (.lit 56)) && wH.S1.reg .r11 == some (.lit 0) &&
    wH.S1.reg .rsp == some (.ptr 0 0) && wH.S1.mem == [] &&
    wH.S2.reg .rsp == some (.ptr 0 0) && wH.S2.mem == []) = true := by decide +kernel

theorem wE_ok : (exitOk wE.S0 (.lit 1) (.lit 5) && writesWithin wE.S0 [(1, 0, 16)] && wE.S0.regions == [32, 24, 48] &&
    wE.S1.reg .rsi == some (.bin .add .W64 (.lit 18446744073709551560) (.reg .rsi)) &&
    wE.S1.reg .r14 == some (.bin .add .W64 (.reg .r14) (.lit 56)) && wE.S1.reg .rsp == some (.ptr 0 0) &&
    wE.S1.mem == [] &&
    exitOk wE.S2 (.lit 1) (.lit 5) && writesWithin wE.S2 [(1, 0, 16)] && wE.S2.regions == [32, 24, 48]) = true := by
  decide +kernel

theorem wP_ok : (exitOk wP.S0 (.lit 0) (.reg .rdx) && loadSym wP.S0.mem 1 16 8 == .reg .r8 &&
    writesWithin wP.S0 [(1, 0, 24)] && wP.S0.regions == [32, 24] &&
    wP.S2.reg .rsp == some (.ptr 0 0) && wP.S2.mem == []) = true := by decide +kernel

theorem wQ_ok : (wQ.S0.reg .rbx == some (.bin .add .W64 (.lit 56) (.reg .rbx)) &&
    wQ.S0.reg .r9 == some (.bin .add .W64 (.lit 18446744073709551560) (.reg .r9)) &&
    wQ.S0.reg .r11 == some (.bin .add .W64 (.reg .r11) (.lit 8)) && wQ.S0.reg .rsp == some (.ptr 0 0) &&
    wQ.S0.mem == [] &&
    exitOk wQ.S1 (.lit 1) (.lit 6) && writesWithin wQ.S1 [(1, 0, 16)] && wQ.S1.regions == [32, 24, 56, 8]) = true := by
  decide +kernel

/-! ## The model -/

/-- The pushes' slots, below RSP. -/
def F (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 24
def outOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def selfOf (m : MachineData) : BitVec 64 := m.regs.get64 .rsi
def blkOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdx
def qOf (m : MachineData) : BitVec 64 := m.regs.get64 .rcx
def qlOf (m : MachineData) : Nat := (m.regs.get64 .r8).toNat
def lwOf (m : MachineData) : BitVec 64 := m.regs.get64 .r9
def prfOf (m : MachineData) : BitVec 64 := word m.dmem (selfOf m + BitVec.ofNat 64 328)
def offOf (m : MachineData) : BitVec 64 := word m.dmem (selfOf m + BitVec.ofNat 64 344)
def obOf (m : MachineData) : BitVec 64 := word m.dmem (prfOf m + BitVec.ofNat 64 32)
def ocOf (m : MachineData) : BitVec 64 := word m.dmem (prfOf m + BitVec.ofNat 64 40)
/-- The opening at the offset, its paths and their count. -/
def vecOf (m : MachineData) : BitVec 64 := obOf m + BitVec.ofNat 64 (24 * (offOf m).toNat)
def pOf (m : MachineData) : BitVec 64 := word m.dmem (vecOf m + BitVec.ofNat 64 8)
def plOf (m : MachineData) : Nat := (word m.dmem (vecOf m + BitVec.ofNat 64 16)).toNat
/-- `log2_strict`'s result: the trailing zeros. -/
def hOf (m : MachineData) : BitVec 64 := UnOp.apply .tzcnt .W64 (blkOf m)
/-- `is_power_of_two`, as the binary tests it (`block_length` nonzero by the precondition). -/
def pow2 (m : MachineData) : Bool := (blkOf m &&& (blkOf m - 1)) == 0
/-- The offset names an opening. -/
def inr (m : MachineData) : Bool := decide ((offOf m).toNat < (ocOf m).toNat)
/-- Path `j`'s shape: its leaf's and its siblings' lengths. -/
def shapeAt (m : MachineData) (j : Nat) : Bool :=
  word m.dmem (pOf m + BitVec.ofNat 64 (56 * j + 16)) == lwOf m && word m.dmem (pOf m + BitVec.ofNat 64 (56 * j + 40)) == hOf m
/-- Path `j`'s position. -/
def posAt (m : MachineData) (j : Nat) : Bool :=
  word m.dmem (pOf m + BitVec.ofNat 64 (56 * j + 48)) == word m.dmem (qOf m + BitVec.ofNat 64 (8 * j))
def shapeOk (m : MachineData) : Bool := (List.range (plOf m)).all (shapeAt m)
def posOk (m : MachineData) : Bool := plOf m == qlOf m && (List.range (plOf m)).all (posAt m)
/-- The error, if any: `NotPowerOfTwo` 1, `MerkleOpeningMissing` 4, `MerkleOpeningShape` 5, `MerkleOpeningPosition`
6. -/
def errOf (m : MachineData) : Option Nat :=
  if !pow2 m then some 1 else if !inr m then some 4 else if !shapeOk m then some 5 else if !posOk m then some 6 else none

/-- What the opening at the offset must be, when the offset names one: its header and its paths data memory, apart
from the regions the function writes or reads. -/
structure VecOk (m : MachineData) : Prop where
  vMap : Mapped m.dmem (vecOf m) 24
  vNw : NoWrap (vecOf m) 24
  pMap : Mapped m.dmem (pOf m) (56 * plOf m)
  pNw : NoWrap (pOf m) (56 * plOf m)
  kv : Apart (F m) 32 (vecOf m) 24
  sv : Apart (selfOf m + BitVec.ofNat 64 328) 24 (vecOf m) 24
  fv : Apart (prfOf m + BitVec.ofNat 64 32) 16 (vecOf m) 24
  kp : Apart (F m) 32 (pOf m) (56 * plOf m)
  op : Apart (outOf m) 24 (pOf m) (56 * plOf m)
  sp : Apart (selfOf m + BitVec.ofNat 64 328) 24 (pOf m) (56 * plOf m)
  qp : Apart (qOf m) (8 * qlOf m) (pOf m) (56 * plOf m)

/-- The precondition: `block_length` nonzero (LTO dropped `is_power_of_two`'s zero test: the callers' lengths are
powers of two); the frame, the result, `self`'s words, the openings' pointer and length, the queries data memory,
apart, not wrapping; the opening's, when the offset names one. -/
structure Pre (m : MachineData) : Prop where
  b0 : blkOf m ≠ 0
  kLo : 24 ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (F m) 32
  kNw : NoWrap (F m) 32
  oMap : Mapped m.dmem (outOf m) 24
  oNw : NoWrap (outOf m) 24
  sMap : Mapped m.dmem (selfOf m + BitVec.ofNat 64 328) 24
  sNw : NoWrap (selfOf m + BitVec.ofNat 64 328) 24
  fMap : Mapped m.dmem (prfOf m + BitVec.ofNat 64 32) 16
  fNw : NoWrap (prfOf m + BitVec.ofNat 64 32) 16
  qMap : Mapped m.dmem (qOf m) (8 * qlOf m)
  qNw : NoWrap (qOf m) (8 * qlOf m)
  ko : Apart (F m) 32 (outOf m) 24
  ks : Apart (F m) 32 (selfOf m + BitVec.ofNat 64 328) 24
  kf : Apart (F m) 32 (prfOf m + BitVec.ofNat 64 32) 16
  kq : Apart (F m) 32 (qOf m) (8 * qlOf m)
  os : Apart (outOf m) 24 (selfOf m + BitVec.ofNat 64 328) 24
  of : Apart (outOf m) 24 (prfOf m + BitVec.ofNat 64 32) 16
  oq : Apart (outOf m) 24 (qOf m) (8 * qlOf m)
  sf : Apart (selfOf m + BitVec.ofNat 64 328) 24 (prfOf m + BitVec.ofNat 64 32) 16
  sq : Apart (selfOf m + BitVec.ofNat 64 328) 24 (qOf m) (8 * qlOf m)
  vec : inr m = true → VecOk m

/-- The postcondition: the result's words for the outcome (the tag, the paths or the error, the length; `MerkleOpening
Missing` also writes 0 at 16); the offset advanced when the length is a power of two and it names an opening; nothing
else written but the frame; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  word m'.dmem (outOf m) = (if errOf m = none then 0 else 1) ∧
  word m'.dmem (outOf m + BitVec.ofNat 64 8) = (errOf m).elim (pOf m) (BitVec.ofNat 64) ∧
  (errOf m = none → word m'.dmem (outOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (plOf m)) ∧
  (errOf m = some 4 → word m'.dmem (outOf m + BitVec.ofNat 64 16) = 0) ∧
  word m'.dmem (selfOf m + BitVec.ofNat 64 344) = (if pow2 m && inr m then offOf m + 1 else offOf m) ∧
  SameOutside m.dmem m'.dmem (fun p => InRange (outOf m) 24 p ∨ InRange (selfOf m + BitVec.ofNat 64 344) 8 p ∨
    InRange (F m) 24 p) ∧
  Saved m m'

/-- What every loop point keeps. -/
structure Mid (m d : MachineData) : Prop where
  pow : pow2 m = true
  inr : inr m = true
  rax : d.regs.get64 .rax = BitVec.ofNat 64 1
  r10 : d.regs.get64 .r10 = BitVec.ofNat 64 8
  rcx : d.regs.get64 .rcx = qOf m
  rdx : d.regs.get64 .rdx = pOf m
  rdi : d.regs.get64 .rdi = outOf m
  r8 : d.regs.get64 .r8 = m.regs.get64 .r8
  rsp : rspOf d = F m
  sbx : word d.dmem (F m) = m.regs.get64 .rbx
  s14 : word d.dmem (F m + BitVec.ofNat 64 8) = m.regs.get64 .r14
  s15 : word d.dmem (F m + BitVec.ofNat 64 16) = m.regs.get64 .r15
  ret : word d.dmem (F m + BitVec.ofNat 64 24) = word m.dmem (rspOf m)
  cs : ∀ r ∈ kept3, d.regs.get64 r = m.regs.get64 r
  offw : word d.dmem (selfOf m + BitVec.ofNat 64 344) = offOf m + 1
  frame : SameOutside m.dmem d.dmem (fun p => InRange (selfOf m + BitVec.ofNat 64 344) 8 p ∨ InRange (F m) 24 p)
  kept : Kept m.dmem d.dmem
  df : d.df = m.df

section
variable [XHostV]

/-- At the opening's read. -/
structure AtB (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 12)
  pow : pow2 m = true
  inr : inr m = true
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 1
  r10 : st.data.regs.get64 .r10 = BitVec.ofNat 64 8
  rcx : st.data.regs.get64 .rcx = qOf m
  rdx : st.data.regs.get64 .rdx = blkOf m
  rsi : st.data.regs.get64 .rsi = selfOf m
  rdi : st.data.regs.get64 .rdi = outOf m
  r8 : st.data.regs.get64 .r8 = m.regs.get64 .r8
  r9 : st.data.regs.get64 .r9 = lwOf m
  rbx : st.data.regs.get64 .rbx = offOf m
  r14 : st.data.regs.get64 .r14 = prfOf m
  rsp : rspOf st.data = F m
  sbx : word st.data.dmem (F m) = m.regs.get64 .rbx
  s14 : word st.data.dmem (F m + BitVec.ofNat 64 8) = m.regs.get64 .r14
  s15 : word st.data.dmem (F m + BitVec.ofNat 64 16) = m.regs.get64 .r15
  cs : ∀ r ∈ kept3, st.data.regs.get64 r = m.regs.get64 r
  frame : SameOutside m.dmem st.data.dmem (InRange (F m) 24)
  kept : Kept m.dmem st.data.dmem
  df : st.data.df = m.df

/-- In the shape loop at `p` (its head 21, a path's check 24), paths `0..i` checked. -/
structure SAt (k : Nat) (m : MachineData) (p i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + p)
  mid : Mid m st.data
  le : i ≤ plOf m
  ok : ∀ j < i, shapeAt m j = true
  r9 : st.data.regs.get64 .r9 = lwOf m
  r11 : st.data.regs.get64 .r11 = hOf m
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (plOf m)
  rsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 (56 * (plOf m - i))
  r14 : st.data.regs.get64 .r14 = pOf m + BitVec.ofNat 64 (56 * i)

/-- In the position loop at `p` (its head 48, a path's check 53), paths `0..i` checked. -/
structure PAt (k : Nat) (m : MachineData) (p i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + p)
  mid : Mid m st.data
  shape : shapeOk m = true
  eq : plOf m = qlOf m
  le : i ≤ plOf m
  ok : ∀ j < i, posAt m j = true
  rsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 (8 * qlOf m)
  r9 : st.data.regs.get64 .r9 = BitVec.ofNat 64 (56 * (plOf m - i))
  r11 : st.data.regs.get64 .r11 = BitVec.ofNat 64 (8 * i)
  rbx : st.data.regs.get64 .rbx = pOf m + BitVec.ofNat 64 (56 * i)

/-- The return. -/
def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-! ## Helpers -/

omit [XHostV] in
theorem fk_add (m : MachineData) : F m + BitVec.ofNat 64 24 = rspOf m := BitVec.sub_add_cancel _ _

omit [XHostV] in
theorem toNat_bv {x : BitVec 64} {a : Nat} (h : x.toNat = a) : x = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, ← h, Nat.mod_eq_of_lt x.isLt]

omit [XHostV] in
theorem notIn {a b : BitVec 64} {N n n' : Nat} (h : Apart a N b n') (ha : NoWrap a N) (hb : NoWrap b n') {o w j : Nat}
    (hn : n ≤ N) (hw : o + w ≤ n') (hj : j < w) : ¬InRange a n (b + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
  unfold Apart NoWrap at *
  range_omega

omit [XHostV] in
theorem notIn2 {a b : BitVec 64} {N n' : Nat} (h : Apart a N b n') (ha : NoWrap a N) (hb : NoWrap b n') {oa na o w j : Nat}
    (hn : oa + na ≤ N) (hw : o + w ≤ n') (hj : j < w) :
    ¬InRange (a + BitVec.ofNat 64 oa) na (b + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
  unfold Apart NoWrap at *
  range_omega

omit [XHostV] in
theorem notIn0 {a b : BitVec 64} {N n n' : Nat} (h : Apart a N b n') (ha : NoWrap a N) (hb : NoWrap b n') {w j : Nat}
    (hn : n ≤ N) (hj : j < w) (hw : w ≤ n') : ¬InRange a n (b + BitVec.ofNat 64 j) := by
  unfold Apart NoWrap at *
  range_omega

omit [XHostV] in
theorem self344 (m : MachineData) : selfOf m + BitVec.ofNat 64 344 = selfOf m + BitVec.ofNat 64 328 + BitVec.ofNat 64 16 := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

omit [XHostV] in
/-- Words of the paths and the queries keep their values through the loops' writes. -/
theorem rd {m d : MachineData} (hpre : Pre m) (hM : Mid m d) (hv : VecOk m) :
    (∀ o, o + 8 ≤ 56 * plOf m → word d.dmem (pOf m + BitVec.ofNat 64 o) = word m.dmem (pOf m + BitVec.ofNat 64 o)) ∧
    (∀ o, o + 8 ≤ 8 * qlOf m → word d.dmem (qOf m + BitVec.ofNat 64 o) = word m.dmem (qOf m + BitVec.ofNat 64 o)) := by
  refine ⟨fun o ho => hM.frame.word fun j hj => not_or.mpr ⟨?_, notIn hv.kp hpre.kNw hv.pNw (by decide) ho hj⟩,
    fun o ho => hM.frame.word fun j hj => not_or.mpr ⟨?_, notIn hpre.kq hpre.kNw hpre.qNw (by decide) ho hj⟩⟩
  · rw [self344]
    exact notIn2 hv.sp hpre.sNw hv.pNw (by decide) ho hj
  · rw [self344]
    exact notIn2 hpre.sq hpre.sNw hpre.qNw (by decide) ho hj

/-- **An exit of a loop walk**: the return, the result's two words, the offset, the frame, the saved registers. -/
theorem exitL {m d : MachineData} (hpre : Pre m) (hM : Mid m d) {R' : List (BitVec 64 × Nat)} {S : SState}
    {st : MachineState} {w0 w8 : Sym} {hi : Nat}
    (hwf : (Env.ofMachine d ((F m, 32) :: (outOf m, 24) :: R') (fun _ => 0) 0).WF)
    (hm : Match (Env.ofMachine d ((F m, 32) :: (outOf m, 24) :: R') (fun _ => 0) 0) S st.data)
    (hex : exitOk S w0 w8 = true) (hww : writesWithin S [(1, 0, hi)] = true) (hhi : hi ≤ 24)
    (hr1 : S.regions[1]? = some 24)
    (hpc : st.pc = Int64.ofBitVec ((Sym.load 0 24 8).eval (Env.ofMachine d ((F m, 32) :: (outOf m, 24) :: R')
      (fun _ => 0) 0))) :
    st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
    word st.data.dmem (outOf m) = w0.eval (Env.ofMachine d ((F m, 32) :: (outOf m, 24) :: R') (fun _ => 0) 0) ∧
    word st.data.dmem (outOf m + BitVec.ofNat 64 8) =
      w8.eval (Env.ofMachine d ((F m, 32) :: (outOf m, 24) :: R') (fun _ => 0) 0) ∧
    word st.data.dmem (selfOf m + BitVec.ofNat 64 344) = offOf m + 1 ∧
    SameOutside m.dmem st.data.dmem (fun p => InRange (outOf m) 24 p ∨ InRange (selfOf m + BitVec.ofNat 64 344) 8 p ∨
      InRange (F m) 24 p) ∧ Saved m st.data := by
  let E := Env.ofMachine d ((F m, 32) :: (outOf m, 24) :: R') (fun _ => 0) 0
  have hkd := hM.kept
  have hl0 : ∀ o, o + 8 ≤ 32 → E.load 0 o 8 = word d.dmem (F m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 0) rfl (hpre.kMap.of_kept hkd) ho
  simp only [exitOk, Bool.and_eq_true, beq_iff_eq] at hex
  obtain ⟨⟨⟨⟨⟨⟨hsp, hbx⟩, h14⟩, h15⟩, hk3⟩, hw0⟩, hw8⟩ := hex
  have hf : SameOutside d.dmem st.data.dmem (InRange (outOf m) hi) := by
    have h := hm.sameOutside_range hwf hww (r := 1) (sz := 24) (lo := 0) (hi := hi) rfl (hpre.oNw.mono hhi)
      (by simp)
    simpa using h
  have hwo : ∀ o, o + 8 ≤ 24 → word st.data.dmem (outOf m + BitVec.ofNat 64 o) = (loadSym S.mem 1 o 8).eval E :=
    fun o ho => hm.word hwf (r := 1) (sz := 24) hr1 rfl ho
  refine ⟨?_, ?_, ?_, by rw [hwo 8 (by decide), hw8], ?_, ?_, ⟨fun r hr => ?_, hkd.trans (hm.kept hwf), hm.df.trans hM.df⟩⟩
  · rw [hpc, show (Sym.load 0 24 8).eval E = E.load 0 24 8 from rfl, hl0 24 (by decide), hM.ret]
    rfl
  · rw [show rspOf st.data = _ from hm.regs .rsp _ hsp]
    refine (eval_ptr (env := E) (sz := 32) rfl 32).trans ?_
    rw [← fk_add m, BitVec.add_assoc, ← BitVec.ofNat_add]
  · have h0 := hwo 0 (by decide)
    rw [BitVec.add_zero] at h0
    rw [h0, hw0]
  · rw [hf.word fun j hj => ?_, hM.offw]
    rw [self344]
    exact notIn hpre.os hpre.oNw hpre.sNw hhi (by decide) hj
  · refine (hM.frame.trans hf).mono fun p hp => ?_
    rcases hp with (hp | hp) | hp
    · exact .inr (.inl hp)
    · exact .inr (.inr hp)
    · exact .inl (hp.mono hhi)
  · have hcases : r = .rbx ∨ r = .r14 ∨ r = .r15 ∨ r ∈ kept3 := by cases r <;> simp_all [calleeSaved, kept3]
    rcases hcases with rfl | rfl | rfl | hmem
    · rw [hm.regs .rbx _ hbx, show (Sym.load 0 0 8).eval E = E.load 0 0 8 from rfl, hl0 0 (by decide), BitVec.add_zero]
      exact hM.sbx
    · rw [hm.regs .r14 _ h14, show (Sym.load 0 8 8).eval E = E.load 0 8 8 from rfl, hl0 8 (by decide)]
      exact hM.s14
    · rw [hm.regs .r15 _ h15, show (Sym.load 0 16 8).eval E = E.load 0 16 8 from rfl, hl0 16 (by decide)]
      exact hM.s15
    · exact (hm.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk3 r hmem))).trans (hM.cs r hmem)

omit [XHostV] in
theorem sub_ptr (x : BitVec 64) (a : Nat) (b : Int) (hb : b = -(a : Int)) :
    x + BitVec.ofNat 64 a + BitVec.ofInt 64 b = x := by
  subst hb
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  omega

omit [XHostV] in
theorem errOf_1 {m : MachineData} (h : pow2 m = false) : errOf m = some 1 := by simp [errOf, h]

omit [XHostV] in
theorem errOf_4 {m : MachineData} (h : pow2 m = true) (h' : inr m = false) : errOf m = some 4 := by
  simp [errOf, h, h']

/-! ## The entry and the opening -/

/-- **The entry**: `log2_strict` and the opening's bound; the errors return, else the opening's read. -/
theorem entry {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (stepX) (fun st => Ret m st ∨ AtB k m st) ⟨m, Host.addrOf k⟩ := by
  have k0 := hpre.kNw; have o0 := hpre.oNw
  unfold NoWrap at k0 o0
  let E := Env.ofMachine m [(F m, 32), (outOf m, 24), (selfOf m + BitVec.ofNat 64 328, 24),
    (prfOf m + BitVec.ofNat 64 32, 16)] (fun _ => 0) 0
  have hwf : E.WF := by
    refine Env.wf_of ?_ (by simp [E, hpre.ko, hpre.ks, hpre.kf, hpre.os, hpre.of, hpre.sf])
    exact ⟨⟨hpre.kMap, hpre.kNw⟩, ⟨hpre.oMap, hpre.oNw⟩, ⟨hpre.sMap, hpre.sNw⟩, ⟨hpre.fMap, hpre.fNw⟩, trivial⟩
  have hl2 : ∀ o, o + 8 ≤ 24 → E.load 2 o 8 = word m.dmem (selfOf m + BitVec.ofNat 64 328 + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 2) rfl hpre.sMap ho
  have hm : Match E SA m := by
    have h0 : Match E (init [32, 24, 24, 16] [(.rsp, .ptr 0 24), (.rdi, .ptr 1 0), (.rsi, .ptr 2 (-328))]) m :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 24).trans (fk_add m)).symm,
        ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, ?_, trivial⟩ trivial trivial trivial
    · refine h0.withAlias ?_
      show E.load 2 0 8 = E.base 3 + BitVec.ofInt 64 (-32)
      rw [hl2 0 (by decide), BitVec.add_zero, Env.base_eq (b := prfOf m + BitVec.ofNat 64 32) (n := 16) rfl,
        sub_ptr _ 32 (-32) rfl]
      rfl
    · show selfOf m = E.base 2 + BitVec.ofInt 64 (-328)
      rw [Env.base_eq (b := selfOf m + BitVec.ofNat 64 328) (n := 24) rfl, sub_ptr _ 328 (-328) rfl]
  have hoff : E.load 2 16 8 = offOf m := by rw [hl2 16 (by decide), ← self344]; rfl
  have hoc : E.load 3 8 8 = ocOf m := by
    rw [load_eq (r := 3) rfl hpre.fMap (by decide), BitVec.add_assoc, ← BitVec.ofNat_add]
    rfl
  have cpow : (SBool.not (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rdx) (.bin .sub .W64 (.reg .rdx) (.lit 1)))
      (.lit 0))).eval E = !pow2 m := by
    show (!(CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (E.regs .rdx) (BinOp.apply .sub .W64 (E.regs .rdx)
      (BitVec.ofNat 64 1))) (BitVec.ofNat 64 0))) = _
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64]
    rfl
  have cinr : (SBool.not (SBool.cmp .ult .W64 (.load 2 16 8) (.load 3 8 8))).eval E = !inr m := by
    show (!(CmpOp.apply .ult .W64 (E.load 2 16 8) (E.load 3 8 8))) = _
    rw [hoff, hoc]
    simp only [CmpOp.apply, low_W64, BitVec.ult]
    rfl
  have hok := wA_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsp0, hcs0⟩, h00⟩, h08⟩, hww0⟩, hr0⟩, hsp1⟩, hcs1⟩, h10⟩, h18⟩, h116⟩, hww1⟩,
    hr1⟩, hax⟩, h10'⟩, hcx⟩, hdx⟩, hsi⟩, hdi⟩, h8⟩, h9⟩, hbx⟩, h14⟩, hsp2⟩, hk3⟩, hs0⟩, hs8⟩, hs16⟩, hww2⟩, hr2⟩ := hok
  have hret : ∀ {S : SState} {st : MachineState}, Match E S st.data → S.reg .rsp = some (.ptr 0 32) →
      st.pc = Int64.ofBitVec ((Sym.load 0 24 8).eval E) → st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 := by
    intro S st hm' hsp hpc
    refine ⟨?_, ?_⟩
    · rw [hpc, show (Sym.load 0 24 8).eval E = E.load 0 24 8 from rfl, load_eq (r := 0) rfl hpre.kMap (by decide),
        fk_add]
      rfl
    · rw [show rspOf st.data = _ from hm'.regs .rsp _ hsp]
      refine (eval_ptr (env := E) (sz := 32) rfl 32).trans ?_
      rw [← fk_add m, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hwo : ∀ {S : SState} {st : MachineState}, Match E S st.data → S.regions = [32, 24, 24, 16] → ∀ o, o + 8 ≤ 24 →
      word st.data.dmem (outOf m + BitVec.ofNat 64 o) = (loadSym S.mem 1 o 8).eval E := fun hm' hr o ho =>
    hm'.word hwf (r := 1) (sz := 24) (by rw [hr]; rfl) rfl ho
  have h344 : ∀ {d : DataMem} {R : BitVec 64 → Prop}, SameOutside m.dmem d R →
      (∀ j < 8, ¬R (selfOf m + BitVec.ofNat 64 328 + BitVec.ofNat 64 16 + BitVec.ofNat 64 j)) →
      word d (selfOf m + BitVec.ofNat 64 344) = offOf m := fun hf h => by
    rw [self344, hf.word h, ← self344]
    rfl
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · -- `NotPowerOfTwo`.
    have hpw : pow2 m = false := by
      have h : _ = true := hc.1
      rw [cpow] at h
      revert h; cases pow2 m <;> simp
    have he := errOf_1 hpw
    have hf : SameOutside m.dmem st'.data.dmem (InRange (outOf m) 16) := by
      have h := hm'.sameOutside_range hwf hww0 (r := 1) (sz := 24) (lo := 0) (hi := 16) rfl (hpre.oNw.mono (by decide))
        (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    obtain ⟨hpcR, hspR⟩ := hret hm' hsp0 hpc'
    have h0 := hwo hm' hr0 0 (by decide)
    rw [BitVec.add_zero] at h0
    refine ⟨hpcR, hspR, by rw [h0, h00, he]; rfl, by rw [hwo hm' hr0 8 (by decide), h08, he]; rfl,
      fun h => (by rw [he] at h; cases h), fun h => (by rw [he] at h; cases h), ?_,
      hf.mono fun _ h => .inl (h.mono (by decide)), hm'.calleeSaved hcs0, hm'.kept hwf, hm'.df⟩
    rw [hpw, Bool.false_and]
    exact h344 hf fun j hj => notIn hpre.os hpre.oNw hpre.sNw (by decide) (by decide) hj
  · -- `MerkleOpeningMissing`.
    have hpw : pow2 m = true := by
      have h : _ = false := hc.2.1
      rw [cpow] at h
      revert h; cases pow2 m <;> simp
    have hin : inr m = false := by
      have h : _ = true := hc.1
      rw [cinr] at h
      revert h; cases inr m <;> simp
    have he := errOf_4 hpw hin
    have hf : SameOutside m.dmem st'.data.dmem (fun p => InRange (outOf m) 24 p ∨ InRange (F m) 24 p) := by
      refine (hm'.sameOutside_within hwf hww1).mono fun q ⟨p, hp, b, sz, hb, h1, h2⟩ => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · simp only [E, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact .inl ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)
      · simp only [E, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact .inr ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)
    obtain ⟨hpcR, hspR⟩ := hret hm' hsp1 hpc'
    have h0 := hwo hm' hr1 0 (by decide)
    rw [BitVec.add_zero] at h0
    refine ⟨hpcR, hspR, by rw [h0, h10, he]; rfl, by rw [hwo hm' hr1 8 (by decide), h18, he]; rfl,
      fun h => (by rw [he] at h; cases h), fun _ => (by rw [hwo hm' hr1 16 (by decide), h116]; rfl), ?_,
      hf.mono fun _ h => h.elim .inl fun h => .inr (.inr h), hm'.calleeSaved hcs1, hm'.kept hwf, hm'.df⟩
    rw [hpw, hin, Bool.true_and]
    refine h344 hf fun j hj => not_or.mpr ⟨notIn hpre.os hpre.oNw hpre.sNw (by decide) (by decide) hj,
      notIn hpre.ks hpre.kNw hpre.sNw (by decide) (by decide) hj⟩
  · -- The opening's read.
    have hpw : pow2 m = true := by
      have h : _ = false := hc.2.1
      rw [cpow] at h
      revert h; cases pow2 m <;> simp
    have hin : inr m = true := by
      have h : _ = false := hc.1
      rw [cinr] at h
      revert h; cases inr m <;> simp
    have hf : SameOutside m.dmem st'.data.dmem (InRange (F m) 24) := by
      have h := hm'.sameOutside_range hwf hww2 (r := 0) (sz := 32) (lo := 0) (hi := 24) rfl (hpre.kNw.mono (by decide))
        (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hw0 : ∀ o, o + 8 ≤ 32 → word st'.data.dmem (F m + BitVec.ofNat 64 o) = (loadSym wA.S2.mem 0 o 8).eval E :=
      fun o ho => hm'.word hwf (r := 0) (sz := 32) (by rw [hr2]; rfl) rfl ho
    refine ⟨hpc', hpw, hin, (hm'.regs .rax _ hax).trans rfl, (hm'.regs .r10 _ h10').trans rfl, hm'.regs .rcx _ hcx,
      hm'.regs .rdx _ hdx, (hm'.regs .rsi _ hsi).trans ?_, (hm'.regs .rdi _ hdi).trans ((eval_ptr rfl 0).trans
      (BitVec.add_zero _)), hm'.regs .r8 _ h8, hm'.regs .r9 _ h9, (hm'.regs .rbx _ hbx).trans hoff,
      (hm'.regs .r14 _ h14).trans ((hl2 0 (by decide)).trans (by rw [BitVec.add_zero]; rfl)),
      (hm'.regs .rsp _ hsp2).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)), ?_, by rw [hw0 8 (by decide), hs8]; rfl,
      by rw [hw0 16 (by decide), hs16]; rfl, fun r hr => hm'.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk3 r hr)),
      hf, hm'.kept hwf, hm'.df⟩
    · show E.base 2 + BitVec.ofInt 64 (-328) = selfOf m
      rw [Env.base_eq (b := selfOf m + BitVec.ofNat 64 328) (n := 24) rfl, sub_ptr _ 328 (-328) rfl]
    · rw [show F m = F m + BitVec.ofNat 64 0 from (BitVec.add_zero _).symm, hw0 0 (by decide), hs0]
      rfl

omit [XHostV] in
theorem errOf_5 {m : MachineData} (h : pow2 m = true) (h' : inr m = true) (hs : shapeOk m = false) :
    errOf m = some 5 := by simp [errOf, h, h', hs]

omit [XHostV] in
theorem errOf_6 {m : MachineData} (h : pow2 m = true) (h' : inr m = true) (hs : shapeOk m = true)
    (hq : posOk m = false) : errOf m = some 6 := by simp [errOf, h, h', hs, hq]

omit [XHostV] in
theorem errOf_none {m : MachineData} (h : pow2 m = true) (h' : inr m = true) (hs : shapeOk m = true)
    (hq : posOk m = true) : errOf m = none := by simp [errOf, h, h', hs, hq]

/-- **The opening's read**: the offset advanced, the paths' count and pointer, the shape loop's head. -/
theorem toS {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState) (hB : AtB k m st) :
    Eventually (stepX) (SAt k m 21 0) st := by
  have hv := hpre.vec hB.inr
  have hkd := hB.kept
  have k0 := hpre.kNw
  unfold NoWrap at k0
  let E := Env.ofMachine st.data [(F m, 32), (selfOf m + BitVec.ofNat 64 328, 24), (prfOf m + BitVec.ofNat 64 32, 16),
    (vecOf m, 24)] (fun _ => 0) 0
  have hwf : E.WF := by
    refine Env.wf_of ?_ (by simp [E, hpre.ks, hpre.kf, hv.kv, hpre.sf, hv.sv, hv.fv])
    exact ⟨⟨hpre.kMap.of_kept hkd, hpre.kNw⟩, ⟨hpre.sMap.of_kept hkd, hpre.sNw⟩, ⟨hpre.fMap.of_kept hkd, hpre.fNw⟩,
      ⟨hv.vMap.of_kept hkd, hv.vNw⟩, trivial⟩
  have hob : E.load 2 0 8 = obOf m := by
    rw [load_eq (r := 2) rfl (hpre.fMap.of_kept hkd) (by decide), BitVec.add_zero,
      hB.frame.word (a := prfOf m + BitVec.ofNat 64 32) fun j hj => notIn0 hpre.kf hpre.kNw hpre.fNw (by decide) hj
        (by decide)]
    rfl
  have hl3 : ∀ o, o + 8 ≤ 24 → E.load 3 o 8 = word m.dmem (vecOf m + BitVec.ofNat 64 o) := fun o ho => by
    rw [load_eq (r := 3) rfl (hv.vMap.of_kept hkd) ho, hB.frame.word fun j hj => notIn hv.kv hpre.kNw hv.vNw
      (by decide) ho hj]
  have hm : Match E SB st.data := by
    have h0 : Match E (init [32, 24, 16, 24] [(.rsp, .ptr 0 0), (.rsi, .ptr 1 (-328))]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨hB.rsp.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
        hB.rsi.trans (by
          show selfOf m = E.base 1 + BitVec.ofInt 64 (-328)
          rw [Env.base_eq (b := selfOf m + BitVec.ofNat 64 328) (n := 24) rfl, sub_ptr _ 328 (-328) rfl]), trivial⟩
        trivial trivial trivial
    refine (h0.withAlias ?_).withAlias ?_
    · show st.data.regs.get64 .r14 = E.base 2 + BitVec.ofInt 64 (-32)
      rw [hB.r14, Env.base_eq (b := prfOf m + BitVec.ofNat 64 32) (n := 16) rfl, sub_ptr _ 32 (-32) rfl]
    · show BinOp.apply .add .W64 (E.load 2 0 8) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (E.regs .rbx)
        (BinOp.apply .mul .W64 (E.regs .rbx) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = E.base 3 + BitVec.ofInt 64 0
      rw [hob, show E.regs .rbx = offOf m from hB.rbx, Env.base_eq (b := vecOf m) (n := 24) rfl]
      unfold vecOf
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofInt, Width.bits]
      omega
  have hok := wB_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hax, h10⟩, hcx⟩, hdx⟩, hsi⟩, hdi⟩, hbx⟩, h8⟩, h9⟩, h11⟩, h14⟩, hsp⟩, hk3⟩, hw16⟩, hww⟩, hr⟩ := hok
  refine walk_then hp wB hwf (by walk_ret) hB.pc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hf : SameOutside st.data.dmem st'.data.dmem (InRange (selfOf m + BitVec.ofNat 64 344) 8) := by
    have h := hm'.sameOutside_range hwf hww (r := 1) (sz := 24) (lo := 16) (hi := 24) rfl hpre.sNw (by decide)
    rw [self344]
    simp only [Nat.reduceSub] at h
    exact h
  have hfk : ∀ o, o + 8 ≤ 32 → word st'.data.dmem (F m + BitVec.ofNat 64 o) = word st.data.dmem (F m + BitVec.ofNat 64 o) :=
    fun o ho => hf.word fun j hj => by rw [self344]; exact notIn2 hpre.ks.symm hpre.sNw hpre.kNw (by decide) ho hj
  have h11' : UnOp.apply .tzcnt .W64 (E.regs .rdx) = hOf m := by
    rw [show E.regs .rdx = _ from hB.rdx]
    rfl
  have hpl : 56 * plOf m < 2 ^ 64 := by
    have := hv.pNw
    unfold NoWrap at this
    omega
  refine ⟨hpc', ⟨hB.pow, hB.inr, (hm'.regs .rax _ hax).trans hB.rax, (hm'.regs .r10 _ h10).trans hB.r10,
    (hm'.regs .rcx _ hcx).trans hB.rcx, (hm'.regs .rdx _ hdx).trans (hl3 8 (by decide)),
    (hm'.regs .rdi _ hdi).trans hB.rdi, (hm'.regs .r8 _ h8).trans hB.r8,
    (hm'.regs .rsp _ hsp).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)), ?_, (hfk 8 (by decide)).trans hB.s14,
    (hfk 16 (by decide)).trans hB.s15, ?_, fun r hr => (hm'.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk3 r hr))).trans
    (hB.cs r hr), ?_, (hB.frame.trans hf).mono fun p hp => hp.elim .inr .inl, hkd.trans (hm'.kept hwf),
    hm'.df.trans hB.df⟩, Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero _), (hm'.regs .r9 _ h9).trans hB.r9,
    (hm'.regs .r11 _ h11).trans h11', (hm'.regs .rbx _ hbx).trans ((hl3 16 (by decide)).trans (toNat_bv rfl)), ?_,
    (hm'.regs .r14 _ h14).trans ((hl3 8 (by decide)).trans (by rw [Nat.mul_zero, BitVec.add_zero]; rfl))⟩
  · have := hfk 0 (by decide)
    rw [BitVec.add_zero] at this
    exact this.trans hB.sbx
  · rw [hfk 24 (by decide), hB.frame.word fun j hj => by range_omega, fk_add]
  · rw [self344, hm'.word hwf (r := 1) (sz := 24) (by rw [hr]; rfl) rfl (by decide), hw16]
    show BinOp.apply .add .W64 (E.regs .rbx) (BitVec.ofNat 64 1) = _
    rw [show E.regs .rbx = offOf m from hB.rbx]
    simp only [BinOp.apply, low_W64, ext_W64]
    rfl
  · rw [hm'.regs .rsi _ hsi]
    show BinOp.apply .mul .W64 (E.load 3 16 8) (BitVec.ofNat 64 56) = _
    rw [hl3 16 (by decide)]
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.sub_zero, Width.bits]
    unfold plOf at hpl ⊢
    omega

omit [XHostV] in
theorem bv_beq_zero {x : Nat} (hx : x < 2 ^ 64) : (BitVec.ofNat 64 x == BitVec.ofNat 64 0) = decide (x = 0) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx] at this
    exact this
  · rintro rfl
    rfl

omit [XHostV] in
theorem bv_beq_ofNat {x : Nat} (hx : x < 2 ^ 64) (y : BitVec 64) : (BitVec.ofNat 64 x == y) = decide (x = y.toNat) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · rintro rfl
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
  · intro h
    rw [h]
    exact (toNat_bv rfl).symm

/-- A loop point's registers through a walk that writes nothing. -/
theorem mid_of {m d : MachineData} (hM : Mid m d) {R' : List (BitVec 64 × Nat)} {S : SState} {st : MachineState}
    (hwf : (Env.ofMachine d ((F m, 32) :: (outOf m, 24) :: R') (fun _ => 0) 0).WF)
    (hm : Match (Env.ofMachine d ((F m, 32) :: (outOf m, 24) :: R') (fun _ => 0) 0) S st.data)
    (hk : keepOk S = true) (hmem : S.mem = []) (hsp : S.reg .rsp = some (.ptr 0 0)) : Mid m st.data := by
  simp only [keepOk, Bool.and_eq_true, beq_iff_eq] at hk
  obtain ⟨⟨⟨⟨⟨⟨hax, h10⟩, hcx⟩, hdx⟩, hdi⟩, h8⟩, hk3⟩ := hk
  have hd : st.data.dmem = d.dmem := Match.dmem_eq hm hwf hmem
  refine ⟨hM.pow, hM.inr, (hm.regs .rax _ hax).trans rfl, (hm.regs .r10 _ h10).trans rfl,
    (hm.regs .rcx _ hcx).trans hM.rcx, (hm.regs .rdx _ hdx).trans hM.rdx,
    (hm.regs .rdi _ hdi).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)), (hm.regs .r8 _ h8).trans hM.r8,
    (hm.regs .rsp _ hsp).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)), by rw [hd]; exact hM.sbx,
    by rw [hd]; exact hM.s14, by rw [hd]; exact hM.s15, by rw [hd]; exact hM.ret,
    fun r hr => (hm.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk3 r hr))).trans (hM.cs r hr),
    by rw [hd]; exact hM.offw, by rw [hd]; exact hM.frame, by rw [hd]; exact hM.kept, hm.df.trans hM.df⟩

omit [XHostV] in
/-- An error's return. -/
theorem ret_err {m : MachineData} {st : MachineState} {e : Nat} (he : errOf m = some e) (h4 : e ≠ 4)
    (hpw : pow2 m = true) (hin : inr m = true) (hpc : st.pc = retOf m) (hsp : rspOf st.data = rspOf m + 8#64)
    (hw0 : word st.data.dmem (outOf m) = BitVec.ofNat 64 1)
    (hw8 : word st.data.dmem (outOf m + BitVec.ofNat 64 8) = BitVec.ofNat 64 e)
    (hoff : word st.data.dmem (selfOf m + BitVec.ofNat 64 344) = offOf m + 1)
    (hf : SameOutside m.dmem st.data.dmem (fun p => InRange (outOf m) 24 p ∨
      InRange (selfOf m + BitVec.ofNat 64 344) 8 p ∨ InRange (F m) 24 p)) (hsv : Saved m st.data) :
    st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data := by
  refine ⟨hpc, hsp, by rw [hw0, he]; rfl, by rw [hw8, he]; rfl, fun h => (by rw [he] at h; cases h),
    fun h => (by rw [he] at h; exact absurd (Option.some.inj h) h4), ?_, hf, hsv⟩
  simp only [hoff, hpw, hin, Bool.and_self, ↓reduceIte]

omit [XHostV] in
theorem keep_ok : (keepOk wH.S1 && keepOk wH.S2 && regsKept wH.S2 [.r9, .r11, .rbx, .rsi, .r14] && keepOk wE.S1 &&
    regsKept wE.S1 [.r9, .r11, .rbx] && keepOk wP.S2 && regsKept wP.S2 [.rsi, .r9, .r11, .rbx] && keepOk wQ.S0 &&
    regsKept wQ.S0 [.rsi]) = true := by decide +kernel

/-! ## The shape loop -/

/-- **The shape loop's head**: past the last path, the lengths compared (the position loop, or `Position`); else
the next path. -/
theorem sHead {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hH : SAt k m 21 i st) :
    Eventually (stepX) (fun st' => Ret m st' ∨ PAt k m 48 0 st' ∨ (SAt k m 24 i st' ∧ i < plOf m)) st := by
  have hM := hH.mid
  have hv := hpre.vec hM.inr
  have hkd := hM.kept
  have hle := hH.le
  have hpl : 56 * plOf m < 2 ^ 64 := by have := hv.pNw; unfold NoWrap at this; omega
  have hql : qlOf m < 2 ^ 64 := (m.regs.get64 .r8).isLt
  let E := Env.ofMachine st.data [(F m, 32), (outOf m, 24)] (fun _ => 0) 0
  have hwf : E.WF := by
    refine Env.wf_of ?_ (by simp [E, hpre.ko])
    exact ⟨⟨hpre.kMap.of_kept hkd, hpre.kNw⟩, ⟨hpre.oMap.of_kept hkd, hpre.oNw⟩, trivial⟩
  have hm : Match E SH st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hM.rsp.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
      hM.rdi.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, hM.rax, hM.r10, trivial⟩ trivial trivial trivial
  have hz : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rsi) (.reg .rsi)) (.lit 0)).eval E = decide (i = plOf m) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (E.regs .rsi) (E.regs .rsi)) (BitVec.ofNat 64 0) = _
    rw [show E.regs .rsi = _ from hH.rsi]
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
    rw [bv_beq_zero (show 56 * (plOf m - i) < 2 ^ 64 by omega), Bool.eq_iff_iff, decide_eq_true_iff,
      decide_eq_true_iff]
    omega
  have hq : (SBool.not (SBool.cmp .eq .W64 (.reg .rbx) (.reg .r8))).eval E = !decide (plOf m = qlOf m) := by
    show (!(CmpOp.apply .eq .W64 (E.regs .rbx) (E.regs .r8))) = _
    rw [show E.regs .rbx = _ from hH.rbx, show E.regs .r8 = _ from hM.r8]
    simp only [CmpOp.apply, low_W64]
    rw [bv_beq_ofNat (show plOf m < 2 ^ 64 by omega)]
    rfl
  have hk := keep_ok
  simp only [Bool.and_eq_true] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hkH1, hkH2⟩, hrH2⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hk
  have hok := wH_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hex0, hww0⟩, hr0⟩, hsi1⟩, hbx1⟩, h91⟩, h111⟩, hsp1⟩, hm1⟩, hsp2⟩, hm2⟩ := hok
  refine walk_then hp wH hwf (by walk_ret) hH.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inl ?_)), fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inr ?_)), trivial⟩
  · -- `Position`: the lengths differ.
    have hi : i = plOf m := by have h : _ = true := hc.2.1; rw [hz] at h; exact of_decide_eq_true h
    have hne : plOf m ≠ qlOf m := by
      have h : _ = true := hc.1; rw [hq] at h; simpa using h
    have hs : shapeOk m = true := List.all_eq_true.mpr fun j hj => hH.ok j (by rw [hi]; exact List.mem_range.mp hj)
    have he := errOf_6 hM.pow hM.inr hs (by simp [posOk, hne])
    obtain ⟨hpcR, hspR, hw0, hw8, hoff, hf, hsv⟩ := exitL hpre hM hwf hm' hex0 hww0 (by decide) (by rw [hr0]; rfl) hpc'
    exact ret_err he (by decide) hM.pow hM.inr hpcR hspR hw0 hw8 hoff hf hsv
  · -- The position loop.
    have hi : i = plOf m := by have h : _ = true := hc.2.1; rw [hz] at h; exact of_decide_eq_true h
    have heq : plOf m = qlOf m := by
      have h : _ = false := hc.1; rw [hq] at h; simpa using h
    refine ⟨hpc', mid_of hM hwf hm' hkH1 hm1 hsp1, List.all_eq_true.mpr fun j hj => hH.ok j (by
      rw [hi]; exact List.mem_range.mp hj), heq, Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero _), ?_, ?_,
      (hm'.regs .r11 _ h111).trans rfl, (hm'.regs .rbx _ hbx1).trans (hM.rdx.trans (by rw [Nat.mul_zero, BitVec.add_zero]))⟩
    · rw [hm'.regs .rsi _ hsi1]
      show BinOp.apply .mul .W64 (E.regs .r8) (BitVec.ofNat 64 8) = _
      rw [show E.regs .r8 = _ from hM.r8]
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits]
      unfold qlOf at heq ⊢
      omega
    · rw [hm'.regs .r9 _ h91]
      show BinOp.apply .mul .W64 (E.regs .rbx) (BitVec.ofNat 64 56) = _
      rw [show E.regs .rbx = _ from hH.rbx]
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.sub_zero, Width.bits]
      omega
  · -- The next path.
    have hi : i < plOf m := by
      have h : _ = false := hc.1; rw [hz] at h
      have := of_decide_eq_false h
      omega
    simp only [regsKept, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hrH2
    obtain ⟨h9, h11, hbx, hsi, h14⟩ := hrH2
    exact ⟨⟨hpc', mid_of hM hwf hm' hkH2 hm2 hsp2, hle, hH.ok, (hm'.regs .r9 _ h9).trans hH.r9,
      (hm'.regs .r11 _ h11).trans hH.r11, (hm'.regs .rbx _ hbx).trans hH.rbx, (hm'.regs .rsi _ hsi).trans hH.rsi,
      (hm'.regs .r14 _ h14).trans hH.r14⟩, hi⟩

omit [XHostV] in
theorem elem_apart {m : MachineData} (hv : VecOk m) {i n : Nat} (hi : i < plOf m) (hn : n ≤ 56) (hn0 : 0 < n) :
    Apart (F m) 32 (pOf m + BitVec.ofNat 64 (56 * i)) n ∧ Apart (outOf m) 24 (pOf m + BitVec.ofNat 64 (56 * i)) n ∧
      NoWrap (pOf m + BitVec.ofNat 64 (56 * i)) n ∧ Mapped m.dmem (pOf m + BitVec.ofNat 64 (56 * i)) n := by
  have kp := hv.kp; have op := hv.op; have p0 := hv.pNw
  refine ⟨?_, ?_, hv.pNw.shift (by omega) hn0, hv.pMap.shift (by omega)⟩ <;>
  · unfold Apart NoWrap at *
    rw [toNat_add_ofNat _ _ (by omega)]
    omega

/-- **A path's shape**: its leaf's and siblings' lengths checked; `Shape`, or the head with the next path. -/
theorem sElem {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hH : SAt k m 24 i st) (hi : i < plOf m) :
    Eventually (stepX) (fun st' => Ret m st' ∨ SAt k m 21 (i + 1) st') st := by
  have hM := hH.mid
  have hv := hpre.vec hM.inr
  have hkd := hM.kept
  have hpl : 56 * plOf m < 2 ^ 64 := by have := hv.pNw; unfold NoWrap at this; omega
  obtain ⟨hke, hoe, hne, hme⟩ := elem_apart hv hi (n := 48) (by decide) (by decide)
  have hrd := (rd hpre hM hv).1
  let E := Env.ofMachine st.data [(F m, 32), (outOf m, 24), (pOf m + BitVec.ofNat 64 (56 * i), 48)] (fun _ => 0) 0
  have hwf : E.WF := by
    refine Env.wf_of ?_ (by simp [E, hpre.ko, hke, hoe])
    exact ⟨⟨hpre.kMap.of_kept hkd, hpre.kNw⟩, ⟨hpre.oMap.of_kept hkd, hpre.oNw⟩, ⟨hme.of_kept hkd, hne⟩, trivial⟩
  have hm : Match E SE st.data := by
    have h0 : Match E (init [32, 24, 48] [(.rsp, .ptr 0 0), (.rdi, .ptr 1 0), (.rax, .lit 1), (.r10, .lit 8)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hM.rsp.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
        hM.rdi.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, hM.rax, hM.r10, trivial⟩ trivial trivial trivial
    refine h0.withAlias ?_
    rw [Env.base_eq (b := pOf m + BitVec.ofNat 64 (56 * i)) (n := 48) rfl]
    exact hH.r14.trans (BitVec.add_zero _).symm
  have hl2 : ∀ o, o + 8 ≤ 48 → E.load 2 o 8 = word m.dmem (pOf m + BitVec.ofNat 64 (56 * i + o)) := fun o ho => by
    rw [load_eq (r := 2) rfl (hme.of_kept hkd) ho, BitVec.add_assoc, ← BitVec.ofNat_add, hrd _ (by omega)]
  have c16 : (SBool.not (SBool.cmp .eq .W64 (.load 2 16 8) (.reg .r9))).eval E =
      !(word m.dmem (pOf m + BitVec.ofNat 64 (56 * i + 16)) == lwOf m) := by
    show (!(CmpOp.apply .eq .W64 (E.load 2 16 8) (E.regs .r9))) = _
    rw [hl2 16 (by decide), show E.regs .r9 = _ from hH.r9]
    rfl
  have c40 : (SBool.cmp .eq .W64 (.load 2 40 8) (.reg .r11)).eval E =
      (word m.dmem (pOf m + BitVec.ofNat 64 (56 * i + 40)) == hOf m) := by
    show CmpOp.apply .eq .W64 (E.load 2 40 8) (E.regs .r11) = _
    rw [hl2 40 (by decide), show E.regs .r11 = _ from hH.r11]
    rfl
  have hk := keep_ok
  simp only [Bool.and_eq_true] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hkE⟩, hrE⟩, -⟩, -⟩, -⟩, -⟩ := hk
  have hok := wE_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hex0, hww0⟩, hr0⟩, hsi1⟩, h141⟩, hsp1⟩, hm1⟩, hex2⟩, hww2⟩, hr2⟩ := hok
  have bad : shapeAt m i = false → errOf m = some 5 := fun h =>
    errOf_5 hM.pow hM.inr (List.all_eq_false.mpr ⟨i, List.mem_range.mpr hi, by simp [h]⟩)
  refine walk_then hp wE hwf (by walk_ret) hH.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · have h : _ = true := hc.1
    rw [c16] at h
    have he := bad (by simp only [shapeAt]; simp only [Bool.not_eq_true'] at h; simp [h])
    obtain ⟨hpcR, hspR, hw0, hw8, hoff, hf, hsv⟩ := exitL hpre hM hwf hm' hex0 hww0 (by decide) (by rw [hr0]; rfl) hpc'
    exact ret_err he (by decide) hM.pow hM.inr hpcR hspR hw0 hw8 hoff hf hsv
  · have h1 : _ = true := hc.1
    have h2 : _ = false := hc.2.1
    rw [c40] at h1
    rw [c16] at h2
    have hs : shapeAt m i = true := by
      simp only [shapeAt]
      simp only [Bool.not_eq_false'] at h2
      simp [h1, h2]
    simp only [regsKept, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hrE
    obtain ⟨h9, h11, hbx⟩ := hrE
    refine ⟨hpc', mid_of hM hwf hm' hkE hm1 hsp1, by omega, fun j hj => ?_, (hm'.regs .r9 _ h9).trans hH.r9,
      (hm'.regs .r11 _ h11).trans hH.r11, (hm'.regs .rbx _ hbx).trans hH.rbx, ?_, ?_⟩
    · rcases Nat.lt_or_ge j i with h | h
      · exact hH.ok j h
      · obtain rfl : j = i := by omega
        exact hs
    · rw [hm'.regs .rsi _ hsi1]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551560) (E.regs .rsi) = _
      rw [show E.regs .rsi = _ from hH.rsi]
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, show (BitVec.ofNat 64 18446744073709551560).toNat = 2 ^ 64 - 56 from rfl,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      simp only [Width.bits]
      omega
    · rw [hm'.regs .r14 _ h141]
      show BinOp.apply .add .W64 (E.regs .r14) (BitVec.ofNat 64 56) = _
      rw [show E.regs .r14 = _ from hH.r14]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 56 * i + 56 = 56 * (i + 1) by omega]
  · have h1 : _ = false := hc.1
    rw [c40] at h1
    have he := bad (by simp only [shapeAt]; simp [h1])
    obtain ⟨hpcR, hspR, hw0, hw8, hoff, hf, hsv⟩ := exitL hpre hM hwf hm' hex2 hww2 (by decide) (by rw [hr2]; rfl) hpc'
    exact ret_err he (by decide) hM.pow hM.inr hpcR hspR hw0 hw8 hoff hf hsv

/-! ## The position loop -/

/-- **The position loop's head**: past the last path, the paths returned; else the next path. -/
theorem pHead {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hH : PAt k m 48 i st) :
    Eventually (stepX) (fun st' => Ret m st' ∨ (PAt k m 53 i st' ∧ i < plOf m)) st := by
  have hM := hH.mid
  have hv := hpre.vec hM.inr
  have hkd := hM.kept
  have hle := hH.le
  have heq := hH.eq
  have hpl : 56 * plOf m < 2 ^ 64 := by have := hv.pNw; unfold NoWrap at this; omega
  let E := Env.ofMachine st.data [(F m, 32), (outOf m, 24)] (fun _ => 0) 0
  have hwf : E.WF := by
    refine Env.wf_of ?_ (by simp [E, hpre.ko])
    exact ⟨⟨hpre.kMap.of_kept hkd, hpre.kNw⟩, ⟨hpre.oMap.of_kept hkd, hpre.oNw⟩, trivial⟩
  have hm : Match E SH st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hM.rsp.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
      hM.rdi.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, hM.rax, hM.r10, trivial⟩ trivial trivial trivial
  have hz : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .r9) (.reg .r9)) (.lit 0)).eval E = decide (i = plOf m) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (E.regs .r9) (E.regs .r9)) (BitVec.ofNat 64 0) = _
    rw [show E.regs .r9 = _ from hH.r9]
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
    rw [bv_beq_zero (show 56 * (plOf m - i) < 2 ^ 64 by omega), Bool.eq_iff_iff, decide_eq_true_iff,
      decide_eq_true_iff]
    omega
  have hk := keep_ok
  simp only [Bool.and_eq_true] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, hkP⟩, hrP⟩, -⟩, -⟩ := hk
  have hok := wP_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨hex0, hw16⟩, hww0⟩, hr0⟩, hsp2⟩, hm2⟩ := hok
  refine walk_then hp wP hwf (by walk_ret) hH.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun _ ⟨_, hc, _⟩ => ?_, fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · -- `Ok(paths)`.
    have hi : i = plOf m := by have h : _ = true := hc.1; rw [hz] at h; exact of_decide_eq_true h
    have hpos : posOk m = true := by
      simp only [posOk, Bool.and_eq_true, beq_iff_eq]
      exact ⟨heq, List.all_eq_true.mpr fun j hj => hH.ok j (by rw [hi]; exact List.mem_range.mp hj)⟩
    have he := errOf_none hM.pow hM.inr hH.shape hpos
    obtain ⟨hpcR, hspR, hw0, hw8, hoff, hf, hsv⟩ := exitL hpre hM hwf hm' hex0 hww0 (by decide) (by rw [hr0]; rfl) hpc'
    refine ⟨hpcR, hspR, by rw [hw0, he]; rfl, by rw [hw8, he]; exact hM.rdx, fun _ => ?_,
      fun h => (by rw [he] at h; cases h), ?_, hf, hsv⟩
    · rw [hm'.word hwf (r := 1) (sz := 24) (by rw [hr0]; rfl) rfl (by decide), hw16]
      show st.data.regs.get64 .r8 = _
      rw [hM.r8, heq]
      exact toNat_bv rfl
    · simp only [hoff, hM.pow, hM.inr, Bool.and_self, ↓reduceIte]
  · -- The queries end first: impossible.
    exfalso
    have h0 : _ = false := hc.2.1
    rw [hz] at h0
    have hi : i < plOf m := by have := of_decide_eq_false h0; omega
    have h : CmpOp.apply .eq .W64 (st.data.regs.get64 .rsi) (st.data.regs.get64 .r11) = true := hc.1
    rw [hH.rsi, hH.r11] at h
    simp only [CmpOp.apply, low_W64] at h
    rw [bv_beq_ofNat (show 8 * qlOf m < 2 ^ 64 by omega), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show 8 * i < 2 ^ 64 by omega)] at h
    have := of_decide_eq_true h
    omega
  · have h0 : _ = false := hc.2.1
    rw [hz] at h0
    have hi : i < plOf m := by have := of_decide_eq_false h0; omega
    simp only [regsKept, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hrP
    obtain ⟨hsi, h9, h11, hbx⟩ := hrP
    exact ⟨⟨hpc', mid_of hM hwf hm' hkP hm2 hsp2, hH.shape, heq, hle, hH.ok, (hm'.regs .rsi _ hsi).trans hH.rsi,
      (hm'.regs .r9 _ h9).trans hH.r9, (hm'.regs .r11 _ h11).trans hH.r11, (hm'.regs .rbx _ hbx).trans hH.rbx⟩, hi⟩

/-- **A path's position**: its leaf index against the query; `Position`, or the head with the next path. -/
theorem pElem {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hH : PAt k m 53 i st) (hi : i < plOf m) :
    Eventually (stepX) (fun st' => Ret m st' ∨ PAt k m 48 (i + 1) st') st := by
  have hM := hH.mid
  have hv := hpre.vec hM.inr
  have hkd := hM.kept
  have heq := hH.eq
  have hpl : 56 * plOf m < 2 ^ 64 := by have := hv.pNw; unfold NoWrap at this; omega
  obtain ⟨hke, hoe, hne, hme⟩ := elem_apart hv hi (n := 56) (by decide) (by decide)
  have hrd := rd hpre hM hv
  have kq := hpre.kq; have oq := hpre.oq; have qp := hv.qp; have q0 := hpre.qNw; have p0 := hv.pNw
  have hkq : Apart (F m) 32 (qOf m + BitVec.ofNat 64 (8 * i)) 8 := by
    unfold Apart NoWrap at *; rw [toNat_add_ofNat _ _ (by omega)]; omega
  have hoq : Apart (outOf m) 24 (qOf m + BitVec.ofNat 64 (8 * i)) 8 := by
    unfold Apart NoWrap at *; rw [toNat_add_ofNat _ _ (by omega)]; omega
  have hpq : Apart (pOf m + BitVec.ofNat 64 (56 * i)) 56 (qOf m + BitVec.ofNat 64 (8 * i)) 8 := by
    unfold Apart NoWrap at *; rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega
  have hqn : NoWrap (qOf m + BitVec.ofNat 64 (8 * i)) 8 := hpre.qNw.shift (by omega) (by decide)
  have hqm : Mapped m.dmem (qOf m + BitVec.ofNat 64 (8 * i)) 8 := hpre.qMap.shift (by omega)
  let E := Env.ofMachine st.data [(F m, 32), (outOf m, 24), (pOf m + BitVec.ofNat 64 (56 * i), 56),
    (qOf m + BitVec.ofNat 64 (8 * i), 8)] (fun _ => 0) 0
  have hwf : E.WF := by
    refine Env.wf_of ?_ (by simp [E, hpre.ko, hke, hoe, hkq, hoq, hpq])
    exact ⟨⟨hpre.kMap.of_kept hkd, hpre.kNw⟩, ⟨hpre.oMap.of_kept hkd, hpre.oNw⟩, ⟨hme.of_kept hkd, hne⟩,
      ⟨hqm.of_kept hkd, hqn⟩, trivial⟩
  have hm : Match E SQ st.data := by
    have h0 : Match E (init [32, 24, 56, 8] [(.rsp, .ptr 0 0), (.rdi, .ptr 1 0), (.rax, .lit 1), (.r10, .lit 8)])
        st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨hM.rsp.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
        hM.rdi.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, hM.rax, hM.r10, trivial⟩ trivial trivial trivial
    refine (h0.withAlias ?_).withAlias ?_
    · rw [Env.base_eq (b := pOf m + BitVec.ofNat 64 (56 * i)) (n := 56) rfl]
      exact hH.rbx.trans (BitVec.add_zero _).symm
    · show BinOp.apply .add .W64 (E.regs .rcx) (E.regs .r11) = E.base 3 + BitVec.ofInt 64 0
      rw [show E.regs .rcx = _ from hM.rcx, show E.regs .r11 = _ from hH.r11,
        Env.base_eq (b := qOf m + BitVec.ofNat 64 (8 * i)) (n := 8) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact (BitVec.add_zero _).symm
  have cpos : (SBool.cmp .eq .W64 (.load 2 48 8) (.load 3 0 8)).eval E = posAt m i := by
    show CmpOp.apply .eq .W64 (E.load 2 48 8) (E.load 3 0 8) = _
    rw [load_eq (r := 2) rfl (hme.of_kept hkd) (by decide), load_eq (r := 3) rfl (hqm.of_kept hkd) (by decide),
      BitVec.add_zero, BitVec.add_assoc, ← BitVec.ofNat_add, hrd.1 _ (by omega)]
    rw [show qOf m + BitVec.ofNat 64 (8 * i) = qOf m + BitVec.ofNat 64 (8 * i) from rfl, hrd.2 _ (by omega)]
    rfl
  have hk := keep_ok
  simp only [Bool.and_eq_true] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hkQ⟩, hrQ⟩ := hk
  have hok := wQ_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hbx0, h90⟩, h110⟩, hsp0⟩, hm0⟩, hex1⟩, hww1⟩, hr1⟩ := hok
  refine walk_then hp wQ hwf (by walk_ret) hH.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · have h : _ = true := hc.1
    rw [cpos] at h
    simp only [regsKept, List.all_cons, List.all_nil, Bool.and_true, beq_iff_eq] at hrQ
    refine ⟨hpc', mid_of hM hwf hm' hkQ hm0 hsp0, hH.shape, heq, by omega, fun j hj => ?_,
      (hm'.regs .rsi _ hrQ).trans hH.rsi, ?_, ?_, ?_⟩
    · rcases Nat.lt_or_ge j i with h' | h'
      · exact hH.ok j h'
      · obtain rfl : j = i := by omega
        exact h
    · rw [hm'.regs .r9 _ h90]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551560) (E.regs .r9) = _
      rw [show E.regs .r9 = _ from hH.r9]
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, show (BitVec.ofNat 64 18446744073709551560).toNat = 2 ^ 64 - 56 from rfl,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      simp only [Width.bits]
      omega
    · rw [hm'.regs .r11 _ h110]
      show BinOp.apply .add .W64 (E.regs .r11) (BitVec.ofNat 64 8) = _
      rw [show E.regs .r11 = _ from hH.r11]
      simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
      rw [show 8 * i + 8 = 8 * (i + 1) by omega]
    · rw [hm'.regs .rbx _ hbx0]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 56) (E.regs .rbx) = _
      rw [show E.regs .rbx = _ from hH.rbx]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add, show 56 * i + 56 = 56 * (i + 1) by omega]
  · have h : _ = false := hc.1
    rw [cpos] at h
    have he := errOf_6 hM.pow hM.inr hH.shape (by
      simp only [posOk, Bool.and_eq_false_iff]
      exact .inr (List.all_eq_false.mpr ⟨i, List.mem_range.mpr hi, by simp [h]⟩))
    obtain ⟨hpcR, hspR, hw0, hw8, hoff, hf, hsv⟩ := exitL hpre hM hwf hm' hex1 hww1 (by decide) (by rw [hr1]; rfl) hpc'
    exact ret_err he (by decide) hM.pow hM.inr hpcR hspR hw0 hw8 hoff hf hsv

/-! ## The contract -/

/-- **The contract**: placed anywhere, `merkle_paths` returns the next opening's paths, or the first error. -/
theorem spec {k : Nat} (hp : Placed code k) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine Eventually.bind (entry hp hpre) fun st h => ?_
  rcases h with hR | hB
  · exact .done _ hR
  refine Eventually.bind (toS hp hpre st hB) fun st1 hS => ?_
  refine Eventually.bind (Sym.loop (Q := fun st => Ret m st ∨ PAt k m 48 0 st)
    (fun n st => ∃ i, n = plOf m - i ∧ SAt k m 21 i st)
    (fun _ st ⟨i, hn, hH⟩ => Eventually.bind (sHead hp hpre st hH) fun st2 h2 => by
      rcases h2 with hR | hP | ⟨hE, hi⟩
      · exact .done _ (.inl (.inl hR))
      · exact .done _ (.inl (.inr hP))
      · exact Eventually.mono (sElem hp hpre st2 hE hi) fun st3 h3 =>
          h3.elim (fun hR => .inl (.inl hR)) fun hS' => .inr ⟨plOf m - (i + 1), by omega, i + 1, rfl, hS'⟩)
    ⟨0, rfl, hS⟩) fun st2 h2 => ?_
  rcases h2 with hR | hP
  · exact .done _ hR
  exact Sym.loop (Q := Ret m) (fun n st => ∃ i, n = plOf m - i ∧ PAt k m 48 i st)
    (fun _ st ⟨i, hn, hH⟩ => Eventually.bind (pHead hp hpre st hH) fun st3 h3 => by
      rcases h3 with hR | ⟨hQ, hi⟩
      · exact .done _ (.inl hR)
      · exact Eventually.mono (pElem hp hpre st3 hQ hi) fun st4 h4 =>
          h4.elim .inl fun hP' => .inr ⟨plOf m - (i + 1), by omega, i + 1, rfl, hP'⟩)
    ⟨0, rfl, hP⟩

end

end

end X86.Pilot.MerklePaths
