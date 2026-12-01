module

public import X86.Sym.Facts
public import X86.Sym.Div
public import X86.Spec.Word
public import X86.Spec.Frame
public import X86.Sym.ByteChain
public import X86.Pilot.Memcpy
public import X86.Pilot.Memset
public import X86.Code.F.New_call_9b5348ec
public meta import X86.Code.F.New_call_9b5348ec
public meta import X86.Sym
public meta import X86.Sym.Div

/-!
# Pilot: the pool task of `ntt::written` in `AdditiveNttF64::encode`

`written(len, fill)` (`crates/stable_prover/pcs/src/ntt.rs`) collects chunks of `ITEM = 4096` words: item `i` is a
zeroed buffer that `fill(4096 i, out)` writes, copied out. `encode`'s `fill` writes word `o` of the item from the
message: with `x = 4096 i + o`, lane `t = x % n_lanes` at row `r = x / n_lanes`, it reads
`msg[lane(t) + (r & (msg_rows - 1)) * row_stride]`, `lane(t)` being `(n_lanes - 1 - t) * msg_rows` for a lane-major
message and `t` otherwise (`idxOf`, wrapping as a release build does). The task over its range `s..e`: per item, a
`memset` of the buffer, the fill's lane and row loops (two `DIV`s for the row range), then the buffer copied twice
by `memcpy` (the return value, then its slot). Eleven walks; the fill's buffer state is a predicate on each word's
lane and row (`done`).
-/

namespace X86.Pilot.WrittenTask

open X86.Sym X86.Code.F.New_call_9b5348ec

@[expose] public section

/-- At the entry: the frame from 65672 below RSP (region 0), the closure (region 1). -/
def SA : SState := init [65680, 16] [(.rsp, .ptr 0 65672), (.rdi, .ptr 1 0)]
/-- At the item loop's head, and around the copies: the frame. -/
def SF : SState := init [65680] [(.rsp, .ptr 0 48)]
/-- Back from `memset`: the frame, the captures (1), `&n_lanes`'s target (2), the lane closure's captures (3), the
lane-major flag (4). -/
def SM : SState := ((((init [65680, 48, 8, 24, 1] [(.rsp, .ptr 0 48)]).withAlias (.load 0 64 8) 1 0).withAlias
  (.load 1 0 8) 2 0).withAlias (.load 1 8 8) 3 0).withAlias (.load 3 0 8) 4 0
/-- At the lane loop's head: the frame, the lane closure's captures (1), its `n_lanes` (2) and `msg_rows` (3). -/
def ST : SState := (((init [65680, 24, 8, 8] [(.rsp, .ptr 0 48)]).withAlias (.reg .r8) 1 0).withAlias
  (.load 1 8 8) 2 0).withAlias (.load 1 16 8) 3 0

/-- The message index the row turn reads. -/
def idxS : Sym := .bin .add .W64 (.reg .r12) (.bin .mul .W64 (.bin .and .W64 (.bin .sub .W64 (.load 0 0 8) (.lit 1))
  (.reg .rbx)) (.load 1 0 8))
def mS : Sym := .bin .add .W64 (.reg .r9) (.bin .mul .W64 idxS (.lit 8))
def tS : Sym := .bin .add .W64 (.bin .add .W64 (.reg .rsp) (.bin .mul .W64 (.reg .rsi) (.lit 8))) (.lit 40)
/-- A row turn's write: `msg_rows`'s word (0), `row_stride`'s (1), the message word (2), the buffer word (3). -/
def SR : SState := ((((init [8, 8, 8, 8] []).withAlias (.reg .rdx) 0 0).withAlias (.reg .r11) 1 0).withAlias mS 2 0).withAlias
  tS 3 0

def S1 : SState := (divState .W64 .rdi (leafState (run code jumps [44, 96] 29 SM) 1 SM)).getD SM
def S2 : SState := (divState .W64 .rdi (leafState (run code jumps [48] 45 S1) 0 S1)).getD SM

sym_walk wA := run code jumps [24] 0 SA
sym_walk wO := run code jumps [24] 24 SF
sym_walk wM := run code jumps [44, 96] 29 SM
sym_walk wD1 := run code jumps [48] 45 S1
sym_walk wD2 := run code jumps [55] 49 S2
sym_walk wT := run code jumps [69, 55, 96] 55 ST
sym_walk wR1 := run code jumps [79, 69, 55, 96] 69 (init [])
sym_walk wR2 := run code jumps [69, 55, 96] 79 SR
sym_walk wC := run code jumps [] 96 SF
sym_walk wC2 := run code jumps [] 107 SF
sym_walk wC3 := run code jumps [24] 111 SF

/-- The lane-major flag's byte as the walk copies it to the frame. -/
def lmS : Sym := .un (.bytes 0 1) .W64 (.un .trunc .W8 (.bin .merge .W8 (.load 3 0 8) (.un .trunc .W8 (.load 4 0 1))))
def wS : Sym := .bin .shl .W64 (.load 0 56 8) (.lit 12)
def w4S : Sym := .bin .add .W64 wS (.lit 4096)
def q1S : Sym := .bin .udiv .W64 wS (.load 2 0 8)
def ceilS : Sym := .bin .sub .W64 (.bin .sub .W64 (.bin .udiv .W64 w4S (.load 2 0 8)) (.lit 18446744073709551615))
  (.ite (.cmp .ult .W64 (.bin .umod .W64 w4S (.load 2 0 8)) (.lit 1)) (.lit 1) (.lit 0))
def laneS : Sym := .bin .mul .W64 (.bin .add .W64 (.load 2 0 8) (.un .not .W64 (.reg .r15))) (.load 3 0 8)
def sidxS : Sym := .bin .sub .W64 (.bin .add .W64 (.reg .r15) (.bin .mul .W64 (.reg .rbx) (.reg .rdi))) (.reg .rcx)

def pushL : List (Reg64 × Nat) := [(.rbx, 65624), (.r12, 65632), (.r13, 65640), (.r14, 65648), (.r15, 65656), (.rbp, 65664)]
/-- The registers the fill's loops keep. -/
def loopL : List Reg64 := [.rax, .rcx, .rdx, .rdi, .r8, .r9, .r11, .rbp, .r13]

theorem wA_ok : (wA.S0.reg .rsp == some (.ptr 0 65680) && csOk wA.S0 && writesWithin wA.S0 [(0, 48, 65672)] &&
    wA.S0.regions == [65680, 16] &&
    wA.S1.reg .rsp == some (.ptr 0 48) && wA.S1.reg .r15 == some (.ptr 0 88) &&
    loadSym wA.S1.mem 0 56 8 == .reg .rsi && loadSym wA.S1.mem 0 64 8 == .load 1 0 8 &&
    loadSym wA.S1.mem 0 72 8 == .load 1 8 8 && loadSym wA.S1.mem 0 80 8 == .reg .rdx &&
    pushL.all (fun p => loadSym wA.S1.mem 0 p.2 8 == .reg p.1) && writesWithin wA.S1 [(0, 48, 65672)] &&
    wA.S1.regions == [65680, 16]) = true := by decide +kernel

theorem wO_ok : (wO.S0.reg .rdi == some (.reg .r15) && wO.S0.reg .rsi == some (.lit 0) &&
    wO.S0.reg .rdx == some (.lit 32768) && wO.S0.reg .rsp == some (.ptr 0 40) && wO.S0.reg .r15 == some (.reg .r15) &&
    writesWithin wO.S0 [(0, 40, 48)] && wO.S0.regions == [65680]) = true := by decide +kernel

theorem wM_ok : (wM.S0.reg .rsp == some (.ptr 0 48) && wM.S0.mem == [] &&
    wM.S1.reg .rdi == some (.load 2 0 8) && wM.S1.reg .rcx == some wS && wM.S1.reg .rax == some wS &&
    wM.S1.getR (.low .rdx .W64) == some (.lit 0) && wM.S1.reg .rsp == some (.ptr 0 48) &&
    loadSym wM.S1.mem 0 55 1 == lmS && writesWithin wM.S1 [(0, 55, 56)]) = true := by decide +kernel

theorem wM_d : (divState .W64 .rdi wM.S1).isSome = true := by decide +kernel
theorem lM1 : leafState (run code jumps [44, 96] 29 SM) 1 SM = wM.S1 := by rw [wM]; rfl

theorem wD1_ok : (wD1.S0.reg .rax == some w4S && wD1.S0.getR (.low .rdx .W64) == some (.lit 0) &&
    wD1.S0.reg .r13 == some q1S && wD1.S0.reg .rdi == some (.load 2 0 8)) = true := by decide +kernel
theorem wD1_d : (divState .W64 .rdi wD1.S0).isSome = true := by decide +kernel
theorem lD1 : leafState (run code jumps [48] 45 S1) 0 S1 = wD1.S0 := by rw [wD1]; rfl

theorem wD2_ok : (wD2.S0.reg .rax == some ceilS && wD2.S0.reg .rdx == some (.load 1 32 8) &&
    wD2.S0.reg .r13 == some q1S && wD2.S0.reg .rcx == some wS && wD2.S0.reg .r11 == some (.load 1 40 8) &&
    wD2.S0.reg .rbp == some (.load 1 24 8) && wD2.S0.reg .r15 == some (.lit 0) &&
    wD2.S0.reg .rdi == some (.load 2 0 8) && wD2.S0.reg .r8 == some (.load 1 8 8) &&
    wD2.S0.reg .r9 == some (.load 1 16 8) && wD2.S0.reg .rsp == some (.ptr 0 48) &&
    loadSym wD2.S0.mem 0 55 1 == lmS && writesWithin wD2.S0 [(0, 55, 56)] &&
    wD2.S0.regions == [65680, 48, 8, 24, 1]) = true := by decide +kernel

theorem wT_ok : (wT.S1.reg .r12 == some (.reg .r15) && wT.S1.reg .rbx == some (.reg .r13) &&
    (.r15 :: loopL).all (fun q => wT.S1.reg q == some (.reg q)) && wT.S1.mem == [] &&
    wT.S1.reg .rsp == some (.ptr 0 48) && wT.S3.reg .rsp == some (.ptr 0 48) &&
    wT.S3.reg .r12 == some laneS && wT.S3.reg .rbx == some (.reg .r13) &&
    (.r15 :: loopL).all (fun q => wT.S3.reg q == some (.reg q)) && wT.S3.mem == []) = true := by decide +kernel

theorem wR1_ok : (wR1.S0.reg .rbx == some (.bin .add .W64 (.reg .rbx) (.lit 1)) &&
    (.rsp :: .r12 :: .r15 :: loopL).all (fun q => wR1.S0.reg q == some (.reg q)) && wR1.S0.mem == [] &&
    wR1.S1.reg .r15 == some (.bin .add .W64 (.reg .r15) (.lit 1)) &&
    (.rsp :: loopL).all (fun q => wR1.S1.reg q == some (.reg q)) && wR1.S1.mem == [] &&
    wR1.S2.reg .rsi == some sidxS && (.rsp :: .rbx :: .r12 :: .r15 :: loopL).all (fun q => wR1.S2.reg q == some (.reg q)) &&
    wR1.S2.mem == []) = true := by decide +kernel

theorem wR2_ok : ([wR2.S1, wR2.S2].all fun S => loadSym S.mem 3 0 8 == .load 2 0 8 &&
      writesWithin S [(3, 0, 8)] && S.regions == [8, 8, 8, 8] && S.reg .rsp == some (.reg .rsp)) &&
    wR2.S1.reg .rbx == some (.bin .add .W64 (.reg .rbx) (.lit 1)) &&
    (.rsp :: .r12 :: .r15 :: loopL).all (fun q => wR2.S1.reg q == some (.reg q)) &&
    wR2.S2.reg .r15 == some (.bin .add .W64 (.reg .r15) (.lit 1)) &&
    (.rsp :: loopL).all (fun q => wR2.S2.reg q == some (.reg q)) = true := by decide +kernel

theorem wC_ok : (wC.S0.reg .rdi == some (.ptr 0 32856) && wC.S0.reg .rsi == some (.ptr 0 88) &&
    wC.S0.reg .rdx == some (.lit 32768) && wC.S0.reg .rsp == some (.ptr 0 40) &&
    wC.S0.reg .r14 == some (.bin .add .W64 (.load 0 72 8) (.bin .shl .W64 (.load 0 56 8) (.lit 15))) &&
    wC.S0.reg .rbx == some (.bin .add .W64 (.load 0 56 8) (.lit 1)) && wC.S0.reg .r12 == some (.ptr 0 32856) &&
    wC.S0.reg .r15 == some (.ptr 0 88) && writesWithin wC.S0 [(0, 40, 48)] && wC.S0.regions == [65680]) = true := by
  decide +kernel

theorem wC2_ok : (wC2.S0.reg .rdi == some (.reg .r14) && wC2.S0.reg .rsi == some (.reg .r12) &&
    wC2.S0.reg .rdx == some (.lit 32768) && wC2.S0.reg .rsp == some (.ptr 0 40) &&
    wC2.S0.reg .rbx == some (.reg .rbx) && wC2.S0.reg .r12 == some (.reg .r12) &&
    wC2.S0.reg .r14 == some (.reg .r14) && wC2.S0.reg .r15 == some (.reg .r15) &&
    writesWithin wC2.S0 [(0, 40, 48)] && wC2.S0.regions == [65680]) = true := by decide +kernel

theorem wC3_ok : (wC3.S0.reg .rsp == some (.ptr 0 48) && wC3.S0.reg .r15 == some (.reg .r15) &&
    loadSym wC3.S0.mem 0 56 8 == .reg .rbx && writesWithin wC3.S0 [(0, 56, 64)] && wC3.S0.regions == [65680] &&
    wC3.S1.reg .rsp == some (.ptr 0 65680) && pushL.all (fun p => wC3.S1.reg p.1 == some (.load 0 p.2 8)) &&
    writesWithin wC3.S1 [(0, 56, 64)] && wC3.S1.regions == [65680]) = true := by decide +kernel

/-! ## The model -/

/-- A zero-filled range reads as zero words. -/
theorem word_zero_of {d : DataMem} {a : BitVec 64} {n : Nat} (h : bytesOf d a n = List.replicate n 0)
    (hm : Mapped d a n) {o : Nat} (ho : o + 8 ≤ n) : word d (a + BitVec.ofNat 64 o) = 0 := by
  have hget : ∀ i < 8, d.get? (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = some ((fun _ => (0 : UInt8)) i) :=
    fun i hi => by
      rw [← add_ofNat_add]
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hm (o + i) (by omega))
      have hb := congrArg (fun l => l[o + i]?) h
      simp only [bytesOf, List.getElem?_map, List.getElem?_range (show o + i < n by omega), Option.map_some, hy,
        Option.getD_some, List.getElem?_replicate, show o + i < n by omega, ↓reduceIte] at hb
      rw [hy, hb]
  unfold word
  rw [loadInt_of_get? _ _ 8 _ hget]
  rfl

section
variable [XHostV]

/-- The frame: 65672 bytes below the return address, the callees' red zone first. -/
def F (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 65672
def clOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def capOf (m : MachineData) : BitVec 64 := word m.dmem (clOf m)
def outB (m : MachineData) : BitVec 64 := word m.dmem (clOf m + BitVec.ofNat 64 8)
def sOf (m : MachineData) : Nat := (m.regs.get64 .rsi).toNat
def eOf (m : MachineData) : Nat := (m.regs.get64 .rdx).toNat
def p0Of (m : MachineData) : BitVec 64 := word m.dmem (capOf m)
/-- `n_lanes`, as the fill's loop reads it. -/
def nW (m : MachineData) : BitVec 64 := word m.dmem (p0Of m)
def nN (m : MachineData) : Nat := (nW m).toNat
def lcA (m : MachineData) : BitVec 64 := word m.dmem (capOf m + BitVec.ofNat 64 8)
def lmA (m : MachineData) : BitVec 64 := word m.dmem (lcA m)
/-- The lane-major flag, its byte. -/
def lmB (m : MachineData) : BitVec 64 := wordN m.dmem (lmA m) 1
def nlA (m : MachineData) : BitVec 64 := word m.dmem (lcA m + BitVec.ofNat 64 8)
def rwA (m : MachineData) : BitVec 64 := word m.dmem (lcA m + BitVec.ofNat 64 16)
/-- `n_lanes` and `msg_rows` as `lane` reads them. -/
def nl2 (m : MachineData) : BitVec 64 := word m.dmem (nlA m)
def rw2 (m : MachineData) : BitVec 64 := word m.dmem (rwA m)
def msgP (m : MachineData) : BitVec 64 := word m.dmem (capOf m + BitVec.ofNat 64 16)
def msgL (m : MachineData) : BitVec 64 := word m.dmem (capOf m + BitVec.ofNat 64 24)
def roA (m : MachineData) : BitVec 64 := word m.dmem (capOf m + BitVec.ofNat 64 32)
def stA (m : MachineData) : BitVec 64 := word m.dmem (capOf m + BitVec.ofNat 64 40)
/-- `msg_rows` and `row_stride` as the fill reads them. -/
def rowsW (m : MachineData) : BitVec 64 := word m.dmem (roA m)
def strW (m : MachineData) : BitVec 64 := word m.dmem (stA m)

/-- `lane(t)`. -/
def laneOf (m : MachineData) (t : Nat) : BitVec 64 :=
  if lmB m = 0 then BitVec.ofNat 64 t else (nl2 m - 1 - BitVec.ofNat 64 t) * rw2 m
/-- The message index of lane `t`'s row `r`. -/
def idxOf (m : MachineData) (t r : Nat) : BitVec 64 := ((rowsW m - 1) &&& BitVec.ofNat 64 r) * strW m + laneOf m t
/-- Word `o` of item `i`: lane `x % n_lanes` at row `x / n_lanes`, `x = 4096 i + o`. -/
def valOf (m : MachineData) (i o : Nat) : BitVec 64 :=
  word m.dmem (msgP m + BitVec.ofNat 64 (8 * (idxOf m ((4096 * i + o) % nN m) ((4096 * i + o) / nN m)).toNat))
/-- Word `o` of item `i` as written: zero when there are no lanes. -/
def expOf (m : MachineData) (i o : Nat) : BitVec 64 := if nN m = 0 then 0 else valOf m i o
/-- The range's slots. -/
def outR (m : MachineData) : BitVec 64 := outB m + BitVec.ofNat 64 (32768 * sOf m)
def oLen (m : MachineData) : Nat := 32768 * (eOf m - sOf m)

/-- The precondition: the frame (with the callees' red zone), the closure's captures, the message and the range's
slots data memory, not wrapping, apart where read and written; every index the fill reads within the message (the
Rust panics otherwise); no address arithmetic wrapping (`eB`); the stack aligned and DF clear, as at a call. -/
structure Pre (m : MachineData) : Prop where
  kLo : 65672 ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (F m) 65680
  kNw : NoWrap (F m) 65680
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  eB : 4096 * eOf m + nN m < 2 ^ 64
  cMap : Mapped m.dmem (clOf m) 16
  cNw : NoWrap (clOf m) 16
  pMap : Mapped m.dmem (capOf m) 48
  pNw : NoWrap (capOf m) 48
  p0Map : Mapped m.dmem (p0Of m) 8
  p0Nw : NoWrap (p0Of m) 8
  lcMap : Mapped m.dmem (lcA m) 24
  lcNw : NoWrap (lcA m) 24
  lmMap : Mapped m.dmem (lmA m) 1
  lmNw : NoWrap (lmA m) 1
  nlMap : Mapped m.dmem (nlA m) 8
  nlNw : NoWrap (nlA m) 8
  rwMap : Mapped m.dmem (rwA m) 8
  rwNw : NoWrap (rwA m) 8
  roMap : Mapped m.dmem (roA m) 8
  roNw : NoWrap (roA m) 8
  stMap : Mapped m.dmem (stA m) 8
  stNw : NoWrap (stA m) 8
  mMap : Mapped m.dmem (msgP m) (8 * (msgL m).toNat)
  mNw : NoWrap (msgP m) (8 * (msgL m).toNat)
  oMap : Mapped m.dmem (outR m) (oLen m)
  oNw : NoWrap (outR m) (oLen m)
  ib : nN m ≠ 0 → ∀ i, sOf m ≤ i → i < eOf m → ∀ o < 4096,
    (idxOf m ((4096 * i + o) % nN m) ((4096 * i + o) / nN m)).toNat < (msgL m).toNat
  kc : Apart (F m) 65680 (clOf m) 16
  kp : Apart (F m) 65680 (capOf m) 48
  kp0 : Apart (F m) 65680 (p0Of m) 8
  klc : Apart (F m) 65680 (lcA m) 24
  klm : Apart (F m) 65680 (lmA m) 1
  knl : Apart (F m) 65680 (nlA m) 8
  krw : Apart (F m) 65680 (rwA m) 8
  kro : Apart (F m) 65680 (roA m) 8
  kst : Apart (F m) 65680 (stA m) 8
  km : Apart (F m) 65680 (msgP m) (8 * (msgL m).toNat)
  ko : Apart (F m) 65680 (outR m) (oLen m)
  op : Apart (outR m) (oLen m) (capOf m) 48
  op0 : Apart (outR m) (oLen m) (p0Of m) 8
  olc : Apart (outR m) (oLen m) (lcA m) 24
  olm : Apart (outR m) (oLen m) (lmA m) 1
  onl : Apart (outR m) (oLen m) (nlA m) 8
  orw : Apart (outR m) (oLen m) (rwA m) 8
  oro : Apart (outR m) (oLen m) (roA m) 8
  ost : Apart (outR m) (oLen m) (stA m) 8
  om : Apart (outR m) (oLen m) (msgP m) (8 * (msgL m).toNat)
  pp0 : Apart (capOf m) 48 (p0Of m) 8
  plc : Apart (capOf m) 48 (lcA m) 24
  plm : Apart (capOf m) 48 (lmA m) 1
  p0lc : Apart (p0Of m) 8 (lcA m) 24
  p0lm : Apart (p0Of m) 8 (lmA m) 1
  lclm : Apart (lcA m) 24 (lmA m) 1
  lcnl : Apart (lcA m) 24 (nlA m) 8
  lcrw : Apart (lcA m) 24 (rwA m) 8
  nlrw : Apart (nlA m) 8 (rwA m) 8
  rost : Apart (roA m) 8 (stA m) 8
  rom : Apart (roA m) 8 (msgP m) (8 * (msgL m).toNat)
  stm : Apart (stA m) 8 (msgP m) (8 * (msgL m).toNat)

/-- The postcondition: word `o` of each item `i` of the range in its slot; every other byte as it was but the slots
and the frame; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (∀ i, sOf m ≤ i → i < eOf m → ∀ o < 4096,
    word m'.dmem (outB m + BitVec.ofNat 64 (32768 * i + 8 * o)) = expOf m i o) ∧
  SameOutside m.dmem m'.dmem (fun p => InRange (outR m) (oLen m) p ∨ InRange (F m) 65672 p) ∧ Saved m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- What every point keeps: the bytes outside the slots and the frame, data memory, DF. -/
structure Fix (m d : MachineData) : Prop where
  frame : SameOutside m.dmem d.dmem (fun p => InRange (outR m) (oLen m) p ∨ InRange (F m) 65672 p)
  kept : Kept m.dmem d.dmem
  df : d.df = m.df

/-- The frame's words every point between items keeps: the captures' pointer, the slots' base, the range's end, the
pushes. -/
structure Locals (m d : MachineData) : Prop where
  w64 : word d.dmem (F m + BitVec.ofNat 64 64) = capOf m
  w72 : word d.dmem (F m + BitVec.ofNat 64 72) = outB m
  w80 : word d.dmem (F m + BitVec.ofNat 64 80) = m.regs.get64 .rdx
  push : ∀ p ∈ pushL, word d.dmem (F m + BitVec.ofNat 64 p.2) = m.regs.get64 p.1

/-- Items `s..i` in their slots. -/
def Done (m : MachineData) (d : DataMem) (i : Nat) : Prop :=
  ∀ i', sOf m ≤ i' → i' < i → ∀ o < 4096, word d (outB m + BitVec.ofNat 64 (32768 * i' + 8 * o)) = expOf m i' o

omit [XHostV] in
theorem f_add (m : MachineData) : F m + BitVec.ofNat 64 65672 = rspOf m := BitVec.sub_add_cancel _ _

omit [XHostV] in
theorem f_nat {m : MachineData} (hpre : Pre m) : (F m).toNat + 65672 = (rspOf m).toNat := by
  have h := hpre.kLo
  unfold F
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

omit [XHostV] in
theorem f_al {m : MachineData} (hpre : Pre m) : (F m).toNat % 16 = 0 := by
  have h := f_nat hpre
  have h2 := hpre.al
  omega

omit [XHostV] in
/-- A capture's word, kept by every point's frame. -/
theorem rdW {m d : MachineData} (hpre : Pre m) (hfx : Fix m d) {a : BitVec 64} {n o : Nat}
    (h1 : Apart (F m) 65680 a n) (h2 : Apart (outR m) (oLen m) a n) (hn : NoWrap a n) (ho : o + 8 ≤ n) :
    word d.dmem (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) :=
  hfx.frame.word fun j hj => not_or.mpr ⟨h2.notIn hpre.oNw hn (Nat.le_refl _) ho hj,
    h1.notIn hpre.kNw hn (by decide) ho hj⟩

omit [XHostV] in
theorem rdW0 {m d : MachineData} (hpre : Pre m) (hfx : Fix m d) {a : BitVec 64} {n : Nat}
    (h1 : Apart (F m) 65680 a n) (h2 : Apart (outR m) (oLen m) a n) (hn : NoWrap a n) (ho : 8 ≤ n) :
    word d.dmem a = word m.dmem a := by
  have h := rdW hpre hfx h1 h2 hn (o := 0) (by omega)
  rwa [BitVec.add_zero] at h

omit [XHostV] in
/-- A slot word's address within the range. -/
theorem slot_eq {m : MachineData} {i o : Nat} (hi : sOf m ≤ i) :
    outB m + BitVec.ofNat 64 (32768 * i + 8 * o) = outR m + BitVec.ofNat 64 (32768 * (i - sOf m) + 8 * o) := by
  unfold outR
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 32768 * sOf m + (32768 * (i - sOf m) + 8 * o) = 32768 * i + 8 * o by
    rw [Nat.mul_sub]; have : 32768 * sOf m ≤ 32768 * i := Nat.mul_le_mul_left _ hi; omega]

omit [XHostV] in
theorem fix_step {m d d' : MachineData} (h : Fix m d) {R : BitVec 64 → Prop} (hf : SameOutside d.dmem d'.dmem R)
    (hR : ∀ p, R p → InRange (outR m) (oLen m) p ∨ InRange (F m) 65672 p) (hk : Kept d.dmem d'.dmem)
    (hdf : d'.df = d.df) : Fix m d' :=
  ⟨(h.frame.trans hf).mono fun p hp => hp.elim id (hR p), h.kept.trans hk, hdf.trans h.df⟩

/-- The frame words a step keeps: the locals from 64 to 88 and the pushes. -/
def KeepsLoc (m : MachineData) (d d' : DataMem) : Prop :=
  ∀ o, (64 ≤ o ∧ o + 8 ≤ 88) ∨ (65624 ≤ o ∧ o + 8 ≤ 65672) →
    word d' (F m + BitVec.ofNat 64 o) = word d (F m + BitVec.ofNat 64 o)

omit [XHostV] in
theorem push_off : ∀ p ∈ pushL, 65624 ≤ p.2 ∧ p.2 + 8 ≤ 65672 := by decide

omit [XHostV] in
theorem loc_step {m d d' : MachineData} (h : Locals m d) (hk : KeepsLoc m d.dmem d'.dmem) : Locals m d' :=
  ⟨(hk 64 (.inl ⟨by decide, by decide⟩)).trans h.w64, (hk 72 (.inl ⟨by decide, by decide⟩)).trans h.w72,
    (hk 80 (.inl ⟨by decide, by decide⟩)).trans h.w80, fun p hp => by
      rw [hk p.2 (.inr (push_off p hp))]
      exact h.push p hp⟩

omit [XHostV] in
/-- A frame confined below 64 or from 88 to 65624 keeps the locals. -/
theorem keeps_of {m : MachineData} (hpre : Pre m) {d d' : DataMem} {lo n : Nat}
    (hf : SameOutside d d' (InRange (F m + BitVec.ofNat 64 lo) n)) (hn : lo + n ≤ 64 ∨ (88 ≤ lo ∧ lo + n ≤ 65624)) :
    KeepsLoc m d d' := fun o ho => hf.word fun j hj => by
  have k0 := hpre.kNw
  unfold NoWrap at k0
  range_omega

omit [XHostV] in
theorem done_step {m : MachineData} {d d' : DataMem} {i : Nat} (h : Done m d i)
    (hk : ∀ i', sOf m ≤ i' → i' < i → ∀ o < 4096,
      word d' (outB m + BitVec.ofNat 64 (32768 * i' + 8 * o)) = word d (outB m + BitVec.ofNat 64 (32768 * i' + 8 * o))) :
    Done m d' i := fun i' h1 h2 o ho => (hk i' h1 h2 o ho).trans (h i' h1 h2 o ho)

omit [XHostV] in
/-- A frame within the frame region keeps every slot. -/
theorem slots_of {m : MachineData} (hpre : Pre m) {d d' : DataMem} {lo n : Nat}
    (hf : SameOutside d d' (InRange (F m + BitVec.ofNat 64 lo) n)) (hn : lo + n ≤ 65680) {i : Nat} (hi : i ≤ eOf m) :
    ∀ i', sOf m ≤ i' → i' < i → ∀ o < 4096,
      word d' (outB m + BitVec.ofNat 64 (32768 * i' + 8 * o)) = word d (outB m + BitVec.ofNat 64 (32768 * i' + 8 * o)) :=
  fun i' h1 h2 o ho => by
    rw [slot_eq h1]
    have hw : 32768 * (i' - sOf m) + 8 * o + 8 ≤ oLen m := by
      unfold oLen
      have : i' - sOf m + 1 ≤ eOf m - sOf m := by omega
      have := Nat.mul_le_mul_left 32768 this
      rw [Nat.mul_add] at this
      omega
    refine hf.word fun j hj hin => ?_
    have h := hpre.ko.notIn hpre.kNw hpre.oNw (n := 65680) (Nat.le_refl _) hw hj
    by_cases h0 : n = 0
    · subst h0; exact absurd hin (by unfold InRange; omega)
    exact h (hin.widen hn hpre.kNw (by omega))

/-- At the item loop's head: items `s..i` in their slots. -/
structure IH (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 24)
  ge : sOf m ≤ i
  lt : i < eOf m
  rsp : rspOf st.data = F m + BitVec.ofNat 64 48
  r15 : st.data.regs.get64 .r15 = F m + BitVec.ofNat 64 88
  w56 : word st.data.dmem (F m + BitVec.ofNat 64 56) = BitVec.ofNat 64 i
  loc : Locals m st.data
  fix : Fix m st.data
  done : Done m st.data.dmem i

/-- Back from `memset`: the item's buffer zero. -/
structure AS (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 29)
  ge : sOf m ≤ i
  lt : i < eOf m
  rsp : rspOf st.data = F m + BitVec.ofNat 64 48
  w56 : word st.data.dmem (F m + BitVec.ofNat 64 56) = BitVec.ofNat 64 i
  loc : Locals m st.data
  fix : Fix m st.data
  done : Done m st.data.dmem i
  buf : ∀ o < 4096, word st.data.dmem (F m + BitVec.ofNat 64 (88 + 8 * o)) = 0

/-- The fill done: the item's buffer written. -/
structure AD (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 96)
  ge : sOf m ≤ i
  lt : i < eOf m
  rsp : rspOf st.data = F m + BitVec.ofNat 64 48
  w56 : word st.data.dmem (F m + BitVec.ofNat 64 56) = BitVec.ofNat 64 i
  loc : Locals m st.data
  fix : Fix m st.data
  done : Done m st.data.dmem i
  buf : ∀ o < 4096, word st.data.dmem (F m + BitVec.ofNat 64 (88 + 8 * o)) = expOf m i o

/-- The frame environment, a call's return address `ret`. -/
abbrev EF (m d : MachineData) (ret : BitVec 64) : Env := Env.ofMachine d [(F m, 65680)] (fun _ => 0) ret

omit [XHostV] in
theorem wf_EF {m d : MachineData} (hpre : Pre m) (hfx : Fix m d) (ret : BitVec 64) : (EF m d ret).WF :=
  Env.wf_of ⟨⟨hpre.kMap.of_kept hfx.kept, hpre.kNw⟩, trivial⟩ (List.pairwise_singleton _ _)

theorem match_SF {m d : MachineData} (hsp : rspOf d = F m + BitVec.ofNat 64 48) (ret : BitVec 64) :
    Match (EF m d ret) SF d :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨hsp.trans (eval_ptr rfl 48).symm, trivial⟩ trivial trivial trivial

omit [XHostV] in
/-- A walk confined to the frame keeps every point's frame. -/
theorem frame_in {m : MachineData} (hpre : Pre m) {d d' : DataMem} {lo n : Nat}
    (hf : SameOutside d d' (InRange (F m + BitVec.ofNat 64 lo) n)) (hn : lo + n ≤ 65672) :
    ∀ p, InRange (F m + BitVec.ofNat 64 lo) n p → InRange (outR m) (oLen m) p ∨ InRange (F m) 65672 p := by
  intro p hp
  by_cases h0 : n = 0
  · subst h0; exact absurd hp (by unfold InRange; omega)
  exact .inr (hp.widen hn (hpre.kNw.mono (by decide)) (by omega))

theorem hframe {m d : MachineData} {S : SState} {d' : MachineData} {ret : BitVec 64}
    (hm : Match (EF m d ret) S d') (hwf : (EF m d ret).WF) (hpre : Pre m) {lo hi : Nat}
    (hww : writesWithin S [(0, lo, hi)] = true) (hhi : hi ≤ 65680) :
    SameOutside d.dmem d'.dmem (InRange (F m + BitVec.ofNat 64 lo) (hi - lo)) :=
  hm.sameOutside_range hwf hww (r := 0) (sz := 65680) (lo := lo) (hi := hi) rfl (hpre.kNw.mono hhi)
    (by simp)

omit [XHostV] in
theorem f_off {m : MachineData} (hpre : Pre m) {o : Nat} (ho : o < 65680) :
    (F m + BitVec.ofNat 64 o).toNat = (F m).toNat + o := by
  have k0 := hpre.kNw
  unfold NoWrap at k0
  rw [toNat_add_ofNat _ _ (by omega)]

omit [XHostV] in
theorem buf_addr (m : MachineData) (o : Nat) :
    F m + BitVec.ofNat 64 88 + BitVec.ofNat 64 (8 * o) = F m + BitVec.ofNat 64 (88 + 8 * o) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **The buffer zeroed**: `memset`. -/
theorem toSet {k : Nat} (hp : Placed code k) (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post)
    {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState) (hH : IH k m i st) :
    Eventually (stepX) (AS k m i) st := by
  have k0 := hpre.kNw
  unfold NoWrap at k0
  have hfal := f_al hpre
  have hwf := wf_EF hpre hH.fix (Host.addrOf (k + 29)).toBitVec
  have hm := match_SF (m := m) hH.rsp (Host.addrOf (k + 29)).toBitVec
  have hok := wO_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hdi, hsi⟩, hdx⟩, hsp⟩, h15⟩, hww⟩, hr⟩ := hok
  refine walk_then hp wO hwf (by walk_ret) hH.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 := hframe hm1 hwf hpre hww (by decide)
  have hk1 := hm1.kept hwf
  have hsp1 : rspOf st1.data = F m + BitVec.ofNat 64 40 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 40)
  have hdst : Memset.dst st1.data = F m + BitVec.ofNat 64 88 := (hm1.regs .rdi _ hdi).trans hH.r15
  have hlen : Memset.len st1.data = 32768 := by
    unfold Memset.len
    rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ hdx]
    rfl
  have hzone : Memset.zone st1.data = F m := by
    unfold Memset.zone
    rw [hsp1, BitVec.add_sub_cancel]
  have hbyte : Memset.byte st1.data = 0 := by
    unfold Memset.byte
    rw [show reg st1.data .rsi = _ from hm1.regs .rsi _ hsi]
    simp only [Sym.eval]
    rfl
  have hkst : Kept m.dmem st1.data.dmem := hH.fix.kept.trans hk1
  have hpreS : Memset.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try simp only [hdst, hlen, hzone]
    · exact (hpre.kMap.shift (o := 88) (n' := 32768) (by decide)).of_kept hkst
    · exact hpre.kNw.shift (by decide) (by decide)
    · exact (hpre.kMap.mono (n' := 48) (by decide)).of_kept hkst
    · exact hpre.kNw.mono (by decide)
    · unfold Apart; rw [f_off hpre (by decide)]; omega
    · rw [hsp1, f_off hpre (by decide)]; omega
    · exact hm1.df.trans (hH.fix.df.trans hpre.df)
  refine call_leaf hpc1 hms hpreS fun st2 hpc2 hsp2 hQ => .done _ ?_
  obtain ⟨hz, -, hf2, hsv⟩ := hQ
  rw [hdst, hlen, hbyte] at hz
  rw [hdst, hlen, hzone] at hf2
  have hf2' : SameOutside st1.data.dmem st2.data.dmem (InRange (F m + BitVec.ofNat 64 0) 32856) :=
    hf2.mono fun p h => by
      rcases h with h | h <;> revert h <;> range_omega
  have hkl : KeepsLoc m st.data.dmem st2.data.dmem := fun o ho => by
    rw [hf2.word fun j hj => by rintro (h | h) <;> revert h <;> range_omega, hf1.word fun j hj => by range_omega]
  have hk2 : Kept st1.data.dmem st2.data.dmem := hsv.2.1
  refine ⟨hpc2, hH.ge, hH.lt, hsp2.trans (by rw [hsp1, BitVec.add_assoc]; rfl), ?_, loc_step hH.loc hkl,
    fix_step (fix_step hH.fix hf1 (frame_in hpre hf1 (by decide)) hk1 hm1.df) hf2' (frame_in hpre hf2' (by decide)) hk2
      hsv.2.2,
    done_step (done_step hH.done (slots_of hpre hf1 (by decide) (Nat.le_of_lt hH.lt)))
      (slots_of hpre hf2' (by decide) (Nat.le_of_lt hH.lt)), fun o ho => ?_⟩
  · rw [hf2.word fun j hj => by rintro (h | h) <;> revert h <;> range_omega, hf1.word fun j hj => by range_omega]
    exact hH.w56
  · rw [← buf_addr]
    exact word_zero_of hz ((hpre.kMap.shift (o := 88) (n' := 32768) (by decide)).of_kept (hkst.trans hk2)) (by omega)

omit [XHostV] in
/-- Memcpy's precondition for a copy within the frame or to a slot, from its parts. -/
theorem cpyPre {m : MachineData} (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem) (hdf : d.df = m.df)
    (hsp : rspOf d = F m + BitVec.ofNat 64 40) {dst src : BitVec 64} (hdst : Memcpy.dst d = dst)
    (hsrc : Memcpy.src d = src) (hlen : Memcpy.len d = 32768) (hdm : Mapped m.dmem dst 32768) (hdn : NoWrap dst 32768)
    (hsm : Mapped m.dmem src 32768) (hsn : NoWrap src 32768) (hds : Apart dst 32768 src 32768)
    (hdz : Apart dst 32768 (F m) 48) (hsz : Apart src 32768 (F m) 48) : Memcpy.Pre d := by
  have k0 := hpre.kNw
  unfold NoWrap at k0
  have hfal := f_al hpre
  have hzone : Memcpy.zone d = F m := by unfold Memcpy.zone; rw [hsp, BitVec.add_sub_cancel]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try simp only [hdst, hsrc, hlen, hzone]
  · exact hdm.of_kept hk
  · exact hdn
  · exact hsm.of_kept hk
  · exact hsn
  · exact hds
  · exact (hpre.kMap.mono (n' := 48) (by decide)).of_kept hk
  · exact hpre.kNw.mono (by decide)
  · exact hdz
  · exact hsz
  · rw [hsp, f_off hpre (by decide)]; omega
  · exact hdf.trans hpre.df

omit [XHostV] in
theorem slotA_eq {m : MachineData} {i : Nat} (hi : sOf m ≤ i) :
    word m.dmem (clOf m + BitVec.ofNat 64 8) + (BitVec.ofNat 64 i <<< 15) =
      outR m + BitVec.ofNat 64 (32768 * (i - sOf m)) := by
  have h := slot_eq (m := m) (o := 0) hi
  simp only [Nat.mul_zero, Nat.add_zero] at h
  rw [← h]
  unfold outB
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- **The item copied out**: the buffer to the return value, then to its slot; the head with `i + 1`, or the
return. -/
theorem copy {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState) (hH : AD k m i st) :
    Eventually (stepX) (fun st' => Ret m st' ∨ IH k m (i + 1) st') st := by
  have k0 := hpre.kNw; have o0 := hpre.oNw; have ko := hpre.ko
  unfold NoWrap at k0 o0
  unfold Apart at ko
  have hge := hH.ge; have hlt := hH.lt
  have hfn := f_nat hpre
  have hl : eOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  have hwf := wf_EF hpre hH.fix (Host.addrOf (k + 107)).toBitVec
  have hm := match_SF (m := m) hH.rsp (Host.addrOf (k + 107)).toBitVec
  have hok := wC_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hdi, hsi⟩, hdx⟩, hsp⟩, h14⟩, hbx⟩, h12⟩, h15⟩, hww⟩, hr⟩ := hok
  refine walk_then hp wC hwf (by walk_ret) hH.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 := hframe hm1 hwf hpre hww (by decide)
  have hk1 := hm1.kept hwf
  have hkst1 : Kept m.dmem st1.data.dmem := hH.fix.kept.trans hk1
  have hsp1 : rspOf st1.data = F m + BitVec.ofNat 64 40 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 40)
  have hL : ∀ o, o + 8 ≤ 65680 → (Sym.load 0 o 8).eval (EF m st.data (Host.addrOf (k + 107)).toBitVec) =
      word st.data.dmem (F m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 0) rfl (hpre.kMap.of_kept hH.fix.kept) ho
  have hpre1 := cpyPre hpre hkst1 (hm1.df.trans hH.fix.df) hsp1 (dst := F m + BitVec.ofNat 64 32856)
    (src := F m + BitVec.ofNat 64 88) ((hm1.regs .rdi _ hdi).trans (eval_ptr rfl 32856))
    ((hm1.regs .rsi _ hsi).trans (eval_ptr rfl 88))
    (by unfold Memcpy.len; rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ hdx]; rfl)
    (hpre.kMap.shift (by decide)) (hpre.kNw.shift (by decide) (by decide)) (hpre.kMap.shift (by decide))
    (hpre.kNw.shift (by decide) (by decide)) (by unfold Apart; rw [f_off hpre (by decide), f_off hpre (by decide)]; omega)
    (by unfold Apart; rw [f_off hpre (by decide)]; omega) (by unfold Apart; rw [f_off hpre (by decide)]; omega)
  refine call_leaf hpc1 hmc hpre1 fun st2 hpc2 hsp2 hQ2 => ?_
  obtain ⟨hb2, -, hf2, hsv2⟩ := hQ2
  have hzone1 : Memcpy.zone st1.data = F m := by unfold Memcpy.zone; rw [hsp1, BitVec.add_sub_cancel]
  have hdst1 : Memcpy.dst st1.data = F m + BitVec.ofNat 64 32856 := (hm1.regs .rdi _ hdi).trans (eval_ptr rfl 32856)
  have hsrc1 : Memcpy.src st1.data = F m + BitVec.ofNat 64 88 := (hm1.regs .rsi _ hsi).trans (eval_ptr rfl 88)
  have hlen1 : Memcpy.len st1.data = 32768 := by
    unfold Memcpy.len; rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ hdx]; rfl
  rw [hdst1, hsrc1, hlen1] at hb2
  rw [hdst1, hlen1, hzone1] at hf2
  have hf2' : SameOutside st1.data.dmem st2.data.dmem (InRange (F m + BitVec.ofNat 64 0) 65624) :=
    hf2.mono fun p h => by rcases h with h | h <;> revert h <;> range_omega
  have hkst2 : Kept m.dmem st2.data.dmem := hkst1.trans hsv2.2.1
  have hsp2' : rspOf st2.data = F m + BitVec.ofNat 64 48 := hsp2.trans (by rw [hsp1, BitVec.add_assoc]; rfl)
  -- The second copy, to the slot.
  have hfx2 : Fix m st2.data := fix_step (fix_step hH.fix hf1 (frame_in hpre hf1 (by decide)) hk1 hm1.df) hf2'
    (frame_in hpre hf2' (by decide)) hsv2.2.1 hsv2.2.2
  have hwf2 := wf_EF hpre hfx2 (Host.addrOf (k + 111)).toBitVec
  have hm2 := match_SF (m := m) hsp2' (Host.addrOf (k + 111)).toBitVec
  have hok := wC2_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨di2, si2⟩, dx2⟩, sp2⟩, bx2⟩, r12_2⟩, r14_2⟩, r15_2⟩, ww2⟩, rr2⟩ := hok
  refine walk_then hp wC2 hwf2 (by walk_ret) hpc2 hm2 ⟨fun st3 ⟨hm3, _, hpc3⟩ => ?_, trivial⟩
  have hf3 := hframe hm3 hwf2 hpre ww2 (by decide)
  have hk3 := hm3.kept hwf2
  have hsp3 : rspOf st3.data = F m + BitVec.ofNat 64 40 := (hm3.regs .rsp _ sp2).trans (eval_ptr rfl 40)
  have h14s : st2.data.regs.get64 .r14 = outR m + BitVec.ofNat 64 (32768 * (i - sOf m)) := by
    rw [hsv2.1 .r14 rfl, hm1.regs .r14 _ h14]
    show BinOp.apply .add .W64 ((Sym.load 0 72 8).eval _) (BinOp.apply .shl .W64 ((Sym.load 0 56 8).eval _)
      (BitVec.ofNat 64 15)) = _
    rw [hL 72 (by decide), hL 56 (by decide), hH.w56, hH.loc.w72]
    simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 15) = 15 from rfl]
    exact slotA_eq hge
  have hslot : 32768 * (i - sOf m) + 32768 ≤ oLen m := by
    unfold oLen
    have : i - sOf m + 1 ≤ eOf m - sOf m := by omega
    have := Nat.mul_le_mul_left 32768 this
    rw [Nat.mul_add] at this
    omega
  have hkst3 : Kept m.dmem st3.data.dmem := hkst2.trans hk3
  have hr12 : st2.data.regs.get64 .r12 = F m + BitVec.ofNat 64 32856 :=
    (hsv2.1 .r12 rfl).trans ((hm1.regs .r12 _ h12).trans (eval_ptr rfl 32856))
  have hdst3 : Memcpy.dst st3.data = outR m + BitVec.ofNat 64 (32768 * (i - sOf m)) :=
    (hm3.regs .rdi _ di2).trans h14s
  have hsrc3 : Memcpy.src st3.data = F m + BitVec.ofNat 64 32856 := (hm3.regs .rsi _ si2).trans hr12
  have hlen3 : Memcpy.len st3.data = 32768 := by
    unfold Memcpy.len; rw [show reg st3.data .rdx = _ from hm3.regs .rdx _ dx2]; rfl
  have hsF : Apart (outR m + BitVec.ofNat 64 (32768 * (i - sOf m))) 32768 (F m + BitVec.ofNat 64 32856) 32768 :=
    hpre.ko.symm.shift hpre.oNw hpre.kNw hslot (by decide) (by decide) (by decide)
  have hsZ : Apart (outR m + BitVec.ofNat 64 (32768 * (i - sOf m))) 32768 (F m) 48 := by
    have h := hpre.ko.symm.shift hpre.oNw hpre.kNw (o' := 0) (m' := 48) hslot (by decide) (by decide) (by decide)
    rwa [BitVec.add_zero] at h
  have hpre3 := cpyPre hpre hkst3 (hm3.df.trans hfx2.df) hsp3 hdst3 hsrc3 hlen3 (hpre.oMap.shift hslot)
    (hpre.oNw.shift hslot (by decide)) (hpre.kMap.shift (by decide)) (hpre.kNw.shift (by decide) (by decide)) hsF hsZ
    (by unfold Apart; rw [f_off hpre (by decide)]; omega)
  refine call_leaf hpc3 hmc hpre3 fun st4 hpc4 hsp4 hQ4 => ?_
  obtain ⟨hb4, -, hf4, hsv4⟩ := hQ4
  have hzone3 : Memcpy.zone st3.data = F m := by unfold Memcpy.zone; rw [hsp3, BitVec.add_sub_cancel]
  rw [hdst3, hsrc3, hlen3] at hb4
  rw [hdst3, hlen3, hzone3] at hf4
  have hkst4 : Kept m.dmem st4.data.dmem := hkst3.trans hsv4.2.1
  have hfx4 : Fix m st4.data := fix_step (fix_step hfx2 hf3 (frame_in hpre hf3 (by decide)) hk3 hm3.df) hf4
    (fun p h => by
      rcases h with h | h
      · exact .inl (h.widen hslot hpre.oNw (by decide))
      · exact .inr (h.mono (by decide))) hsv4.2.1 hsv4.2.2
  have hsp4' : rspOf st4.data = F m + BitVec.ofNat 64 48 := hsp4.trans (by rw [hsp3, BitVec.add_assoc]; rfl)
  -- The frame words kept from `st` to `st4`.
  have hkl : KeepsLoc m st.data.dmem st4.data.dmem := fun o ho => by
    rw [hf4.word fun j hj => by rintro (h | h) <;> revert h <;> range_omega,
      hf3.word fun j hj => by range_omega,
      hf2.word fun j hj => by rintro (h | h) <;> revert h <;> range_omega,
      hf1.word fun j hj => by range_omega]
  have hloc4 : Locals m st4.data := loc_step hH.loc hkl
  have hrbx : st4.data.regs.get64 .rbx = BitVec.ofNat 64 (i + 1) := by
    rw [hsv4.1 .rbx rfl, hm3.regs .rbx _ bx2, show (Sym.reg .rbx).eval _ = st2.data.regs.get64 .rbx from rfl,
      hsv2.1 .rbx rfl, hm1.regs .rbx _ hbx]
    show BinOp.apply .add .W64 ((Sym.load 0 56 8).eval _) (BitVec.ofNat 64 1) = _
    rw [hL 56 (by decide), hH.w56]
    simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
  have hr15 : st4.data.regs.get64 .r15 = F m + BitVec.ofNat 64 88 := by
    rw [hsv4.1 .r15 rfl, hm3.regs .r15 _ r15_2, show (Sym.reg .r15).eval _ = st2.data.regs.get64 .r15 from rfl,
      hsv2.1 .r15 rfl, hm1.regs .r15 _ h15]
    exact eval_ptr rfl 88
  have hslotw : ∀ o < 4096, word st4.data.dmem (outB m + BitVec.ofNat 64 (32768 * i + 8 * o)) = expOf m i o := by
    intro o ho
    rw [slot_eq hge, show 32768 * (i - sOf m) + 8 * o = 32768 * (i - sOf m) + 8 * o from rfl, ← BitVec.ofNat_add_ofNat,
      ← BitVec.add_assoc,
      word_of_bytesOf hb4 ((hpre.kMap.shift (o := 32856) (n' := 32768) (by decide)).of_kept hkst3)
        ((hpre.oMap.shift hslot).of_kept hkst4) (by omega),
      hf3.word fun j hj => by range_omega,
      word_of_bytesOf hb2 ((hpre.kMap.shift (o := 88) (n' := 32768) (by decide)).of_kept hkst1)
        ((hpre.kMap.shift (o := 32856) (n' := 32768) (by decide)).of_kept hkst2) (by omega),
      hf1.word fun j hj => by range_omega, buf_addr]
    exact hH.buf o ho
  have hdone4 : Done m st4.data.dmem (i + 1) := by
    intro i' h1 h2 o ho
    rcases Nat.lt_or_ge i' i with hi' | hi'
    · have hlt' : 32768 * (i' - sOf m) + 32768 ≤ 32768 * (i - sOf m) := by
        have : i' - sOf m + 1 ≤ i - sOf m := by omega
        have := Nat.mul_le_mul_left 32768 this
        rw [Nat.mul_add] at this
        omega
      rw [slot_eq h1, hf4.word fun j hj => by rintro (h | h) <;> revert h <;> range_omega,
        hf3.word fun j hj => by range_omega, hf2.word fun j hj => by rintro (h | h) <;> revert h <;> range_omega,
        hf1.word fun j hj => by range_omega, ← slot_eq h1]
      exact hH.done i' h1 hi' o ho
    · obtain rfl : i' = i := by omega
      exact hslotw o ho
  have hwf4 := wf_EF hpre hfx4 0
  have hm4 := match_SF (m := m) hsp4' 0
  have hok := wC3_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨sp5, r15_5⟩, w56_5⟩, ww5⟩, rr5⟩, sp6⟩, pops6⟩, ww6⟩, rr6⟩ := hok
  have hL4 : ∀ o, o + 8 ≤ 65680 → (Sym.load 0 o 8).eval (EF m st4.data 0) = word st4.data.dmem (F m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl (hpre.kMap.of_kept hkst4) ho
  have he : word st4.data.dmem (F m + BitVec.ofNat 64 80) = BitVec.ofNat 64 (eOf m) := by
    rw [hloc4.w80]
    exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt hl).symm)
  have hcond : ∀ b : Bool, (SBool.not (SBool.cmp .eq .W64 (.reg .rbx) (.load 0 80 8))).eval (EF m st4.data 0) = b →
      (b = true ↔ i + 1 ≠ eOf m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64] at hb
    rw [show (Sym.reg .rbx).eval (EF m st4.data 0) = _ from hrbx, hL4 80 (by decide), he] at hb
    rw [← hb]
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    constructor
    · intro h h'; exact h (by rw [h'])
    · intro h h'
      apply h
      have := congrArg BitVec.toNat h'
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hl] at this
  refine walk_then hp wC3 hwf4 (by walk_ret) hpc4 hm4 ⟨fun st5 ⟨hm5, hc5, hpc5⟩ => .done _ (.inr ?_),
    fun st5 ⟨hm5, hc5, hpc5⟩ => .done _ (.inl ?_), trivial⟩
  · have hn := (hcond _ hc5.1).mp rfl
    have hf5 := hframe hm5 hwf4 hpre ww5 (by decide)
    refine ⟨hpc5, by omega, by omega, (hm5.regs .rsp _ sp5).trans (eval_ptr rfl 48), (hm5.regs .r15 _ r15_5).trans hr15,
      ?_, loc_step hloc4 (keeps_of hpre hf5 (by decide)),
      fix_step hfx4 hf5 (frame_in hpre hf5 (by decide)) (hm5.kept hwf4) hm5.df,
      done_step hdone4 (slots_of hpre hf5 (by decide) (by omega))⟩
    rw [hm5.word hwf4 (r := 0) (sz := 65680) (by rw [rr5]; rfl) rfl (by decide), w56_5]
    exact hrbx
  · have hn : i + 1 = eOf m := by
      have := hcond _ hc5.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    have hf6 := hframe hm5 hwf4 hpre ww6 (by decide)
    have hfx6 := fix_step hfx4 hf6 (frame_in hpre hf6 (by decide)) (hm5.kept hwf4) hm5.df
    have hret : word st4.data.dmem (F m + BitVec.ofNat 64 65672) = word m.dmem (rspOf m) := by
      rw [hfx4.frame.word fun j hj => by rintro (h | h) <;> revert h <;> range_omega, f_add]
    have hpc' : st5.pc = Int64.ofBitVec ((Sym.load 0 65672 8).eval (EF m st4.data 0)) := hpc5
    refine ⟨by rw [hpc', hL4 65672 (by decide), hret]; rfl,
      (hm5.regs .rsp _ sp6).trans ((eval_ptr rfl 65680).trans (by rw [← f_add m, BitVec.add_assoc]; rfl)),
      fun i' h1 h2 o ho => ?_, hfx6.frame, fun r hr => ?_, hfx6.kept, hfx6.df⟩
    · rw [(slots_of hpre hf6 (by decide) (Nat.le_refl _)) i' h1 h2 o ho]
      exact hdone4 i' h1 (by omega) o ho
    · have hmem : ∃ p ∈ pushL, p.1 = r := by
        cases r <;> simp_all [calleeSaved, pushL]
      obtain ⟨p, hp', rfl⟩ := hmem
      rw [hm5.regs p.1 _ (beq_iff_eq.mp (List.all_eq_true.mp pops6 p hp')), hL4 p.2 (by have := push_off p hp'; omega)]
      exact hloc4.push p hp'

/-! ## The fill -/

/-- `⌈a / n⌉`, as the binary computes it. -/
def cdiv (a n : Nat) : Nat := a / n + if a % n = 0 then 0 else 1

/-- What the fill's loops keep: the item, the frame, the loop's constants in their registers. -/
structure LC (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  ge : sOf m ≤ i
  lt : i < eOf m
  n0 : 0 < nN m
  rsp : rspOf st.data = F m + BitVec.ofNat 64 48
  w56 : word st.data.dmem (F m + BitVec.ofNat 64 56) = BitVec.ofNat 64 i
  b55 : wordN st.data.dmem (F m + BitVec.ofNat 64 55) 1 = lmB m
  loc : Locals m st.data
  fix : Fix m st.data
  done : Done m st.data.dmem i
  rdi : st.data.regs.get64 .rdi = nW m
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 (4096 * i)
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (4096 * i / nN m)
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (cdiv (4096 * i + 4096) (nN m))
  rdx : st.data.regs.get64 .rdx = roA m
  r11 : st.data.regs.get64 .r11 = stA m
  rbp : st.data.regs.get64 .rbp = msgL m
  r9 : st.data.regs.get64 .r9 = msgP m
  r8 : st.data.regs.get64 .r8 = lcA m

/-- At the lane loop's head: lanes below `t` written. -/
structure TH (k : Nat) (m : MachineData) (i t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 55)
  lc : LC m i st
  tl : t < nN m
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 t
  buf : ∀ o < 4096, word st.data.dmem (F m + BitVec.ofNat 64 (88 + 8 * o)) =
    if (4096 * i + o) % nN m < t then valOf m i o else 0

/-- Word `o`'s lane below `t`, or lane `t` at a row below `r`. -/
abbrev Dn (m : MachineData) (i t r o : Nat) : Prop :=
  (4096 * i + o) % nN m < t ∨ ((4096 * i + o) % nN m = t ∧ (4096 * i + o) / nN m < r)

/-- At the row loop's head: lane `t`'s rows below `r` written. -/
structure RH (k : Nat) (m : MachineData) (i t r : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 69)
  lc : LC m i st
  tl : t < nN m
  rlo : 4096 * i / nN m ≤ r
  rhi : r < cdiv (4096 * i + 4096) (nN m)
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 t
  r12 : st.data.regs.get64 .r12 = laneOf m t
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 r
  buf : ∀ o < 4096, word st.data.dmem (F m + BitVec.ofNat 64 (88 + 8 * o)) =
    if Dn m i t r o then valOf m i o else 0

omit [XHostV] in
theorem wordN1_lt {d : DataMem} {a : BitVec 64} (hm : Mapped d a 1) : (wordN d a 1).toNat < 256 := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hm 0 (by decide))
  rw [BitVec.add_zero] at hb
  have h := loadInt_of_get? d a 1 (fun _ => b) fun i hi => by
    obtain rfl : i = 0 := by omega
    rw [BitVec.add_zero, hb]
  unfold wordN
  rw [h]
  simp only [List.range_one, List.map_cons, List.map_nil, Int.ofBytes, List.foldr_cons, List.foldr_nil, Int.zero_mul,
    Int.zero_add, Option.getD_some, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
  have := b.toNat_lt
  omega

omit [XHostV] in
/-- The flag's byte as the walk copies it. -/
theorem lm_eval (x y : BitVec 64) (hy : y.toNat < 256) :
    UnOp.apply (.bytes 0 1) .W64 (UnOp.apply .trunc .W8 (BinOp.apply .merge .W8 x (UnOp.apply .trunc .W8 y))) = y := by
  simp only [UnOp.apply, BinOp.apply, Gf2.low8_replaceLow]
  apply BitVec.eq_of_toNat_eq
  simp only [Sym.bytesOf, low, ext, Width.bits, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  omega

/-- The environment back from `memset`: the frame and the captures the item reads. -/
abbrev EM (m d : MachineData) : Env :=
  Env.ofMachine d [(F m, 65680), (capOf m, 48), (p0Of m, 8), (lcA m, 24), (lmA m, 1)] (fun _ => 0) 0

omit [XHostV] in
theorem wf_EM {m d : MachineData} (hpre : Pre m) (hfx : Fix m d) : (EM m d).WF :=
  Env.wf_of ⟨⟨hpre.kMap.of_kept hfx.kept, hpre.kNw⟩, ⟨hpre.pMap.of_kept hfx.kept, hpre.pNw⟩,
    ⟨hpre.p0Map.of_kept hfx.kept, hpre.p0Nw⟩, ⟨hpre.lcMap.of_kept hfx.kept, hpre.lcNw⟩,
    ⟨hpre.lmMap.of_kept hfx.kept, hpre.lmNw⟩, trivial⟩
    (by simp [hpre.kp, hpre.kp0, hpre.klc, hpre.klm, hpre.pp0, hpre.plc, hpre.plm, hpre.p0lc, hpre.p0lm, hpre.lclm])

/-- The captures' words, read back from memory. -/
structure Caps (m : MachineData) (E : Env) : Prop where
  c32 : (Sym.load 1 32 8).eval E = roA m
  c40 : (Sym.load 1 40 8).eval E = stA m
  c24 : (Sym.load 1 24 8).eval E = msgL m
  c16 : (Sym.load 1 16 8).eval E = msgP m
  c8 : (Sym.load 1 8 8).eval E = lcA m
  n : (Sym.load 2 0 8).eval E = nW m
  lm : (Sym.load 4 0 1).eval E = lmB m

theorem caps_EM {m d : MachineData} (hpre : Pre m) (hfx : Fix m d) : Caps m (EM m d) := by
  have hc : ∀ o, o + 8 ≤ 48 → (Sym.load 1 o 8).eval (EM m d) = word m.dmem (capOf m + BitVec.ofNat 64 o) :=
    fun o ho => (load_eq (r := 1) rfl (hpre.pMap.of_kept hfx.kept) ho).trans (rdW hpre hfx hpre.kp hpre.op hpre.pNw ho)
  refine ⟨hc 32 (by decide), hc 40 (by decide), hc 24 (by decide), hc 16 (by decide), hc 8 (by decide), ?_, ?_⟩
  · show (EM m d).load 2 0 8 = _
    rw [load_eq (r := 2) rfl (hpre.p0Map.of_kept hfx.kept) (by decide), BitVec.add_zero]
    exact rdW0 hpre hfx hpre.kp0 hpre.op0 hpre.p0Nw (by decide)
  · show (EM m d).load 4 0 1 = _
    rw [load_eqN (r := 4) rfl (hpre.lmMap.of_kept hfx.kept) (by decide), BitVec.add_zero]
    exact hfx.frame.wordN fun j hj => by
      obtain rfl : j = 0 := by omega
      have h1 := hpre.olm.notIn hpre.oNw hpre.lmNw (Nat.le_refl _) (o := 0) (w := 1) (by decide) hj
      have h2 := hpre.klm.notIn hpre.kNw hpre.lmNw (n := 65672) (by decide) (o := 0) (w := 1) (by decide) hj
      simp only [BitVec.add_zero] at h1 h2 ⊢
      exact not_or.mpr ⟨h1, h2⟩

theorem match_EM {k : Nat} {m : MachineData} (hpre : Pre m) {i : Nat} {st : MachineState} (hA : AS k m i st) :
    Match (EM m st.data) SM st.data := by
  have hmF := hpre.kMap.of_kept hA.fix.kept
  have h0 : Match (EM m st.data) (init [65680, 48, 8, 24, 1] [(.rsp, .ptr 0 48)]) st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 48).symm, trivial⟩ trivial trivial
      trivial
  refine (((h0.withAlias ?_).withAlias ?_).withAlias ?_).withAlias ?_
  · show (EM m st.data).load 0 64 8 = _
    rw [load_eq (r := 0) rfl hmF (by decide), hA.loc.w64, Env.base_eq (b := capOf m) (n := 48) rfl]
    exact (BitVec.add_zero _).symm
  · show (EM m st.data).load 1 0 8 = _
    rw [load_eq (r := 1) rfl (hpre.pMap.of_kept hA.fix.kept) (by decide), BitVec.add_zero,
      rdW0 hpre hA.fix hpre.kp hpre.op hpre.pNw (by decide), Env.base_eq (b := p0Of m) (n := 8) rfl]
    exact (BitVec.add_zero _).symm
  · show (EM m st.data).load 1 8 8 = _
    rw [load_eq (r := 1) rfl (hpre.pMap.of_kept hA.fix.kept) (by decide),
      rdW hpre hA.fix hpre.kp hpre.op hpre.pNw (by decide), Env.base_eq (b := lcA m) (n := 24) rfl]
    exact (BitVec.add_zero _).symm
  · show (EM m st.data).load 3 0 8 = _
    rw [load_eq (r := 3) rfl (hpre.lcMap.of_kept hA.fix.kept) (by decide), BitVec.add_zero,
      rdW0 hpre hA.fix hpre.klc hpre.olc hpre.lcNw (by decide), Env.base_eq (b := lmA m) (n := 1) rfl]
    exact (BitVec.add_zero _).symm

omit [XHostV] in
theorem fix_of_dmem {m d d' : MachineData} (h : Fix m d) (hd : d'.dmem = d.dmem) (hdf : d'.df = d.df) : Fix m d' :=
  ⟨by rw [hd]; exact h.frame, by rw [hd]; exact h.kept, hdf.trans h.df⟩

/-- **Past `memset`**: no lanes, the buffer stays zero; else the row range by two divisions, the lane loop's head. -/
theorem mid {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hA : AS k m i st) : Eventually (stepX) (fun st' => AD k m i st' ∨ TH k m i 0 st') st := by
  have k0 := hpre.kNw
  unfold NoWrap at k0
  have hge := hA.ge; have hlt := hA.lt; have heB := hpre.eB
  have hwf := wf_EM hpre hA.fix
  have hm := match_EM hpre hA
  have hc := caps_EM hpre hA.fix
  have hmF := hpre.kMap.of_kept hA.fix.kept
  have hL : ∀ o, o + 8 ≤ 65680 → (Sym.load 0 o 8).eval (EM m st.data) = word st.data.dmem (F m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmF ho
  have hok := wM_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨sp0, mem0⟩, di1⟩, cx1⟩, ax1⟩, dx1⟩, sp1⟩, lm1⟩, ww1⟩ := hok
  have hz : ∀ b : Bool, (SBool.cmp .eq .W64 (.bin .and .W64 (.load 2 0 8) (.load 2 0 8)) (.lit 0)).eval (EM m st.data) = b →
      (b = true ↔ nN m = 0) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, BitVec.and_self] at hb
    rw [← hb, beq_iff_eq, show (EM m st.data).load 2 0 8 = _ from hc.n]
    unfold nN
    constructor
    · intro h; rw [h]; rfl
    · intro h; exact BitVec.eq_of_toNat_eq (by rw [h]; rfl)
  refine walk_then hp wM hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inl ?_),
    fun ⟨d1, pc1⟩ ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · -- No lanes.
    have h0 := (hz _ hc1.1).mp rfl
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf mem0
    refine ⟨hpc1, hge, hlt, (hm1.regs .rsp _ sp0).trans (eval_ptr rfl 48), by rw [hd]; exact hA.w56,
      loc_step hA.loc fun o _ => by rw [hd], fix_of_dmem hA.fix hd hm1.df, by rw [hd]; exact hA.done,
      fun o ho => by rw [hd, hA.buf o ho]; simp [expOf, h0]⟩
  · -- The row range.
    have hn0 : nN m ≠ 0 := fun h => absurd ((hz _ hc1.1).mpr h) (by decide)
    simp only [Stop.Ok] at hpc1
    subst hpc1
    have hdi1 : d1.regs.get64 .rdi = nW m := (hm1.regs .rdi _ di1).trans hc.n
    obtain ⟨S1', hS1'⟩ := Option.isSome_iff_exists.mp wM_d
    have hdp1 : (divD .W64 .rdi :: code.drop 45).IsInfixAt Host.prog (k + 44) :=
      List.IsInfixAt.trans (show (divD .W64 .rdi :: code.drop 45).IsInfixAt code 44 from ⟨[], by rfl⟩) hp.1
        (List.cons_ne_nil _ _)
    refine Eventually.bind (div_ok rfl hdp1 hwf hm1 hS1' ?_ ?_) fun ⟨d2, pc2⟩ ⟨hm2, hpc2⟩ => ?_
    · rw [hm1.getR dx1]; rfl
    · rw [get_low, hdi1, low_W64]; exact hn0
    have hst1 : S1 = S1' := by
      show (divState .W64 .rdi (leafState (run code jumps [44, 96] 29 SM) 1 SM)).getD SM = S1'
      rw [lM1, hS1']; rfl
    have hm2' : Match (EM m st.data) S1 d2 := by rw [hst1]; exact hm2
    have hok1 := wD1_ok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok1
    obtain ⟨⟨⟨ax2, dx2⟩, r132⟩, di2⟩ := hok1
    refine walk_then hp wD1 hwf (by walk_ret) hpc2 hm2' ⟨fun ⟨d3, pc3⟩ ⟨hm3, _, hpc3⟩ => ?_, trivial⟩
    simp only [Stop.Ok] at hpc3
    subst hpc3
    have hdi3 : d3.regs.get64 .rdi = nW m := (hm3.regs .rdi _ di2).trans hc.n
    obtain ⟨S2', hS2'⟩ := Option.isSome_iff_exists.mp wD1_d
    have hdp2 : (divD .W64 .rdi :: code.drop 49).IsInfixAt Host.prog (k + 48) :=
      List.IsInfixAt.trans (show (divD .W64 .rdi :: code.drop 49).IsInfixAt code 48 from ⟨[], by rfl⟩) hp.1
        (List.cons_ne_nil _ _)
    refine Eventually.bind (div_ok rfl hdp2 hwf hm3 hS2' ?_ ?_) fun ⟨d4, pc4⟩ ⟨hm4, hpc4⟩ => ?_
    · rw [hm3.getR dx2]; rfl
    · rw [get_low, hdi3, low_W64]; exact hn0
    have hst2 : S2 = S2' := by
      show (divState .W64 .rdi (leafState (run code jumps [48] 45 S1) 0 S1)).getD SM = S2'
      rw [lD1, hS2']; rfl
    have hok2 := wD2_ok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok2
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ax5, dx5⟩, r135⟩, cx5⟩, r115⟩, bp5⟩, r155⟩, di5⟩, r85⟩, r95⟩, sp5⟩, lm5⟩, ww5⟩, rr5⟩ := hok2
    refine walk_then hp wD2 hwf (by walk_ret) hpc4 (by rw [hst2]; exact hm4)
      ⟨fun st5 ⟨hm5, _, hpc5⟩ => .done _ (.inr ?_), trivial⟩
    have hi4 : 4096 * i + 4096 < 2 ^ 64 := by omega
    have hnl : nN m < 2 ^ 64 := (nW m).isLt
    have hwv : wS.eval (EM m st.data) = BitVec.ofNat 64 (4096 * i) := by
      show BinOp.apply .shl .W64 ((Sym.load 0 56 8).eval _) (BitVec.ofNat 64 12) = _
      rw [hL 56 (by decide), hA.w56]
      simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 12) = 12 from rfl]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Width.bits]
      omega
    have hw4 : w4S.eval (EM m st.data) = BitVec.ofNat 64 (4096 * i + 4096) := by
      show BinOp.apply .add .W64 (wS.eval _) (BitVec.ofNat 64 4096) = _
      rw [hwv]
      simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
    have hq1 : q1S.eval (EM m st.data) = BitVec.ofNat 64 (4096 * i / nN m) := by
      show BinOp.apply .udiv .W64 (wS.eval _) ((Sym.load 2 0 8).eval _) = _
      rw [hwv, hc.n]
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_udiv, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [Width.bits]; omega),
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by simp only [Width.bits]; omega))]
      rfl
    have hceil : ceilS.eval (EM m st.data) = BitVec.ofNat 64 (cdiv (4096 * i + 4096) (nN m)) := by
      show BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (BinOp.apply .udiv .W64 (w4S.eval _) ((Sym.load 2 0 8).eval _))
        (BitVec.ofNat 64 18446744073709551615)) (if (SBool.cmp .ult .W64 (.bin .umod .W64 w4S (.load 2 0 8))
          (.lit 1)).eval (EM m st.data) then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = _
      have hcnd : (SBool.cmp .ult .W64 (.bin .umod .W64 w4S (.load 2 0 8)) (.lit 1)).eval (EM m st.data) =
          decide ((4096 * i + 4096) % nN m = 0) := by
        show (low .W64 (BinOp.apply .umod .W64 (w4S.eval _) ((Sym.load 2 0 8).eval _))).ult
          (low .W64 (BitVec.ofNat 64 1)) = _
        rw [hw4, hc.n]
        simp only [low_W64, BinOp.apply, ext_W64, BitVec.ult, BitVec.toNat_umod, BitVec.toNat_ofNat, Width.bits,
          Nat.mod_eq_of_lt hi4]
        rw [show (nW m).toNat = nN m from rfl]
        exact decide_eq_decide.mpr (by constructor <;> intro h <;> omega)
      rw [hcnd, hw4, hc.n]
      have hq : (4096 * i + 4096) / nN m < 2 ^ 64 - 1 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
      apply BitVec.eq_of_toNat_eq
      unfold cdiv
      by_cases h0 : (4096 * i + 4096) % nN m = 0 <;>
        simp only [h0, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, BinOp.apply, low_W64, ext_W64,
          BitVec.toNat_sub, BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi4,
          show (nW m).toNat = nN m from rfl] <;> omega
    have hf5 : SameOutside st.data.dmem st5.data.dmem (InRange (F m + BitVec.ofNat 64 55) (56 - 55)) :=
      hm5.sameOutside_range hwf ww5 (r := 0) (sz := 65680) (lo := 55) (hi := 56) rfl (hpre.kNw.mono (by decide))
        (by decide)
    have hb55 : wordN st5.data.dmem (F m + BitVec.ofNat 64 55) 1 = lmB m := by
      have hr := hm5.read hwf (r := 0) (o := 55) (n := 1) (sz := 65680) (by rw [rr5]; rfl) (by decide) (by decide)
      rw [lm5, Env.base_eq (b := F m) (n := 65680) rfl] at hr
      unfold wordN
      rw [hr, Option.getD_some, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      show UnOp.apply (.bytes 0 1) .W64 (UnOp.apply .trunc .W8 (BinOp.apply .merge .W8 ((Sym.load 3 0 8).eval _)
        (UnOp.apply .trunc .W8 ((Sym.load 4 0 1).eval _)))) = _
      rw [lm_eval _ _ (by rw [hc.lm]; exact wordN1_lt hpre.lmMap), hc.lm]
    refine ⟨hpc5, ⟨hge, hlt, by omega, (hm5.regs .rsp _ sp5).trans (eval_ptr rfl 48),
      by rw [hf5.word fun j hj => by range_omega]; exact hA.w56, hb55, loc_step hA.loc (keeps_of hpre hf5 (by decide)),
      fix_step hA.fix hf5 (frame_in hpre hf5 (by decide)) (hm5.kept hwf) hm5.df,
      done_step hA.done (slots_of hpre hf5 (by decide) (Nat.le_of_lt hlt)), (hm5.regs .rdi _ di5).trans hc.n,
      (hm5.regs .rcx _ cx5).trans hwv, (hm5.regs .r13 _ r135).trans hq1, (hm5.regs .rax _ ax5).trans hceil,
      (hm5.regs .rdx _ dx5).trans hc.c32, (hm5.regs .r11 _ r115).trans hc.c40, (hm5.regs .rbp _ bp5).trans hc.c24,
      (hm5.regs .r9 _ r95).trans hc.c16, (hm5.regs .r8 _ r85).trans hc.c8⟩, by omega,
      (hm5.regs .r15 _ r155).trans rfl, fun o ho => ?_⟩
    rw [hf5.word fun j hj => by range_omega, hA.buf o ho]
    simp

/-! ### The row loop's arithmetic -/

omit [XHostV] in
theorem lt_cdiv {y A n : Nat} (hn : 0 < n) (hy : y < A) : y / n < cdiv A n := by
  unfold cdiv
  by_cases h0 : A % n = 0
  · simp only [h0, ↓reduceIte, Nat.add_zero]
    have hA : n * (A / n) = A := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h0)
    exact (Nat.div_lt_iff_lt_mul hn).mpr (by rw [Nat.mul_comm]; omega)
  · simp only [h0, ↓reduceIte]
    have := Nat.div_le_div_right (c := n) (Nat.le_of_lt hy)
    omega

omit [XHostV] in
theorem mul_le_of_lt_cdiv {r A n : Nat} (hr : r < cdiv A n) : n * r ≤ A := by
  unfold cdiv at hr
  have h1 : n * (A / n) ≤ A := Nat.mul_div_le A n
  by_cases h0 : A % n = 0
  · simp only [h0, ↓reduceIte, Nat.add_zero] at hr
    have := Nat.mul_le_mul_left n (Nat.le_of_lt hr)
    omega
  · simp only [h0, ↓reduceIte] at hr
    have := Nat.mul_le_mul_left n (Nat.le_of_lt_succ hr)
    omega

omit [XHostV] in
/-- The word a lane's row lands on: `y = n r + t` exactly when `y`'s lane is `t` and its row `r`. -/
theorem lane_row {y n r t : Nat} (hn : 0 < n) (ht : t < n) : (y % n = t ∧ y / n = r) ↔ y = n * r + t := by
  constructor
  · rintro ⟨h1, h2⟩
    have := Nat.div_add_mod y n
    rw [h2, h1] at this
    omega
  · rintro rfl
    refine ⟨by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ht], by rw [Nat.mul_add_div hn, Nat.div_eq_of_lt ht, Nat.add_zero]⟩

omit [XHostV] in
theorem dn_succ {m : MachineData} {i t r o : Nat} :
    Dn m i t (r + 1) o ↔ Dn m i t r o ∨ ((4096 * i + o) % nN m = t ∧ (4096 * i + o) / nN m = r) := by
  unfold Dn
  omega

omit [XHostV] in
theorem dn_first {m : MachineData} {i t o : Nat} : Dn m i t (4096 * i / nN m) o ↔ (4096 * i + o) % nN m < t := by
  have := Nat.div_le_div_right (c := nN m) (show 4096 * i ≤ 4096 * i + o by omega)
  unfold Dn
  omega

omit [XHostV] in
theorem dn_last {m : MachineData} {i t o : Nat} (hn : 0 < nN m) (ho : o < 4096) :
    Dn m i t (cdiv (4096 * i + 4096) (nN m)) o ↔ (4096 * i + o) % nN m < t + 1 := by
  have := lt_cdiv (y := 4096 * i + o) (A := 4096 * i + 4096) hn (by omega)
  unfold Dn
  omega

omit [XHostV] in
/-- The skip test: the borrow or the index past the item. -/
theorem skip_eval (x y : BitVec 64) (c1 c2 : Bool) :
    CmpOp.apply .eq .W8 (BinOp.apply .or .W8 (BinOp.apply .merge .W8 x (if c1 = true then BitVec.ofNat 64 1 else
      BitVec.ofNat 64 0)) (BinOp.apply .merge .W8 y (if c2 = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)))
      (BitVec.ofNat 64 0) = (!c1 && !c2) := by
  simp only [CmpOp.apply, BinOp.apply, Gf2.low8_replaceLow]
  cases c1 <;> cases c2 <;> rfl

omit [XHostV] in
/-- A walk that writes nothing and keeps the loop's registers keeps the loop's context. -/
theorem lc_of {m : MachineData} {i : Nat} {st st' : MachineState} (h : LC m i st) (hd : st'.data.dmem = st.data.dmem)
    (hdf : st'.data.df = st.data.df) (hr : ∀ q ∈ loopL, st'.data.regs.get64 q = st.data.regs.get64 q)
    (hsp : rspOf st'.data = rspOf st.data) : LC m i st' :=
  ⟨h.ge, h.lt, h.n0, hsp.trans h.rsp, by rw [hd]; exact h.w56, by rw [hd]; exact h.b55,
    loc_step h.loc fun o _ => by rw [hd], fix_of_dmem h.fix hd hdf, by rw [hd]; exact h.done,
    (hr .rdi (by simp [loopL])).trans h.rdi, (hr .rcx (by simp [loopL])).trans h.rcx, (hr .r13 (by simp [loopL])).trans h.r13,
    (hr .rax (by simp [loopL])).trans h.rax, (hr .rdx (by simp [loopL])).trans h.rdx, (hr .r11 (by simp [loopL])).trans h.r11,
    (hr .rbp (by simp [loopL])).trans h.rbp, (hr .r9 (by simp [loopL])).trans h.r9, (hr .r8 (by simp [loopL])).trans h.r8⟩

omit [XHostV] in
theorem cdiv_lt {m : MachineData} {i : Nat} (hpre : Pre m) (hlt : i < eOf m) :
    cdiv (4096 * i + 4096) (nN m) < 2 ^ 64 := by
  have := hpre.eB
  unfold cdiv
  have := Nat.div_le_self (4096 * i + 4096) (nN m)
  split <;> omega

/-- The environment of a lane turn: the frame, the lane closure's captures and its targets. -/
abbrev ET (m d : MachineData) : Env :=
  Env.ofMachine d [(F m, 65680), (lcA m, 24), (nlA m, 8), (rwA m, 8)] (fun _ => 0) 0

omit [XHostV] in
theorem not_add (x y : BitVec 64) : x + ~~~y = x - 1 - y := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (1 : BitVec 64).toNat = 1 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_sub, h1]
  have := y.isLt
  omega

/-- **A lane's start**: its lane index, its first row. -/
theorem tturn {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i t : Nat} (st : MachineState)
    (hH : TH k m i t st) : Eventually (stepX) (RH k m i t (4096 * i / nN m)) st := by
  have hfx := hH.lc.fix
  have hn := hH.lc.n0
  have hwf : (ET m st.data).WF := Env.wf_of ⟨⟨hpre.kMap.of_kept hfx.kept, hpre.kNw⟩,
    ⟨hpre.lcMap.of_kept hfx.kept, hpre.lcNw⟩, ⟨hpre.nlMap.of_kept hfx.kept, hpre.nlNw⟩,
    ⟨hpre.rwMap.of_kept hfx.kept, hpre.rwNw⟩, trivial⟩ (by simp [hpre.klc, hpre.knl, hpre.krw, hpre.lcnl, hpre.lcrw,
      hpre.nlrw])
  have hl1 : ∀ o, o + 8 ≤ 24 → (Sym.load 1 o 8).eval (ET m st.data) = word m.dmem (lcA m + BitVec.ofNat 64 o) :=
    fun o ho => (load_eq (r := 1) rfl (hpre.lcMap.of_kept hfx.kept) ho).trans (rdW hpre hfx hpre.klc hpre.olc hpre.lcNw ho)
  have hm : Match (ET m st.data) ST st.data := by
    have h0 : Match (ET m st.data) (init [65680, 24, 8, 8] [(.rsp, .ptr 0 48)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨hH.lc.rsp.trans (eval_ptr rfl 48).symm, trivial⟩ trivial trivial
        trivial
    refine ((h0.withAlias ?_).withAlias ?_).withAlias ?_
    · rw [Env.base_eq (b := lcA m) (n := 24) rfl]
      exact hH.lc.r8.trans (BitVec.add_zero _).symm
    · rw [hl1 8 (by decide), Env.base_eq (b := nlA m) (n := 8) rfl]
      exact (BitVec.add_zero _).symm
    · rw [hl1 16 (by decide), Env.base_eq (b := rwA m) (n := 8) rfl]
      exact (BitVec.add_zero _).symm
  have hok := wT_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨r12a, bxa⟩, kpa⟩, mema⟩, spa⟩, spb⟩, r12b⟩, bxb⟩, kpb⟩, memb⟩ := hok
  have hC := cdiv_lt hpre hH.lc.lt
  have hfirst := lt_cdiv (y := 4096 * i) (A := 4096 * i + 4096) hn (by omega)
  have hempty : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 (.reg .r13) (.reg .rax))).eval (ET m st.data) = b →
      b = false := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult] at hb
    rw [show (Sym.reg .r13).eval (ET m st.data) = _ from hH.lc.r13,
      show (Sym.reg .rax).eval (ET m st.data) = _ from hH.lc.rax, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := Nat.div_le_self (4096 * i) (nN m); simp only [Width.bits]; omega),
      Nat.mod_eq_of_lt hC] at hb
    rw [← hb]
    simp [hfirst]
  have hlm : ∀ b : Bool, (SBool.cmp .eq .W8 (.load 0 55 1) (.lit 0)).eval (ET m st.data) = b → (b = true ↔ lmB m = 0) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply] at hb
    rw [show (Sym.load 0 55 1).eval (ET m st.data) = _ from load_eqN (r := 0) rfl (hpre.kMap.of_kept hfx.kept)
      (by decide), hH.lc.b55] at hb
    rw [← hb, beq_iff_eq]
    have hb256 := wordN1_lt hpre.lmMap
    unfold lmB at hb256 ⊢
    constructor
    · intro h
      apply BitVec.eq_of_toNat_eq
      have := congrArg BitVec.toNat h
      rw [low, low, BitVec.toNat_setWidth, BitVec.toNat_setWidth] at this
      simp only [Width.bits, Sym.eval, BitVec.toNat_ofNat] at this
      rw [show (0 : BitVec 64).toNat = 0 from rfl]
      omega
    · intro h; rw [h]; rfl
  have common : ∀ (S : SState) (st' : MachineState), Match (ET m st.data) S st'.data → S.mem = [] →
      (.r15 :: loopL).all (fun q => S.reg q == some (.reg q)) = true → S.reg .rsp = some (.ptr 0 48) → LC m i st' ∧
      st'.data.regs.get64 .r15 = BitVec.ofNat 64 t ∧ (∀ o < 4096, word st'.data.dmem (F m + BitVec.ofNat 64 (88 + 8 * o)) =
        if Dn m i t (4096 * i / nN m) o then valOf m i o else 0) := by
    intro S st' hm' hmem hkp hsp
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem
    refine ⟨lc_of hH.lc hd hm'.df (fun q hq => hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q
      (List.mem_cons_of_mem _ hq)))) ((hm'.regs .rsp _ hsp).trans ((eval_ptr rfl 48).trans hH.lc.rsp.symm)),
      (hm'.regs .r15 _ (beq_iff_eq.mp (List.all_eq_true.mp hkp .r15 (List.mem_cons_self)))).trans hH.r15,
      fun o ho => ?_⟩
    rw [hd, hH.buf o ho]
    simp only [dn_first]
  refine walk_then hp wT hwf (by walk_ret) hH.pc hm ⟨fun _ ⟨_, hc, _⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_,
    fun st' ⟨hm', hc, hpc'⟩ => .done _ ?_, fun _ ⟨_, hc, _⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_,
    fun st' ⟨hm', hc, hpc'⟩ => .done _ ?_, trivial⟩
  · exact absurd (hempty _ hc.2.1) (by decide)
  · exact absurd (hempty _ hc.2.1) (by decide)
  · have h0 := (hlm _ hc.2.1).mp rfl
    obtain ⟨hL, h15, hbuf⟩ := common _ st' hm' mema kpa spa
    refine ⟨hpc', hL, hH.tl, Nat.le_refl _, hfirst, h15, ?_, (hm'.regs .rbx _ bxa).trans hH.lc.r13, hbuf⟩
    rw [hm'.regs .r12 _ r12a, show (Sym.reg .r15).eval (ET m st.data) = _ from hH.r15]
    simp [laneOf, h0]
  · exact absurd (hempty _ hc.2.1) (by decide)
  · exact absurd (hempty _ hc.2.1) (by decide)
  · have h0 : lmB m ≠ 0 := fun h => absurd ((hlm _ hc.2.1).mpr h) (by decide)
    obtain ⟨hL, h15, hbuf⟩ := common _ st' hm' memb kpb spb
    refine ⟨hpc', hL, hH.tl, Nat.le_refl _, hfirst, h15, ?_, (hm'.regs .rbx _ bxb).trans hH.lc.r13, hbuf⟩
    rw [hm'.regs .r12 _ r12b]
    show BinOp.apply .mul .W64 (BinOp.apply .add .W64 ((Sym.load 2 0 8).eval _) (UnOp.apply .not .W64
      (st.data.regs.get64 .r15))) ((Sym.load 3 0 8).eval _) = _
    rw [show (Sym.load 2 0 8).eval (ET m st.data) = nl2 m from (load_eq (r := 2) rfl (hpre.nlMap.of_kept hfx.kept)
        (by decide)).trans (by rw [BitVec.add_zero]; exact rdW0 hpre hfx hpre.knl hpre.onl hpre.nlNw (by decide)),
      show (Sym.load 3 0 8).eval (ET m st.data) = rw2 m from (load_eq (r := 3) rfl (hpre.rwMap.of_kept hfx.kept)
        (by decide)).trans (by rw [BitVec.add_zero]; exact rdW0 hpre hfx hpre.krw hpre.orw hpre.rwNw (by decide)),
      hH.r15]
    simp only [BinOp.apply, UnOp.apply, low_W64, ext_W64, laneOf, h0, ↓reduceIte, not_add]

/-- The next lane's head, the last row done. -/
theorem to_TH {k : Nat} {m : MachineData} {i t r : Nat} {st : MachineState} (hpc : st.pc = Host.addrOf (k + 55))
    (hL : LC m i st) (ht : t + 1 < nN m) (hr : r + 1 = cdiv (4096 * i + 4096) (nN m))
    (h15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (t + 1))
    (hbuf : ∀ o < 4096, word st.data.dmem (F m + BitVec.ofNat 64 (88 + 8 * o)) =
      if Dn m i t (r + 1) o then valOf m i o else 0) : TH k m i (t + 1) st :=
  ⟨hpc, hL, ht, h15, fun o ho => by rw [hbuf o ho, hr]; simp only [dn_last hL.n0 ho]⟩

/-- The fill's end, the last lane's last row done. -/
theorem to_AD {k : Nat} {m : MachineData} {i t r : Nat} {st : MachineState} (hpc : st.pc = Host.addrOf (k + 96))
    (hL : LC m i st) (ht : t + 1 = nN m) (hr : r + 1 = cdiv (4096 * i + 4096) (nN m))
    (hbuf : ∀ o < 4096, word st.data.dmem (F m + BitVec.ofNat 64 (88 + 8 * o)) =
      if Dn m i t (r + 1) o then valOf m i o else 0) : AD k m i st :=
  ⟨hpc, hL.ge, hL.lt, hL.rsp, hL.w56, hL.loc, hL.fix, hL.done, fun o ho => by
    have h1 : (4096 * i + o) % nN m < t + 1 := by rw [ht]; exact Nat.mod_lt _ hL.n0
    rw [hbuf o ho, hr]
    simp only [dn_last hL.n0 ho, h1, ↓reduceIte, expOf, show ¬nN m = 0 by have := hL.n0; omega]⟩

theorem nextR {E : Env} {r C : Nat} (hb : (Sym.reg .rbx).eval E = BitVec.ofNat 64 r)
    (ha : (Sym.reg .rax).eval E = BitVec.ofNat 64 C) (hC : C < 2 ^ 64) (hrC : r < C) :
    ∀ b : Bool, (SBool.cmp .ult .W64 (.bin .add .W64 (.reg .rbx) (.lit 1)) (.reg .rax)).eval E = b →
      (b = true ↔ r + 1 < C) := by
  intro b hb'
  simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, Sym.eval, BinOp.apply, ext_W64] at hb'
  rw [show E.regs .rbx = _ from hb, show E.regs .rax = _ from ha, ← BitVec.ofNat_add, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [Width.bits]; omega), Nat.mod_eq_of_lt hC] at hb'
  rw [← hb']
  simp

theorem nextT {E : Env} {t n : Nat} (h15 : (Sym.reg .r15).eval E = BitVec.ofNat 64 t) (hdi : (Sym.reg .rdi).eval E = BitVec.ofNat 64 n)
    (hn : n < 2 ^ 64) (ht : t < n) :
    ∀ b : Bool, (SBool.not (SBool.cmp .eq .W64 (.bin .add .W64 (.reg .r15) (.lit 1)) (.reg .rdi))).eval E = b →
      (b = true ↔ t + 1 ≠ n) := by
  intro b hb'
  simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64] at hb'
  rw [show E.regs .r15 = _ from h15, show E.regs .rdi = _ from hdi, ← BitVec.ofNat_add] at hb'
  rw [← hb']
  simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
  constructor
  · intro h h'; exact h (by rw [h'])
  · intro h h'
    apply h
    have := congrArg BitVec.toNat h'
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hn] at this

omit [XHostV] in
theorem nW_eq (m : MachineData) : nW m = BitVec.ofNat 64 (nN m) :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (nW m).isLt).symm)

def sumS : Sym := .bin .add .W64 (.reg .r15) (.bin .mul .W64 (.reg .rbx) (.reg .rdi))
/-- The skip test's value: the borrow, or the index past the item. -/
def skipS : Sym := .bin .or .W8 (.bin .merge .W8 (.reg .r10) (.ite (.not (.cmp .ult .W64 sidxS (.lit 4096))) (.lit 1)
  (.lit 0))) (.bin .merge .W8 (.reg .r14) (.ite (.cmp .ult .W64 sumS (.reg .rcx)) (.lit 1) (.lit 0)))

theorem sum_eval {E : Env} {t r n : Nat} (h15 : (Sym.reg .r15).eval E = BitVec.ofNat 64 t)
    (hbx : (Sym.reg .rbx).eval E = BitVec.ofNat 64 r) (hdi : (Sym.reg .rdi).eval E = BitVec.ofNat 64 n)
    (hr : r < 2 ^ 64) (hn : n < 2 ^ 64) (hx : n * r + t < 2 ^ 64) : sumS.eval E = BitVec.ofNat 64 (n * r + t) := by
  show BinOp.apply .add .W64 ((Sym.reg .r15).eval E) (BinOp.apply .mul .W64 ((Sym.reg .rbx).eval E)
    ((Sym.reg .rdi).eval E)) = _
  rw [h15, hbx, hdi]
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  have hc : r * n = n * r := Nat.mul_comm _ _
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits]
  rw [Nat.mod_eq_of_lt (show t < 2 ^ 64 by omega), Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (show r * n < 2 ^ 64 by omega)]
  omega

/-- The skip test: the row's word lies in the item. -/
theorem skip_val {E : Env} {t r n w : Nat} (h15 : (Sym.reg .r15).eval E = BitVec.ofNat 64 t)
    (hbx : (Sym.reg .rbx).eval E = BitVec.ofNat 64 r) (hdi : (Sym.reg .rdi).eval E = BitVec.ofNat 64 n)
    (hcx : (Sym.reg .rcx).eval E = BitVec.ofNat 64 w) (hr : r < 2 ^ 64) (hn : n < 2 ^ 64) (hx : n * r + t < 2 ^ 64)
    (hw : w < 2 ^ 64) :
    (SBool.cmp .eq .W8 skipS (.lit 0)).eval E = decide (w ≤ n * r + t ∧ n * r + t - w < 4096) := by
  have hs := sum_eval h15 hbx hdi hr hn hx
  show CmpOp.apply .eq .W8 (BinOp.apply .or .W8 (BinOp.apply .merge .W8 ((Sym.reg .r10).eval E)
    (if (SBool.not (SBool.cmp .ult .W64 sidxS (.lit 4096))).eval E = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))
    (BinOp.apply .merge .W8 ((Sym.reg .r14).eval E)
      (if (SBool.cmp .ult .W64 sumS (.reg .rcx)).eval E = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)))
    (BitVec.ofNat 64 0) = _
  rw [skip_eval]
  have hc2 : (SBool.cmp .ult .W64 sumS (.reg .rcx)).eval E = decide (n * r + t < w) := by
    show (low .W64 (sumS.eval E)).ult (low .W64 ((Sym.reg .rcx).eval E)) = _
    rw [hs, hcx]
    simp only [low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hw]
  have hc1 : (SBool.not (SBool.cmp .ult .W64 sidxS (.lit 4096))).eval E =
      !decide ((2 ^ 64 - w + (n * r + t)) % 2 ^ 64 < 4096) := by
    show (!(low .W64 (BinOp.apply .sub .W64 (sumS.eval E) ((Sym.reg .rcx).eval E))).ult
      (low .W64 (BitVec.ofNat 64 4096))) = _
    rw [hs, hcx]
    simp only [low_W64, BinOp.apply, ext_W64, BitVec.ult, BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits,
      Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hw]
  rw [hc1, hc2, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_not, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
  omega

omit [XHostV] in
/-- A walk that writes one buffer word and keeps the loop's registers keeps the loop's context. -/
theorem lc_buf {m : MachineData} (hpre : Pre m) {i o : Nat} {st st' : MachineState} (h : LC m i st) (ho : o < 4096)
    (hf : SameOutside st.data.dmem st'.data.dmem (InRange (F m + BitVec.ofNat 64 (88 + 8 * o)) 8))
    (hk : Kept st.data.dmem st'.data.dmem) (hdf : st'.data.df = st.data.df)
    (hr : ∀ q ∈ loopL, st'.data.regs.get64 q = st.data.regs.get64 q) (hsp : rspOf st'.data = rspOf st.data) :
    LC m i st' := by
  have k0 := hpre.kNw
  unfold NoWrap at k0
  have hf' : SameOutside st.data.dmem st'.data.dmem (InRange (F m + BitVec.ofNat 64 (88 + 8 * o)) 8) := hf
  exact ⟨h.ge, h.lt, h.n0, hsp.trans h.rsp, by rw [hf.word fun j hj => by range_omega]; exact h.w56,
    by rw [hf.wordN fun j hj => by range_omega]; exact h.b55, loc_step h.loc (keeps_of hpre hf' (by omega)),
    fix_step h.fix hf' (frame_in hpre hf' (by omega)) hk hdf,
    done_step h.done (slots_of hpre hf' (by omega) (Nat.le_of_lt h.lt)),
    (hr .rdi (by simp [loopL])).trans h.rdi, (hr .rcx (by simp [loopL])).trans h.rcx,
    (hr .r13 (by simp [loopL])).trans h.r13, (hr .rax (by simp [loopL])).trans h.rax,
    (hr .rdx (by simp [loopL])).trans h.rdx, (hr .r11 (by simp [loopL])).trans h.r11,
    (hr .rbp (by simp [loopL])).trans h.rbp, (hr .r9 (by simp [loopL])).trans h.r9, (hr .r8 (by simp [loopL])).trans h.r8⟩

/-- The environment of a row's write: `msg_rows`'s word, `row_stride`'s, the message word, the buffer word `o`. -/
abbrev ER (m d : MachineData) (t r o : Nat) : Env :=
  Env.ofMachine d [(roA m, 8), (stA m, 8), (msgP m + BitVec.ofNat 64 (8 * (idxOf m t r).toNat), 8),
    (F m + BitVec.ofNat 64 (88 + 8 * o), 8)] (fun _ => 0) 0

theorem add1_eval {E : Env} {q : Reg64} {a : Nat} (h : (Sym.reg q).eval E = BitVec.ofNat 64 a) :
    (Sym.bin .add .W64 (.reg q) (.lit 1)).eval E = BitVec.ofNat 64 (a + 1) := by
  show BinOp.apply .add .W64 ((Sym.reg q).eval E) (BitVec.ofNat 64 1) = _
  rw [h]
  simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]

/-- **A row's word written**: the message word at lane `t`'s row `r` into buffer word `o`; then the next row, lane
or the fill's end. -/
theorem rwrite {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i t r o : Nat} (st1 : MachineState)
    (hL : LC m i st1) (hpc : st1.pc = Host.addrOf (k + 79)) (ht : t < nN m) (hrlo : 4096 * i / nN m ≤ r)
    (hrhi : r < cdiv (4096 * i + 4096) (nN m)) (h15 : st1.data.regs.get64 .r15 = BitVec.ofNat 64 t)
    (h12 : st1.data.regs.get64 .r12 = laneOf m t) (hbx : st1.data.regs.get64 .rbx = BitVec.ofNat 64 r)
    (hsi : st1.data.regs.get64 .rsi = BitVec.ofNat 64 o) (ho : o < 4096) (hxy : 4096 * i + o = nN m * r + t)
    (hbuf : ∀ o' < 4096, word st1.data.dmem (F m + BitVec.ofNat 64 (88 + 8 * o')) =
      if Dn m i t r o' then valOf m i o' else 0) :
    Eventually (stepX) (fun st' => RH k m i t (r + 1) st' ∨ TH k m i (t + 1) st' ∨ AD k m i st') st1 := by
  have hn := hL.n0; have hlt := hL.lt; have hge := hL.ge
  have hlr := (lane_row (y := 4096 * i + o) hn ht).mpr hxy
  have hib : (idxOf m t r).toNat < (msgL m).toNat := by
    have := hpre.ib (by omega) i hge hlt o ho
    rwa [hlr.1, hlr.2] at this
  have hC := cdiv_lt hpre hlt
  have hnl : nN m < 2 ^ 64 := (nW m).isLt
  have k0 := hpre.kNw; have m0 := hpre.mNw
  unfold NoWrap at k0 m0
  have hkst : Kept m.dmem st1.data.dmem := hL.fix.kept
  have hmM : Mapped m.dmem (msgP m + BitVec.ofNat 64 (8 * (idxOf m t r).toNat)) 8 := hpre.mMap.shift (by omega)
  have hmN : NoWrap (msgP m + BitVec.ofNat 64 (8 * (idxOf m t r).toNat)) 8 := hpre.mNw.shift (by omega) (by decide)
  have a2 : Apart (roA m) 8 (msgP m + BitVec.ofNat 64 (8 * (idxOf m t r).toNat)) 8 :=
    hpre.rom.part hpre.roNw hpre.mNw (o := 8 * (idxOf m t r).toNat) (m := 8) (by omega) (by decide) (by decide)
  have a3 : Apart (roA m) 8 (F m + BitVec.ofNat 64 (88 + 8 * o)) 8 :=
    hpre.kro.symm.part hpre.roNw hpre.kNw (o := 88 + 8 * o) (m := 8) (by omega) (by decide) (by decide)
  have a4 : Apart (stA m) 8 (msgP m + BitVec.ofNat 64 (8 * (idxOf m t r).toNat)) 8 :=
    hpre.stm.part hpre.stNw hpre.mNw (o := 8 * (idxOf m t r).toNat) (m := 8) (by omega) (by decide) (by decide)
  have a5 : Apart (stA m) 8 (F m + BitVec.ofNat 64 (88 + 8 * o)) 8 :=
    hpre.kst.symm.part hpre.stNw hpre.kNw (o := 88 + 8 * o) (m := 8) (by omega) (by decide) (by decide)
  have a6 : Apart (msgP m + BitVec.ofNat 64 (8 * (idxOf m t r).toNat)) 8 (F m + BitVec.ofNat 64 (88 + 8 * o)) 8 :=
    hpre.km.symm.shift hpre.mNw hpre.kNw (o := 8 * (idxOf m t r).toNat) (m := 8) (o' := 88 + 8 * o) (m' := 8)
      (by omega) (by omega) (by decide) (by decide)
  have hmT : Mapped st1.data.dmem (F m + BitVec.ofNat 64 (88 + 8 * o)) 8 :=
    (hpre.kMap.shift (o := 88 + 8 * o) (n' := 8) (by omega)).of_kept hkst
  have hnT : NoWrap (F m + BitVec.ofNat 64 (88 + 8 * o)) 8 := hpre.kNw.shift (o := 88 + 8 * o) (n' := 8) (by omega) (by decide)
  have hwf : (ER m st1.data t r o).WF := Env.wf_of ⟨⟨hpre.roMap.of_kept hkst, hpre.roNw⟩,
    ⟨hpre.stMap.of_kept hkst, hpre.stNw⟩, ⟨hmM.of_kept hkst, hmN⟩, ⟨hmT, hnT⟩, trivial⟩
    (by simp [hpre.rost, a2, a3, a4, a5, a6])
  have hrows : (Sym.load 0 0 8).eval (ER m st1.data t r o) = rowsW m := by
    show (ER m st1.data t r o).load 0 0 8 = _
    rw [load_eq (r := 0) rfl (hpre.roMap.of_kept hkst) (by decide), BitVec.add_zero]
    exact rdW0 hpre hL.fix hpre.kro hpre.oro hpre.roNw (by decide)
  have hstr : (Sym.load 1 0 8).eval (ER m st1.data t r o) = strW m := by
    show (ER m st1.data t r o).load 1 0 8 = _
    rw [load_eq (r := 1) rfl (hpre.stMap.of_kept hkst) (by decide), BitVec.add_zero]
    exact rdW0 hpre hL.fix hpre.kst hpre.ost hpre.stNw (by decide)
  have hval : (Sym.load 2 0 8).eval (ER m st1.data t r o) = valOf m i o := by
    show (ER m st1.data t r o).load 2 0 8 = _
    rw [load_eq (r := 2) rfl (hmM.of_kept hkst) (by decide), BitVec.add_zero,
      rdW hpre hL.fix hpre.km hpre.om hpre.mNw (by omega)]
    unfold valOf
    rw [hlr.1, hlr.2]
  have hidx : idxS.eval (ER m st1.data t r o) = idxOf m t r := by
    show BinOp.apply .add .W64 (st1.data.regs.get64 .r12) (BinOp.apply .mul .W64 (BinOp.apply .and .W64
      (BinOp.apply .sub .W64 ((Sym.load 0 0 8).eval _) (BitVec.ofNat 64 1)) (st1.data.regs.get64 .rbx))
      ((Sym.load 1 0 8).eval _)) = _
    rw [h12, hbx, hrows, hstr]
    simp only [BinOp.apply, low_W64, ext_W64, idxOf]
    rw [BitVec.add_comm]
    rfl
  have hm : Match (ER m st1.data t r o) SR st1.data := by
    have h0 : Match (ER m st1.data t r o) (init [8, 8, 8, 8] []) st1.data :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ trivial trivial trivial trivial
    refine (((h0.withAlias ?_).withAlias ?_).withAlias ?_).withAlias ?_
    · rw [Env.base_eq (b := roA m) (n := 8) rfl]
      exact hL.rdx.trans (BitVec.add_zero _).symm
    · rw [Env.base_eq (b := stA m) (n := 8) rfl]
      exact hL.r11.trans (BitVec.add_zero _).symm
    · show BinOp.apply .add .W64 (st1.data.regs.get64 .r9) (BinOp.apply .mul .W64 (idxS.eval _) (BitVec.ofNat 64 8)) = _
      rw [hidx, hL.r9, Env.base_eq (b := msgP m + BitVec.ofNat 64 (8 * (idxOf m t r).toNat)) (n := 8) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofInt, Width.bits]
      omega
    · show BinOp.apply .add .W64 (BinOp.apply .add .W64 (st1.data.regs.get64 .rsp) (BinOp.apply .mul .W64
        (st1.data.regs.get64 .rsi) (BitVec.ofNat 64 8))) (BitVec.ofNat 64 40) = _
      rw [show st1.data.regs.get64 .rsp = _ from hL.rsp, hsi,
        Env.base_eq (b := F m + BitVec.ofNat 64 (88 + 8 * o)) (n := 8) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofInt, Width.bits]
      omega
  have hok := wR2_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨hall, bx1⟩, kp1⟩, r152⟩, kp2⟩ := hok
  have hS : ∀ S ∈ [wR2.S1, wR2.S2], loadSym S.mem 3 0 8 = .load 2 0 8 ∧ writesWithin S [(3, 0, 8)] = true ∧
      S.regions = [8, 8, 8, 8] ∧ S.reg .rsp = some (.reg .rsp) := fun S hS => by
    have h := List.all_eq_true.mp hall S hS
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  -- What the write leaves.
  have aft : ∀ (S : SState) (st' : MachineState), Match (ER m st1.data t r o) S st'.data →
      S ∈ [wR2.S1, wR2.S2] → (∀ o' < 4096, word st'.data.dmem (F m + BitVec.ofNat 64 (88 + 8 * o')) =
        if Dn m i t (r + 1) o' then valOf m i o' else 0) ∧
      SameOutside st1.data.dmem st'.data.dmem (InRange (F m + BitVec.ofNat 64 (88 + 8 * o)) 8) ∧
      rspOf st'.data = rspOf st1.data := by
    intro S st' hm' hmem
    obtain ⟨hw, hww, hr, hsp⟩ := hS S hmem
    have hf : SameOutside st1.data.dmem st'.data.dmem (InRange (F m + BitVec.ofNat 64 (88 + 8 * o) + BitVec.ofNat 64 0)
        (8 - 0)) :=
      hm'.sameOutside_range hwf hww (r := 3) (sz := 8) (lo := 0) (hi := 8) rfl hnT (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at hf
    refine ⟨fun o' ho' => ?_, hf, hm'.regs .rsp _ hsp⟩
    by_cases heq : o' = o
    · subst heq
      have hd : Dn m i t (r + 1) o' := dn_succ.mpr (.inr hlr)
      rw [show F m + BitVec.ofNat 64 (88 + 8 * o') = F m + BitVec.ofNat 64 (88 + 8 * o') + BitVec.ofNat 64 0 by
        rw [BitVec.add_zero], hm'.word hwf (r := 3) (sz := 8) (by rw [hr]; rfl) rfl (by decide), hw, hval]
      simp only [hd, ↓reduceIte]
    · have hd : Dn m i t (r + 1) o' ↔ Dn m i t r o' := by
        rw [dn_succ, lane_row hn ht]
        omega
      rw [hf.word fun j hj => by range_omega, hbuf o' ho']
      simp only [hd]
  have hreg : ∀ (S : SState) (st' : MachineState) (l : List Reg64), Match (ER m st1.data t r o) S st'.data →
      l.all (fun q => S.reg q == some (.reg q)) = true → ∀ q ∈ l, st'.data.regs.get64 q = st1.data.regs.get64 q :=
    fun S st' l hm' hk q hq => hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hk q hq))
  have hnR := nextR (E := ER m st1.data t r o) hbx hL.rax hC hrhi
  have hnT := nextT (E := ER m st1.data t r o) h15 (hL.rdi.trans (nW_eq m)) hnl ht
  refine walk_then hp wR2 hwf (by walk_ret) hpc hm ⟨fun _ ⟨_, hc, _⟩ => ?_,
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inl ?_)),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inr ?_)), trivial⟩
  · exfalso
    have h : (SBool.not (SBool.cmp .ult .W64 idxS (.reg .rbp))).eval (ER m st1.data t r o) = true := hc.1
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, Bool.not_eq_true', decide_eq_false_iff_not] at h
    rw [hidx, show (Sym.reg .rbp).eval (ER m st1.data t r o) = _ from hL.rbp] at h
    exact h hib
  · have hr1 := (hnR _ hc.1).mp rfl
    obtain ⟨hbuf', hf, hsp⟩ := aft _ st' hm' (by simp)
    refine ⟨hpc', lc_buf hpre hL ho hf (hm'.kept hwf) hm'.df (fun q hq => hreg _ _ _ hm' kp1 q (by simp [hq])) hsp,
      ht, by omega, hr1, (hreg _ _ _ hm' kp1 .r15 (by simp)).trans h15, (hreg _ _ _ hm' kp1 .r12 (by simp)).trans h12,
      (hm'.regs .rbx _ bx1).trans (add1_eval hbx), hbuf'⟩
  · have ht1 := (hnT _ hc.1).mp rfl
    have hr1 : ¬r + 1 < cdiv (4096 * i + 4096) (nN m) := fun h => absurd ((hnR _ hc.2.1).mpr h) (by decide)
    obtain ⟨hbuf', hf, hsp⟩ := aft _ st' hm' (by simp)
    exact to_TH hpc' (lc_buf hpre hL ho hf (hm'.kept hwf) hm'.df (fun q hq => hreg _ _ _ hm' kp2 q (by simp [hq])) hsp)
      (by omega) (by omega) ((hm'.regs .r15 _ r152).trans (add1_eval h15)) hbuf'
  · have ht1 : ¬t + 1 ≠ nN m := fun h => absurd ((hnT _ hc.1).mpr h) (by decide)
    have hr1 : ¬r + 1 < cdiv (4096 * i + 4096) (nN m) := fun h => absurd ((hnR _ hc.2.1).mpr h) (by decide)
    obtain ⟨hbuf', hf, hsp⟩ := aft _ st' hm' (by simp)
    exact to_AD hpc' (lc_buf hpre hL ho hf (hm'.kept hwf) hm'.df (fun q hq => hreg _ _ _ hm' kp2 q (by simp [hq])) hsp)
      (by omega) (by omega) hbuf'

/-- **A row**: skipped when its word is outside the item, else written; then the next row, lane or the fill's
end. -/
theorem rturn {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i t r : Nat} (st : MachineState)
    (hH : RH k m i t r st) :
    Eventually (stepX) (fun st' => RH k m i t (r + 1) st' ∨ TH k m i (t + 1) st' ∨ AD k m i st') st := by
  have hL := hH.lc
  have hn := hL.n0; have ht := hH.tl; have hrhi := hH.rhi; have hlt := hL.lt; have hrlo := hH.rlo
  have heB := hpre.eB
  have hC := cdiv_lt hpre hlt
  have hnr := mul_le_of_lt_cdiv hrhi
  have hnl : nN m < 2 ^ 64 := (nW m).isLt
  have hx : nN m * r + t < 2 ^ 64 := by omega
  have hw : 4096 * i < 2 ^ 64 := by omega
  have hrl : r < 2 ^ 64 := by omega
  let E := Env.ofMachine st.data [] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of trivial List.Pairwise.nil
  have hm : Match E (init []) st.data := match_nil st.data
  have hrdi : (Sym.reg .rdi).eval E = BitVec.ofNat 64 (nN m) := hL.rdi.trans (nW_eq m)
  have hskip := skip_val (E := E) hH.r15 hH.rbx hrdi hL.rcx hrl hnl hx hw
  have hok := wR1_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨bx0, kp0⟩, mem0⟩, r151⟩, kp1⟩, mem1⟩, si2⟩, kp2⟩, mem2⟩ := hok
  have hreg : ∀ (S : SState) (st' : MachineState) (l : List Reg64), Match E S st'.data →
      l.all (fun q => S.reg q == some (.reg q)) = true → ∀ q ∈ l, st'.data.regs.get64 q = st.data.regs.get64 q :=
    fun S st' l hm' hk q hq => hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hk q hq))
  have hsk : (SBool.not (SBool.cmp .eq .W8 skipS (.lit 0))).eval E = true →
      ∀ o < 4096, (Dn m i t (r + 1) o ↔ Dn m i t r o) := by
    intro h o ho
    rw [show (SBool.not (SBool.cmp .eq .W8 skipS (.lit 0))).eval E = !(SBool.cmp .eq .W8 skipS (.lit 0)).eval E from rfl,
      hskip] at h
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
    rw [dn_succ, lane_row hn ht]
    omega
  have hnR := nextR (E := E) hH.rbx hL.rax hC hrhi
  have hnT := nextT (E := E) hH.r15 hrdi hnl ht
  refine walk_then hp wR1 hwf (by walk_ret) hH.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inl ?_)), fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inr ?_)),
    fun ⟨d1, pc1⟩ ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · have hr1 := (hnR _ hc.1).mp rfl
    have hs := hsk hc.2.1
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf mem0
    refine ⟨hpc', lc_of hL hd hm'.df (fun q hq => hreg _ _ _ hm' kp0 q (by simp [hq]))
      (hreg _ _ _ hm' kp0 .rsp (by simp)), ht, by omega, hr1, (hreg _ _ _ hm' kp0 .r15 (by simp)).trans hH.r15,
      (hreg _ _ _ hm' kp0 .r12 (by simp)).trans hH.r12, (hm'.regs .rbx _ bx0).trans (add1_eval hH.rbx),
      fun o ho => by rw [hd, hH.buf o ho]; simp only [hs o ho]⟩
  · have ht1 := (hnT _ hc.1).mp rfl
    have hr1 : ¬r + 1 < cdiv (4096 * i + 4096) (nN m) := fun h => absurd ((hnR _ hc.2.1).mpr h) (by decide)
    have hs := hsk hc.2.2.1
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf mem1
    exact to_TH (t := t) (r := r) hpc' (lc_of hL hd hm'.df (fun q hq => hreg _ _ _ hm' kp1 q (by simp [hq]))
      (hreg _ _ _ hm' kp1 .rsp (by simp))) (by omega) (by omega) ((hm'.regs .r15 _ r151).trans (add1_eval hH.r15))
      (fun o ho => by rw [hd, hH.buf o ho]; simp only [hs o ho])
  · have ht1 : ¬t + 1 ≠ nN m := fun h => absurd ((hnT _ hc.1).mpr h) (by decide)
    have hr1 : ¬r + 1 < cdiv (4096 * i + 4096) (nN m) := fun h => absurd ((hnR _ hc.2.1).mpr h) (by decide)
    have hs := hsk hc.2.2.1
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf mem1
    exact to_AD (t := t) (r := r) hpc' (lc_of hL hd hm'.df (fun q hq => hreg _ _ _ hm' kp1 q (by simp [hq]))
      (hreg _ _ _ hm' kp1 .rsp (by simp))) (by omega) (by omega)
      (fun o ho => by rw [hd, hH.buf o ho]; simp only [hs o ho])
  · simp only [Stop.Ok] at hpc1
    subst hpc1
    have hP : 4096 * i ≤ nN m * r + t ∧ nN m * r + t - 4096 * i < 4096 := by
      have h : (SBool.not (SBool.cmp .eq .W8 skipS (.lit 0))).eval E = false := hc1.1
      rw [show (SBool.not (SBool.cmp .eq .W8 skipS (.lit 0))).eval E = !(SBool.cmp .eq .W8 skipS (.lit 0)).eval E from rfl,
        hskip] at h
      simpa using h
    have hd : d1.dmem = st.data.dmem := Match.dmem_eq hm1 hwf mem2
    have hsi : d1.regs.get64 .rsi = BitVec.ofNat 64 (nN m * r + t - 4096 * i) := by
      rw [hm1.regs .rsi _ si2]
      show BinOp.apply .sub .W64 (sumS.eval E) ((Sym.reg .rcx).eval E) = _
      rw [sum_eval (E := E) hH.r15 hH.rbx hrdi hrl hnl hx, show (Sym.reg .rcx).eval E = _ from hL.rcx]
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits]
      omega
    exact rwrite hp hpre ⟨d1, Host.addrOf (k + 79)⟩ (lc_of hL hd hm1.df (fun q hq => hreg _ _ _ hm1 kp2 q (by simp [hq]))
      (hreg _ _ _ hm1 kp2 .rsp (by simp))) rfl ht hH.rlo hrhi ((hreg _ _ _ hm1 kp2 .r15 (by simp)).trans hH.r15)
      ((hreg _ _ _ hm1 kp2 .r12 (by simp)).trans hH.r12) ((hreg _ _ _ hm1 kp2 .rbx (by simp)).trans hH.rbx) hsi
      (by omega) (by omega) (fun o ho => by rw [hd]; exact hH.buf o ho)

/-- A lane's rows, to the next lane or the fill's end. -/
theorem rloop {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i t r : Nat} (st : MachineState)
    (hH : RH k m i t r st) : Eventually (stepX) (fun st' => TH k m i (t + 1) st' ∨ AD k m i st') st :=
  Sym.loop (Q := fun st' => TH k m i (t + 1) st' ∨ AD k m i st')
    (fun n st => ∃ r, n = cdiv (4096 * i + 4096) (nN m) - r ∧ RH k m i t r st)
    (fun _ st ⟨r, hn, hH⟩ => Eventually.mono (rturn hp hpre st hH) fun st' h =>
      h.elim (fun h => .inr ⟨cdiv (4096 * i + 4096) (nN m) - (r + 1), by have := hH.rhi; omega, r + 1, rfl, h⟩) .inl)
    ⟨r, rfl, hH⟩

/-- The lanes, to the fill's end. -/
theorem tloop {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i t : Nat} (st : MachineState)
    (hH : TH k m i t st) : Eventually (stepX) (AD k m i) st :=
  Sym.loop (Q := AD k m i) (fun n st => ∃ t, n = nN m - t ∧ TH k m i t st)
    (fun _ st ⟨t, hn, hH⟩ => Eventually.bind (tturn hp hpre st hH) fun st1 h1 =>
      Eventually.mono (rloop hp hpre st1 h1) fun st' h =>
        h.elim (fun h => .inr ⟨nN m - (t + 1), by have := hH.tl; omega, t + 1, rfl, h⟩) .inl)
    ⟨t, rfl, hH⟩

/-- **An item**: zeroed, filled, copied out. -/
theorem item {k : Nat} (hp : Placed code k) (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post)
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) {m : MachineData} (hpre : Pre m) {i : Nat}
    (st : MachineState) (hH : IH k m i st) :
    Eventually (stepX) (fun st' => Ret m st' ∨ IH k m (i + 1) st') st :=
  Eventually.bind (toSet hp hms hpre st hH) fun st1 h1 =>
    Eventually.bind (Eventually.bind (mid hp hpre st1 h1) fun st2 h2 =>
      h2.elim (fun h => .done _ h) (tloop hp hpre st2)) fun st3 h3 => copy hp hmc hpre st3 h3

/-- **The contract**: placed anywhere, the task writes each item of its range into its slot. -/
theorem spec {k : Nat} (hp : Placed code k) (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post)
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have k0 := hpre.kNw
  unfold NoWrap at k0
  let E := Env.ofMachine m [(F m, 65680), (clOf m, 16)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hpre.kMap, hpre.kNw⟩, ⟨hpre.cMap, hpre.cNw⟩, trivial⟩ (by simp [E, hpre.kc])
  have hm : Match E SA m :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 65672).trans (f_add m)).symm,
      ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
  have hok := wA_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sp0, cs0⟩, ww0⟩, rr0⟩, sp1⟩, r151⟩, l56⟩, l64⟩, l72⟩, l80⟩, push1⟩, ww1⟩, rr1⟩ := hok
  have hcond : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 (.reg .rsi) (.reg .rdx))).eval E = b →
      (b = true ↔ eOf m ≤ sOf m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult] at hb
    rw [← hb]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
    rfl
  have hframe0 : ∀ (S : SState) (st' : MachineState), Match E S st'.data → writesWithin S [(0, 48, 65672)] = true →
      SameOutside m.dmem st'.data.dmem (InRange (F m + BitVec.ofNat 64 48) (65672 - 48)) := fun S st' hm' hww =>
    hm'.sameOutside_range hwf hww (r := 0) (sz := 65680) (lo := 48) (hi := 65672) rfl (hpre.kNw.mono (by decide))
      (by decide)
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ ?_,
    fun st' ⟨hm', hc, hpc'⟩ => ?_, trivial⟩
  · have hes := (hcond _ hc.1).mp rfl
    have hf := hframe0 _ st' hm' ww0
    have hpc0 : st'.pc = Int64.ofBitVec ((Sym.load 0 65672 8).eval E) := hpc'
    refine ⟨by rw [hpc0, show (Sym.load 0 65672 8).eval E = E.load 0 65672 8 from rfl,
        load_eq (r := 0) rfl hpre.kMap (by decide), f_add]; rfl,
      (hm'.regs .rsp _ sp0).trans ((eval_ptr rfl 65680).trans (by rw [← f_add m, BitVec.add_assoc]; rfl)),
      fun i h1 h2 => absurd h2 (by omega), hf.mono fun p h => .inr (h.widen (by decide) (hpre.kNw.mono (by decide))
        (by decide)), hm'.calleeSaved cs0, hm'.kept hwf, hm'.df⟩
  · have hlt : sOf m < eOf m := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff, Nat.not_le] at this
      exact this
    have hf := hframe0 _ st' hm' ww1
    have hw1 : ∀ o, o + 8 ≤ 65680 → word st'.data.dmem (F m + BitVec.ofNat 64 o) = (loadSym wA.S1.mem 0 o 8).eval E :=
      fun o ho => hm'.word hwf (r := 0) (sz := 65680) (by rw [rr1]; rfl) rfl ho
    have hl1 : ∀ o, o + 8 ≤ 16 → (Sym.load 1 o 8).eval E = word m.dmem (clOf m + BitVec.ofNat 64 o) :=
      fun o ho => load_eq (r := 1) rfl hpre.cMap ho
    have hH : IH k m (sOf m) st' := by
      refine ⟨hpc', Nat.le_refl _, hlt, (hm'.regs .rsp _ sp1).trans (eval_ptr rfl 48),
        (hm'.regs .r15 _ r151).trans (eval_ptr rfl 88), ?_, ⟨?_, ?_, ?_, fun p hp' => ?_⟩,
        ⟨hf.mono fun p h => .inr (h.widen (by decide) (hpre.kNw.mono (by decide)) (by decide)), hm'.kept hwf, hm'.df⟩,
        fun i' h1 h2 => absurd h2 (by omega)⟩
      · rw [hw1 56 (by decide), l56]
        exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (m.regs.get64 .rsi).isLt).symm)
      · rw [hw1 64 (by decide), l64, hl1 0 (by decide), BitVec.add_zero]; rfl
      · rw [hw1 72 (by decide), l72, hl1 8 (by decide)]; rfl
      · rw [hw1 80 (by decide), l80]; rfl
      · rw [hw1 p.2 (by have := push_off p hp'; omega), beq_iff_eq.mp (List.all_eq_true.mp push1 p hp')]; rfl
    exact Sym.loop (Q := Ret m) (fun n st => ∃ i, n = eOf m - i ∧ IH k m i st)
      (fun _ st ⟨i, hn, hH⟩ => Eventually.mono (item hp hms hmc hpre st hH) fun st' h =>
        h.elim .inl fun hH' => .inr ⟨eOf m - (i + 1), by have := hH.lt; omega, i + 1, rfl, hH'⟩)
      ⟨sOf m, rfl, hH⟩

end

end

end X86.Pilot.WrittenTask
