module

public import X86.Pilot.NC4Walks
public import X86.Pilot.NC4BodyModel4
public import X86.Pilot.EmbedRunModel
public meta import X86.Pilot.NC4Walks
public meta import X86.Pilot.NC4BodyModel4
public meta import X86.Pilot.EmbedRunModel

/-!
# The walks of `skip::sums`' fold body (`New_call_4`), stage 4: the mixed points

Turn `t` of the mixed points' loop (254), RCX known, `MIXED_POINTS` and `CHI_RUNS` known tables at their labels
(regions 2 and 3): one walk per turn (`wM t`). Each copy's slot `p` the XOR of its slots `p - 2 pl` and `p - pl`
(`xS`); row `t`'s 32 words the old ones XOR the five runs' products (`rowS`, as the executor builds them: the 256-bit
accumulators `chainV`, a product `prodV`). The last turn goes on to the next step (126), row (120) or the end (367).
-/

namespace X86.Pilot.NC4BodyWalks4

open X86.Sym X86.Code.F.New_call_4 X86.Pilot.NC4Walks X86.Pilot.NC4BodyModel4 X86.Pilot.EmbedRunModel

@[expose] public section

/-- A word's little-endian bytes. -/
def leB (n : Nat) : List UInt8 := (List.range 8).map fun i => UInt8.ofNat (n / 256 ^ i % 256)
def mixB : List UInt8 := mixedPoints.flatMap fun e => leB e.1 ++ leB e.2
/-- `CHI_RUNS`. -/
def chiB : List UInt8 := [1, 2, 2, 3, 3, 4, 4, 0, 0, 1].flatMap leB
def lab2 : Label := ".Lanon.eab1bcad989b71cd11c854090e398c6a.2"
def lab5 : Label := ".Lanon.eab1bcad989b71cd11c854090e398c6a.5"

def SM (t : Nat) : SState :=
  ((init [92032, 56, 2080, 80] [(.rsp, .ptr 0 32), (.rbp, .ptr 1 40), (.rcx, .lit t), (.r10, .ptr 0 6784)]
    [(lab2, 2), (lab5, 3)]).withAlign 0 5).withKnownList (knownOf 2 mixB ++ knownOf 3 chiB)
def wM (t : Nat) : Option (List Leaf) := run code jumps [254, 126, 120, 367] 254 (SM t)

/-- Copy `q`'s slot `s`, word `i`. -/
def ldS (q s i : Nat) : Sym := .load 0 (6752 + 10368 * q + 64 * s + 8 * i) 8
/-- Turn `t`'s slot in copy `q`, word `i`. -/
def xS (t q i : Nat) : Sym := .bin .xor .W64 (ldS q (mpP t - 2 * mpL t) i) (ldS q (mpP t - mpL t) i)
def aV (t q k : Nat) : VSym := .lanes4 (xS t q (4 * k)) (xS t q (4 * k + 1)) (xS t q (4 * k + 2)) (xS t q (4 * k + 3))
def ldW (x h k e : Nat) : Sym := .load 0 (288 + 128 * x + 64 * h + 32 * k + 8 * e) 8
def wV (x h k : Nat) : VSym := .lanes4 (ldW x h k 0) (ldW x h k 1) (ldW x h k 2) (ldW x h k 3)

/-- Run `x`'s product into accumulator `g` of half `h`. -/
def prodV (t g h x : Nat) : VSym :=
  if g % 2 = 0 then
    .bin (.clmul 0) .W256 (.bin (.clmul 0) .W256 (aV t ((x + 1) % 5) (g / 2)) (aV t ((x + 2) % 5) (g / 2)))
      (wV x h (g / 2))
  else .bin (.clmul 17) .W256 (.bin (.unpack 64 false) .W256
    (.bin (.clmul 0) .W256 (aV t ((x + 1) % 5) (g / 2)) (aV t ((x + 2) % 5) (g / 2)))
    (.bin (.clmul 17) .W256 (aV t ((x + 1) % 5) (g / 2)) (aV t ((x + 2) % 5) (g / 2)))) (wV x h (g / 2))

def zeroV : VSym := .lanes4 (.lit 0) (.lit 0) (.lit 0) (.lit 0)
def chainV (t g h : Nat) : VSym := (List.range 5).foldl (fun acc x => .bin .xor .W256 (prodV t g h x) acc) zeroV
def ldR (t G e : Nat) : Sym := .load 0 (58592 + 256 * t + 32 * G + 8 * e) 8
def oldV (t G : Nat) : VSym := .lanes4 (ldR t G 0) (ldR t G 1) (ldR t G 2) (ldR t G 3)

/-- Row `t`'s word `w` after the turn. -/
def rowS (t w : Nat) : Sym :=
  .vlane (.un .low .W256 (.bin .xor .W256 (chainV t (w / 4 % 4) (w / 16)) (oldV t (w / 4)))) (w % 4)

/-- A turn's memory: the slots, the row, nothing else. -/
def memOk (t : Nat) (S : SState) : Bool :=
  S.regions == [92032, 56, 2080, 80] && frOk S && kp S [.r12, .r13, .rbx] &&
    ((List.range 5).all fun q => (List.range 8).all fun i =>
      loadSym S.mem 0 (6752 + 10368 * q + 64 * mpP t + 8 * i) 8 == xS t q i) &&
    ((List.range 32).all fun w => loadSym S.mem 0 (58592 + 256 * t + 8 * w) 8 == rowS t w) &&
    writesWithin S (((List.range 5).map fun q => (0, 6752 + 10368 * q + 64 * mpP t, 6816 + 10368 * q + 64 * mpP t)) ++
      [(0, 58592 + 256 * t, 58848 + 256 * t)])

/-- A turn's leaf: the next turn's head, or after the last the next step's, row's or the end. -/
def mLeaf (t : Nat) (lf : Leaf) : Bool :=
  memOk t lf.S && if t < 129 then lf.stop == .at 254 && lf.S.reg .rcx == some (.lit (t + 1)) &&
      lf.S.reg .r10 == some (.ptr 0 6784)
    else (lf.stop == .at 126 && lf.S.reg .rax == some (.bin .add .W64 (.lit 8) (.load 0 120 8))) ||
      (lf.stop == .at 120 && lf.S.reg .rax == some (.bin .add .W64 (.lit 320) (.load 0 112 8)) &&
        lf.S.reg .rcx == some (.load 0 104 8)) || lf.stop == .at 367

def mOk (t : Nat) : Bool :=
  match wM t with
  | some lv => lv.all (mLeaf t)
  | none => false

end

end X86.Pilot.NC4BodyWalks4
