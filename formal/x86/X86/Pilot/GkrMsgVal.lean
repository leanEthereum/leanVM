module

public import X86.Spec.CallFrame

/-!
# `gkr::add_message`: the values the frame holds, and the checks on a walk

`add_message(group, eq, acc)` (`crates/stable_prover/lean_vm_core/src/gkr.rs`): straight-line code, 22 calls (14
`F128x8::mul_unreduced`, 8 `Acc8::reduce`). LTO passes `group` in RDI, `eq`'s pointer in RSI, `acc` in RDX.

The walks' environment has five regions: the frame (0, 4800 bytes from 32 below the final RSP, so the callees' return
slot is at 24), `eq` (1, 128 bytes), `acc` (2, 1024), `group` (3, 1024), the pushes and the return address (4, 56 bytes
from RSP - 48). A `Val` names a vector the frame holds, as the binary computes it (`add`'s operands in either order):
an `F128x8` (four 32-byte chunks, chunk `k` elements `2k` and `2k + 1`) or an `Acc8` (eight chunks, chunk `k` element
pair `k / 2`, coefficient `k % 2`). A point's frame is a list of chunks `(offset, value, chunk index)`.
-/

namespace X86.Pilot.GkrMsgVal

open X86.Sym

@[expose] public section

def mulL : Label := "_RNvMs_NtNtNtCsfbRHrTo4UN0_17stable_primitives5field5lanes3x86NtB4_6F128x813mul_unreduced"
def redL : Label := "_RNvMs0_NtNtNtCsfbRHrTo4UN0_17stable_primitives5field5lanes3x86NtB5_4Acc86reduce"

/-- A vector of the frame: `group`'s lane `j` (`lanes(|p| group[8 p + j])`), `eq`, `acc[i]`, a lane-wise sum, a
reduced product (`F128x8`), an unreduced product (`Acc8`). -/
inductive Val where
  | g (j : Nat)
  | eq
  | acc (i : Nat)
  | add (a b : Val)
  | mul (a b : Val)
  | mulU (a b : Val)
  deriving DecidableEq, Repr

abbrev Chunk := Nat × Val × Nat

/-- An input word: `eq`'s (region 1), `acc[i]`'s (2) or `group`'s (3) word `w` of chunk `k`, within the region. -/
def leafOk (v : Val) (k w : Nat) : Sym → Bool
  | .load r o n => n == 8 && match v with
    | .eq => r == 1 && o == 32 * k + 8 * w && decide (o + 8 ≤ 128)
    | .acc i => r == 2 && o == 256 * i + 32 * k + 8 * w && decide (o + 8 ≤ 1024)
    | .g j => r == 3 && o == 16 * (8 * (2 * k + w / 2) + j) + 8 * (w % 2) && decide (o + 8 ≤ 1024)
    | _ => false
  | _ => false

/-- **A walk's word as a value**: word `w` of chunk `k` of `v`, read from the frame's chunks `L` (region 0), the inputs,
or a XOR of two such words (in either order). -/
def wv (L : List Chunk) : Sym → Val → Nat → Nat → Bool
  | .bin op wd a b, v, k, w => match v with
    | .add va vb => op == .xor && wd == .W64 &&
      ((wv L a va k w && wv L b vb k w) || (wv L a vb k w && wv L b va k w))
    | _ => false
  | .load r o n, v, k, w =>
    (r == 0 && n == 8 && decide (w < 4) && decide (o + 8 ≤ 4800) &&
      L.any fun c => c.1 + 8 * w == o && c.2.1 == v && c.2.2 == k) || leafOk v k w (.load r o n)
  | _, _, _, _ => false

/-- Chunks of an `F128x8` at four offsets, of one contiguous, of an `Acc8`. -/
def v8 (o0 o1 o2 o3 : Nat) (v : Val) : List Chunk := [(o0, v, 0), (o1, v, 1), (o2, v, 2), (o3, v, 3)]
def v8c (o : Nat) (v : Val) : List Chunk := v8 o (o + 32) (o + 64) (o + 96) v
def a8 (o : Nat) (v : Val) : List Chunk := (List.range 8).map fun k => (o + 32 * k, v, k)

/-- A chunk of the frame, aligned, past the return slot and within the frame. -/
def chunkIn (c : Chunk) : Bool :=
  decide (32 ≤ c.1) && decide (c.1 + 32 ≤ 4800) && c.1 % 8 == 0 && decide (c.2.2 < 8)

/-- Chunk `o..o + 32` misses `lo..lo + n`. -/
def missC (o lo n : Nat) : Bool := decide (o + 32 ≤ lo) || decide (lo + n ≤ o)

/-- A chunk of `L'` kept by a callee writing `lo..lo + n`: each word read through the walk. -/
def keptOk (L : List Chunk) (S : SState) (c : Chunk) : Bool :=
  (List.range 4).all fun w => wv L (loadSym S.mem 0 (c.1 + 8 * w) 8) c.2.1 c.2.2 w

/-- The callee-saved registers the next point names (R12 to R15), as the leaf has them. -/
def regsOk (S : SState) (rg : List (Reg64 × Nat × Nat)) : Bool :=
  rg.all fun p => [Reg64.r12, .r13, .r14, .r15].contains p.1 && S.reg p.1 == some (.ptr p.2.1 (p.2.2 : Int)) &&
    decide (p.2.1 < 5)

/-- What every leaf at a call keeps: RSP at the return slot, RBX `acc`, RBP the pushes' frame, only frame writes. -/
def leafBase (S : SState) : Bool :=
  S.reg .rsp == some (.ptr 0 24) && S.reg .rbx == some (.ptr 2 0) && S.reg .rbp == some (.ptr 4 40) &&
    writesWithin S [(0, 24, 4800)] && S.regions == [4800, 128, 1024, 1024, 56]

/-- An operand of `mul_unreduced`: the frame's 128 bytes at `o` (32-byte aligned, past the return slot, apart from the
output `oO..oO + 256`), or `eq` (region 1). -/
def opIn (r o oO : Nat) : Bool :=
  (r == 0 && o % 32 == 0 && decide (32 ≤ o) && decide (o + 128 ≤ 4800) &&
    (decide (o + 128 ≤ oO) || decide (oO + 256 ≤ o)))
    || (r == 1 && o == 0)

/-- An operand's words: chunk `k < n` of `v` at `o` in region `r`, read through the walk. -/
def opOk (L : List Chunk) (S : SState) (r o n : Nat) (v : Val) : Bool :=
  (List.range n).all fun k => (List.range 4).all fun w => wv L (loadSym S.mem r (o + 32 * k + 8 * w) 8) v k w

/-- **A step to `mul_unreduced(out, self, rhs)`**: the operands hold `va` and `vb`; each chunk of the next point
outside the output read through the walk, inside it the product. -/
def mulOk (L : List Chunk) (S : SState) (oO rs os oR : Nat) (va vb : Val) (L' : List Chunk)
    (rg : List (Reg64 × Nat × Nat)) : Bool :=
  leafBase S && S.reg .rdi == some (.ptr 0 (oO : Int)) && S.reg .rsi == some (.ptr rs (os : Int)) &&
    S.reg .rdx == some (.ptr 0 (oR : Int)) && oO % 32 == 0 && decide (32 ≤ oO) && decide (oO + 256 ≤ 4800) &&
    opIn rs os oO && opIn 0 oR oO && (rs == 1 || decide (os + 128 ≤ oR) || decide (oR + 128 ≤ os)) &&
    opOk L S rs os 4 va && opOk L S 0 oR 4 vb &&
    L'.all (fun c => chunkIn c && if missC c.1 oO 256 then keptOk L S c else
      c.2.1 == .mulU va vb && c.1 == oO + 32 * c.2.2) && regsOk S rg

/-- **A step to `Acc8::reduce(out, acc)`**: the accumulator holds `mulU va vb`; the output its reduction. -/
def redOk (L : List Chunk) (S : SState) (oO oA : Nat) (va vb : Val) (L' : List Chunk)
    (rg : List (Reg64 × Nat × Nat)) : Bool :=
  leafBase S && S.reg .rdi == some (.ptr 0 (oO : Int)) && S.reg .rsi == some (.ptr 0 (oA : Int)) &&
    oO % 32 == 0 && oA % 32 == 0 && decide (32 ≤ oO) && decide (oO + 128 ≤ 4800) && decide (32 ≤ oA) &&
    decide (oA + 256 ≤ 4800) && (decide (oO + 128 ≤ oA) || decide (oA + 256 ≤ oO)) &&
    opOk L S 0 oA 8 (.mulU va vb) &&
    L'.all (fun c => chunkIn c && if missC c.1 oO 128 then keptOk L S c else
      c.2.1 == .mul va vb && c.1 == oO + 32 * c.2.2 && decide (c.2.2 < 4)) && regsOk S rg

/-- **The last walk**: `acc[i]`'s chunk `k` holds `F i`; the pops and the return. -/
def finOk (L : List Chunk) (S : SState) (F : Nat → Val) : Bool :=
  (List.range 4).all (fun i => (List.range 8).all fun k => (List.range 4).all fun w =>
    wv L (loadSym S.mem 2 (256 * i + 32 * k + 8 * w) 8) (F i) k w) &&
    S.reg .rsp == some (.ptr 4 56) &&
    popsOk S 4 [(.rbx, 0), (.r12, 8), (.r13, 16), (.r14, 24), (.r15, 32), (.rbp, 40)] &&
    writesWithin S [(0, 32, 4800), (2, 0, 1024)] && S.regions == [4800, 128, 1024, 1024, 56]

/-- The registers a point names: RSP 32 into the frame, RBX `acc`, RBP the pushes' frame, then `rg`. -/
def regsS (rg : List (Reg64 × Nat × Nat)) : List (Reg64 × Sym) :=
  (.rsp, .ptr 0 32) :: (.rbx, .ptr 2 0) :: (.rbp, .ptr 4 40) :: rg.map fun p => (p.1, .ptr p.2.1 (p.2.2 : Int))

/-- A point between calls. -/
def SW (rg : List (Reg64 × Nat × Nat)) : SState :=
  (((init [4800, 128, 1024, 1024, 56] (regsS rg)).withAlign 0 5).withAlign 1 5).withAlign 2 5

/-- At the entry: the pushes and the return address (region 0, from RSP - 48). -/
def SE : SState := init [56] [(.rsp, .ptr 0 48)]

/-- After the pushes and the alignment: RSP 736 into the frame, the arguments. -/
def SP : SState := (((init [4800, 128, 1024, 1024, 56] [(.rsp, .ptr 0 736), (.rsi, .ptr 1 0), (.rdx, .ptr 2 0),
  (.rdi, .ptr 3 0), (.rbp, .ptr 4 40)]).withAlign 0 5).withAlign 1 5).withAlign 2 5

/-! ## The values -/

open Val

def X04 : Val := add (g 0) (g 4)
def A0 : Val := mul eq (g 0)
def D0 : Val := mul eq X04
def X15 : Val := add (g 1) (g 5)
def L0 : Val := mul A0 (g 1)
def L2 : Val := mul D0 X15
def AD : Val := add D0 A0
def T : Val := mul AD (g 5)
def LL : Val := add L2 L0
def L1 : Val := add LL T
def X26 : Val := add (g 2) (g 6)
def X37 : Val := add (g 3) (g 7)
def R0 : Val := mul (g 2) (g 3)
def R2 : Val := mul X26 X37
def U : Val := mul (g 6) (g 7)
def UR : Val := add U R0
def R1 : Val := add R2 UR
def RR : Val := add R2 R0
def L12 : Val := add L1 L2
def C0 : Val := mulU L0 R0
def C4 : Val := mulU L2 R2
def MID : Val := mulU L1 R1
def AT : Val := mulU T U
def CE : Val := mulU LL RR
def CH : Val := mulU L12 UR

/-- The accumulators at the exit, as the binary sums them. -/
def fin : Nat → Val
  | 0 => add (add AT (acc 0)) C0
  | 1 => add (add (add C4 MID) (add CE (acc 1))) C0
  | 2 => add (add C4 MID) (add CH (acc 2))
  | _ => add C4 (acc 3)

/-! ## The points: the frame's chunks and R12 to R15 after each call -/

def gs : List Chunk := (List.range 8).flatMap fun j => v8c (2464 + 128 * j) (g j)
def g1c : List Chunk := v8 128 96 64 32 (g 1)
def g2c : List Chunk := v8 192 160 384 352 (g 2)
def g3c : List Chunk := v8 320 288 256 224 (g 3)
def x04c : List Chunk := v8 512 480 448 416 X04
def tc : List Chunk := v8 1280 1248 1216 1184 T
def llc : List Chunk := v8 512 480 448 416 LL
def l1c : List Chunk := v8 128 96 64 32 L1
def r0c : List Chunk := v8 192 160 384 352 R0
def uc : List Chunk := v8 1024 992 960 928 U
def urc : List Chunk := v8 320 288 256 224 UR
def r2c : List Chunk := v8 1152 1120 1088 1056 R2
def r1c : List Chunk := v8 896 864 832 800 R1

/-- The frame after call `j` (1 to 22). -/
def LP : Nat → List Chunk
  | 1 => gs ++ g1c ++ g2c ++ g3c ++ x04c ++ a8 544 (mulU eq (g 0))
  | 2 => gs ++ g1c ++ g2c ++ g3c ++ x04c ++ v8c 1696 A0
  | 3 => gs ++ g1c ++ g2c ++ g3c ++ v8c 1696 A0 ++ a8 544 (mulU eq X04)
  | 4 => gs ++ g1c ++ g2c ++ g3c ++ v8c 1696 A0 ++ v8c 4128 D0
  | 5 => gs ++ g1c ++ g2c ++ g3c ++ v8c 1696 A0 ++ v8c 4128 D0 ++ a8 544 (mulU A0 (g 1))
  | 6 => gs ++ g1c ++ g2c ++ g3c ++ v8c 1696 A0 ++ v8c 4128 D0 ++ v8c 1824 L0
  | 7 => gs ++ g2c ++ g3c ++ v8c 1696 A0 ++ v8c 4128 D0 ++ v8c 1824 L0 ++ a8 544 (mulU D0 X15)
  | 8 => gs ++ g2c ++ g3c ++ v8c 1696 A0 ++ v8c 4128 D0 ++ v8c 1824 L0 ++ v8c 1568 L2
  | 9 => gs ++ g2c ++ g3c ++ v8c 1824 L0 ++ v8c 1568 L2 ++ a8 544 (mulU AD (g 5))
  | 10 => gs ++ g2c ++ g3c ++ v8c 1824 L0 ++ v8c 1568 L2 ++ v8c 1952 T
  | 11 => gs ++ g2c ++ g3c ++ v8c 1824 L0 ++ v8c 1568 L2 ++ tc ++ llc ++ l1c ++ a8 544 (mulU (g 2) (g 3))
  | 12 => gs ++ g2c ++ g3c ++ v8c 1824 L0 ++ v8c 1568 L2 ++ tc ++ llc ++ l1c ++ v8c 2336 R0
  | 13 => gs ++ v8c 1824 L0 ++ v8c 1568 L2 ++ tc ++ llc ++ l1c ++ v8c 2336 R0 ++ a8 544 (mulU X26 X37)
  | 14 => gs ++ v8c 1824 L0 ++ v8c 1568 L2 ++ tc ++ llc ++ l1c ++ v8c 2336 R0 ++ v8c 4256 R2
  | 15 => v8c 1824 L0 ++ v8c 1568 L2 ++ tc ++ llc ++ l1c ++ v8c 2336 R0 ++ v8c 4256 R2 ++ a8 544 (mulU (g 6) (g 7))
  | 16 => v8c 1824 L0 ++ v8c 1568 L2 ++ tc ++ llc ++ l1c ++ v8c 2336 R0 ++ v8c 4256 R2 ++ v8c 1312 U
  | 17 => v8c 1568 L2 ++ v8c 4256 R2 ++ tc ++ llc ++ l1c ++ r0c ++ uc ++ urc ++ r2c ++ r1c ++ a8 4384 C0
  | 18 => v8c 1568 L2 ++ tc ++ llc ++ l1c ++ r0c ++ uc ++ urc ++ r2c ++ r1c ++ a8 4384 C0 ++ a8 3488 C4
  | 19 => v8c 1568 L2 ++ tc ++ llc ++ l1c ++ r0c ++ uc ++ urc ++ r2c ++ a8 4384 C0 ++ a8 3488 C4 ++ a8 3744 MID
  | 20 => v8c 1568 L2 ++ llc ++ l1c ++ r0c ++ urc ++ r2c ++ a8 4384 C0 ++ a8 3488 C4 ++ a8 3744 MID ++ a8 1952 AT
  | 21 => v8c 1568 L2 ++ l1c ++ urc ++ a8 4384 C0 ++ a8 3488 C4 ++ a8 3744 MID ++ a8 1952 AT ++ a8 1312 CE
  | _ => a8 4384 C0 ++ a8 3488 C4 ++ a8 3744 MID ++ a8 1952 AT ++ a8 1312 CE ++ a8 544 CH

/-- R12 to R15 after call `j`. -/
def RP : Nat → List (Reg64 × Nat × Nat)
  | 1 | 2 => [(.r12, 0, 544), (.r13, 0, 1312), (.r14, 1, 0), (.r15, 0, 3104)]
  | 3 => [(.r12, 0, 1312), (.r13, 0, 544), (.r14, 1, 0), (.r15, 0, 3104)]
  | 4 => [(.r12, 0, 1312), (.r13, 0, 544), (.r14, 0, 4128), (.r15, 0, 3104)]
  | 5 | 6 | 7 | 8 => [(.r12, 0, 544), (.r13, 0, 1312), (.r14, 0, 4128), (.r15, 0, 3104)]
  | 9 => [(.r12, 0, 544), (.r13, 0, 1312), (.r14, 0, 1312), (.r15, 0, 3104)]
  | 10 => [(.r12, 0, 544), (.r13, 0, 1312), (.r14, 0, 1312), (.r15, 0, 1952)]
  | 11 | 12 => [(.r12, 0, 1312), (.r13, 0, 1312), (.r14, 0, 544), (.r15, 0, 1952)]
  | 13 => [(.r12, 0, 1312), (.r13, 0, 1312), (.r14, 0, 544), (.r15, 0, 544)]
  | 14 => [(.r12, 0, 1312), (.r13, 0, 1312), (.r14, 0, 4256), (.r15, 0, 544)]
  | 15 | 16 => [(.r12, 0, 1312), (.r13, 0, 544), (.r14, 0, 4256), (.r15, 0, 544)]
  | 17 | 18 => [(.r12, 0, 1312), (.r13, 0, 544), (.r14, 0, 4256), (.r15, 0, 4384)]
  | 19 => [(.r12, 0, 544), (.r13, 0, 544), (.r14, 0, 1312), (.r15, 0, 4384)]
  | 20 => [(.r12, 0, 1952), (.r13, 0, 544), (.r14, 0, 1312), (.r15, 0, 4384)]
  | 21 => [(.r12, 0, 1952), (.r13, 0, 1312), (.r14, 0, 2208), (.r15, 0, 4384)]
  | _ => [(.r12, 0, 1952), (.r13, 0, 1312), (.r14, 0, 544), (.r15, 0, 4384)]

end

end X86.Pilot.GkrMsgVal
