module

public import X86.Spec.Kit
public import X86.Pilot.XmulXAt
public import X86.Code.F.Pair_5591b055
public meta import X86.Code.F.Pair_5591b055
public meta import X86.Sym

/-!
# `keccak_gkr::table::Summand::pair`: the walks

`Summand::pair(&self, low, high)` (`crates/stable_prover/keccak_gkr/src/table.rs`): the round's values at `0` and
infinity over one pair of rows. LTO passes the output in RDI, `self` in RSI (`weights` at 0 and 8, `constant` from
16), `low`'s pointer in RDX (its length is `BITS`), `high`'s pointer and length in RCX and R8.

The frame: `push rbp; mov rsp, rbp`, five pushes, `andq $-32`, `sub 2240`. Region 0 is the aligned frame from 64
below the final RSP (the callees' return slots and `memcpy`'s zone), 2304 bytes: a frame offset is RSP's plus 64. The
pushes and the return address are a region of 56 bytes from RBP - 40, used by the entry and the exit.

Frame words: 80 the output, 96 `weights.ptr`, 104 `constant`, 112 `high.ptr`, 120 `high.len`, 128 `low.ptr`, 136
`weights.len`, 88 the next lane, 144 `along(64 lane, 2)`, 152 `along(64 lane, 1)`, 160 `64 lane`, 168 the next `z`,
176 the turns left, 184 the weights' block; bytes 79 the `k` loop's flag. Blocks: 352 `lb`, 480 `lb + hb`, 608 `lc`,
736 `lc + hc`, 1504 the constant's block, 1632 zeros, 224 the weights' copy, 864 `B`, 992 and 1248 the two
accumulators, 1760 `mul_unreduced`'s product and the final copy.
-/

namespace X86.Pilot.PairWalks

open X86.Sym X86.Code.F.Pair_5591b055
open X86.Pilot.XmulXAt (redX)

@[expose] public section

def alL : Label := "_RNvNtCs115nMNGgPDe_17stable_keccak_gkr7kernels5along"
def mulL : Label := "_RNvMs_NtNtNtCsfbRHrTo4UN0_17stable_primitives5field5lanes3x86NtB4_6F128x813mul_unreduced"
def redL : Label := "_RNvMs0_NtNtNtCsfbRHrTo4UN0_17stable_primitives5field5lanes3x86NtB5_4Acc86reduce"

/-- The entry: the pushes (region 0, from the pushes' base). -/
def SE : SState := init [56] [(.rsp, .ptr 0 48)]
/-- The prologue: the frame (region 0), `self`'s slice header (region 1). -/
def SP : SState := (init [2304, 16] [(.rsp, .ptr 0 64), (.rsi, .ptr 1 0)]).withAlign 0 5
/-- The frame alone. -/
def SO : SState := (init [2304] [(.rsp, .ptr 0 64)]).withAlign 0 5

/-- Byte offsets of the turn's blocks: `b + z`, `c + z`, `64 lane + z`, times 16. -/
def bS : Sym := .bin .shl .W64 (.bin .add .W64 (.reg .r10) (.load 0 152 8)) (.lit 4)
def cS : Sym := .bin .shl .W64 (.bin .add .W64 (.reg .r10) (.load 0 144 8)) (.lit 4)
def aS : Sym := .bin .shl .W64 (.bin .add .W64 (.reg .r10) (.load 0 160 8)) (.lit 4)

/-- A turn over `z`: the frame, `low[b + z..]`, `low[c + z..]`, `high[b + z..]`, `high[c + z..]`, `constant[a + z..]`
(regions 1 to 5, 128 bytes each). -/
def SM : SState := (((((init [2304, 128, 128, 128, 128, 128] [(.rsp, .ptr 0 64), (.r8, .ptr 0 1632)]).withAlign 0 5).withAlias
  (.bin .add .W64 (.load 0 128 8) bS) 1 0).withAlias (.bin .add .W64 (.load 0 128 8) cS) 2 0).withAlias
  (.bin .add .W64 (.reg .r15) bS) 3 0).withAlias (.bin .add .W64 (.reg .r15) cS) 4 0 |>.withAlias
  (.bin .add .W64 (.load 0 104 8) aS) 5 0

/-- The `k` loop's head: the frame, the weights' block (region 1, at frame word 184). -/
def SK : SState := ((init [2304, 128] [(.rsp, .ptr 0 64)]).withAlign 0 5).withAlias (.load 0 184 8) 1 0
/-- Before the second product, constant `k` at R14. -/
def SN (k : Nat) : SState := (init [2304] [(.rsp, .ptr 0 64), (.r14, .ptr 0 (1504 + 128 * k))]).withAlign 0 5
/-- After it, accumulator `k` at R13. -/
def SQ (k : Nat) : SState :=
  (init [2304] [(.rsp, .ptr 0 64), (.r13, .ptr 0 (992 + 256 * k)), (.r8, .ptr 0 1632)]).withAlign 0 5
/-- The exit through RBP. -/
def SX : SState := init [56] [(.rbp, .ptr 0 40)]

sym_walk wE := run code jumps [10] 0 SE
sym_walk wP := run code jumps [41] 10 SP
sym_walk wO := run code jumps [] 41 SO
sym_walk wA := run code jumps [] 50 SO
sym_walk wQ := run code jumps [60] 55 SO
sym_walk wM := run code jumps [154] 60 SM
sym_walk wK := run code jumps [] 154 SK
sym_walk wR := run code jumps [] 171 SO
sym_walk wN0 := run code jumps [] 174 (SN 0)
sym_walk wN1 := run code jumps [] 174 (SN 1)
sym_walk wT0 := run code jumps [154, 60, 41] 191 (SQ 0)
sym_walk wT1 := run code jumps [154, 60, 41] 191 (SQ 1)
/-- The final sums: accumulator `k` at RBX, its value's slot at RCX, the next slot at RAX; the output (region 1). -/
def SC : SState := (init [2304] [(.rsp, .ptr 0 64), (.rbx, .ptr 0 1760)]).withAlign 0 5
def SS (k : Nat) : SState := ((init [2304, 32] [(.rsp, .ptr 0 64), (.rbx, .ptr 0 (1760 + 256 * k)),
  (.rcx, .ptr 0 (192 + 16 * k)), (.rax, .ptr 0 208)]).withAlign 0 5).withAlias (.load 0 80 8) 1 0

sym_walk wC := run code jumps [242] 238 SC
sym_walk wS0 := run code jumps [242, 302] 242 (SS 0)
sym_walk wS1 := run code jumps [242, 302] 242 (SS 1)
sym_walk wX := run code jumps [] 302 SX

/-- The registers the callees and the walks keep. -/
def keepR : List Reg64 := [.rbp, .r12, .r13, .r14, .r15, .rbx]

/-- `VPXOR`'s zero, as the executor leaves it. -/
def isZS : Sym → Bool
  | .vlane (.un .low .W256 (.bin .xor .W128 v v')) _ => v == v'
  | _ => false

theorem isZS_eval [Labels] (E : Env) {s : Sym} (h : isZS s = true) : s.eval E = 0 := by
  match s, h with
  | .vlane (.un .low .W256 (.bin .xor .W128 v v')) k, h =>
    have hv : v = v' := beq_iff_eq.mp h
    subst hv
    simp only [Sym.eval, VSym.eval, VBin.apply, VUn.apply, BitVec.xor_self, vext, vlow]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.take]

/-- A zero, folded or as `VPXOR` leaves it. -/
def isZ (s : Sym) : Bool := isZS s || s == .lit 0

theorem isZ_eval [Labels] (E : Env) {s : Sym} (h : isZ s = true) : s.eval E = 0 := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact isZS_eval E h
  · rw [beq_iff_eq.mp h]
    rfl

def alS : Sym := .bin .sub .W64 (.bin .and .W64 (.ptr 0 0) (.lit 18446744073709551584)) (.lit 2240)

theorem wE_ok : (wE.S0.reg .rsp == some alS && wE.S0.reg .rbp == some (.ptr 0 40) &&
    [Reg64.rdi, .rsi, .rdx, .rcx, .r8, .r12, .r13, .r14, .r15, .rbx].all (fun q => wE.S0.reg q == some (.reg q)) &&
    loadSym wE.S0.mem 0 0 8 == .reg .rbx && loadSym wE.S0.mem 0 8 8 == .reg .r12 &&
    loadSym wE.S0.mem 0 16 8 == .reg .r13 && loadSym wE.S0.mem 0 24 8 == .reg .r14 &&
    loadSym wE.S0.mem 0 32 8 == .reg .r15 && loadSym wE.S0.mem 0 40 8 == .reg .rbp &&
    writesWithin wE.S0 [(0, 0, 48)] && wE.S0.regions == [56]) = true := by decide +kernel

theorem wP_ok : (wP.S0.reg .rax == some (.lit 0) && wP.S0.reg .rsp == some (.ptr 0 64) &&
    wP.S0.reg .r14 == some (.reg .r8) && wP.S0.reg .r15 == some (.reg .rcx) &&
    [Reg64.rbp, .r12, .r13, .rbx].all (fun q => wP.S0.reg q == some (.reg q)) &&
    loadSym wP.S0.mem 0 80 8 == .reg .rdi && loadSym wP.S0.mem 0 96 8 == .load 1 0 8 &&
    loadSym wP.S0.mem 0 104 8 == .ptr 1 16 && loadSym wP.S0.mem 0 112 8 == .reg .rcx &&
    loadSym wP.S0.mem 0 120 8 == .reg .r8 && loadSym wP.S0.mem 0 128 8 == .reg .rdx &&
    loadSym wP.S0.mem 0 136 8 == .load 1 8 8 &&
    (List.range 64).all (fun j => isZ (loadSym wP.S0.mem 0 (992 + 8 * j) 8)) &&
    writesWithin wP.S0 [(0, 80, 144), (0, 992, 1504)] && wP.S0.regions == [2304, 16]) = true := by decide +kernel

theorem wO_ok : (wO.S0.reg .rdi == some (.bin .shl .W64 (.reg .rax) (.lit 6)) && wO.S0.reg .rsi == some (.lit 1) &&
    wO.S0.reg .rbx == some (.bin .shl .W64 (.reg .rax) (.lit 6)) && wO.S0.reg .rsp == some (.ptr 0 56) &&
    keepR.all (fun q => q == .rbx || wO.S0.reg q == some (.reg q)) &&
    loadSym wO.S0.mem 0 88 8 == .bin .add .W64 (.reg .rax) (.lit 1) &&
    writesWithin wO.S0 [(0, 56, 64), (0, 88, 96)] && wO.S0.regions == [2304]) = true := by decide +kernel

theorem wA_ok : (wA.S0.reg .rdi == some (.reg .rbx) && wA.S0.reg .rsi == some (.lit 2) &&
    wA.S0.reg .rsp == some (.ptr 0 56) && keepR.all (fun q => wA.S0.reg q == some (.reg q)) &&
    loadSym wA.S0.mem 0 152 8 == .reg .rax && loadSym wA.S0.mem 0 160 8 == .reg .rbx &&
    writesWithin wA.S0 [(0, 56, 64), (0, 152, 168)] && wA.S0.regions == [2304]) = true := by decide +kernel

theorem wQ_ok : (wQ.S0.reg .rsp == some (.ptr 0 64) && wQ.S0.reg .r8 == some (.ptr 0 1632) &&
    wQ.S0.reg .r9 == some (.lit 8) && wQ.S0.reg .r10 == some (.lit 0) &&
    keepR.all (fun q => wQ.S0.reg q == some (.reg q)) && loadSym wQ.S0.mem 0 144 8 == .reg .rax &&
    writesWithin wQ.S0 [(0, 144, 152)] && wQ.S0.regions == [2304]) = true := by decide +kernel

/-- The turn's index into `weights` and `constant`, `64 lane + z`, as the binary adds it. -/
def wpS : Sym := .bin .add .W64 (.load 0 96 8) aS

/-- The `z` turn's stores: the blocks, the zeros, the counters. -/
def turnOk (S : SState) : Bool :=
  S.reg .rsp == some (.ptr 0 64) && S.reg .r8 == some (.ptr 0 1632) &&
    S.reg .r9 == some (.bin .sub .W64 (.reg .r9) (.lit 1)) &&
    S.reg .r10 == some (.bin .add .W64 (.lit 8) (.reg .r10)) && S.reg .rax == some (.bin .merge .W8 wpS (.lit 1)) &&
    S.reg .rdx == some (.ptr 0 352) && S.reg .r12 == some (.ptr 0 608) && S.reg .r13 == some (.ptr 0 992) &&
    S.reg .r14 == some (.ptr 0 1504) && [Reg64.rbp, .r15, .rbx].all (fun q => S.reg q == some (.reg q)) &&
    loadSym S.mem 0 168 8 == .bin .add .W64 (.lit 8) (.reg .r10) &&
    loadSym S.mem 0 176 8 == .bin .sub .W64 (.reg .r9) (.lit 1) && loadSym S.mem 0 184 8 == wpS &&
    (List.range 16).all (fun w =>
      loadSym S.mem 0 (352 + 8 * w) 8 == .load 1 (8 * w) 8 &&
      loadSym S.mem 0 (480 + 8 * w) 8 == .bin .xor .W64 (.load 1 (8 * w) 8) (.load 3 (8 * w) 8) &&
      loadSym S.mem 0 (608 + 8 * w) 8 == .load 2 (8 * w) 8 &&
      loadSym S.mem 0 (736 + 8 * w) 8 == .bin .xor .W64 (.load 2 (8 * w) 8) (.load 4 (8 * w) 8) &&
      loadSym S.mem 0 (1504 + 8 * w) 8 == .load 5 (8 * w) 8 && isZ (loadSym S.mem 0 (1632 + 8 * w) 8)) &&
    writesWithin S [(0, 168, 192), (0, 352, 864), (0, 1504, 1760)] && S.regions == [2304, 128, 128, 128, 128, 128]

/-- The `z` turn's last leaf, after ten traps (the bounds checks): the `k` loop's head. -/
theorem wM_ok : turnOk wM.S10 = true := by decide +kernel

theorem wK_ok : (wK.S0.reg .rdi == some (.ptr 0 1760) && wK.S0.reg .rsi == some (.ptr 0 224) &&
    wK.S0.reg .rbx == some (.ptr 0 1760) && wK.S0.reg .r15 == some (.ptr 0 224) && wK.S0.reg .rsp == some (.ptr 0 56) &&
    [Reg64.rbp, .r12, .r13, .r14].all (fun q => wK.S0.reg q == some (.reg q)) &&
    (List.range 16).all (fun w => loadSym wK.S0.mem 0 (224 + 8 * w) 8 == .load 1 (8 * w) 8) &&
    loadSym wK.S0.mem 0 79 1 == .un (.bytes 0 1) .W64 (.un .trunc .W8 (.reg .rax)) &&
    writesWithin wK.S0 [(0, 56, 64), (0, 79, 80), (0, 224, 352)] && wK.S0.regions == [2304, 128]) = true := by
  decide +kernel

theorem wR_ok : (wR.S0.reg .rdi == some (.reg .r15) && wR.S0.reg .rsi == some (.reg .rbx) &&
    wR.S0.reg .rsp == some (.ptr 0 56) && keepR.all (fun q => wR.S0.reg q == some (.reg q)) &&
    writesWithin wR.S0 [(0, 56, 64)] && wR.S0.regions == [2304]) = true := by decide +kernel

/-- Before the second product: `B = w x + constant` into 864. -/
def nOk (S : SState) (k : Nat) : Bool :=
  S.reg .rdi == some (.reg .rbx) && S.reg .rsi == some (.ptr 0 864) && S.reg .rdx == some (.reg .r12) &&
    S.reg .rsp == some (.ptr 0 56) && keepR.all (fun q => q == .r14 || S.reg q == some (.reg q)) &&
    (List.range 16).all (fun w => loadSym S.mem 0 (864 + 8 * w) 8 ==
      .bin .xor .W64 (.load 0 (224 + 8 * w) 8) (.load 0 (1504 + 128 * k + 8 * w) 8)) &&
    writesWithin S [(0, 56, 64), (0, 864, 992)] && S.regions == [2304]

theorem wN0_ok : nOk wN0.S0 0 = true := by decide +kernel
theorem wN1_ok : nOk wN1.S0 1 = true := by decide +kernel

/-- After the second product: accumulator `k` plus the product, then the next head, the next turn, lane or the copy. -/
def accOk (S : SState) (k : Nat) : Bool :=
  (List.range 32).all (fun w => loadSym S.mem 0 (992 + 256 * k + 8 * w) 8 ==
    .bin .xor .W64 (.load 0 (1760 + 8 * w) 8) (.load 0 (992 + 256 * k + 8 * w) 8)) &&
    S.regions == [2304]

def tOk (l0 l1 l2 l3 : SState) (k : Nat) : Bool :=
      [l0, l1, l2, l3].all (fun S => accOk S k) &&
      l0.reg .rax == some (.lit 0) && l0.reg .rdx == some (.ptr 0 480) && l0.reg .r12 == some (.ptr 0 736) &&
      l0.reg .r13 == some (.ptr 0 1248) && l0.reg .r14 == some (.ptr 0 1632) && l0.reg .rsp == some (.ptr 0 64) &&
      [Reg64.rbp, .r15, .rbx].all (fun q => l0.reg q == some (.reg q)) &&
      writesWithin l0 [(0, 992 + 256 * k, 1248 + 256 * k)] &&
      l1.reg .r9 == some (.load 0 176 8) && l1.reg .r10 == some (.load 0 168 8) &&
      l1.reg .r14 == some (.load 0 120 8) && l1.reg .r15 == some (.load 0 112 8) &&
      l1.reg .rbx == some (.ptr 0 1760) && l1.reg .rsp == some (.ptr 0 64) &&
      [Reg64.rbp].all (fun q => l1.reg q == some (.reg q)) &&
      writesWithin l1 [(0, 992 + 256 * k, 1248 + 256 * k)] &&
      l2.reg .rax == some (.load 0 88 8) && l2.reg .rbx == some (.ptr 0 1760) &&
      l2.reg .r14 == some (.load 0 120 8) && l2.reg .r15 == some (.load 0 112 8) &&
      l2.reg .rsp == some (.ptr 0 64) && [Reg64.rbp].all (fun q => l2.reg q == some (.reg q)) &&
      writesWithin l2 [(0, 992 + 256 * k, 1248 + 256 * k)] &&
      l3.reg .rdi == some (.ptr 0 1760) && l3.reg .rsi == some (.ptr 0 992) && l3.reg .rdx == some (.lit 512) &&
      l3.reg .rbx == some (.ptr 0 1760) && l3.reg .rsp == some (.ptr 0 56) &&
      [Reg64.rbp].all (fun q => l3.reg q == some (.reg q)) &&
      writesWithin l3 [(0, 56, 64), (0, 992 + 256 * k, 1248 + 256 * k)]

theorem wT0_ok : tOk wT0.S0 wT0.S1 wT0.S2 wT0.S3 0 = true := by decide +kernel
theorem wT1_ok : tOk wT1.S0 wT1.S1 wT1.S2 wT1.S3 1 = true := by decide +kernel

theorem wC_ok : (wC.S0.reg .rax == some (.ptr 0 208) && wC.S0.reg .rcx == some (.ptr 0 192) &&
    wC.S0.reg .rsi == some (.bin .merge .W8 (.reg .rsi) (.lit 1)) && wC.S0.reg .rbx == some (.ptr 0 1760) &&
    wC.S0.reg .rsp == some (.ptr 0 64) && [Reg64.rbp, .r12, .r13, .r14, .r15].all (fun q => wC.S0.reg q == some (.reg q)) &&
    wC.S0.mem == []) = true := by decide +kernel

/-- Lane `w` of coefficient `c`'s sum over accumulator `k`'s four registers, as the binary XORs them. -/
def yP (k c w : Nat) : Sym :=
  let b := 1760 + 256 * k + 32 * c + 8 * w
  .bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.load 0 (b + 64) 8) (.load 0 b 8)) (.load 0 (b + 128) 8))
    (.load 0 (b + 192) 8)

/-- The two 128-bit lanes XORed. -/
def vP (k c : Nat) : VSym :=
  .bin .xor .W128 (.lanes4 (yP k c 2) (yP k c 3) (.lit 0) (.lit 0)) (.lanes4 (yP k c 0) (yP k c 1) (yP k c 2) (yP k c 3))

/-- Value `k`'s coefficient `c`, reduced. -/
def coefS (k c : Nat) : Sym := redX (.vlane (vP k c) 0) (.vlane (vP k c) 1)

/-- A sum's turn: value `k`'s coefficients stored at 192 + 16 k. -/
def sOk (S : SState) (k : Nat) : Bool :=
  loadSym S.mem 0 (192 + 16 * k) 8 == coefS k 0 && loadSym S.mem 0 (200 + 16 * k) 8 == coefS k 1 &&
    S.reg .rsi == some (.lit 0) && S.reg .rcx == some (.ptr 0 208) && S.reg .rbx == some (.ptr 0 (2016 + 256 * k)) &&
    S.reg .rsp == some (.ptr 0 64) && [Reg64.rbp, .r12, .r13, .r14, .r15].all (fun q => S.reg q == some (.reg q))

theorem wS0_ok : (sOk wS0.S0 0 && writesWithin wS0.S0 [(0, 192, 208)]) = true := by decide +kernel

/-- The last turn's exit: both values to the output. -/
theorem wS1_ok : (sOk wS1.S1 1 && loadSym wS1.S1.mem 1 0 8 == .load 0 192 8 && loadSym wS1.S1.mem 1 8 8 == .load 0 200 8 &&
    loadSym wS1.S1.mem 1 16 8 == coefS 1 0 && loadSym wS1.S1.mem 1 24 8 == coefS 1 1 &&
    writesWithin wS1.S1 [(0, 208, 224), (1, 0, 32)] && wS1.S1.regions == [2304, 32]) = true := by decide +kernel

theorem wX_ok : (wX.S0.reg .rsp == some (.ptr 0 56) && wX.S0.reg .rbx == some (.load 0 0 8) &&
    wX.S0.reg .r12 == some (.load 0 8 8) && wX.S0.reg .r13 == some (.load 0 16 8) &&
    wX.S0.reg .r14 == some (.load 0 24 8) && wX.S0.reg .r15 == some (.load 0 32 8) &&
    wX.S0.reg .rbp == some (.load 0 40 8) && wX.S0.mem == []) = true := by decide +kernel

end

end X86.Pilot.PairWalks
