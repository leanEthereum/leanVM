module

public import X86.Spec.Kit
public import X86.Spec.CallStep
public import X86.Sym.Div
public import X86.Pilot.XmulXAt
public import X86.Code.F.New_call_256db43a
public meta import X86.Code.F.New_call_256db43a
public meta import X86.Sym

/-!
# The walks of `Dense::table`'s pool task (`New_call_28`)

`fold_reduce`'s `map_collect` task over blocks `s..e` (`crates/stable_prover/parallel/src/lib.rs`), its fold
`Dense::table`'s map (`crates/stable_prover/pcs/src/whir.rs`): block `b`'s items `t` in `block(b, n, blocks)`, each
`m = t / n_chunks`, `k = t % n_chunks`, the lanes `f.lane(2m)`, `f.lane(2m + 1)` and the weights' rows, then per chunk
of eight `c` in `k * 4096 .. min((k + 1) * 4096, low)`: eight `x_at` and four `mul_unreduced` into four accumulators,
summed (`Acc8::sum`) into the block's partial; the partial into `out[b]`.

Region 0 is the frame from `G`, RSP at offset 128 (frame offset = RSP offset + 128), 32-byte aligned; region 1 the
pushes and the return address (RBP at its offset 40). Frame words: 168 the fold's closure, 176 `out`, 184 `&blocks`,
192 `&n`, 200 `e`, 208 `b`, 216 `&n_chunks`, 224 the block's end, 160 the map's closure, 232 `t`; 144, 152, 288 the
lanes' vector (then the chunk's counters, a weight copy); 272 `lf`, 264 `lg` and 280 its length; 256 `low_stride`,
248 and 240 the weights' rows; 320..384 the partial; 992 `f`, 1120 `g`, 1248 `w0`, 1376 `w1`, 1504 `x f`, 512 `w0 +
w1`, 432..496 the products' operand pointers, 1632 the callees' outputs, 2656..3680 the accumulators.
-/

namespace X86.Pilot.NC28Walks

open X86.Sym X86.Code.F.New_call_256db43a
open X86.Pilot.XmulXAt (redX)

@[expose] public section

def blockL : Label := "_RNvCs6Asrera4wPK_15stable_parallel5block"
def rowL : Label :=
  "_RINvNtCs7AEUeLLfiuW_10stable_pcs10whir_lanes3rowNtNtNtCsfbRHrTo4UN0_17stable_primitives5field8gf2_64x24F128EB4_"
def xatL : Label :=
  "_RINvNtCs7AEUeLLfiuW_10stable_pcs4xmul4x_atNtNtNtCsfbRHrTo4UN0_17stable_primitives5field8gf2_64x24F128EB4_"
def mulL : Label := "_RNvMs_NtNtNtCsfbRHrTo4UN0_17stable_primitives5field5lanes3x86NtB4_6F128x813mul_unreduced"

/-- The registers `qs` kept. -/
def kp (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

def F0 : List (Reg64 × Sym) := [(.rsp, .ptr 0 128), (.rbp, .ptr 1 40)]
/-- The frame, the pushes, then regions `rs`. -/
def fr (rs : List Nat) (known : List (Reg64 × Sym) := []) : SState :=
  (init (3712 :: 56 :: rs) (F0 ++ known)).withAlign 0 5
def frOk (S : SState) : Bool := S.reg .rsp == some (.ptr 0 128) && S.reg .rbp == some (.ptr 1 40)
def callOk (S : SState) : Bool := S.reg .rsp == some (.ptr 0 120) && S.reg .rbp == some (.ptr 1 40)
def pops : List (Reg64 × Nat) := [(.rbx, 0), (.r12, 8), (.r13, 16), (.r14, 24), (.r15, 32), (.rbp, 40)]
def exitOk (S : SState) : Bool := S.reg .rsp == some (.ptr 1 56) && popsOk S 1 pops

/-! ## The prologue -/

def SE : SState := init [56] [(.rsp, .ptr 0 48)]
sym_walk wE := run code jumps [10] 0 SE

def alS : Sym := .bin .sub .W64 (.bin .and .W64 (.ptr 0 0) (.lit 18446744073709551584)) (.lit 3584)

theorem wE_ok : (wE.S0.reg .rsp == some alS && wE.S0.reg .rbp == some (.ptr 0 40) && kp wE.S0 [.rdi, .rsi, .rdx] &&
    [0, 1, 2, 3, 4, 5].all (fun i => loadSym wE.S0.mem 0 (8 * i) 8 ==
      .reg ([Reg64.rbx, .r12, .r13, .r14, .r15, .rbp].getD i .rax)) &&
    writesWithin wE.S0 [(0, 0, 48)] && wE.S0.regions == [56]) = true := by decide +kernel

theorem wE_ret : (loadSym wE.S0.mem 0 48 8 == .load 0 48 8) = true := by decide +kernel

def SP : SState := fr [40] [(.rdi, .ptr 2 0)]
sym_walk wP := run code jumps [22] 10 SP

theorem wP_ok : (exitOk wP.S0 && writesWithin wP.S0 [(0, 200, 208)] && wP.S0.regions == [3712, 56, 40] &&
    frOk wP.S1 && wP.S1.reg .rcx == some (.reg .rsi) && loadSym wP.S1.mem 0 168 8 == .load 2 24 8 &&
    loadSym wP.S1.mem 0 176 8 == .load 2 32 8 && loadSym wP.S1.mem 0 184 8 == .load 2 16 8 &&
    loadSym wP.S1.mem 0 192 8 == .load 2 8 8 && loadSym wP.S1.mem 0 200 8 == .reg .rdx &&
    writesWithin wP.S1 [(0, 168, 208)] && wP.S1.regions == [3712, 56, 40]) = true := by decide +kernel

/-! ## A block -/

/-- The block's head: `n` (region 2) and `blocks` (3) through their frame words. -/
def SO : SState := ((fr [8, 8]).withAlias (.load 0 192 8) 2 0).withAlias (.load 0 184 8) 3 0
sym_walk wO := run code jumps [22, 43, 370] 22 SO

theorem wO_ok : (callOk wO.S0 && wO.S0.reg .rdi == some (.reg .rcx) && wO.S0.reg .rsi == some (.load 2 0 8) &&
    wO.S0.reg .rdx == some (.load 3 0 8) && loadSym wO.S0.mem 0 208 8 == .reg .rcx &&
    (List.range 8).all (fun j => loadSym wO.S0.mem 0 (320 + 8 * j) 8 == .lit 0) &&
    writesWithin wO.S0 [(0, 120, 128), (0, 208, 216), (0, 320, 384)] && wO.S0.regions == [3712, 56, 8, 8]) = true := by
  decide +kernel

/-- Back from `block`: the fold's closure (region 2) and the map's (3, its first word). -/
def SB : SState := ((fr [16, 8]).withAlias (.load 0 168 8) 2 0).withAlias (.load 2 8 8) 3 0
sym_walk wB := run code jumps [22, 43, 370] 34 SB

def cB : SBool := .not (.cmp .ult .W64 (.reg .rax) (.reg .rdx))

theorem wB_ok : (wB.S0.regions == [3712, 56, 16, 8] && wB.S1.regions == [3712, 56, 16, 8] &&
    frOk wB.S0 && loadSym wB.S0.mem 0 224 8 == .reg .rdx && writesWithin wB.S0 [(0, 224, 232)] &&
    frOk wB.S1 && wB.S1.reg .r14 == some (.reg .rax) && loadSym wB.S1.mem 0 216 8 == .load 3 0 8 &&
    loadSym wB.S1.mem 0 160 8 == .load 2 8 8 && loadSym wB.S1.mem 0 224 8 == .reg .rdx &&
    writesWithin wB.S1 [(0, 160, 168), (0, 216, 232)]) = true := by decide +kernel

/-! ## An item -/

/-- The item's head: `n_chunks` (region 2) through its frame word. -/
def SI : SState := (fr [8]).withAlias (.load 0 216 8) 2 0
sym_walk wI := run code jumps [51] 43 SI

def cI : SBool := .cmp .eq .W64 (.bin .and .W64 (.load 2 0 8) (.load 2 0 8)) (.lit 0)

theorem wI_d : ((divState .W64 .rcx wI.S1).map fun S =>
    S.reg .rax == some (.bin .udiv .W64 (.reg .r14) (.load 2 0 8)) &&
    S.reg .rdx == some (.bin .umod .W64 (.reg .r14) (.load 2 0 8)) && frOk S &&
    loadSym S.mem 0 232 8 == .reg .r14 && writesWithin S [(0, 232, 240)] && S.regions == [3712, 56, 8]) =
    some true := by decide +kernel

theorem wI_ds : (divState .W64 .rcx wI.S1).isSome = true := by decide +kernel

theorem wI_ok : (wI.S1.reg .rcx == some (.load 2 0 8) && wI.S1.reg .rdx == some (.lit 0)) = true := by decide +kernel

/-- Past the division: the map's closure (region 2), the lanes (3). -/
def SD : SState := ((fr [40, 40]).withAlias (.load 0 160 8) 2 0).withAlias (.load 2 8 8) 3 0
sym_walk wD := run code jumps [] 52 SD

def m2S : Sym := .bin .add .W64 (.reg .rax) (.reg .rax)

theorem wD_ok : (callOk wD.S0 && wD.S0.reg .rdi == some (.load 3 8 8) && wD.S0.reg .rsi == some (.load 3 16 8) &&
    wD.S0.reg .rdx == some (.load 3 32 8) && wD.S0.reg .rcx == some m2S && wD.S0.reg .r15 == some m2S &&
    wD.S0.reg .r12 == some (.load 0 160 8) && wD.S0.reg .r13 == some (.reg .rax) &&
    wD.S0.reg .r14 == some (.reg .rdx) && loadSym wD.S0.mem 0 152 8 == .load 3 8 8 &&
    loadSym wD.S0.mem 0 144 8 == .load 3 16 8 && loadSym wD.S0.mem 0 288 8 == .load 3 32 8 &&
    writesWithin wD.S0 [(0, 120, 128), (0, 144, 160), (0, 288, 296)] &&
    wD.S0.regions == [3712, 56, 40, 40]) = true := by
  decide +kernel

def SR1 : SState := fr []
sym_walk wR1 := run code jumps [] 66 SR1

def m21S : Sym := .bin .add .W64 (.bin .mul .W64 (.reg .r13) (.lit 2)) (.lit 1)

theorem wR1_ok : (callOk wR1.S0 && wR1.S0.reg .rdi == some (.load 0 152 8) &&
    wR1.S0.reg .rsi == some (.load 0 144 8) && wR1.S0.reg .rdx == some (.load 0 288 8) &&
    wR1.S0.reg .rcx == some m21S && wR1.S0.reg .r13 == some m21S && wR1.S0.reg .rbx == some (.reg .rdx) &&
    kp wR1.S0 [.r12, .r14, .r15] && loadSym wR1.S0.mem 0 272 8 == .reg .rax &&
    writesWithin wR1.S0 [(0, 120, 128), (0, 272, 280)] && wR1.S0.regions == [3712, 56]) = true := by decide +kernel

/-- Back from the second row: the map's closure (region 2, in R12), the weights' header (3), `low_stride` (4). -/
def SR2 : SState :=
  (((fr [40, 24, 8]).withAlias (.reg .r12) 2 0).withAlias (.load 2 16 8) 3 0).withAlias (.load 2 24 8) 4 0
def wR2 : Option (List Leaf) := run code jumps [] 74 SR2

/-- The weights' slices: `w.len() - l * stride` and its tests, for `l` in R15 (`2 m`) and R13 (`2 m + 1`). -/
def wlS (r : Reg64) : Sym := .bin .mul .W64 (.reg r) (.load 4 0 8)
def wrS (r : Reg64) : Sym := .bin .sub .W64 (.load 3 16 8) (wlS r)
def cw1 (r : Reg64) : SBool := .cmp .ult .W64 (.load 3 16 8) (wlS r)
def cw2 (r : Reg64) : SBool :=
  .and (.not (.cmp .ult .W64 (.load 4 0 8) (wrS r))) (.not (.cmp .eq .W64 (.load 4 0 8) (wrS r)))

theorem wR2_ok : (match wR2 with
    | some [l0, l1, l2, l3, l4] =>
      l0.stop == .stuck 395 && l1.stop == .stuck 395 && l2.stop == .stuck 395 && l3.stop == .stuck 395 &&
      l0.conds == [(cw1 .r15, true)] && l1.conds == [(cw2 .r15, true), (cw1 .r15, false)] &&
      l2.conds == [(cw1 .r13, true), (cw2 .r15, false), (cw1 .r15, false)] &&
      l3.conds == [(cw2 .r13, true), (cw1 .r13, false), (cw2 .r15, false), (cw1 .r15, false)] &&
      l4.stop == .call "memset" 99 && callOk l4.S && l4.S.reg .rdi == some (.ptr 0 2656) &&
      l4.S.reg .rsi == some (.lit 0) && l4.S.reg .rdx == some (.lit 1024) && l4.S.reg .r12 == some (wlS .r15) &&
      l4.S.reg .r15 == some (wlS .r13) && l4.S.reg .r13 == some (.load 3 8 8) && kp l4.S [.rbx, .r14] &&
      loadSym l4.S.mem 0 264 8 == .reg .rax && loadSym l4.S.mem 0 280 8 == .reg .rdx &&
      loadSym l4.S.mem 0 256 8 == .load 4 0 8 && writesWithin l4.S [(0, 120, 128), (0, 256, 288)] &&
      l4.S.regions == [3712, 56, 40, 24, 8]
    | _ => false) = true := by decide +kernel

/-- Back from `memset`: the map's closure (region 2), `low` (3). -/
def SM : SState := ((fr [40, 8]).withAlias (.load 0 160 8) 2 0).withAlias (.load 2 32 8) 3 0
sym_walk wM := run code jumps [119, 279] 99 SM

/-- `k * 4096`, its chunk's end `min((k + 1) * 4096, low)`, the count of chunks of eight. -/
def k12 : Sym := .bin .shl .W64 (.reg .r14) (.lit 12)
def k12e : Sym := .bin .add .W64 k12 (.lit 4096)
def hiS : Sym := .ite (.cmp .ult .W64 k12e (.load 3 0 8)) k12e (.load 3 0 8)
def cM : SBool := .or (.cmp .ult .W64 hiS k12) (.cmp .eq .W64 hiS k12)
def cntS : Sym := .bin .sub .W64 (.bin .sub .W64 (.bin .shr .W64 (.bin .sub .W64 hiS k12) (.lit 3))
  (.lit 18446744073709551615)) (.ite (.cmp .ult .W64 (.bin .and .W32 hiS (.lit 7)) (.lit 1)) (.lit 1) (.lit 0))
def w0S : Sym := .bin .add .W64 (.reg .r13) (.bin .shl .W64 (.reg .r12) (.lit 4))
def w1S : Sym := .bin .add .W64 (.reg .r13) (.bin .shl .W64 (.reg .r15) (.lit 4))

theorem wM_ok : (wM.S0.regions == [3712, 56, 40, 8] && wM.S1.regions == [3712, 56, 40, 8] &&
    frOk wM.S0 && wM.S0.mem == [] && frOk wM.S1 && wM.S1.reg .r14 == some k12 && wM.S1.reg .rsi == some cntS &&
    kp wM.S1 [.rbx] && loadSym wM.S1.mem 0 248 8 == w0S && loadSym wM.S1.mem 0 240 8 == w1S &&
    writesWithin wM.S1 [(0, 240, 256)]) = true := by decide +kernel

/-! ## A chunk -/

/-- A row's chunk at `c` (R14), from its frame word `o`. -/
def ofs (o : Nat) : Sym := .bin .add .W64 (.load 0 o 8) (.bin .shl .W64 (.reg .r14) (.lit 4))
/-- The chunk's head: `g` (region 2), `f` (3), `w0` (4), `w1` (5). -/
def SC : SState := (((((fr [128, 128, 128, 128]).withAlias (ofs 264) 2 0).withAlias (ofs 272) 3 0).withAlias
  (ofs 248) 4 0).withAlias (ofs 240) 5 0)
def wC : Option (List Leaf) := run code jumps [119, 279] 119 SC

/-- A length test: `len - c < 0`, then `len - c ≤ 7`. -/
def cL1 (x : Sym) : SBool := .cmp .ult .W64 x (.reg .r14)
def cL2 (x : Sym) : SBool := .or (.cmp .ult .W64 (.bin .sub .W64 x (.reg .r14)) (.lit 7))
  (.cmp .eq .W64 (.bin .sub .W64 x (.reg .r14)) (.lit 7))
/-- The weights' copies: piece `p` (32 bytes) of `w0` and of `w1`. -/
def c0 : List Nat := [288, 832, 800, 768]
def c1 : List Nat := [736, 704, 672, 640]
/-- What the chunk head copies: `f`, `g`, `w0`, `w1` and the weights' pieces. -/
def blkOk (S : SState) : Bool :=
  (List.range 16).all fun j =>
    loadSym S.mem 0 (992 + 8 * j) 8 == .load 3 (8 * j) 8 && loadSym S.mem 0 (1120 + 8 * j) 8 == .load 2 (8 * j) 8 &&
    loadSym S.mem 0 (1248 + 8 * j) 8 == .load 4 (8 * j) 8 && loadSym S.mem 0 (1376 + 8 * j) 8 == .load 5 (8 * j) 8 &&
    loadSym S.mem 0 (c0.getD (j / 4) 0 + 8 * (j % 4)) 8 == .load 4 (8 * j) 8 &&
    loadSym S.mem 0 (c1.getD (j / 4) 0 + 8 * (j % 4)) 8 == .load 5 (8 * j) 8

theorem wC_ok : (match wC with
    | some [l0, l1, l2, l3, l4, l5, l6] =>
      l0.stop == .stuck 395 && l1.stop == .stuck 395 && l2.stop == .stuck 395 && l3.stop == .stuck 395 &&
      l4.stop == .stuck 395 && l5.stop == .stuck 395 &&
      l0.conds == [(cL1 (.reg .rbx), true)] && l1.conds == [(cL2 (.reg .rbx), true), (cL1 (.reg .rbx), false)] &&
      l2.conds == [(cL1 (.load 0 280 8), true), (cL2 (.reg .rbx), false), (cL1 (.reg .rbx), false)] &&
      l3.conds == [(cL2 (.load 0 280 8), true), (cL1 (.load 0 280 8), false), (cL2 (.reg .rbx), false),
        (cL1 (.reg .rbx), false)] &&
      l4.conds == [(cL1 (.load 0 256 8), true), (cL2 (.load 0 280 8), false), (cL1 (.load 0 280 8), false),
        (cL2 (.reg .rbx), false), (cL1 (.reg .rbx), false)] &&
      l5.conds == [(cL2 (.load 0 256 8), true), (cL1 (.load 0 256 8), false), (cL2 (.load 0 280 8), false),
        (cL1 (.load 0 280 8), false), (cL2 (.reg .rbx), false), (cL1 (.reg .rbx), false)] &&
      l6.stop == .call xatL 194 && callOk l6.S && l6.S.reg .rdi == some (.load 0 272 8) &&
      l6.S.reg .rsi == some (.reg .rbx) && l6.S.reg .rdx == some (.reg .r14) && l6.S.reg .r15 == some (.load 0 272 8) &&
      l6.S.reg .r12 == some (.lit 0) && l6.S.reg .r13 == some (.lit 0) && kp l6.S [.rbx, .r14] && blkOk l6.S &&
      loadSym l6.S.mem 0 144 8 == .bin .add .W64 (.reg .r14) (.lit 8) &&
      loadSym l6.S.mem 0 152 8 == .bin .sub .W64 (.reg .rsi) (.lit 1) &&
      writesWithin l6.S [(0, 120, 128), (0, 144, 160), (0, 288, 320), (0, 640, 864), (0, 992, 1504)] &&
      l6.S.regions == [3712, 56, 128, 128, 128, 128]
    | _ => false) = true := by decide +kernel

/-! ## The `x_at` turns -/

/-- Back from `x_at` of turn `j`. -/
def SX (j : Nat) : SState := fr [] [(.r12, .lit (16 * j)), (.r13, .lit j)]
def wX (j : Nat) : Option (List Leaf) := run code jumps [119, 279] 194 (SX j)

/-- A turn's store of `x_at`'s result. -/
def xsOk (S : SState) (j : Nat) : Bool :=
  loadSym S.mem 0 (1632 + 16 * j) 8 == .reg .rax && loadSym S.mem 0 (1640 + 16 * j) 8 == .reg .rdx

def xOk (j : Nat) : Bool :=
  match wX j with
  | some [l] => l.stop == .call xatL 194 && callOk l.S && l.S.reg .rdi == some (.reg .r15) &&
      l.S.reg .rsi == some (.reg .rbx) && l.S.reg .rdx == some (.bin .add .W64 (.reg .r14) (.lit (j + 1))) &&
      l.S.reg .r12 == some (.lit (16 * (j + 1))) && l.S.reg .r13 == some (.lit (j + 1)) &&
      kp l.S [.rbx, .r14, .r15] && xsOk l.S j &&
      writesWithin l.S [(0, 120, 128), (0, 1632 + 16 * j, 1648 + 16 * j)] && l.S.regions == [3712, 56]
  | _ => false

theorem x_ok : ∀ j < 7, xOk j = true := by decide +kernel

sym_walk wX7 := run code jumps [119, 279] 194 (SX 7)

/-- The products' operand pointers, at 432 + 16 i: `(w0, g)`, `(w0 + w1, f)`, `(w0, x f)`, `(w1, x f)`. -/
def opA : List Nat := [1248, 512, 1248, 1376]
def opB : List Nat := [1120, 992, 1504, 1504]
/-- The last turn's copies: `x f` to 1504, `w0 + w1` to 512 from the pieces, the operand pointers. -/
def x7Ok (S : SState) : Bool :=
  (List.range 16).all (fun j => loadSym S.mem 0 (1504 + 8 * j) 8 ==
      (if j < 14 then .load 0 (1632 + 8 * j) 8 else .reg (if j = 14 then .rax else .rdx)) &&
    loadSym S.mem 0 (512 + 8 * j) 8 == .bin .xor .W64 (.load 0 (c1.getD (j / 4) 0 + 8 * (j % 4)) 8)
      (.load 0 (c0.getD (j / 4) 0 + 8 * (j % 4)) 8)) &&
  (List.range 4).all fun i => loadSym S.mem 0 (432 + 16 * i) 8 == .ptr 0 (opA.getD i 0) &&
    loadSym S.mem 0 (440 + 16 * i) 8 == .ptr 0 (opB.getD i 0)

theorem wX7_ok : (callOk wX7.S0 && wX7.S0.reg .rdi == some (.ptr 0 1632) && wX7.S0.reg .rsi == some (.ptr 0 1248) &&
    wX7.S0.reg .rdx == some (.ptr 0 1120) && wX7.S0.reg .r12 == some (.lit 256) && wX7.S0.reg .r13 == some (.lit 0) &&
    wX7.S0.reg .r14 == some (.ptr 0 440) && wX7.S0.reg .r15 == some (.ptr 0 1632) && x7Ok wX7.S0 &&
    writesWithin wX7.S0 [(0, 120, 128), (0, 432, 640), (0, 1504, 1760)] && wX7.S0.regions == [3712, 56]) = true := by
  decide +kernel

/-! ## The products -/

/-- Back from product `j`. -/
def SU (j : Nat) : SState :=
  fr [] [(.r12, .lit (256 * (j + 1))), (.r13, .lit (256 * j)), (.r14, .ptr 0 (440 + 16 * j)), (.r15, .ptr 0 1632)]
def wU (j : Nat) : Option (List Leaf) := run code jumps [119, 279] 247 (SU j)

/-- Accumulator `j`'s words XOR the product's. -/
def auOk (S : SState) (j : Nat) : Bool :=
  (List.range 32).all fun w => loadSym S.mem 0 (2656 + 256 * j + 8 * w) 8 ==
    .bin .xor .W64 (.load 0 (1632 + 8 * w) 8) (.load 0 (2656 + 256 * j + 8 * w) 8)

def uOk (j : Nat) : Bool :=
  match wU j with
  | some [l] => l.stop == .call mulL 247 && callOk l.S && l.S.reg .rdi == some (.ptr 0 1632) &&
      l.S.reg .rsi == some (.load 0 (432 + 16 * (j + 1)) 8) && l.S.reg .rdx == some (.load 0 (440 + 16 * (j + 1)) 8) &&
      l.S.reg .r12 == some (.lit (256 * (j + 2))) && l.S.reg .r13 == some (.lit (256 * (j + 1))) &&
      l.S.reg .r14 == some (.ptr 0 (456 + 16 * j)) && l.S.reg .r15 == some (.ptr 0 1632) && auOk l.S j &&
      writesWithin l.S [(0, 120, 128), (0, 2656 + 256 * j, 2912 + 256 * j)] && l.S.regions == [3712, 56]
  | _ => false

theorem u_ok : ∀ j < 3, uOk j = true := by decide +kernel

sym_walk wU3 := run code jumps [119, 279] 247 (SU 3)

def cU : SBool := .not (.cmp .eq .W64 (.bin .and .W64 (.load 0 152 8) (.load 0 152 8)) (.lit 0))

/-- Both leaves (more chunks, or the sums) end in one state. -/
theorem wU3_ok : (wU3.S0.regions == [3712, 56] && frOk wU3.S0 && auOk wU3.S0 3 &&
    wU3.S0.reg .r14 == some (.load 0 144 8) && wU3.S0.reg .rsi == some (.load 0 152 8) &&
    wU3.S0.reg .rbx == some (.reg .rbx) && writesWithin wU3.S0 [(0, 3424, 3680)]) = true := by decide +kernel

/-! ## The item's sums -/

def SF : SState := fr []
sym_walk wF := run code jumps [43, 370] 279 SF

theorem wF_ok : (callOk wF.S0 && wF.S0.reg .rdi == some (.ptr 0 1632) && wF.S0.reg .rsi == some (.ptr 0 2656) &&
    wF.S0.reg .rdx == some (.lit 1024) && wF.S0.reg .rbx == some (.ptr 0 1632) &&
    wF.S0.reg .r14 == some (.bin .add .W64 (.load 0 232 8) (.lit 1)) && writesWithin wF.S0 [(0, 120, 128)] &&
    wF.S0.regions == [3712, 56]) = true := by decide +kernel

def SG : SState := fr [] [(.rbx, .ptr 0 1632)]
sym_walk wG := run code jumps [43, 370] 288 SG

/-- `Acc8::sum`'s lanes: accumulator `k`'s coefficient `c`, word `w`, XORed over its four registers. -/
def yQ (k c w : Nat) : Sym :=
  let b := 1632 + 256 * k + 32 * c + 8 * w
  .bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.load 0 (b + 64) 8) (.load 0 b 8)) (.load 0 (b + 128) 8))
    (.load 0 (b + 192) 8)
def vQ (k c : Nat) : VSym :=
  .bin .xor .W128 (.lanes4 (yQ k c 2) (yQ k c 3) (.lit 0) (.lit 0))
    (.lanes4 (yQ k c 0) (yQ k c 1) (yQ k c 2) (yQ k c 3))
/-- Value `k`'s coefficient `c`, reduced. -/
def coefQ (k c : Nat) : Sym := redX (.vlane (vQ k c) 0) (.vlane (vQ k c) 1)
/-- The partial plus the item's values. -/
def pOk (S : SState) : Bool := (List.range 4).all fun k => (List.range 2).all fun c =>
  loadSym S.mem 0 (320 + 16 * k + 8 * c) 8 == .bin .xor .W64 (coefQ k c) (.load 0 (320 + 16 * k + 8 * c) 8)

def cG : SBool := .not (.cmp .eq .W64 (.reg .r14) (.load 0 224 8))
def gLim : List (Nat × Nat × Nat) := [(0, 320, 384), (0, 512, 576), (0, 864, 992), (0, 1632, 1696)]

/-- Both leaves (the next item, or the output) end in one state. -/
theorem wG_ok : (wG.S0.regions == [3712, 56] && frOk wG.S0 && kp wG.S0 [.r14] && pOk wG.S0 &&
    writesWithin wG.S0 gLim) = true := by decide +kernel

/-! ## The block's output -/

/-- `out[b]`, `b` at 208. -/
def slS : Sym := .bin .add .W64 (.load 0 176 8) (.bin .shl .W64 (.load 0 208 8) (.lit 6))
def SS : SState := (fr [64]).withAlias slS 2 0
sym_walk wS := run code jumps [22] 370 SS

def cS : SBool := .not (.cmp .eq .W64 (.bin .add .W64 (.load 0 208 8) (.lit 1)) (.load 0 200 8))
def slOk (S : SState) : Bool :=
  (List.range 8).all fun j => loadSym S.mem 2 (8 * j) 8 == .load 0 (320 + 8 * j) 8
def sLim : List (Nat × Nat × Nat) := [(0, 1632, 1696), (2, 0, 64)]

theorem wS_ok : (wS.S0.regions == [3712, 56, 64] && wS.S1.regions == [3712, 56, 64] &&
    frOk wS.S0 && wS.S0.reg .rcx == some (.bin .add .W64 (.load 0 208 8) (.lit 1)) && slOk wS.S0 &&
    writesWithin wS.S0 sLim && exitOk wS.S1 && slOk wS.S1 && writesWithin wS.S1 sLim) = true := by decide +kernel

end

end X86.Pilot.NC28Walks
