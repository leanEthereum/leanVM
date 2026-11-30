module

public import X86.Pilot.NewCall0WBase
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`'s `chain_ends` loop (241 to 1334): the walks

One walk per cut of `NewCall0XChCuts`, each reaching at most one call: the cuts `cuts` (the loop heads, the return
addresses, and 302, 359, 406, 485 where a refuted path would reach a second call). The digit reads at `896 + j`
(`w247`, `w268`) are indexed loads of the frame under a bound on R13; the ends' read at `1216 + 16 c` (`w425`) one
under a bound on `16 c`; the scatter (`w374`) an indexed store over the 58 slots. A heap element is a region of its
own (`withAlias`). Leaf `S<n>` is the walk's `n`th; a `ud2` leaf is refuted by the proof.
-/

namespace X86.Pilot.NewCall0XChW

open X86.Sym X86.Code.F.New_call X86.Pilot.NewCall0WBase

@[expose] public section

/-- The cuts. -/
def cuts : List Nat := [242, 247, 256, 268, 283, 292, 302, 317, 321, 329, 334, 342, 355, 359, 367, 374, 388, 393, 401,
  406, 425, 442, 453, 457, 474, 478, 485]

/-- The frame alone. -/
def F0 : SState := (init [3392] [(.rsp, .ptr 0 16)]).withAlign 0 4

/- 242: frame 48 the round's successor, R13 and RAX zero, to 247. -/
sym_walk w242 := run code jumps cuts 242 F0

theorem w242_ok : (keeps w242.S0 [.rbx, .rbp, .r12, .r14, .r15] && w242.S0.reg .rax == some (.lit 0) &&
    w242.S0.reg .r13 == some (.lit 0) && w242.S0.reg .rsp == some (.ptr 0 16) &&
    loadSym w242.S0.mem 0 64 8 == .bin .add .W64 (.reg .rbx) (.lit 1) && writesWithin w242.S0 [(0, 64, 72)] &&
    w242.S0.regions == [3392]) = true := by
  decide +kernel

/-- 247 (R13 below 59): none running (292), the next digit (247), `malloc(32)` (back at 256). -/
def I247 : SState := F0.withBound (.reg .r13) 59

sym_walk w247 := run code jumps cuts 247 I247

theorem w247_ok : (keeps w247.S0 [.rax, .rbx, .rbp, .r12, .r13, .r15] && w247.S0.reg .r14 == some (.reg .r13) &&
    w247.S0.reg .rsp == some (.ptr 0 16) && w247.S0.mem == [] && w247.S0.regions == [3392] &&
    keeps w247.S1 [.rax, .rbx, .rbp, .r12, .r15] && w247.S1.reg .r14 == some (.reg .r13) &&
    w247.S1.reg .r13 == some (.bin .add .W64 (.reg .r13) (.lit 1)) && w247.S1.reg .rsp == some (.ptr 0 16) &&
    w247.S1.mem == [] && w247.S1.regions == [3392] &&
    keeps w247.S2 [.rbx, .rbp, .r12, .r15] && w247.S2.reg .r14 == some (.reg .r13) &&
    w247.S2.reg .r13 == some (.bin .add .W64 (.reg .r13) (.lit 1)) && w247.S2.reg .rdi == some (.lit 32) &&
    w247.S2.reg .rsp == some (.ptr 0 8) && loadSym w247.S2.mem 0 8 8 == .retAddr &&
    writesWithin w247.S2 [(0, 8, 16)] && w247.S2.regions == [3392]) = true := by
  decide +kernel

/-- 256 (RAX the block, region 1): the vector `[j]` at 2240, R15 1, R12 8, to 268. -/
def I256 : SState := (init [3392, 32] [(.rax, .ptr 1 0), (.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w256 := run code jumps cuts 256 I256

theorem w256_ok : (keeps w256.S1 [.rbx, .rbp, .r13, .r14] && w256.S1.reg .rax == some (.ptr 1 0) &&
    w256.S1.reg .rcx == some (.ite (.not (.cmp .ult .W64 (.reg .r13) (.lit 59))) (.reg .r13) (.lit 58)) &&
    w256.S1.reg .r12 == some (.lit 8) && w256.S1.reg .r15 == some (.lit 1) && w256.S1.reg .rsp == some (.ptr 0 16) &&
    loadSym w256.S1.mem 0 2256 8 == .lit 4 && loadSym w256.S1.mem 0 2264 8 == .ptr 1 0 &&
    loadSym w256.S1.mem 0 2272 8 == .lit 1 && loadSym w256.S1.mem 1 0 8 == .reg .r14 &&
    writesWithin w256.S1 [(0, 2256, 2280), (1, 0, 8)] && w256.S1.regions == [3392, 32]) = true := by
  decide +kernel

/-- 268 (RCX 58, R13 below 59, region 1 the element at `RAX + 8 R15`): the end (342), not running (268), the push
(268), `grow_amortized` (back at 283). -/
def I268 : SState := ((init [3392, 8] [(.rcx, .lit 58), (.rsp, .ptr 0 16)]).withAlign 0 4).withBound (.reg .r13) 59
  |>.withAlias (.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .r15) (.lit 8))) 1 0

sym_walk w268 := run code jumps cuts 268 I268

theorem w268_ok : (keeps w268.S0 [.rax, .rbx, .rbp, .r12, .r13, .r14, .r15] && w268.S0.reg .rcx == some (.lit 58) &&
    w268.S0.reg .rsp == some (.ptr 0 16) && w268.S0.mem == [] &&
    keeps w268.S1 [.rax, .rbx, .r12, .r14, .r15] && w268.S1.reg .rcx == some (.lit 58) &&
    w268.S1.reg .rbp == some (.reg .r13) && w268.S1.reg .r13 == some (.bin .add .W64 (.reg .r13) (.lit 1)) &&
    w268.S1.reg .rsp == some (.ptr 0 16) && w268.S1.mem == [] &&
    keeps w268.S2 [.rax, .rbx, .r14] && w268.S2.reg .rbp == some (.reg .r13) &&
    w268.S2.reg .rcx == some (.ite (.not (.cmp .ult .W64 (.bin .add .W64 (.reg .r13) (.lit 1)) (.lit 59)))
      (.bin .add .W64 (.reg .r13) (.lit 1)) (.lit 58)) &&
    w268.S2.reg .r12 == some (.bin .add .W64 (.lit 8) (.reg .r12)) &&
    w268.S2.reg .r13 == some (.bin .add .W64 (.reg .r13) (.lit 1)) &&
    w268.S2.reg .r15 == some (.bin .add .W64 (.reg .r15) (.lit 1)) && w268.S2.reg .rsp == some (.ptr 0 16) &&
    loadSym w268.S2.mem 0 2272 8 == .bin .add .W64 (.reg .r15) (.lit 1) && loadSym w268.S2.mem 1 0 8 == .reg .r13 &&
    writesWithin w268.S2 [(0, 2272, 2280), (1, 0, 8)] &&
    keeps w268.S3 [.rbx, .r12, .r14, .r15] && w268.S3.reg .rbp == some (.reg .r13) &&
    w268.S3.reg .r13 == some (.bin .add .W64 (.reg .r13) (.lit 1)) && w268.S3.reg .rdi == some (.ptr 0 2256) &&
    w268.S3.reg .rsi == some (.reg .r15) && w268.S3.reg .rdx == some (.lit 1) && w268.S3.reg .rcx == some (.lit 8) &&
    w268.S3.reg .r8 == some (.lit 8) && w268.S3.reg .rsp == some (.ptr 0 8) && loadSym w268.S3.mem 0 8 8 == .retAddr &&
    writesWithin w268.S3 [(0, 8, 16)] && w268.S3.regions == [3392, 8]) = true := by
  decide +kernel

/-- 283 (RAX `Ok`, region 1 the element at the new block's `8 R15`): the push, to 268. -/
def I283 : SState := ((init [3392, 8] [(.rax, .lit (2 ^ 64 - 1)), (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias
  (.bin .add .W64 (.load 0 2264 8) (.bin .mul .W64 (.reg .r15) (.lit 8))) 1 0

sym_walk w283 := run code jumps cuts 283 I283

theorem w283_ok : (keeps w283.S0 [.rbx, .rbp, .r13, .r14] && w283.S0.reg .rax == some (.load 0 2264 8) &&
    w283.S0.reg .rcx == some (.ite (.not (.cmp .ult .W64 (.reg .r13) (.lit 59))) (.reg .r13) (.lit 58)) &&
    w283.S0.reg .r12 == some (.bin .add .W64 (.lit 8) (.reg .r12)) &&
    w283.S0.reg .r15 == some (.bin .add .W64 (.reg .r15) (.lit 1)) && w283.S0.reg .rsp == some (.ptr 0 16) &&
    loadSym w283.S0.mem 0 2272 8 == .bin .add .W64 (.reg .r15) (.lit 1) && loadSym w283.S0.mem 1 0 8 == .reg .rbp &&
    writesWithin w283.S0 [(0, 2272, 2280), (1, 0, 8)] && w283.S0.regions == [3392, 8]) = true := by
  decide +kernel

/- 342: the header to 32 and 40, `__rust_alloc(64 n, 1)` (back at 355); the overflow trap and 406 refuted. -/
sym_walk w342 := run code jumps cuts 342 F0

theorem w342_ok : (keeps w342.S2 [.rbx, .r12, .r13, .r14, .r15] && w342.S2.reg .rax == some (.load 0 2264 8) &&
    w342.S2.reg .rdi == some (.bin .shl .W64 (.reg .r15) (.lit 6)) &&
    w342.S2.reg .rbp == some (.bin .shl .W64 (.reg .r15) (.lit 6)) && w342.S2.reg .rsi == some (.lit 1) &&
    w342.S2.reg .rsp == some (.ptr 0 8) && loadSym w342.S2.mem 0 8 8 == .retAddr &&
    loadSym w342.S2.mem 0 48 8 == .load 0 2264 8 && loadSym w342.S2.mem 0 56 8 == .load 0 2256 8 &&
    writesWithin w342.S2 [(0, 8, 16), (0, 48, 64)] && w342.S2.regions == [3392]) = true := by
  decide +kernel

/- 355: the inputs' header (RBP, RAX, 0) at 96, frame 56 RBP, R13 the running chains' end, R15 their block, RBX's
byte the tweak byte, to 425; the null trap and 302 refuted. -/
sym_walk w355 := run code jumps cuts 355 F0

theorem w355_ok : (keeps w355.S0 [.rbp, .r12, .r14] && w355.S0.reg .rax == some (.load 0 48 8) &&
    w355.S0.reg .rcx == some (.reg .rax) && w355.S0.reg .r15 == some (.load 0 48 8) &&
    w355.S0.reg .r13 == some (.bin .add .W64 (.load 0 48 8) (.bin .mul .W64 (.reg .r15) (.lit 8))) &&
    w355.S0.reg .rbx == some (.bin .merge .W8 (.bin .merge .W8 (.reg .rbx) (.bin .shl .W8 (.reg .rbx) (.lit 5)))
      (.bin .add .W8 (.bin .merge .W8 (.reg .rbx) (.bin .shl .W8 (.reg .rbx) (.lit 5))) (.lit 1))) &&
    w355.S0.reg .rsp == some (.ptr 0 16) && loadSym w355.S0.mem 0 72 8 == .reg .rbp &&
    loadSym w355.S0.mem 0 112 8 == .reg .rbp && loadSym w355.S0.mem 0 120 8 == .reg .rax &&
    loadSym w355.S0.mem 0 128 8 == .lit 0 && writesWithin w355.S0 [(0, 72, 80), (0, 112, 136)] &&
    w355.S0.regions == [3392]) = true := by
  decide +kernel

/-- 425 (R15 the running chain's element, region 1; `16 c` below 913): the payload at 2240, `spec_extend` of the
public parameter (back at 442); the index trap refuted. -/
def I425 : SState := ((init [3392, 8] [(.r15, .ptr 1 0), (.rsp, .ptr 0 16)]).withAlign 0 4).withBound
  (.bin .shl .W64 (.load 1 0 8) (.lit 4)) 913

sym_walk w425 := run code jumps cuts 425 I425

theorem w425_ok : (keeps w425.S1 [.rbx, .r12, .r13, .r14] && w425.S1.reg .rax == some (.lit 0) &&
    w425.S1.reg .rcx == some (.bin .shl .W64 (.load 1 0 8) (.lit 4)) && w425.S1.reg .rdx == some (.load 0 152 8) &&
    w425.S1.reg .rsi == some (.load 0 88 8) && w425.S1.reg .rdi == some (.ptr 0 112) &&
    w425.S1.reg .rbp == some (.ptr 0 112) && w425.S1.reg .r15 == some (.ptr 1 8) &&
    w425.S1.reg .rsp == some (.ptr 0 8) && loadSym w425.S1.mem 0 8 8 == .retAddr &&
    loadSym w425.S1.mem 0 2256 8 == .loadx 0 1232 (.bin .shl .W64 (.load 1 0 8) (.lit 4)) 8 &&
    loadSym w425.S1.mem 0 2264 8 == .loadx 0 1240 (.bin .shl .W64 (.load 1 0 8) (.lit 4)) 8 &&
    loadSym w425.S1.mem 0 2272 8 == .load 1 0 8 && loadSym w425.S1.mem 0 2280 8 == .lit 0 &&
    writesWithin w425.S1 [(0, 8, 16), (0, 2256, 2288)] && w425.S1.regions == [3392, 8]) = true := by
  decide +kernel

/-- 442 (RBP 96): the address at 144, `spec_extend` of it (back at 453). -/
def I442 : SState := (init [3392] [(.rbp, .ptr 0 112), (.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w442 := run code jumps cuts 442 I442

theorem w442_ok : (keeps w442.S0 [.rbx, .r12, .r13, .r14, .r15] && w442.S0.reg .rax == some (.lit 0) &&
    w442.S0.reg .rdi == some (.ptr 0 112) && w442.S0.reg .rsi == some (.ptr 0 160) &&
    w442.S0.reg .rdx == some (.ptr 0 176) && w442.S0.reg .rbp == some (.ptr 0 112) &&
    w442.S0.reg .rsp == some (.ptr 0 8) && loadSym w442.S0.mem 0 8 8 == .retAddr &&
    loadSym w442.S0.mem 0 160 4 == .un .trunc .W32 (.load 0 40 8) && loadSym w442.S0.mem 0 164 2 == .lit 0 &&
    loadSym w442.S0.mem 0 166 1 == .lit 0 && findWrite 0 167 w442.S0.mem == some (.un .trunc .W8 (.reg .rbx), 0) &&
    loadSym w442.S0.mem 0 168 8 == .lit 0 && writesWithin w442.S0 [(0, 8, 16), (0, 160, 176)] &&
    w442.S0.regions == [3392]) = true := by
  decide +kernel

/- 453 (RBP 96): `spec_extend` of the payload (back at 457). -/
sym_walk w453 := run code jumps cuts 453 I442

theorem w453_ok : (keeps w453.S0 [.rbx, .r12, .r13, .r14, .r15] && w453.S0.reg .rdi == some (.ptr 0 112) &&
    w453.S0.reg .rsi == some (.ptr 0 2256) && w453.S0.reg .rdx == some (.ptr 0 2288) &&
    w453.S0.reg .rbp == some (.ptr 0 112) && w453.S0.reg .rsp == some (.ptr 0 8) &&
    loadSym w453.S0.mem 0 8 8 == .retAddr && writesWithin w453.S0 [(0, 8, 16)] && w453.S0.regions == [3392]) =
    true := by
  decide +kernel

/- 457: the next input (425), or the inputs' header out, the zero template, `__rust_alloc(32 n, 1)` (back at 474);
485 refuted. -/
sym_walk w457 := run code jumps cuts 457 F0

theorem w457_ok : (keeps w457.S0 [.rbx, .rbp, .r13, .r14, .r15] &&
    w457.S0.reg .r12 == some (.bin .add .W64 (.lit 18446744073709551608) (.reg .r12)) &&
    w457.S0.reg .rsp == some (.ptr 0 16) && w457.S0.mem == [] &&
    keeps w457.S2 [.r13, .r14, .r15] && w457.S2.reg .rax == some (.load 0 112 8) &&
    w457.S2.reg .rbx == some (.load 0 120 8) &&
    w457.S2.reg .r12 == some (.bin .shr .W64 (.load 0 128 8) (.lit 6)) &&
    w457.S2.reg .rdi == some (.bin .shl .W64 (.bin .shr .W64 (.load 0 128 8) (.lit 6)) (.lit 5)) &&
    w457.S2.reg .rbp == some (.bin .shl .W64 (.bin .shr .W64 (.load 0 128 8) (.lit 6)) (.lit 5)) &&
    w457.S2.reg .rsi == some (.lit 1) && w457.S2.reg .rsp == some (.ptr 0 8) &&
    loadSym w457.S2.mem 0 8 8 == .retAddr && loadSym w457.S2.mem 0 72 8 == .load 0 112 8 &&
    loadSym w457.S2.mem 0 144 8 == .load 0 128 8 && loadSym w457.S2.mem 0 2256 8 == .lit 0 &&
    loadSym w457.S2.mem 0 2264 8 == .lit 0 && loadSym w457.S2.mem 0 2272 8 == .lit 0 &&
    loadSym w457.S2.mem 0 2280 8 == .lit 0 &&
    writesWithin w457.S2 [(0, 8, 16), (0, 72, 80), (0, 144, 152), (0, 2256, 2288)] &&
    w457.S2.regions == [3392]) = true := by
  decide +kernel

/- 474: R15 the hashes' block, RAX 0, to 478; the null trap refuted. -/
sym_walk w474 := run code jumps cuts 474 F0

theorem w474_ok : (keeps w474.S1 [.rbx, .rbp, .r12, .r13, .r14] && w474.S1.reg .rax == some (.lit 0) &&
    w474.S1.reg .r15 == some (.reg .rax) && w474.S1.reg .rsp == some (.ptr 0 16) && w474.S1.mem == [] &&
    w474.S1.regions == [3392]) = true := by
  decide +kernel

/-- 478 (region 1 the 32 bytes at `R15 + RAX`): the zeros, the next (478), or `hash_many` (back at 317). -/
def I478 : SState := ((init [3392, 32] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias
  (.bin .add .W64 (.reg .r15) (.reg .rax)) 1 0

sym_walk w478 := run code jumps cuts 478 I478

theorem w478_ok : (keeps w478.S0 [.rbx, .rbp, .r12, .r13, .r14, .r15] &&
    w478.S0.reg .rax == some (.bin .add .W64 (.lit 32) (.reg .rax)) && w478.S0.reg .rsp == some (.ptr 0 16) &&
    loadSym w478.S0.mem 1 0 8 == .load 0 2256 8 && loadSym w478.S0.mem 1 8 8 == .load 0 2264 8 &&
    loadSym w478.S0.mem 1 16 8 == .load 0 2272 8 && loadSym w478.S0.mem 1 24 8 == .load 0 2280 8 &&
    writesWithin w478.S0 [(1, 0, 32)] &&
    keeps w478.S1 [.rbx, .r12, .r13, .r14, .r15] && w478.S1.reg .rdi == some (.reg .rbx) &&
    w478.S1.reg .rsi == some (.load 0 144 8) && w478.S1.reg .rdx == some (.lit 64) &&
    w478.S1.reg .rcx == some (.un .trunc .W32 (.label ".Lanon.d12256a0162cfca439d7922472b72cd2.1")) &&
    w478.S1.reg .r8 == some (.reg .r15) && w478.S1.reg .r9 == some (.bin .shl .W64 (.reg .r12) (.lit 5)) &&
    w478.S1.reg .rbp == some (.load 0 56 8) && w478.S1.reg .rsp == some (.ptr 0 8) &&
    loadSym w478.S1.mem 0 8 8 == .retAddr && loadSym w478.S1.mem 1 0 8 == .load 0 2256 8 &&
    loadSym w478.S1.mem 1 8 8 == .load 0 2264 8 && loadSym w478.S1.mem 1 16 8 == .load 0 2272 8 &&
    loadSym w478.S1.mem 1 24 8 == .load 0 2280 8 && writesWithin w478.S1 [(0, 8, 16), (1, 0, 32)] &&
    w478.S1.regions == [3392, 32]) = true := by
  decide +kernel

/- 292 (302 not a cut): the empty inputs, `hash_many` of none (back at 317). -/
sym_walk w292 := run code jumps (cuts.filter (· != 302)) 292 F0

theorem w292_ok : (keeps w292.S0 [.r14] && w292.S0.reg .rbx == some (.lit 1) && w292.S0.reg .rdi == some (.lit 1) &&
    w292.S0.reg .rsi == some (.lit 0) && w292.S0.reg .rdx == some (.lit 64) &&
    w292.S0.reg .rcx == some (.un .trunc .W32 (.label ".Lanon.d12256a0162cfca439d7922472b72cd2.1")) &&
    w292.S0.reg .r8 == some (.lit 1) && w292.S0.reg .r9 == some (.lit 0) && w292.S0.reg .r12 == some (.lit 0) &&
    w292.S0.reg .r13 == some (.lit 8) && w292.S0.reg .r15 == some (.lit 1) && w292.S0.reg .rbp == some (.lit 0) &&
    w292.S0.reg .rsp == some (.ptr 0 8) && loadSym w292.S0.mem 0 8 8 == .retAddr &&
    loadSym w292.S0.mem 0 48 8 == .lit 8 && loadSym w292.S0.mem 0 72 8 == .lit 0 &&
    writesWithin w292.S0 [(0, 8, 16), (0, 48, 56), (0, 72, 80), (0, 112, 136), (0, 2256, 2288)] &&
    w292.S0.regions == [3392]) = true := by
  decide +kernel

/-- 317 with none run (R12, RBP 0, R14 58; 242 and 401 the cuts): to 401; the free refuted. -/
def I317e : SState := (init [3392] [(.r12, .lit 0), (.rbp, .lit 0), (.r14, .lit 58), (.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w317e := run code jumps [242, 401] 317 I317e

theorem w317e_ok : (w317e.S0.reg .r12 == some (.ptr 0 1232) && w317e.S0.reg .r13 == some (.ptr 0 1247) &&
    w317e.S0.reg .rsp == some (.ptr 0 16) && loadSym w317e.S0.mem 0 56 8 == .lit 0 &&
    writesWithin w317e.S0 [(0, 56, 64)] && w317e.S0.regions == [3392]) = true := by
  decide +kernel

/- 317: `free` of the inputs (back at 321), or 321. -/
sym_walk w317 := run code jumps cuts 317 F0

theorem w317_ok : (keeps w317.S0 [.rbx, .rbp, .r12, .r13, .r14, .r15] && w317.S0.reg .rsp == some (.ptr 0 16) &&
    w317.S0.mem == [] &&
    keeps w317.S1 [.rbx, .rbp, .r12, .r13, .r14, .r15] && w317.S1.reg .rdi == some (.reg .rbx) &&
    w317.S1.reg .rsp == some (.ptr 0 8) && loadSym w317.S1.mem 0 8 8 == .retAddr &&
    writesWithin w317.S1 [(0, 8, 16)] && w317.S1.regions == [3392]) = true := by
  decide +kernel

/- 321: frame 40 RBP, `__rust_alloc(16 n, 1)` (back at 329); 359 refuted. -/
sym_walk w321 := run code jumps cuts 321 F0

theorem w321_ok : (keeps w321.S1 [.rbx, .rbp, .r12, .r13, .r14, .r15] && w321.S1.reg .rsi == some (.lit 1) &&
    w321.S1.reg .rdi == some (.bin .shl .W64 (.reg .r12) (.lit 4)) && w321.S1.reg .rsp == some (.ptr 0 8) &&
    loadSym w321.S1.mem 0 8 8 == .retAddr && loadSym w321.S1.mem 0 56 8 == .reg .rbp &&
    writesWithin w321.S1 [(0, 8, 16), (0, 56, 64)] && w321.S1.regions == [3392]) = true := by
  decide +kernel

/- 329: RBX the digests' block, RAX 0, RCX R12, to 334; the null trap refuted. -/
sym_walk w329 := run code jumps cuts 329 F0

theorem w329_ok : (keeps w329.S1 [.rbp, .r12, .r13, .r14, .r15] && w329.S1.reg .rax == some (.lit 0) &&
    w329.S1.reg .rbx == some (.reg .rax) && w329.S1.reg .rcx == some (.reg .r12) &&
    w329.S1.reg .rsp == some (.ptr 0 16) && w329.S1.mem == [] && w329.S1.regions == [3392]) = true := by
  decide +kernel

/-- 334 (region 1 the hash at `R15 + 2 RAX`, region 2 the digest at `RBX + RAX`): the copy, the next (334), or
`free` of the hashes (back at 367); 367 refuted. -/
def I334 : SState := (((init [3392, 16, 16] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias
  (.bin .add .W64 (.reg .r15) (.bin .mul .W64 (.reg .rax) (.lit 2))) 1 0).withAlias
  (.bin .add .W64 (.reg .rbx) (.reg .rax)) 2 0

sym_walk w334 := run code jumps cuts 334 I334

theorem w334_ok : (keeps w334.S0 [.rbx, .rbp, .r12, .r13, .r14, .r15] &&
    w334.S0.reg .rax == some (.bin .add .W64 (.lit 16) (.reg .rax)) &&
    w334.S0.reg .rcx == some (.bin .sub .W64 (.reg .rcx) (.lit 1)) && w334.S0.reg .rsp == some (.ptr 0 16) &&
    loadSym w334.S0.mem 2 0 8 == .load 1 0 8 && loadSym w334.S0.mem 2 8 8 == .load 1 8 8 &&
    writesWithin w334.S0 [(2, 0, 16)] &&
    keeps w334.S2 [.rbx, .r12, .r13, .r14, .r15] && w334.S2.reg .rdi == some (.reg .r15) &&
    w334.S2.reg .rbp == some (.reg .r12) && w334.S2.reg .rsp == some (.ptr 0 8) &&
    loadSym w334.S2.mem 0 8 8 == .retAddr && loadSym w334.S2.mem 2 0 8 == .load 1 0 8 &&
    loadSym w334.S2.mem 2 8 8 == .load 1 8 8 && writesWithin w334.S2 [(0, 8, 16), (2, 0, 16)] &&
    w334.S2.regions == [3392, 16, 16]) = true := by
  decide +kernel

/- 367: R14 the running chains' block, R12 `16 n`, RAX 0, RCX R14, to 374; 388 refuted. -/
sym_walk w367 := run code jumps cuts 367 F0

theorem w367_ok : (keeps w367.S1 [.rbx, .rbp, .r13, .r15] && w367.S1.reg .rax == some (.lit 0) &&
    w367.S1.reg .rcx == some (.load 0 48 8) && w367.S1.reg .r14 == some (.load 0 48 8) &&
    w367.S1.reg .r12 == some (.bin .shl .W64 (.reg .r12) (.lit 4)) && w367.S1.reg .rsp == some (.ptr 0 16) &&
    w367.S1.mem == [] && w367.S1.regions == [3392]) = true := by
  decide +kernel

/-- 374 (RCX the running chains' element, region 1; region 2 the digest at `RBX + RAX`; the element below 58): the
digest to the ends' slot of the element, then the next (374) or the end (388); the first 388 and the index trap
refuted. -/
def I374 : SState := (((init [3392, 8, 16] [(.rcx, .ptr 1 0), (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias
  (.bin .add .W64 (.reg .rbx) (.reg .rax)) 2 0).withBound (.load 1 0 8) 58

sym_walk w374 := run code jumps cuts 374 I374

/-- The scatter's writes: the 16 bytes of region 2 to the ends' slot of the element, the others kept. -/
def scatOk (S : SState) : Bool :=
  (List.range 58).all fun c =>
    loadSym S.mem 0 (1232 + 16 * c) 8 == .ite (.cmp .eq .W64 (.load 1 0 8) (.lit c)) (.load 2 0 8)
      (.load 0 (1232 + 16 * c) 8) &&
    loadSym S.mem 0 (1240 + 16 * c) 8 == .ite (.cmp .eq .W64 (.load 1 0 8) (.lit c)) (.load 2 8 8)
      (.load 0 (1240 + 16 * c) 8)

theorem w374_ok : (keeps w374.S2 [.rbx, .rbp, .r12, .r13, .r14, .r15] &&
    w374.S2.reg .rax == some (.bin .add .W64 (.lit 16) (.reg .rax)) && w374.S2.reg .rcx == some (.ptr 1 8) &&
    w374.S2.reg .rsp == some (.ptr 0 16) && scatOk w374.S2 && writesWithin w374.S2 [(0, 1232, 2160)] &&
    w374.S2.regions == [3392, 8, 16]) = true := by
  decide +kernel

/- 388: `free` of the digests (back at 393); 393 refuted. -/
sym_walk w388 := run code jumps cuts 388 F0

theorem w388_ok : (keeps w388.S1 [.rbx, .rbp, .r12, .r13, .r14, .r15] && w388.S1.reg .rdi == some (.reg .rbx) &&
    w388.S1.reg .rsp == some (.ptr 0 8) && loadSym w388.S1.mem 0 8 8 == .retAddr &&
    writesWithin w388.S1 [(0, 8, 16)] && w388.S1.regions == [3392]) = true := by
  decide +kernel

/- 393: R12 1216, R13 1231, `free` of the running chains (back at 401); 401 refuted. -/
sym_walk w393 := run code jumps cuts 393 F0

theorem w393_ok : (keeps w393.S1 [.rbx, .r14, .r15] && w393.S1.reg .rdi == some (.reg .r14) &&
    w393.S1.reg .r12 == some (.ptr 0 1232) && w393.S1.reg .r13 == some (.ptr 0 1247) &&
    w393.S1.reg .rsp == some (.ptr 0 8) && loadSym w393.S1.mem 0 8 8 == .retAddr &&
    writesWithin w393.S1 [(0, 8, 16)] && w393.S1.regions == [3392]) = true := by
  decide +kernel

/- 401: RBX the next round, to 242; or the ends' copy to 2240 (`memcpy`, back at 1334). -/
sym_walk w401 := run code jumps cuts 401 F0

theorem w401_ok : (keeps w401.S0 [.rbp, .r12, .r13, .r14, .r15] && w401.S0.reg .rbx == some (.load 0 64 8) &&
    w401.S0.reg .rsp == some (.ptr 0 16) && w401.S0.mem == [] && w401.S0.regions == [3392] &&
    keeps w401.S1 [.rbp, .r12, .r13, .r14, .r15] && w401.S1.reg .rbx == some (.ptr 0 2256) &&
    w401.S1.reg .rdi == some (.ptr 0 2256) && w401.S1.reg .rsi == some (.reg .r12) &&
    w401.S1.reg .rdx == some (.lit 928) && w401.S1.reg .rsp == some (.ptr 0 8) &&
    loadSym w401.S1.mem 0 8 8 == .retAddr && writesWithin w401.S1 [(0, 8, 16)] && w401.S1.regions == [3392]) =
    true := by
  decide +kernel

end

end X86.Pilot.NewCall0XChW
