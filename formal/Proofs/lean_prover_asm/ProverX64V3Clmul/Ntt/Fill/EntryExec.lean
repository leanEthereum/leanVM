module

public import ProverX64V3Clmul.Ntt.Fill.Exec
public meta import ProverX64V3Clmul.Ntt.Fill.Exec

/-!
# `Stage::fill`'s entry, run by the symbolic executor (x86-64)

Region 0 is the frame (the 184 bytes below the entry's RSP and the return address), region 1 `Stage`
(48 bytes at RDI). From the entry (`entryS`):

- `zero0`, `zret`: `b0` branches to `.LStageFill_45` when the stage has no row (`rowsS = 0`), and the
  epilogue `b50` returns;
- `entP`, `ent8`, `ent0`: the entry's path to the loop with padding (`entryPath p`, `0 < p < 8`), to
  it with all eight lanes padding (`p = 8`), to the loop without padding (`p = 0`, through `b48`).

Each path's tests are the assertions (`asserts`), lane 7's padding test and, but for `p = 8`, the test
that no lane is padding (`maskS`, the padding bits rustc gathers with `setb`, `shlb`, `orb`); each
leaves the loop's registers and frame words (`padOk`, `fullOk`, `unpadOk`): the lanes' bases
(`baseS k`, `cbaseS k` zero for a padding lane), `log_step` at 56, the pushed registers.
-/

namespace ProverX64V3Clmul.Ntt.Fill

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Calib ProverX64V3Clmul.Ntt.StageFill

@[expose] public section

/-- At the entry: RSP at the frame's offset 184, RDI `Stage`. -/
def entryS : SState := init [192, 48] [(.rsp, .ptr 0 184), (.rdi, .ptr 1 0)]

/-- The stage's rows, `len >> 6`. -/
def rowsS : Sym := .bin .shr .W64 (.reg .rdx) (.lit 6)

/-- Lane `j` of the octet, `8 octet + j`. -/
def octS (j : Nat) : Sym :=
  if j = 0 then .bin .mul .W64 (.reg .r8) (.lit 8) else .bin .add .W64 (.bin .mul .W64 (.reg .r8) (.lit 8)) (.lit j)

/-- The padding, `row_words - n_lanes`. -/
def padS : Sym := .bin .sub .W64 (.load 1 40 8) (.load 1 16 8)

/-- Lane `j`'s padding test, `8 octet + j < pad`. -/
def laneC (j : Nat) : SBool := .cmp .ult .W64 (octS j) padS

/-- Lane `j`'s padding bit, `setb`'s byte. -/
def bitI (j : Nat) : Sym := .ite (laneC j) (.lit 1) (.lit 0)

/-- Lane `j`'s padding bit zero-extended, `movzbl`'s. -/
def bitA (j : Nat) : Sym := .un (.zext .W8) .W32 (.un (.bytes 0 1) .W64 (bitI j))

/-- `a > b` (`ja`). -/
def aboveC (a b : Sym) : SBool := .and (.not (.cmp .ult .W64 a b)) (.not (.cmp .eq .W64 a b))

/-- The assertions, each branch to its panic not taken: the stage has rows, it is whole rows, the data
lanes and the octet within a row, the lane blocks within the message, the residues' rows within a
lane block. -/
def asserts : List (SBool × Bool) :=
  [(.cmp .eq .W64 rowsS (.lit 0), false),
    (.not (.cmp .eq .W64 (.reg .rdx) (.bin .and .W64 (.lit 1152921504606846912) (.reg .rdx))), false),
    (.cmp .ult .W64 (.load 1 40 8) (.load 1 16 8), false),
    (aboveC (.bin .add .W64 (octS 0) (.lit 8)) (.load 1 40 8), false),
    (aboveC (.bin .mul .W64 (.load 1 16 8) (.load 1 32 8)) (.load 1 8 8), false),
    (aboveC (.bin .add .W64 (.lit 8) (.bin .add .W64 (.reg .rcx) (.bin .shl .W64
      (.bin .add .W64 rowsS (.lit 18446744073709551615)) (.bin .and .W32 (.load 1 24 8) (.lit 63)))))
      (.load 1 32 8), false)]

/-- **No lane of the octet's first seven is padding**: the low byte of the bits rustc gathers is zero. -/
def maskS : SBool :=
    (.cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 (.bin .merge .W8 (bitA 5) (.bin .shl .W8 (bitA 5) (.lit 5)))
    (.bin .or .W8 (.bin .merge .W8 (bitA 5) (.bin .shl .W8 (bitA 5) (.lit 5))) (.bin .merge .W8 (bitA 4) (.bin
    .shl .W8 (bitA 4) (.lit 4))))) (.un .trunc .W32 (.bin .merge .W8 (.bin .merge .W8 (.bin .merge .W8 (bitA 3)
    (.bin .shl .W8 (bitA 3) (.lit 3))) (.bin .or .W8 (.bin .merge .W8 (bitA 3) (.bin .shl .W8 (bitA 3) (.lit 3)))
    (.bin .merge .W8 (bitA 2) (.bin .shl .W8 (bitA 2) (.lit 2))))) (.bin .or .W8 (.bin .merge .W8 (.bin .merge .W8
    (bitA 3) (.bin .shl .W8 (bitA 3) (.lit 3))) (.bin .or .W8 (.bin .merge .W8 (bitA 3) (.bin .shl .W8 (bitA 3)
    (.lit 3))) (.bin .merge .W8 (bitA 2) (.bin .shl .W8 (bitA 2) (.lit 2))))) (.bin .merge .W8 (.bin .merge .W8
    (.bin .merge .W8 (.bin .merge .W8 (.bin .shr .W64 (.reg .rdx) (.lit 6)) (bitI 1)) (.bin .add .W8 (.bin .merge
    .W8 (.bin .shr .W64 (.reg .rdx) (.lit 6)) (bitI 1)) (.bin .merge .W8 (.bin .shr .W64 (.reg .rdx) (.lit 6))
    (bitI 1)))) (.bin .or .W8 (.bin .merge .W8 (.bin .merge .W8 (.bin .shr .W64 (.reg .rdx) (.lit 6)) (bitI 1))
    (.bin .add .W8 (.bin .merge .W8 (.bin .shr .W64 (.reg .rdx) (.lit 6)) (bitI 1)) (.bin .merge .W8 (.bin .shr
    .W64 (.reg .rdx) (.lit 6)) (bitI 1)))) (.bin .merge .W8 (.load 1 40 8) (bitI 0)))) (.bin .or .W8 (.bin .merge
    .W8 (.bin .merge .W8 (.bin .merge .W8 (.bin .shr .W64 (.reg .rdx) (.lit 6)) (bitI 1)) (.bin .add .W8 (.bin
    .merge .W8 (.bin .shr .W64 (.reg .rdx) (.lit 6)) (bitI 1)) (.bin .merge .W8 (.bin .shr .W64 (.reg .rdx) (.lit
    6)) (bitI 1)))) (.bin .or .W8 (.bin .merge .W8 (.bin .merge .W8 (.bin .shr .W64 (.reg .rdx) (.lit 6)) (bitI
    1)) (.bin .add .W8 (.bin .merge .W8 (.bin .shr .W64 (.reg .rdx) (.lit 6)) (bitI 1)) (.bin .merge .W8 (.bin
    .shr .W64 (.reg .rdx) (.lit 6)) (bitI 1)))) (.bin .merge .W8 (.load 1 40 8) (bitI 0)))) (.bin .merge .W8 (bitA
    6) (.bin .shl .W8 (bitA 6) (.lit 6))))))))) (.lit 0))

/-- Lane `k`'s offset from `row_words`, `-(8 octet + k + 1)`, as rustc computes it. -/
def laneOff : Nat → Sym
  | 0 => .un .not .W64 (octS 0)
  | 7 => .bin .mul .W64 (.un .not .W64 (.reg .r8)) (.lit 8)
  | k => .bin .xor .W64 (.lit (2 ^ 61 - 1 - k)) (octS 0)

/-- **Lane `k`'s base**: `msg + 8 ((row_words - 1 - (8 octet + k)) msg_rows + t0)`. -/
def baseS (k : Nat) : Sym :=
  .bin .add .W64 (.bin .add .W64 (.load 1 0 8)
    (.bin .mul .W64 (.bin .mul .W64 (.bin .add .W64 (.load 1 40 8) (laneOff k)) (.load 1 32 8)) (.lit 8)))
    (.bin .mul .W64 (.reg .rcx) (.lit 8))

/-- Lane `k`'s base, zero for a padding lane (`cmovb`). -/
def cbaseS (k : Nat) : Sym := .ite (laneC k) (.lit 0) (baseS k)

/-- The frame's word at `o` is `v`. -/
def frameWordB (S : SState) (o : Nat) (v : Sym) : Bool :=
  (List.range 8).all fun t ↦ findWrite 0 (o + t) S.mem == some (v, t)

/-- The frame's words the loops read and the pushed registers; writes only in the frame below 184. -/
def frameOk (S : SState) : Bool :=
  frameWordB S 56 (.bin .and .W32 (.load 1 24 8) (.lit 63)) &&
    [(136, Reg64.rbx), (144, .r12), (152, .r13), (160, .r14), (168, .r15), (176, .rbp)].all
      (fun q ↦ frameWordB S q.1 (.reg q.2)) &&
    S.mem.all fun w ↦ w.r == 0 && w.off + w.n ≤ 184

/-- The registers both paths into the loop with padding leave. -/
def padRegsOk (S : SState) : Bool :=
  S.reg .rax == some (.lit 0) && S.reg .rbp == some rowsS && S.reg .rsp == some (.ptr 0 0) &&
    S.reg .rsi == some (.bin .add .W64 (.lit 480) (.reg .rsi)) && S.reg .r10 == some (octS 0) &&
    S.reg .rdx == some padS && S.reg .r11 == some (octS 4) && S.reg .rcx == some (octS 5) &&
    S.reg .r15 == some (octS 6) && S.reg .r9 == some (octS 7) && frameOk S

/-- **Into the loop with padding, `0 < p < 8`**: the lanes' bases in the frame and registers. -/
def padOk (S : SState) (x : Exit) : Bool :=
  x == .cond (condsB (asserts ++ [(laneC 7, false), (maskS, false)])) "" && padRegsOk S &&
    frameWordB S 48 (baseS 0) && frameWordB S 40 (baseS 1) && frameWordB S 32 (baseS 2) &&
    frameWordB S 24 (baseS 3) && S.reg .rbx == some (baseS 4) && S.reg .r14 == some (baseS 5) &&
    S.reg .r12 == some (baseS 6) && S.reg .rdi == some (baseS 7)

/-- **Into the loop with padding, all lanes padding.** -/
def fullOk (S : SState) (x : Exit) : Bool :=
  x == .cond (condsB (asserts ++ [(laneC 7, true)])) "" && padRegsOk S

/-- **Into the loop without padding**: RCX the row, R8 the rows, the lanes' bases in registers. -/
def unpadOk (S : SState) (x : Exit) : Bool :=
  x == .cond (condsB (asserts ++ [(laneC 7, false), (maskS, true)])) "" &&
    S.reg .rcx == some (.lit 0) && S.reg .r8 == some rowsS && S.reg .rsp == some (.ptr 0 0) &&
    S.reg .rsi == some (.bin .add .W64 (.lit 480) (.reg .rsi)) && frameOk S &&
    S.reg .r9 == some (cbaseS 0) && S.reg .r10 == some (cbaseS 1) && S.reg .r11 == some (cbaseS 2) &&
    S.reg .rbx == some (cbaseS 3) && S.reg .rax == some (cbaseS 4) && S.reg .r13 == some (cbaseS 5) &&
    S.reg .r12 == some (baseS 6) && S.reg .rdi == some (baseS 7)

end

set_option Elab.async false

sym_part zero0 := exec b0 entryS
sym_part zret := exec b50 zero0.out
sym_part entP := pathPart (entryPath 1) entryS
sym_part ent8 := pathPart (entryPath 8) entryS
sym_part ent0 := pathPart (entryPath 0 ++ [(b48, none)]) entryS

public section

theorem zero0_exit : zero0.exit = .cond (.cmp .eq .W64 rowsS (.lit 0)) ".LStageFill_45" := by heavy_decide

theorem zret_exit : zret.exit = .ret (.load 0 184 8) := by heavy_decide

theorem zret_rsp : zret.out.reg .rsp = some (.ptr 0 ((184 + 8 : Nat) : Int)) := by heavy_decide

theorem zret_keeps : keeps entryS zret.out = true := by heavy_decide

theorem zret_mem : ∀ w ∈ zret.out.mem, w.r = 0 ∧ w.off + w.n ≤ 184 := by heavy_decide

theorem entP_ok : padOk entP.out entP.exit = true := by heavy_decide

theorem ent8_ok : fullOk ent8.out ent8.exit = true := by heavy_decide

theorem ent0_ok : unpadOk ent0.out ent0.exit = true := by heavy_decide

/-- The entry's paths in the code. -/
theorem entry_paths :
    (pathAt code (entryPath 1) 0).map Prod.snd = some b12Offset ∧
      (pathAt code (entryPath 8) 0).map Prod.snd = some b12Offset ∧
      (pathAt code (entryPath 0 ++ [(b48, none)]) 0).map Prod.snd = some b49Offset := by
  heavy_decide

end

end ProverX64V3Clmul.Ntt.Fill
