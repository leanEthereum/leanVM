module

public import ProverX64V3Clmul.Ntt.Fill.Paths
public meta import ProverX64V3Clmul.Ntt.Fill.Paths
public import ProverAsm.Heavy

/-!
# `Stage::fill`'s loops, run by the symbolic executor (x86-64)

Region 0 is the frame: the 184 bytes below the entry's RSP and the return address; in the body RSP
is its base. Its words: the lane bases of lanes 0 to 3 at 48, 40, 32, 24 and `log_step` at 56 (the
loops'), the pushed registers at 136 to 176.

- `headS p`: `.LStageFill_10`, the head of the loop with padding, `p` lanes of the octet padding:
  region 1 the stage's row (512 bytes, RSI at its 480), region `2 + k` lane `k`'s 64 bytes of the
  row (`keyS k`, its base plus `8 · (i << log_step)`, RAX the row `i`), empty for a padding lane.
  `row p` runs `rowPath p`, `tail p` the row's last block `b11` (`.LStageFill_42`), back to
  `.LStageFill_10` or out to `.LStageFill_45`.
- `head0S`: `.LStageFill_44`, the head of the loop without padding (RCX the row); `rowU` runs its
  block `b49`.
- `endS`: `.LStageFill_45`, the epilogue `b50` (`epi`).

The checks: a row's conditions are its lanes' padding tests, each taken as `p` says (`condTest`);
it writes word `8 s + k` of the stage's row as lane `k`'s word `s`, zero for a padding lane
(`rowOk`), only in the row (`writesIn`), and keeps the loop's registers (`tailOk`, `rowUOk`).
-/

namespace ProverX64V3Clmul.Ntt.Fill

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Calib ProverX64V3Clmul.Ntt.StageFill

@[expose] public section

/-- R13 in the loop with padding: the row (RAX) shifted by `log_step`. -/
def r13S : Sym := .bin .shl .W64 (.reg .rax) (.load 0 56 8)

/-- Lane `k`'s base in the loop with padding: a frame word for lanes 0 to 3, a register for the others. -/
def laneBaseS : Nat → Sym
  | 0 => .load 0 48 8 | 1 => .load 0 40 8 | 2 => .load 0 32 8 | 3 => .load 0 24 8
  | 4 => .reg .rbx | 5 => .reg .r14 | 6 => .reg .r12 | _ => .reg .rdi

/-- The address of lane `k`'s words of the row: its base plus `8 · (i << log_step)`. -/
def keyS (k : Nat) : Sym := .bin .add .W64 (laneBaseS k) (.bin .mul .W64 r13S (.lit 8))

/-- Lane `k`'s region's size: empty for a padding lane. -/
def laneSize (p k : Nat) : Nat := if k < p then 0 else 64

/-- **The head of the loop with padding**, `p` lanes padding. -/
def headS (p : Nat) : SState :=
  init (192 :: 512 :: (List.range 8).map (laneSize p)) [(.rsp, .ptr 0 0), (.rsi, .ptr 1 480)]
    (aliases := ((List.range 8).filter (p ≤ ·)).map fun k ↦ (keyS k, 2 + k, 0))

/-- RDX in the loop without padding: the row (RCX) shifted by `log_step`. -/
def rdxS : Sym := .bin .shl .W64 (.reg .rcx) (.load 0 56 8)

/-- Lane `k`'s base in the loop without padding. -/
def baseU : Nat → Sym
  | 0 => .reg .r9 | 1 => .reg .r10 | 2 => .reg .r11 | 3 => .reg .rbx | 4 => .reg .rax | 5 => .reg .r13
  | 6 => .reg .r12 | _ => .reg .rdi

/-- The address of lane `k`'s words of the row, without padding. -/
def keyU (k : Nat) : Sym := .bin .add .W64 (baseU k) (.bin .mul .W64 rdxS (.lit 8))

/-- **The head of the loop without padding.** -/
def head0S : SState :=
  init (192 :: 512 :: (List.range 8).map (laneSize 0)) [(.rsp, .ptr 0 0), (.rsi, .ptr 1 480)]
    (aliases := (List.range 8).map fun k ↦ (keyU k, 2 + k, 0))

/-- **The epilogue's state**: RSP the frame's base. -/
def endS : SState := init [192] [(.rsp, .ptr 0 0)]

/-- Lane `j`'s padding test: `8 octet + j < pad`, R10 `8 octet`, RDX `pad`, R11, RCX, R15, R9 the
lanes 4 to 7. -/
def laneCond (j : Nat) : SBool :=
  let x : Sym := match j with
    | 0 => .reg .r10 | 4 => .reg .r11 | 5 => .reg .rcx | 6 => .reg .r15 | 7 => .reg .r9
    | j => .bin .add .W64 (.reg .r10) (.lit j)
  .cmp .ult .W64 x (.reg .rdx)

/-- A test of a path's conditions that holds where lane `j`'s padding test is `j < p`. -/
def laneLit (p : Nat) (a : SBool) : Bool :=
  (List.range 8).any fun j ↦
    (a == laneCond j && decide (j < p)) || (a == .not (laneCond j) && !decide (j < p)) ||
      (a == .not (.not (laneCond j)) && decide (j < p))

/-- **A path's conditions** (`condsB`) are padding tests taken as `p` says. -/
def condTest (p : Nat) : SBool → Bool
  | .lit true => true
  | .and a c => laneLit p a && condTest p c
  | _ => false

/-- Word `w = 8 s + k` of a row: lane `k`'s word `s`, zero for a padding lane. -/
def rowWord (p w : Nat) : Sym := if w % 8 < p then .lit 0 else .load (2 + w % 8) (8 * (w / 8)) 8

/-- The row's 64 words are `rowWord`'s. -/
def rowOk (p : Nat) (S : SState) : Bool :=
  (List.range 64).all fun w ↦ (List.range 8).all fun t ↦ findWrite 1 (8 * w + t) S.mem == some (rowWord p w, t)

/-- The writes are in the row. -/
def writesIn (S : SState) : Bool := S.mem.all fun w ↦ w.r == 1 && w.off + w.n ≤ 512

/-- The registers a row of the loop with padding keeps. -/
def keepP : List Reg64 := [.rbx, .rcx, .rdx, .rdi, .rbp, .r9, .r10, .r11, .r12, .r14, .r15]

/-- **A row of the loop with padding, at its end**: RAX the next row, RSI the next row's 480, RSP the
frame's base, the other registers kept, the row written; out when the next row is the count (RBP). -/
def tailOk (p : Nat) (S : SState) (x : Exit) : Bool :=
  x == .cond (.cmp .eq .W64 (.reg .rbp) (.bin .add .W64 (.reg .rax) (.lit 1))) ".LStageFill_45" &&
    S.reg .rax == some (.bin .add .W64 (.reg .rax) (.lit 1)) && S.reg .rsi == some (.ptr 1 992) && S.reg .rsp == some (.ptr 0 0) &&
    keepP.all (fun r ↦ S.reg r == some (.reg r)) && rowOk p S && writesIn S

/-- The registers a row of the loop without padding keeps. -/
def keepU : List Reg64 :=
  [.rax, .rbx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

/-- **A row of the loop without padding**: RCX the next row, RSI the next row's 480, RSP the frame's
base, the other registers kept, the row written; back while the next row is not the count (R8). -/
def rowUOk (S : SState) (x : Exit) : Bool :=
  x == .cond (.not (.cmp .eq .W64 (.reg .r8) (.bin .add .W64 (.reg .rcx) (.lit 1)))) ".LStageFill_44" &&
    S.reg .rcx == some (.bin .add .W64 (.reg .rcx) (.lit 1)) && S.reg .rsi == some (.ptr 1 992) && S.reg .rsp == some (.ptr 0 0) &&
    keepU.all (fun r ↦ S.reg r == some (.reg r)) && rowOk 0 S && writesIn S

end

set_option Elab.async false

sym_part row1 := pathPart (rowPath 1) (headS 1)
sym_part row2 := pathPart (rowPath 2) (headS 2)
sym_part row3 := pathPart (rowPath 3) (headS 3)
sym_part row4 := pathPart (rowPath 4) (headS 4)
sym_part row5 := pathPart (rowPath 5) (headS 5)
sym_part row6 := pathPart (rowPath 6) (headS 6)
sym_part row7 := pathPart (rowPath 7) (headS 7)
sym_part row8 := pathPart (rowPath 8) (headS 8)
sym_part tail1 := exec b11 row1.out
sym_part tail2 := exec b11 row2.out
sym_part tail3 := exec b11 row3.out
sym_part tail4 := exec b11 row4.out
sym_part tail5 := exec b11 row5.out
sym_part tail6 := exec b11 row6.out
sym_part tail7 := exec b11 row7.out
sym_part tail8 := exec b11 row8.out
sym_part rowU := exec b49 head0S
sym_part epi := exec b50 endS

public section

/-- **A row of the loop with padding**, `p` lanes padding: `rowPath p` from `.LStageFill_10` to
`.LStageFill_42` in the code, its tests the padding tests, then `b11`. -/
theorem row_facts {p : Nat} (h1 : 1 ≤ p) (h8 : p ≤ 8) :
    ∃ S c, (pathAt code (rowPath p) b12Offset).map Prod.snd = some b11Offset ∧
      pathPart (rowPath p) (headS p) = some (S, .cond c "") ∧ condTest p c = true ∧
      ∃ S' x, exec b11 S = some (S', x) ∧ tailOk p S' x = true := by
  interval_cases p
  · exact ⟨_, _, by heavy_decide, row1.run, by heavy_decide, _, _, tail1.run, by heavy_decide⟩
  · exact ⟨_, _, by heavy_decide, row2.run, by heavy_decide, _, _, tail2.run, by heavy_decide⟩
  · exact ⟨_, _, by heavy_decide, row3.run, by heavy_decide, _, _, tail3.run, by heavy_decide⟩
  · exact ⟨_, _, by heavy_decide, row4.run, by heavy_decide, _, _, tail4.run, by heavy_decide⟩
  · exact ⟨_, _, by heavy_decide, row5.run, by heavy_decide, _, _, tail5.run, by heavy_decide⟩
  · exact ⟨_, _, by heavy_decide, row6.run, by heavy_decide, _, _, tail6.run, by heavy_decide⟩
  · exact ⟨_, _, by heavy_decide, row7.run, by heavy_decide, _, _, tail7.run, by heavy_decide⟩
  · exact ⟨_, _, by heavy_decide, row8.run, by heavy_decide, _, _, tail8.run, by heavy_decide⟩

/-- **A row of the loop without padding.** -/
theorem rowU_ok : rowUOk rowU.out rowU.exit = true := by heavy_decide

theorem epi_exit : epi.exit = .ret (.load 0 184 8) := by heavy_decide

theorem epi_rsp : epi.out.reg .rsp = some (.ptr 0 192) := by heavy_decide

theorem epi_mem : epi.out.mem = [] := by heavy_decide

/-- The epilogue pops the pushed registers. -/
theorem epi_regs : epi.out.reg .rbx = some (.load 0 136 8) ∧ epi.out.reg .r12 = some (.load 0 144 8) ∧
    epi.out.reg .r13 = some (.load 0 152 8) ∧ epi.out.reg .r14 = some (.load 0 160 8) ∧
    epi.out.reg .r15 = some (.load 0 168 8) ∧ epi.out.reg .rbp = some (.load 0 176 8) := by
  heavy_decide

end

end ProverX64V3Clmul.Ntt.Fill
