module

public import ProverAsm.Layout.X64.Build.S4Cuts
public import ProverAsm.Layout.X64.Build.Walks3
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.X64.Build.S4Cuts
public meta import ProverAsm.Layout.X64.Build.Walks3
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# The tables' loop (S4): its walks and edge checks

- `wk4` from `c4`: `IN_TASK` cleared, the padding block's `free` (to `cF1`) or not; `wkF1`: the `Blocks`' `free`
  (to `cF2`) or not; `wkF2`: the pairs laid out, to the loop's head at table `0`;
- for each table `k < 6`: `wkH k` to `n_committed_columns`' call, `wkN k` to `padding`'s, `wkP k` to `fill`'s
  (or a window range past `N_COLUMNS`: `slice_end_index_len_fail`), `wkFl k` to the padding row's `free` or past it
  (or `filled` not the column count: `assert_failed`), `wkR k` to the next table's head or, after the last, the
  windows' lengths' checks and `c5`.

`leafS4Ok k A` checks every leaf of a walk from `A`, a cut of table `k`. Each table's walks are their own module
(`S4Table0` to `S4Table5`), so that each kernel check stays small.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution
open ProverAsm.Statement.Build.X64 (TableVtable tableVtables)

set_option Elab.async false

@[expose] public section

/-- Table `k`'s method `f`'s label. -/
def methodOf (k : Nat) (f : TableVtable → Label) : Label := ((tableVtables[k]?).map f).getD ""

/-- S4's writes: S3's (`lim3`) but the windows, which S4 only reads: the frame's and `IN_TASK`'s. -/
def lim4 : List (Nat × Nat × Nat) := dirtyB ++ [(4, 0, 1)]

/-- An edge from `A` to `B` with the ghosts `σ`, its writes in `lim4`. -/
def edgeS4 (σ : List (Nat × Sym)) (A B : Cut2) (S : SState) : Bool :=
  edgeOk2 σ A B rs3.length S lim4

/-- A call from `A` returning to `B`: results `res` (registers) and `resM` (words), the callee's writes `clim`, its
writes in `lim4`. -/
def callS4 (res : List (Reg64 × Nat)) (resM : List (Nat × Nat × Nat)) (A B : Cut2) (S : SState)
    (clim : List (Nat × Nat × Nat)) : Bool :=
  callOk2 [] res resM A B rs3.length S lim4 clim []

/-- Writes within ranges are within more ranges. -/
theorem writesWithin_mono {S : SState} {l l' : List (Nat × Nat × Nat)} (h : writesWithin S l = true)
    (hs : ∀ q ∈ l, q ∈ l') : writesWithin S l' = true := by
  unfold writesWithin at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro w hw
  obtain ⟨p, hp, h'⟩ := List.any_eq_true.mp (h w hw)
  exact List.any_eq_true.mpr ⟨p, hs p hp, h'⟩

theorem lim4_sub3 : ∀ q ∈ lim4, q ∈ lim3 := by decide

/-- An edge of S4 is one of S3's. -/
theorem edgeS4_lim3 {σ : List (Nat × Sym)} {A B : Cut2} {S : SState} (h : edgeS4 σ A B S = true) :
    edgeOk2 σ A B rs3.length S lim3 = true := by
  unfold edgeS4 edgeOk2 at *
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨⟨⟨h.1.1.1, writesWithin_mono h.1.1.2 lim4_sub3⟩, h.1.2⟩, h.2⟩

/-- A call of S4 is one of S3's. -/
theorem callS4_lim3 {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {A B : Cut2} {S : SState}
    {clim : List (Nat × Nat × Nat)} (h : callS4 res resM A B S clim = true) :
    callOk2 [] res resM A B rs3.length S lim3 clim [] = true := by
  unfold callS4 callOk2 at *
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨⟨⟨⟨⟨h.1.1.1.1.1, writesWithin_mono h.1.1.1.1.2 lim4_sub3⟩, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩

/-- The ghosts of the edge to `c5`: the first four windows' buffers. -/
def σ5 (S : SState) : List (Nat × Sym) :=
  [(227, wordOf8 S 0 968), (228, wordOf8 S 0 976), (229, wordOf8 S 0 984), (230, wordOf8 S 0 992)]

/-- The edge to `c5` reads the first four windows' lengths (at `16 c + 8` in the windows' block, region `rWin`), each
the memory's (ghost 24), else it stops. -/
def lenCond5 (c : Nat) : SBool := .not (.cmp .eq .W64 (.load rWin (16 * c + 8) 8) (.var 24))

/-- **The edge to `c5` holds the first four windows** (`Win5`): the ghosts the windows' addresses (at `16 c` in their
block), each length the memory's. -/
def win5Ok (lf : Leaf) : Bool :=
  σ5 lf.S == (List.range 4).map (fun c => (227 + c, .load rWin (16 * c) 8)) &&
    (List.range 4).all fun c => lf.conds.contains (lenCond5 c, false)

/-- The `FillCtx` at `1344(%rsp)` at table `k`'s `fill` call: the padding row's `Vec` (ghosts 223 to 225), the trace
(the execution's `56`), the memory (the execution), `gpow` (`g_powers`' buffer 22 and length 26), the instructions
(the program's buffer 221 and length 21), the `KECCAK` input lanes (`q_keccak`'s window 204, `50 · steps` words),
the height `2^{taus[k]}` (the `Layout`'s word, ghost `44 + k`), `filled` `0`. -/
def ctxWords (k : Nat) : List (Nat × Sym) :=
  [(1352, .var 223), (1360, .var 224), (1368, .var 225), (1376, .ptr 1 56), (1384, .ptr 1 0), (1392, .var 22),
    (1400, .var 26), (1408, .var 221), (1416, .var 21), (1424, .var 204),
    (1432, .bin .shl .W64 (.lit 50) (.var 62)), (1440, .bin .shl .W64 (.lit 1) (.var (44 + k))), (1448, .lit 0)]

/-- What a table's `fill` writes of the cut's regions: `filled` (`1440(%rsp)`) and the `Pool`, which its dispatch
writes. -/
def climF : List (Nat × Nat × Nat) := [(0, 1448, 1456), (rPool, 0, 640)]

/-- The 8-byte word at `o` of region `r` of a leaf is `v`: each of its bytes is `v`'s, from a write or the cut's
known words. -/
def wordIs8 (S : SState) (r o : Nat) (v : Sym) : Bool :=
  (List.range 8).all fun u => findWrite r (o + u) (S.mem ++ S.known) == some (v, u)

/-- A leaf's `FillCtx` is table `k`'s (`ctxWords`). -/
def ctx4 (k : Nat) (S : SState) : Bool := (ctxWords k).all fun q => wordIs8 S 0 q.1 q.2

/-- A leaf's `IN_TASK` (region 4) is clear. -/
def inTask0 (S : SState) : Bool := findWrite 4 0 (S.mem ++ S.known) == some (.lit 0, 0)

/-- The padding block's `free` is skipped for a capacity of `0` or `-1` (none): `cap - 1 ≥ 2^64 - 2`. -/
def padCond : SBool := .not (.cmp .ult .W64 (.bin .sub .W64 (.var 206) (.lit 1)) (.lit 18446744073709551614))

/-- The `Blocks`' buffer's `free` is skipped for a capacity (ghost 27) of `0`. -/
def blocksCond : SBool := .cmp .eq .W64 (.var 27) (.lit 0)

/-- **A leaf of a walk of S4 from `A`, a cut of table `k`.** -/
def leafS4Ok (k : Nat) (A : Cut2) (lf : Leaf) : Bool :=
  match lf.stop with
  | .at j =>
    if stopSites.contains j then lf.S.reg .rsp == some (.ptr 0 8)
    else if j == 2022 then A.i == 2009 && edgeS4 [] A cF1 lf.S
    else if j == 2027 then A.i == 2022 && edgeS4 [] A cF2 lf.S
    else if j == 2060 then
      if A.i == 2027 then edgeS4 [(221, wordOf8 lf.S 0 296)] A (cH 0) lf.S && wordOf8 lf.S 0 296 == .load 18 8 8
      else k < 5 && (A.i == 2113 || A.i == 2125) && edgeS4 [] A (cH (k + 1)) lf.S
    else if j == 2158 then k == 5 && (A.i == 2113 || A.i == 2125) && edgeS4 (σ5 lf.S) A c5 lf.S && win5Ok lf
    else false
  | .call l r =>
    lf.S.reg .rsp == some (.ptr 0 0) && r == A.ret &&
    if l == "free" && r == 2022 then
      lf.S.reg .rdi == some (.var 211) && lf.conds.contains (padCond, false) && callS4 [] [] A cF1 lf.S []
    else if l == "free" && r == 2027 then
      lf.S.reg .rdi == some (.var 28) && lf.conds.contains (blocksCond, false) && callS4 [] [] A cF2 lf.S []
    else if l == "free" && r == 2125 then lf.S.reg .rdi == some (.var 224) && callS4 [] [] A (cRf k) lf.S []
    else if l == methodOf k (·.nCommitted) && r == 2068 then
      lf.S.reg .rdi == some (tableData.getD k (.lit 0)) && callS4 [(.rax, 222)] [] A (cN k) lf.S []
    else if l == methodOf k (·.padding) && r == 2076 then
      lf.S.reg .rdi == some (.ptr 0 328) && lf.S.reg .rsi == some (tableData.getD k (.lit 0)) &&
        callS4 [] [(0, 328, 223), (0, 336, 224), (0, 344, 225)] A (cPd k) lf.S [(0, 328, 352)]
    else if l == methodOf k (·.fill) && r == 2113 then
      lf.S.reg .rdi == some (tableData.getD k (.lit 0)) && lf.S.reg .rsi == some (.ptr 0 1352) &&
        lf.S.reg .rcx == some (.var 222) && lf.S.reg .rdx == some (.ptr rWin (16 * columnBases.getD k 0)) &&
        ctx4 k lf.S && inTask0 lf.S && callS4 [] [(0, 1448, 226)] A (cFlP k) lf.S climF
    else false
  | _ => false

sym_walk_shared wk4 := run code jt cuts4 c4.i c4.S
sym_walk_shared wkF1 := run code jt cuts4 cF1.i cF1.S
sym_walk_shared wkF2 := run code jt cuts4 cF2.i cF2.S

/-! ## The edge checks, each in the module of its walk -/

theorem wk4_ok : leavesOk (run code jt cuts4 (c4).i (c4).S) (leafS4Ok 0 (c4)) = true := by
  decide +kernel

theorem wkF1_ok : leavesOk (run code jt cuts4 (cF1).i (cF1).S) (leafS4Ok 0 (cF1)) = true := by
  decide +kernel

theorem wkF2_ok : leavesOk (run code jt cuts4 (cF2).i (cF2).S) (leafS4Ok 0 (cF2)) = true := by
  decide +kernel

end

end ProverAsm.Layout.X64.Build
