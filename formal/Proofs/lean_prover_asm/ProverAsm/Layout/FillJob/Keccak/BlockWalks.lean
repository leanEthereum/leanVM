module

public import ProverAsm.Layout.FillJob.Keccak.RowCuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.FillJob.Keccak.RowCuts

/-!
# `KECCAK`'s block closure: the walks between its cuts (`Layout.FillJob.Keccak.BlockCuts`)

One walk from each cut before the rows' (`Keccak.RowWalks*`) but `cP`, the 4-way Keccak-f loop's head, which
`Keccak.loop_ok.permute_spec` runs, and `cG 32` and `cGr 8`, which no run reaches: `cL 31`'s leaf back to the
gather's head needs R9, `10000(%rsp)` after row 31, to differ from the rows' end `3600 + 200 n` (ghost 1125, `n ≤ 32`
the block's rows), and `cA 7`'s to the groups' head a ninth group of four states. Each ends at cuts, at the calls of `memset`, `memcpy` (through the GOT) and
`keccak_f`, or at the calls of `panic_bounds_check` (a lane's index out of the input lanes).

Then each leaf at a cut, an edge (`edgeOk2`), checked here with the walks' states (`edge_A_B_j`, `j` the leaf's
state), under the ghosts `kσ` gives.

The gather's walks (`cG j`, `cL j`) and their checks (`GOk`, `LOk`) are in `Keccak.BlockWalksG0` to `G3` and
`Keccak.BlockWalksL0` to `L3`, eight rows a module; those of the copy, the groups and `keccak_f`'s loop (`cC1`,
`cGr q`, `cM1 q`, `cA q`, `cR`, `cK`, `cKr`) with their edges in `Keccak.BlockWalksK`.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.FillJob.Block (pOf svKeep svIs)

set_option Elab.async false

@[expose] public section

sym_walk w0 := run code jt cuts c0.i c0.S
sym_walk wM0 := run code jt cuts cM0.i cM0.S

/-! ## The edges: each leaf at a cut, under the ghosts `kσ` gives (`Keccak.RowCuts`) -/

theorem edge_c0_cE_0 : edgeOk2 (kσ c0 cE w0.S0) c0 cE (pOf edgeCap c0 cE) w0.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cM0_cE_0 : edgeOk2 (kσ cM0 cE wM0.S0) cM0 cE (pOf edgeCap cM0 cE) wM0.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cM0_cG0_1 : edgeOk2 (kσ cM0 (cG 0) wM0.S1) cM0 (cG 0) (pOf edgeCap cM0 (cG 0)) wM0.S1 dirtyAll = true := by
  decide +kernel


/-! ## The calls: each call leaf's edge to the cut after it (`callOk2`)

`memset` of the block's lanes (`c0`, its second leaf, to `cM0`, no results: `cM0` names only callee-saved
registers), `memcpy` of the lanes to the states (`cL j` to `cC1`), `memset` of the 4-way lanes (`cGr q` to `cM1 q`),
`keccak_f` (`cK` to `cKr`); the last three with the caller-saved registers results (`cRes`), each callee's writes
in the frame within `clim`. -/

/-- The caller-saved registers, each its ghost. -/
def cRes : List (Reg64 × Nat) :=
  [Reg64.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11].map fun r => (r, 100 + r.idx)

/-- A call edge's ghosts. -/
def cσ (res : List (Reg64 × Nat)) (A B : Cut2) (S : SState) : List (Nat × Sym) :=
  ProverAsm.Layout.FillJob.Block.mkσ edgeCap (res.map (·.2)) A B S

theorem call_c0_cM0 : callOk2 (cσ [] c0 cM0 w0.S1) [] [] c0 cM0 (pOf edgeCap c0 cM0) w0.S1 dirtyAll
    [(0, 3600, 10000)] [] = true := by
  decide +kernel

/-! ## The leaves' facts the steps use, checked here with the walks' states -/

/-- The ghosts every edge keeps: the frame's base and the start's (`Keccak.keepG`). -/
def keepL : List Nat :=
  [17, 18, 19, 20, 21, 22, 23, 30, 31, 40, 41, 42, 43, 44, 45, 46, 47, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209,
    210, 211, 1003, 1039, 1041, 1080, 1081, 1082, 1083, 1119, 1120, 1121, 1122]

/-- The block's rows, as the start computes them: `min (nRows - 32 t) R14`. -/
def nS : Sym :=
  .ite (.not (.cmp .ult .W64 (.bin .sub .W64 (.var 101) (.var 115)) (.var 114))) (.var 114)
    (.bin .sub .W64 (.var 101) (.var 115))

theorem leaf_c0_0 :
    svKeep (kσ c0 cE w0.S0) (keepL ++ [103, 105, 112, 113, 114]) = true ∧ w0.S0.mem = [] := by
  decide +kernel

theorem leaf_c0_1 :
    svKeep (cσ [] c0 cM0 w0.S1) keepL = true ∧
    svIs (cσ [] c0 cM0 w0.S1) [(1006, nS), (1007, .var 112), (1040, .var 103), (1043, .var 114), (1117, .var 101)] = true ∧
    w0.S1.reg .rdi = some (.ptr 0 3600) ∧ w0.S1.reg .rsi = some (.lit 0) ∧ w0.S1.reg .rdx = some (.lit 6400) ∧
    w0.S1.reg .rsp = some (.ptr 0 0) ∧ writesWithin w0.S1 [(0, 0, 16400)] = true := by
  decide +kernel


/-- The gather's words the edge `cM0`→`cG 0` computes: the lanes' length, `8 h`, the lane offsets (`laneIxG`), lane
0's count past `32 t`, the addresses of lanes 0 and 1 of row `32 t`, `16 h`, the rows' end. -/
def cM0sv : List (Nat × Sym) := [
  (104, .var 41),
  (115, .bin .mul .W64 (.var 47) (.lit 8)),
  (1092, .bin .add .W64 (.var 47) (.var 1003)),
  (1088, .bin .add .W64 (.var 1003) (.bin .mul .W64 (.var 47) (.lit 2))),
  (1084, .bin .add .W64 (.var 1003) (.bin .add .W64 (.var 47) (.bin .mul .W64 (.var 47) (.lit 2)))),
  (1104, .bin .add .W64 (.var 1003) (.bin .mul .W64 (.var 47) (.lit 4))),
  (1108, .bin .add .W64 (.var 1003) (.bin .add .W64 (.var 47) (.bin .mul .W64 (.var 47) (.lit 4)))),
  (1156, .bin .add .W64 (.var 1003) (.bin .mul .W64 (.bin .add .W64 (.var 47) (.bin .mul .W64 (.var 47) (.lit 2))) (.lit 2))),
  (1140, .bin .sub .W64 (.bin .add .W64 (.var 1003) (.bin .mul .W64 (.var 47) (.lit 8))) (.var 47)),
  (1152, .bin .add .W64 (.var 1003) (.bin .mul .W64 (.var 47) (.lit 8))),
  (1148, .bin .add .W64 (.var 1003) (.bin .add .W64 (.var 47) (.bin .mul .W64 (.var 47) (.lit 8)))),
  (1144, .bin .add .W64 (.var 1003) (.bin .mul .W64 (.bin .add .W64 (.var 47) (.bin .mul .W64 (.var 47) (.lit 4))) (.lit 2))),
  (1139, .bin .add .W64 (.bin .add .W64 (.var 47) (.var 1003)) (.bin .mul .W64 (.bin .add .W64 (.var 47) (.bin .mul .W64 (.var 47) (.lit 4))) (.lit 2))),
  (1138, .bin .add .W64 (.var 1003) (.bin .mul .W64 (.bin .add .W64 (.var 47) (.bin .mul .W64 (.var 47) (.lit 2))) (.lit 4))),
  (1137, .bin .add .W64 (.bin .add .W64 (.var 47) (.var 1003)) (.bin .mul .W64 (.bin .add .W64 (.var 47) (.bin .mul .W64 (.var 47) (.lit 2))) (.lit 4))),
  (1136, .bin .add .W64 (.var 1003) (.bin .sub .W64 (.bin .shl .W64 (.var 47) (.lit 4)) (.bin .add .W64 (.var 47) (.var 47)))),
  (1135, .bin .add .W64 (.var 1003) (.bin .add .W64 (.bin .add .W64 (.var 47) (.bin .mul .W64 (.var 47) (.lit 4))) (.bin .mul .W64 (.bin .add .W64 (.var 47) (.bin .mul .W64 (.var 47) (.lit 4))) (.lit 2)))),
  (1134, .bin .add .W64 (.var 1003) (.bin .shl .W64 (.var 47) (.lit 4))),
  (1133, .bin .add .W64 (.bin .add .W64 (.var 47) (.var 1003)) (.bin .shl .W64 (.var 47) (.lit 4))),
  (1132, .bin .add .W64 (.var 1003) (.bin .mul .W64 (.bin .add .W64 (.var 47) (.bin .mul .W64 (.var 47) (.lit 8))) (.lit 2))),
  (1131, .bin .add .W64 (.bin .add .W64 (.var 47) (.var 1003)) (.bin .mul .W64 (.bin .add .W64 (.var 47) (.bin .mul .W64 (.var 47) (.lit 8))) (.lit 2))),
  (1130, .bin .add .W64 (.var 1003) (.bin .mul .W64 (.bin .add .W64 (.var 47) (.bin .mul .W64 (.var 47) (.lit 4))) (.lit 4))),
  (1129, .bin .add .W64 (.bin .add .W64 (.var 47) (.var 1003)) (.bin .mul .W64 (.bin .add .W64 (.var 47) (.bin .mul .W64 (.var 47) (.lit 4))) (.lit 4))),
  (1128, .bin .add .W64 (.var 1003) (.bin .add .W64 (.bin .add .W64 (.var 47) (.var 47)) (.bin .mul .W64 (.bin .add .W64 (.var 47) (.bin .mul .W64 (.var 47) (.lit 4))) (.lit 4)))),
  (1127, .bin .sub .W64 (.bin .add .W64 (.var 1003) (.bin .mul .W64 (.bin .add .W64 (.var 47) (.bin .mul .W64 (.var 47) (.lit 2))) (.lit 8))) (.var 47)),
  (1126, .bin .add .W64 (.var 1003) (.bin .mul .W64 (.bin .add .W64 (.var 47) (.bin .mul .W64 (.var 47) (.lit 2))) (.lit 8))),
  (1096, .ite (.cmp .ult .W64 (.var 41) (.var 1003)) (.lit 0) (.bin .sub .W64 (.var 41) (.var 1003))),
  (1123, .bin .add .W64 (.var 40) (.bin .mul .W64 (.bin .add .W64 (.var 47) (.var 1003)) (.lit 8))),
  (1124, .bin .add .W64 (.var 1041) (.var 40)),
  (1042, .bin .shl .W64 (.var 47) (.lit 4)),
  (1125, .bin .add .W64 (.lit 3592) (.bin .add .W64 (.ptr 0 8) (.bin .mul .W64 (.var 1006) (.lit 200))))]

theorem leaf_cM0_1 :
    svKeep (kσ cM0 (cG 0) wM0.S1) (keepL ++ [1006, 1007, 1040, 1043, 1117]) = true ∧
    svIs (kσ cM0 (cG 0) wM0.S1) cM0sv = true ∧ writesWithin wM0.S1 [(0, 0, 3600)] = true := by
  decide +kernel


/-! ## The gather's head: its bounds checks and its edge to the loads

Each leaf of `cG j`'s walk is a failed bounds check (a call of `panic_bounds_check`, 2704) under one of
`panicConds j`, which the gather's words refute (`Keccak.StepsGather`), or the edge to `cL j` with the 25 lanes'
addresses `laneKey j l` (regions 21 to 45, new: `pOf` is 21). -/

/-- A failed bounds check of row `j`: lane 0's count past `32 t` (ghost 1096) is `j`, or lane `c`'s index `x + j`
(`x` the ghost of its offset, `laneIxG`) at least the lanes' length (ghost 104). -/
def panicConds (j : Nat) : List SBool :=
  .cmp .eq .W64 (.var 1096) (.lit j) :: laneIxG.flatMap fun q =>
    [.not (.cmp .ult .W64 (.bin .add .W64 (.var q.1) (.lit j)) (.var 104)),
      .not (.cmp .ult .W64 (.bin .add .W64 (.lit j) (.var q.1)) (.var 104)),
      .not (.cmp .ult .W64 (.var q.1) (.var 104))]

/-- The ghosts the gather keeps: `keepL`, `PostW`'s, its words (`GatherW`). -/
def gatherKeep : List Nat :=
  keepL ++ [1006, 1007, 1040, 1043, 1117, 104, 1096, 1123, 1124, 1042, 115, 1125] ++ laneIxG.map (·.1)

/-- **`cG j`'s leaves**: each a failed bounds check, or the edge to `cL j`. -/
def GOk (j : Nat) (lv : List Leaf) : Bool :=
  lv.all fun lf =>
    (lf.stop == .at 2704 && lf.conds.any fun p => p.2 && decide (p.1 ∈ panicConds j)) ||
    (lf.stop == .at 288 &&
      edgeOk2 (kσ (cG j) (cL j) lf.S) (cG j) (cL j) (pOf edgeCap (cG j) (cL j)) lf.S dirtyAll &&
      svKeep (kσ (cG j) (cL j) lf.S) gatherKeep &&
      svIs (kσ (cG j) (cL j) lf.S) ((List.range 25).map fun l => (60 + l, laneKey j l)) &&
      writesWithin lf.S [(0, 0, 3600)] && decide (pOf edgeCap (cG j) (cL j) = 21))


/-! ## The gather's loads: the row's lanes stored, to the next row or to the copy -/

/-- Row `j`'s 25 lanes stored at `3592 + 200 j` (region 0's `3600 + 200 j`), lane `l` the word loaded from region
`21 + l`. -/
def rowWs (j : Nat) (S : SState) : Bool :=
  (List.range 25).all fun l => (List.range 8).all fun u =>
    findWrite 0 (3600 + 200 * j + 8 * l + u) S.mem == some (.load (21 + l) 0 8, u)

/-- The loads' test: R9 past row `j` is not the rows' end. -/
def lastCond (j : Nat) : SBool := .not (.cmp .eq .W64 (.ptr 0 (3800 + 200 * j)) (.var 1125))

/-- **`cL j`'s leaves**: to `cG (j + 1)` (none from row 31), or `memcpy` of the lanes to the states and `cC1`. Each
writes the row's lanes and the loads' spill slots (`72` to `816` of region 0), the call leaf also its return
address. -/
def LOk (j : Nat) (lv : List Leaf) : Bool :=
  lv.all fun lf =>
    (lf.stop == .at 189 && lf.conds.contains (lastCond j, true) &&
      (decide (j = 31) ||
        edgeOk2 (kσ (cL j) (cG (j + 1)) lf.S) (cL j) (cG (j + 1)) (pOf edgeCap (cL j) (cG (j + 1))) lf.S dirtyAll &&
        svKeep (kσ (cL j) (cG (j + 1)) lf.S) gatherKeep && rowWs j lf.S &&
        writesWithin lf.S [(0, 72, 816), (0, 3600 + 200 * j, 3800 + 200 * j)] &&
        writesWithin lf.S [(0, 0, 51496)])) ||
    (lf.stop == .callAt (.load 6 0 8) 405 && lf.conds.contains (lastCond j, false) &&
      callOk2 (cσ cRes (cL j) cC1 lf.S) cRes [] (cL j) cC1 (pOf edgeCap (cL j) cC1) lf.S dirtyAll [(0, 10000, 16400)] [] &&
      decide (cC1.rs.length ≤ pOf edgeCap (cL j) cC1) &&
      svKeep (cσ cRes (cL j) cC1 lf.S) (keepL ++ [1006, 1007, 1040, 1043, 1117]) && rowWs j lf.S &&
      lf.S.reg .rdi == some (.ptr 0 10000) && lf.S.reg .rsi == some (.ptr 0 3600) &&
      lf.S.reg .rdx == some (.lit 6400) && lf.S.reg .rsp == some (.ptr 0 0) &&
      writesWithin lf.S [(0, 0, 8), (0, 72, 816), (0, 3600 + 200 * j, 3800 + 200 * j)] && writesWithin lf.S [(0, 0, 51496)])


end

end ProverAsm.Layout.FillJob.Keccak
