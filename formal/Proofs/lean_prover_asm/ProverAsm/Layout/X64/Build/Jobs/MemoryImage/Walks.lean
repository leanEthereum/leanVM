module

public import ProverAsm.Layout.X64.Build.Jobs.MemoryImage.Cuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import ProverAsm.Layout.X64.Build.Jobs.MemoryImage.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Witness.Closure5Closure2

/-!
# The memory image's closure: the walks between its cuts

Each walk from a cut (`ProverAsm.Layout.X64.Build.Jobs.MemoryImage.Cuts`) to the next cuts, the calls of
`memcpy` and the stop calls (`panic_bounds_check`), checked by the kernel. The walks run on the
closure's jump table written as a literal (`jt`), so no check searches the code for a label.
-/

namespace ProverAsm.Layout.X64.Build.Jobs.MemoryImage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.Closure5Closure2
open ProverAsm.Statement.Build.X64 (unwrittenCellLabel)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- The closure's jump table (`jumpTable code`): each branch's directive and its target's. -/
def jt : List (Nat × Nat) :=
  [(10, 519), (36, 50), (49, 519), (60, 67), (64, 38), (65, 71), (70, 38), (81, 113), (112, 38),
    (126, 136), (133, 533), (140, 529), (152, 162), (159, 533), (166, 529), (178, 188), (185, 533),
    (192, 529), (204, 214), (211, 533), (218, 529), (230, 240), (237, 533), (244, 529), (256, 266),
    (263, 533), (270, 529), (282, 292), (289, 533), (296, 529), (308, 317), (314, 533), (321, 529),
    (357, 369), (409, 420), (458, 469), (507, 83), (518, 83), (532, 536)]

/-- The value of the newest write of the leaf `S` that starts at byte `o` of region `r` and overlaps 8 bytes
there. -/
def memAt (S : SState) (r o : Nat) : Option Sym :=
  match firstOverlap r o 8 (S.mem ++ S.known) with
  | some u => if u.off = o then some u.v else none
  | none => none

/-- A leaf's value as a ghost of `B`: a pointer to the start of one of `A`'s regions is that region's base
ghost. -/
def ghostVal (A : Cut2) (v : Sym) : Sym :=
  match v with
  | .ptr r 0 => match A.rs[r]? with
    | some (u, _) => .var u
    | none => v
  | _ => v

/-- The substitution of an edge from `A` by the leaf `S` to `B`. -/
def σOf (A B : Cut2) (S : SState) : List (Nat × Sym) :=
  let reg : List (Nat × Sym) := B.regs.filterMap fun q ↦ match q.2 with
    | .var j => if 18 ≤ j then (S.reg q.1).map fun v ↦ (j, ghostVal A v) else none
    | .ptr r 0 => match B.rs[r]? with
      | some (j, _) => if 18 ≤ j then (S.reg q.1).map fun v ↦ (j, ghostVal A v) else none
      | none => none
    | _ => none
  let word : List (Nat × Sym) := B.words.filterMap fun w ↦ match w.v with
    | .var j => if 18 ≤ j ∧ w.r = 0 then (memAt S 0 w.off).map fun v ↦ (j, v) else none
    | _ => none
  let al : List (Nat × Sym) := B.aliases.filterMap fun q ↦ match B.rs[q.2.1]? with
    | some (j, _) => if 18 ≤ j ∧ q.2.2 = 0 ∧ (A.rs.all (·.1 != j)) then some (j, q.1) else none
    | none => none
  let all := reg ++ word ++ al
  -- The first value of each ghost, none the leaf does not know (`.reg`), none the ghost itself.
  (all.zipIdx.filter fun (q, i) ↦ (all.take i).all (·.1 != q.1)).filterMap fun (q, _) ↦
    match q.2 with
    | .reg _ => none
    | v => if v == .var q.1 then none else some q

/-- The regions `B` inherits from `A` under `σ`: those before the first it cannot map. -/
def pOf (σ : List (Nat × Sym)) (A B : Cut2) : Nat :=
  ((List.range B.rs.length).find? fun r ↦ (rmap σ [] A.toCut B.toCut r).isNone).getD B.rs.length

/-- The leaf's writes, each its own range. -/
def limOf (S : SState) : List (Nat × Nat × Nat) := S.mem.map fun w ↦ (w.r, w.off, w.off + w.n)

theorem writesWithin_limOf (S : SState) : writesWithin S (limOf S) = true := by
  unfold writesWithin limOf
  refine List.all_eq_true.mpr fun w hw ↦ List.any_eq_true.mpr ⟨_, List.mem_map_of_mem hw, ?_⟩
  simp


sym_walk wEntry := run code jt cuts entry.i entry.S
sym_walk w50 := run code jt cuts c50.i c50.S
sym_walk w61 := run code jt cuts c61.i c61.S
sym_walk wLH := run code jt cuts cLH.i cLH.S
sym_walk wL0 := run code jt cuts (cL 0).i (cL 0).S
sym_walk wL1 := run code jt cuts (cL 1).i (cL 1).S
sym_walk wL2 := run code jt cuts (cL 2).i (cL 2).S
sym_walk wL3 := run code jt cuts (cL 3).i (cL 3).S
sym_walk wL4 := run code jt cuts (cL 4).i (cL 4).S
sym_walk wL5 := run code jt cuts (cL 5).i (cL 5).S
sym_walk wL6 := run code jt cuts (cL 6).i (cL 6).S
sym_walk wL7 := run code jt cuts (cL 7).i (cL 7).S
sym_walk wM0 := run code jt cuts (cM 0).i (cM 0).S
sym_walk wM1 := run code jt cuts (cM 1).i (cM 1).S
sym_walk wM2 := run code jt cuts (cM 2).i (cM 2).S
sym_walk wM3 := run code jt cuts (cM 3).i (cM 3).S
sym_walk wM4 := run code jt cuts (cM 4).i (cM 4).S
sym_walk wM5 := run code jt cuts (cM 5).i (cM 5).S
sym_walk wM6 := run code jt cuts (cM 6).i (cM 6).S
sym_walk wM7 := run code jt cuts (cM 7).i (cM 7).S
sym_walk wR1_0 := run code jt cuts (cR1 0).i (cR1 0).S
sym_walk wR1_1 := run code jt cuts (cR1 1).i (cR1 1).S
sym_walk wR1_2 := run code jt cuts (cR1 2).i (cR1 2).S
sym_walk wR1_3 := run code jt cuts (cR1 3).i (cR1 3).S
sym_walk wN0 := run code jt cuts (cN 0).i (cN 0).S
sym_walk wN1 := run code jt cuts (cN 1).i (cN 1).S
sym_walk wN2 := run code jt cuts (cN 2).i (cN 2).S
sym_walk wN3 := run code jt cuts (cN 3).i (cN 3).S
sym_walk wT0 := run code jt cuts (cT 0).i (cT 0).S
sym_walk wT1 := run code jt cuts (cT 1).i (cT 1).S
sym_walk wT2 := run code jt cuts (cT 2).i (cT 2).S
sym_walk wT3 := run code jt cuts (cT 3).i (cT 3).S
sym_walk wR2_0 := run code jt cuts (cR2 0).i (cR2 0).S
sym_walk wR2_1 := run code jt cuts (cR2 1).i (cR2 1).S
sym_walk wR2_2 := run code jt cuts (cR2 2).i (cR2 2).S
sym_walk wR2_3 := run code jt cuts (cR2 3).i (cR2 3).S
sym_walk w38 := run code jt cuts c38.i c38.S
sym_walk w519 := run code jt cuts c519.i c519.S

/-! ## An empty claim

From the entry, with `50` the only cut: the emptiness test `start ≥ stop` (`zc`) to the epilogue
and the return, or to the first block's head. -/

sym_walk wZ := run code jt [50] entry.i entry.S

/-- The emptiness test: `¬ (start < stop)`, RSI and RDX at the entry. -/
def zc : SBool := .not (.cmp .ult .W64 (.var 4) (.var 3))

theorem wZ_leaves : run code jt [50] entry.i entry.S =
    some [⟨[(zc, true)], wZ.S0, .ret (.var 16)⟩, ⟨[(zc, false)], wZ.S1, .at 50⟩] := wZ

theorem wZ_within : writesWithin wZ.S0 [(0, 0, 480)] = true := by decide +kernel

theorem wZ_exit : exitOk 480 entry.toCut wZ.S0 (.var 16) [(0, 0, 480)] = true := by decide +kernel

/-! ## The edges

Each leaf that reaches a cut is an edge to it (`edgeOkF`), under the substitution `σOf A B S`: each ghost
of the target that one of its registers or frame words holds is the leaf's value there, a region's base
ghost the region's base when the leaf points into one of `A`'s, a region new at the edge that the target
reaches through an alias the alias's value. The target inherits `A`'s regions up to `pOf`; the leaf's writes are
`limOf`. -/

theorem e_entry_50 : edgeOkF 18 (σOf entry c50 wEntry.S1) entry c50 (pOf (σOf entry c50 wEntry.S1) entry c50) wEntry.S1
    (limOf wEntry.S1) = true := by decide +kernel

theorem e50_38 : edgeOkF 18 (σOf c50 c38 w50.S0) c50 c38 (pOf (σOf c50 c38 w50.S0) c50 c38) w50.S0
    (limOf w50.S0) = true := by decide +kernel

theorem e50_LH : edgeOkF 18 (σOf c50 cLH w50.S1) c50 cLH (pOf (σOf c50 cLH w50.S1) c50 cLH) w50.S1
    (limOf w50.S1) = true := by decide +kernel

theorem e50_61 : edgeOkF 18 (σOf c50 c61 w50.S2) c50 c61 (pOf (σOf c50 c61 w50.S2) c50 c61) w50.S2
    (limOf w50.S2) = true := by decide +kernel

theorem e61_38 : edgeOkF 18 (σOf c61 c38 w61.S0) c61 c38 (pOf (σOf c61 c38 w61.S0) c61 c38) w61.S0
    (limOf w61.S0) = true := by decide +kernel

theorem e61_LH : edgeOkF 18 (σOf c61 cLH w61.S1) c61 cLH (pOf (σOf c61 cLH w61.S1) c61 cLH) w61.S1
    (limOf w61.S1) = true := by decide +kernel

theorem eLH_L0a : edgeOkF 18 (σOf cLH (cL 0) wLH.S0) cLH (cL 0) (pOf (σOf cLH (cL 0) wLH.S0) cLH (cL 0)) wLH.S0
    (limOf wLH.S0) = true := by decide +kernel

theorem eLH_L0b : edgeOkF 18 (σOf cLH (cL 0) wLH.S2) cLH (cL 0) (pOf (σOf cLH (cL 0) wLH.S2) cLH (cL 0)) wLH.S2
    (limOf wLH.S2) = true := by decide +kernel

theorem eL0_M : edgeOkF 18 (σOf (cL 0) (cM 0) wL0.S1) (cL 0) (cM 0) (pOf (σOf (cL 0) (cM 0) wL0.S1) (cL 0) (cM 0))
    wL0.S1
    (limOf wL0.S1) = true := by decide +kernel

theorem eL1_M : edgeOkF 18 (σOf (cL 1) (cM 1) wL1.S1) (cL 1) (cM 1) (pOf (σOf (cL 1) (cM 1) wL1.S1) (cL 1) (cM 1))
    wL1.S1
    (limOf wL1.S1) = true := by decide +kernel

theorem eL2_M : edgeOkF 18 (σOf (cL 2) (cM 2) wL2.S1) (cL 2) (cM 2) (pOf (σOf (cL 2) (cM 2) wL2.S1) (cL 2) (cM 2))
    wL2.S1
    (limOf wL2.S1) = true := by decide +kernel

theorem eL3_M : edgeOkF 18 (σOf (cL 3) (cM 3) wL3.S1) (cL 3) (cM 3) (pOf (σOf (cL 3) (cM 3) wL3.S1) (cL 3) (cM 3))
    wL3.S1
    (limOf wL3.S1) = true := by decide +kernel

theorem eL4_M : edgeOkF 18 (σOf (cL 4) (cM 4) wL4.S1) (cL 4) (cM 4) (pOf (σOf (cL 4) (cM 4) wL4.S1) (cL 4) (cM 4))
    wL4.S1
    (limOf wL4.S1) = true := by decide +kernel

theorem eL5_M : edgeOkF 18 (σOf (cL 5) (cM 5) wL5.S1) (cL 5) (cM 5) (pOf (σOf (cL 5) (cM 5) wL5.S1) (cL 5) (cM 5))
    wL5.S1
    (limOf wL5.S1) = true := by decide +kernel

theorem eL6_M : edgeOkF 18 (σOf (cL 6) (cM 6) wL6.S1) (cL 6) (cM 6) (pOf (σOf (cL 6) (cM 6) wL6.S1) (cL 6) (cM 6))
    wL6.S1
    (limOf wL6.S1) = true := by decide +kernel

theorem eL7_M : edgeOkF 18 (σOf (cL 7) (cM 7) wL7.S1) (cL 7) (cM 7) (pOf (σOf (cL 7) (cM 7) wL7.S1) (cL 7) (cM 7))
    wL7.S1
    (limOf wL7.S1) = true := by decide +kernel

theorem eM0_La : edgeOkF 18 (σOf (cM 0) (cL 1) wM0.S0) (cM 0) (cL 1) (pOf (σOf (cM 0) (cL 1) wM0.S0) (cM 0) (cL 1))
    wM0.S0
    (limOf wM0.S0) = true := by decide +kernel

theorem eM0_Lb : edgeOkF 18 (σOf (cM 0) (cL 1) wM0.S2) (cM 0) (cL 1) (pOf (σOf (cM 0) (cL 1) wM0.S2) (cM 0) (cL 1))
    wM0.S2
    (limOf wM0.S2) = true := by decide +kernel

theorem eM1_La : edgeOkF 18 (σOf (cM 1) (cL 2) wM1.S0) (cM 1) (cL 2) (pOf (σOf (cM 1) (cL 2) wM1.S0) (cM 1) (cL 2))
    wM1.S0
    (limOf wM1.S0) = true := by decide +kernel

theorem eM1_Lb : edgeOkF 18 (σOf (cM 1) (cL 2) wM1.S2) (cM 1) (cL 2) (pOf (σOf (cM 1) (cL 2) wM1.S2) (cM 1) (cL 2))
    wM1.S2
    (limOf wM1.S2) = true := by decide +kernel

theorem eM2_La : edgeOkF 18 (σOf (cM 2) (cL 3) wM2.S0) (cM 2) (cL 3) (pOf (σOf (cM 2) (cL 3) wM2.S0) (cM 2) (cL 3))
    wM2.S0
    (limOf wM2.S0) = true := by decide +kernel

theorem eM2_Lb : edgeOkF 18 (σOf (cM 2) (cL 3) wM2.S2) (cM 2) (cL 3) (pOf (σOf (cM 2) (cL 3) wM2.S2) (cM 2) (cL 3))
    wM2.S2
    (limOf wM2.S2) = true := by decide +kernel

theorem eM3_La : edgeOkF 18 (σOf (cM 3) (cL 4) wM3.S0) (cM 3) (cL 4) (pOf (σOf (cM 3) (cL 4) wM3.S0) (cM 3) (cL 4))
    wM3.S0
    (limOf wM3.S0) = true := by decide +kernel

theorem eM3_Lb : edgeOkF 18 (σOf (cM 3) (cL 4) wM3.S2) (cM 3) (cL 4) (pOf (σOf (cM 3) (cL 4) wM3.S2) (cM 3) (cL 4))
    wM3.S2
    (limOf wM3.S2) = true := by decide +kernel

theorem eM4_La : edgeOkF 18 (σOf (cM 4) (cL 5) wM4.S0) (cM 4) (cL 5) (pOf (σOf (cM 4) (cL 5) wM4.S0) (cM 4) (cL 5))
    wM4.S0
    (limOf wM4.S0) = true := by decide +kernel

theorem eM4_Lb : edgeOkF 18 (σOf (cM 4) (cL 5) wM4.S2) (cM 4) (cL 5) (pOf (σOf (cM 4) (cL 5) wM4.S2) (cM 4) (cL 5))
    wM4.S2
    (limOf wM4.S2) = true := by decide +kernel

theorem eM5_La : edgeOkF 18 (σOf (cM 5) (cL 6) wM5.S0) (cM 5) (cL 6) (pOf (σOf (cM 5) (cL 6) wM5.S0) (cM 5) (cL 6))
    wM5.S0
    (limOf wM5.S0) = true := by decide +kernel

theorem eM5_Lb : edgeOkF 18 (σOf (cM 5) (cL 6) wM5.S2) (cM 5) (cL 6) (pOf (σOf (cM 5) (cL 6) wM5.S2) (cM 5) (cL 6))
    wM5.S2
    (limOf wM5.S2) = true := by decide +kernel

theorem eM6_La : edgeOkF 18 (σOf (cM 6) (cL 7) wM6.S0) (cM 6) (cL 7) (pOf (σOf (cM 6) (cL 7) wM6.S0) (cM 6) (cL 7))
    wM6.S0
    (limOf wM6.S0) = true := by decide +kernel

theorem eM6_Lb : edgeOkF 18 (σOf (cM 6) (cL 7) wM6.S2) (cM 6) (cL 7) (pOf (σOf (cM 6) (cL 7) wM6.S2) (cM 6) (cL 7))
    wM6.S2
    (limOf wM6.S2) = true := by decide +kernel

theorem eR1_0_T : edgeOkF 18 (σOf (cR1 0) (cT 0) wR1_0.S0) (cR1 0) (cT 0) (pOf (σOf (cR1 0) (cT 0) wR1_0.S0) (cR1 0)
    (cT 0)) wR1_0.S0
    (limOf wR1_0.S0) = true := by decide +kernel

theorem eR1_0_N : edgeOkF 18 (σOf (cR1 0) (cN 0) wR1_0.S1) (cR1 0) (cN 0) (pOf (σOf (cR1 0) (cN 0) wR1_0.S1) (cR1 0)
    (cN 0)) wR1_0.S1
    (limOf wR1_0.S1) = true := by decide +kernel

theorem eN0_T : edgeOkF 18 (σOf (cN 0) (cT 0) wN0.S0) (cN 0) (cT 0) (pOf (σOf (cN 0) (cT 0) wN0.S0) (cN 0) (cT 0))
    wN0.S0
    (limOf wN0.S0) = true := by decide +kernel

theorem eR1_1_T : edgeOkF 18 (σOf (cR1 1) (cT 1) wR1_1.S0) (cR1 1) (cT 1) (pOf (σOf (cR1 1) (cT 1) wR1_1.S0) (cR1 1)
    (cT 1)) wR1_1.S0
    (limOf wR1_1.S0) = true := by decide +kernel

theorem eR1_1_N : edgeOkF 18 (σOf (cR1 1) (cN 1) wR1_1.S1) (cR1 1) (cN 1) (pOf (σOf (cR1 1) (cN 1) wR1_1.S1) (cR1 1)
    (cN 1)) wR1_1.S1
    (limOf wR1_1.S1) = true := by decide +kernel

theorem eN1_T : edgeOkF 18 (σOf (cN 1) (cT 1) wN1.S0) (cN 1) (cT 1) (pOf (σOf (cN 1) (cT 1) wN1.S0) (cN 1) (cT 1))
    wN1.S0
    (limOf wN1.S0) = true := by decide +kernel

theorem eR1_2_T : edgeOkF 18 (σOf (cR1 2) (cT 2) wR1_2.S0) (cR1 2) (cT 2) (pOf (σOf (cR1 2) (cT 2) wR1_2.S0) (cR1 2)
    (cT 2)) wR1_2.S0
    (limOf wR1_2.S0) = true := by decide +kernel

theorem eR1_2_N : edgeOkF 18 (σOf (cR1 2) (cN 2) wR1_2.S1) (cR1 2) (cN 2) (pOf (σOf (cR1 2) (cN 2) wR1_2.S1) (cR1 2)
    (cN 2)) wR1_2.S1
    (limOf wR1_2.S1) = true := by decide +kernel

theorem eN2_T : edgeOkF 18 (σOf (cN 2) (cT 2) wN2.S0) (cN 2) (cT 2) (pOf (σOf (cN 2) (cT 2) wN2.S0) (cN 2) (cT 2))
    wN2.S0
    (limOf wN2.S0) = true := by decide +kernel

theorem eR1_3_T : edgeOkF 18 (σOf (cR1 3) (cT 3) wR1_3.S0) (cR1 3) (cT 3) (pOf (σOf (cR1 3) (cT 3) wR1_3.S0) (cR1 3)
    (cT 3)) wR1_3.S0
    (limOf wR1_3.S0) = true := by decide +kernel

theorem eR1_3_N : edgeOkF 18 (σOf (cR1 3) (cN 3) wR1_3.S1) (cR1 3) (cN 3) (pOf (σOf (cR1 3) (cN 3) wR1_3.S1) (cR1 3)
    (cN 3)) wR1_3.S1
    (limOf wR1_3.S1) = true := by decide +kernel

theorem eN3_T : edgeOkF 18 (σOf (cN 3) (cT 3) wN3.S0) (cN 3) (cT 3) (pOf (σOf (cN 3) (cT 3) wN3.S0) (cN 3) (cT 3))
    wN3.S0
    (limOf wN3.S0) = true := by decide +kernel

theorem eR2_3_38 : edgeOkF 18 (σOf (cR2 3) c38 wR2_3.S0) (cR2 3) c38 (pOf (σOf (cR2 3) c38 wR2_3.S0) (cR2 3) c38)
    wR2_3.S0
    (limOf wR2_3.S0) = true := by decide +kernel

theorem eR2_3_LH : edgeOkF 18 (σOf (cR2 3) cLH wR2_3.S0) (cR2 3) cLH (pOf (σOf (cR2 3) cLH wR2_3.S0) (cR2 3) cLH)
    wR2_3.S0
    (limOf wR2_3.S0) = true := by decide +kernel

theorem e38_519 : edgeOkF 18 (σOf c38 c519 w38.S0) c38 c519 (pOf (σOf c38 c519 w38.S0) c38 c519) w38.S0
    (limOf w38.S0) = true := by decide +kernel

theorem e38_50 : edgeOkF 18 (σOf c38 c50 w38.S0) c38 c50 (pOf (σOf c38 c50 w38.S0) c38 c50) w38.S0
    (limOf w38.S0) = true := by decide +kernel

/-! The calls of `memcpy`: from `cM 7` and each `cT c` directly, from `cR2 c` through RBX (`44`), which
holds `memcpy`'s address. -/

theorem cM7_R1 : callOk2 (σOf (cM 7) (cR1 0) wM7.S0) [] [] (cM 7) (cR1 0) (pOf (σOf (cM 7) (cR1 0) wM7.S0) (cM 7)
    (cR1 0)) wM7.S0
    (limOf wM7.S0) [] [] = true := by decide +kernel

theorem cT0_R2 : callOk2 (σOf (cT 0) (cR2 0) wT0.S0) [] [] (cT 0) (cR2 0) (pOf (σOf (cT 0) (cR2 0) wT0.S0) (cT 0)
    (cR2 0)) wT0.S0
    (limOf wT0.S0) [] [] = true := by decide +kernel

theorem cT1_R2 : callOk2 (σOf (cT 1) (cR2 1) wT1.S0) [] [] (cT 1) (cR2 1) (pOf (σOf (cT 1) (cR2 1) wT1.S0) (cT 1)
    (cR2 1)) wT1.S0
    (limOf wT1.S0) [] [] = true := by decide +kernel

theorem cT2_R2 : callOk2 (σOf (cT 2) (cR2 2) wT2.S0) [] [] (cT 2) (cR2 2) (pOf (σOf (cT 2) (cR2 2) wT2.S0) (cT 2)
    (cR2 2)) wT2.S0
    (limOf wT2.S0) [] [] = true := by decide +kernel

theorem cT3_R2 : callOk2 (σOf (cT 3) (cR2 3) wT3.S0) [] [] (cT 3) (cR2 3) (pOf (σOf (cT 3) (cR2 3) wT3.S0) (cT 3)
    (cR2 3)) wT3.S0
    (limOf wT3.S0) [] [] = true := by decide +kernel

theorem cR2_0_R1 : callOk2 (σOf (cR2 0) (cR1 1) wR2_0.S0) [] [] (cR2 0) (cR1 1) (pOf (σOf (cR2 0) (cR1 1) wR2_0.S0)
    (cR2 0) (cR1 1)) wR2_0.S0
    (limOf wR2_0.S0) [] [] = true := by decide +kernel

theorem cR2_1_R1 : callOk2 (σOf (cR2 1) (cR1 2) wR2_1.S0) [] [] (cR2 1) (cR1 2) (pOf (σOf (cR2 1) (cR1 2) wR2_1.S0)
    (cR2 1) (cR1 2)) wR2_1.S0
    (limOf wR2_1.S0) [] [] = true := by decide +kernel

theorem cR2_2_R1 : callOk2 (σOf (cR2 2) (cR1 3) wR2_2.S0) [] [] (cR2 2) (cR1 3) (pOf (σOf (cR2 2) (cR1 3) wR2_2.S0)
    (cR2 2) (cR1 3)) wR2_2.S0
    (limOf wR2_2.S0) [] [] = true := by decide +kernel


/-! ## The edges as literals

Each edge's substitution (`σOf`), the regions it inherits (`pOf`) and its frame (`covered`), as the
proofs of the steps use them. The substitutions of the cells' edges are functions of the cell. -/

/-- The page log's mask, `pageLog & 63`. -/
def plMask : Sym := .bin .and .W32 (.un (.zext .W8) .W32 (.load 4 0 1)) (.lit 63)

/-- Cell `j`'s index from the line's RBX (`39`, `1024·t + 8·L + 7`). -/
def cellIdx (j : Nat) : Sym := if j = 7 then .var 39 else .bin .add .W64 (.var 39) (.lit (2 ^ 64 - 7 + j))

/-- Cell `j`'s address in the line's page (`29`). -/
def cellSym (j : Nat) : Sym :=
  .bin .add .W64 (.var 29) (.bin .shl .W64 (.bin .bzhi .W64 (cellIdx j) plMask) (.lit 5))

/-- `gpow`'s word of the cell's count, the count read from the cell. -/
def gwSym : Sym := .bin .add .W64 (.load 8 8 8) (.bin .mul .W64 (.load 9 24 4) (.lit 8))

/-- Block `t`'s index of its page, `1024 t >> pageLog`. -/
def pidxSym : Sym := .bin .shr .W64 (.bin .shl .W64 (.var 28) (.lit 10)) (.un (.zext .W8) .W32 (.load 4 0 1))

def σE50 : List (Nat × Sym) :=
  [(28, .var 4), (30, .bin .sub .W64 (.ptr 0 168) (.bin .shl .W64 (.var 4) (.lit 13))), (22, .load 1 16 8),
      (23, .load 1 24 8), (31, .bin .or .W64 (.bin .shl .W64 (.var 4) (.lit 10)) (.lit 7)),
          (32, .bin .add .W64 (.bin .shl .W64 (.var 4) (.lit 13)) (.lit 64)),
              (33, .bin .add .W64 (.bin .shl .W64 (.var 4) (.lit 13)) (.lit 63)),
                  (34, .bin .shl .W64 (.var 4) (.lit 13)), (35, .un .neg .W64 (.bin .shl .W64 (.var 4) (.lit 13))),
                      (21, .load 1 8 8), (24, .load 1 0 8)]

def σ50LH : List (Nat × Sym) := [(39, .var 31), (40, .lit 0), (29, .lit 0), (36, .var 34), (37, .var 33), (38, .var 32),
    (25, .load 5 8 8)]

def σ50_61 : List (Nat × Sym) :=
  [(41, pidxSym), (42, .bin .shl .W64 (.var 28) (.lit 10)),
    (26, .bin .add .W64 (.load 7 8 8) (.bin .mul .W64 pidxSym (.lit 8)))]

def σ61LH : List (Nat × Sym) := [(39, .var 31), (40, .lit 0), (29, .load 8 0 8), (36, .var 34), (37, .var 33),
    (38, .var 32), (25, .load 5 8 8)]

def σLM : List (Nat × Sym) := [(41, .load 9 24 4), (27, gwSym)]

/-- The buffer's word of a cell's column `c`, as the walk loads it: limb `c` of the cell (region `9`),
or `gpow`'s word of its count (region `10`). -/
def bufSym (c : Nat) : Sym := [Sym.load 9 0 8, .load 9 8 8, .load 9 16 8, .load 10 0 8].getD c (.lit 0)

/-- From cell `j`'s check to cell `j + 1`, at the address `v`: the buffer's words of cell `j`. -/
def σMx (v : Sym) (j : Nat) : List (Nat × Sym) :=
  [(26, v), (50 + j, .load 9 0 8), (58 + j, .load 9 8 8), (66 + j, .load 9 16 8), (74 + j, .load 10 0 8)]

/-- From cell `j`'s check to cell `j + 1`, an unwritten page (`a`) or the page (`b`). -/
def σMLa (j : Nat) : List (Nat × Sym) := σMx (.label unwrittenCellLabel) j

def σMLb (j : Nat) : List (Nat × Sym) := σMx (cellSym (j + 1)) j

def σM7 : List (Nat × Sym) :=
  [(44, .load 6 0 8), (45, .bin .sub .W64 (.bin .add .W64 (.bin .add .W64 (.var 40) (.var 35))
      (.bin .and .W64 (.bin .add .W64 (.load 6 0 8) (.var 37)) (.lit 18446744073709551552))) (.load 6 0 8)),
          (46, .bin .add .W64 (.lit 64) (.bin .sub .W64 (.bin .add .W64 (.load 6 0 8) (.var 36))
              (.bin .and .W64 (.bin .add .W64 (.load 6 0 8) (.var 37)) (.lit 18446744073709551552)))),
                  (47, .bin .add .W64 (.load 6 0 8) (.var 36)), (48, .un .neg .W64 (.load 6 0 8)),
                      (49, .bin .and .W64 (.bin .add .W64 (.load 6 0 8) (.var 37)) (.lit 18446744073709551552)),
                          (57, .load 9 0 8), (65, .load 9 8 8), (73, .load 9 16 8), (81, .load 10 0 8),
                              (43, .bin .add .W64 (.var 40) (.var 35))]

def σR1N0 : List (Nat × Sym) :=
    [(26, .bin .add .W64 (.var 45) (.var 47)), (42, .bin .add .W64 (.var 49) (.bin .add .W64 (.var 30) (.var 48))),
    (41, .var 40)]

/-- Column `c ≥ 1`'s first `memcpy` to its non-temporal copy. -/
def σR1N : List (Nat × Sym) :=
    [(26, .bin .add .W64 (.var 48) (.var 47)), (42, .bin .add .W64 (.var 30) (.bin .sub .W64 (.var 49) (.var 44))),
    (41, .var 40)]

def σT0 : List (Nat × Sym) :=
  [(44, .label "memcpy"), (45, .var 43), (46, .bin .and .W32 (.var 46) (.lit 63)),
      (47, .bin .add .W64 (.bin .sub .W64
          (.bin .add .W64 (.bin .add .W64 (.var 49) (.bin .and .W32 (.bin .sub .W32 (.bin .add .W32 (.var 44) (.var 38))
              (.var 49)) (.lit 64))) (.var 43)) (.var 44)) (.var 47)),
                  (48, .bin .add .W64 (.bin .add .W64 (.var 49)
                      (.bin .and .W32 (.bin .sub .W32 (.bin .add .W32 (.var 44) (.var 38)) (.var 49)) (.lit 64)))
                          (.bin .add .W64 (.var 40) (.bin .add .W64 (.var 30) (.var 48))))]

/-- Columns `1` and `2`'s tails. -/
def σT12 : List (Nat × Sym) :=
  [(45, .label "memcpy"), (46, .bin .and .W32 (.var 46) (.lit 63)), (47, .var 43),
      (48, .bin .add .W64 (.bin .add .W64 (.var 43)
          (.bin .sub .W64 (.bin .add .W64 (.var 49) (.bin .and .W32 (.bin .sub .W32 (.bin .add .W32 (.var 44) (.var 38))
              (.var 49)) (.lit 64))) (.var 44))) (.var 48))]

def σT3 : List (Nat × Sym) :=
  [(46, .bin .and .W32 (.var 46) (.lit 63)), (47, .var 38),
      (48, .bin .add .W64 (.bin .add .W64
          (.bin .sub .W64 (.bin .add .W64 (.var 49)
              (.bin .and .W32 (.bin .sub .W32 (.un .trunc .W32 (.bin .add .W64 (.var 44) (.var 38))) (.var 49))
                  (.lit 64))) (.var 44)) (.var 43)) (.var 48))]

/-- Column `c + 1`'s first `memcpy`, the column's address at `8 (c + 1)` in region `6`, its `h`
from the frame word `56`'s ghost (`45` for column `1`, `47` for the others). -/
def σR2 (c : Nat) : List (Nat × Sym) :=
  let col : Sym := .load 6 (8 * (c + 1)) 8
  let al : Sym := .bin .and .W64 (.bin .add .W64 col (.var 37)) (.lit 18446744073709551552)
  [(44, col), (46, .bin .add .W64 (.lit 64) (.bin .sub .W64 (.bin .add .W64 col (.var 36)) al)),
    (47, .bin .sub .W64 (.bin .add .W64 al (.var (if c = 0 then 45 else 47))) col),
    (48, .bin .add .W64 col (.var 36)), (49, al)]

def σR23LH : List (Nat × Sym) :=
    [(39, .bin .add .W64 (.lit 8) (.var 39)), (40, .bin .add .W64 (.lit 18446744073709551552) (.var 45)),
    (36, .bin .add .W64 (.lit 64) (.var 36)), (37, .bin .add .W64 (.lit 64) (.var 37)),
    (38, .bin .add .W64 (.lit 64) (.var 47))]

def σ3850 : List (Nat × Sym) :=
    [(28, .bin .add .W64 (.var 28) (.lit 1)), (30, .bin .add .W64 (.lit 18446744073709543424) (.var 30)),
    (31, .bin .add .W64 (.lit 1024) (.var 31)), (32, .bin .add .W64 (.lit 8192) (.var 32)),
    (33, .bin .add .W64 (.lit 8192) (.var 33)), (34, .bin .add .W64 (.lit 8192) (.var 34)),
    (35, .bin .add .W64 (.lit 18446744073709543424) (.var 35))]

/-! ## The leaves by cell and column -/

/-- The null-page test (`testq %r11, %r11`). -/
def zc29 : SBool := .cmp .eq .W64 (.bin .and .W64 (.var 29) (.var 29)) (.lit 0)

/-- The page index's bound check of cell `j` (`ja`: above `65535`). -/
def idxBig (j : Nat) : SBool :=
  (SBool.cmp .ult .W64 (.bin .bzhi .W64 (cellIdx j) plMask) (.lit 65535)).not.and
    (SBool.cmp .eq .W64 (.bin .bzhi .W64 (cellIdx j) plMask) (.lit 65535)).not

/-- The count's bound check (`jbe`: `gpow`'s length at most the count). -/
def cntBig : SBool :=
  (SBool.cmp .ult .W64 (.load 8 16 8) (.load 9 24 4)).or (SBool.cmp .eq .W64 (.load 8 16 8) (.load 9 24 4))

/-- `panic_bounds_check`. -/
def panicL : Label := "_RNvNtCskADBYZwJmSU_4core9panicking18panic_bounds_check"

/-- The leaves of cell `j`'s load: the panic, cell `j`'s check passed. -/
def wLp : Nat → SState
  | 0 => wL0.S0 | 1 => wL1.S0 | 2 => wL2.S0 | 3 => wL3.S0 | 4 => wL4.S0 | 5 => wL5.S0 | 6 => wL6.S0
  | _ => wL7.S0

def wLo : Nat → SState
  | 0 => wL0.S1 | 1 => wL1.S1 | 2 => wL2.S1 | 3 => wL3.S1 | 4 => wL4.S1 | 5 => wL5.S1 | 6 => wL6.S1
  | _ => wL7.S1

theorem wL_leaves {j : Nat} (hj : j < 8) : run code jt cuts (cL j).i (cL j).S =
    some [⟨[(cntBig, true)], wLp j, .call panicL 539⟩, ⟨[(cntBig, false)], wLo j, .at (mAt j)⟩] := by
  match j, hj with
  | 0, _ => exact wL0 | 1, _ => exact wL1 | 2, _ => exact wL2 | 3, _ => exact wL3
  | 4, _ => exact wL4 | 5, _ => exact wL5 | 6, _ => exact wL6 | 7, _ => exact wL7

/-- The leaves of cell `j < 7`'s check: cell `j + 1` unwritten (`a`), the panic (`p`), in its page (`b`). -/
def wMa : Nat → SState
  | 0 => wM0.S0 | 1 => wM1.S0 | 2 => wM2.S0 | 3 => wM3.S0 | 4 => wM4.S0 | 5 => wM5.S0 | _ => wM6.S0

def wMp : Nat → SState
  | 0 => wM0.S1 | 1 => wM1.S1 | 2 => wM2.S1 | 3 => wM3.S1 | 4 => wM4.S1 | 5 => wM5.S1 | _ => wM6.S1

def wMb : Nat → SState
  | 0 => wM0.S2 | 1 => wM1.S2 | 2 => wM2.S2 | 3 => wM3.S2 | 4 => wM4.S2 | 5 => wM5.S2 | _ => wM6.S2

theorem wM_leaves {j : Nat} (hj : j < 7) : run code jt cuts (cM j).i (cM j).S =
    some [⟨[(zc29, true)], wMa j, .at (lAt (j + 1))⟩,
      ⟨[(idxBig (j + 1), true), (zc29, false)], wMp j, .call panicL 539⟩,
      ⟨[(idxBig (j + 1), false), (zc29, false)], wMb j, .at (lAt (j + 1))⟩] := by
  match j, hj with
  | 0, _ => exact wM0 | 1, _ => exact wM1 | 2, _ => exact wM2 | 3, _ => exact wM3
  | 4, _ => exact wM4 | 5, _ => exact wM5 | 6, _ => exact wM6

theorem wLH_leaves : run code jt cuts cLH.i cLH.S =
    some [⟨[(zc29, true)], wLH.S0, .at (lAt 0)⟩,
      ⟨[(idxBig 0, true), (zc29, false)], wLH.S1, .call panicL 539⟩,
      ⟨[(idxBig 0, false), (zc29, false)], wLH.S2, .at (lAt 0)⟩] := wLH

/-! ## The edges, by their literals -/

theorem eE50 : edgeOkF 18 σE50 entry c50 4 wEntry.S1 (limOf wEntry.S1) = true ∧
    (entry.dirty ++ limOf wEntry.S1).all (covered σE50 [] entry c50) = true := by
  have e1 : σOf entry c50 wEntry.S1 = σE50 := rfl
  have e2 : pOf σE50 entry c50 = 4 := rfl
  refine ⟨?_, by decide +kernel⟩
  have := e_entry_50
  rwa [e1, e2] at this

theorem e50LH : edgeOkF 18 σ50LH c50 cLH 8 w50.S1 (limOf w50.S1) = true ∧
    (c50.dirty ++ limOf w50.S1).all (covered σ50LH [] c50 cLH) = true := by
  have e1 : σOf c50 cLH w50.S1 = σ50LH := rfl
  have e2 : pOf σ50LH c50 cLH = 8 := rfl
  refine ⟨?_, by decide +kernel⟩
  have := e50_LH
  rwa [e1, e2] at this

/-- The substitution `σOf` gives region `8`'s base by `c61`'s alias, in `c61`'s ghosts; this one
gives it in `c50`'s. -/
theorem e50_61' : edgeOkF 18 σ50_61 c50 c61 8 w50.S2 (limOf w50.S2) = true ∧
    (c50.dirty ++ limOf w50.S2).all (covered σ50_61 [] c50 c61) = true := by
  decide +kernel

theorem e61LH : edgeOkF 18 σ61LH c61 cLH 8 w61.S1 (limOf w61.S1) = true ∧
    (c61.dirty ++ limOf w61.S1).all (covered σ61LH [] c61 cLH) = true := by
  have e1 : σOf c61 cLH w61.S1 = σ61LH := rfl
  have e2 : pOf σ61LH c61 cLH = 8 := rfl
  refine ⟨?_, by decide +kernel⟩
  have := e61_LH
  rwa [e1, e2] at this

theorem eLHa : edgeOkF 18 [(26, .label unwrittenCellLabel)] cLH (cL 0) 9 wLH.S0 (limOf wLH.S0) = true ∧
    (cLH.dirty ++ limOf wLH.S0).all (covered [(26, .label unwrittenCellLabel)] [] cLH (cL 0)) = true := by
  have e1 : σOf cLH (cL 0) wLH.S0 = [(26, .label unwrittenCellLabel)] := rfl
  have e2 : pOf [(26, .label unwrittenCellLabel)] cLH (cL 0) = 9 := rfl
  refine ⟨?_, by decide +kernel⟩
  have := eLH_L0a
  rwa [e1, e2] at this

theorem eLHb : edgeOkF 18 [(26, cellSym 0)] cLH (cL 0) 9 wLH.S2 (limOf wLH.S2) = true ∧
    (cLH.dirty ++ limOf wLH.S2).all (covered [(26, cellSym 0)] [] cLH (cL 0)) = true := by
  have e1 : σOf cLH (cL 0) wLH.S2 = [(26, cellSym 0)] := rfl
  have e2 : pOf [(26, cellSym 0)] cLH (cL 0) = 9 := rfl
  refine ⟨?_, by decide +kernel⟩
  have := eLH_L0b
  rwa [e1, e2] at this

theorem eLM {j : Nat} (hj : j < 8) : edgeOkF 18 σLM (cL j) (cM j) 10 (wLo j) (limOf (wLo j)) = true ∧
    ((cL j).dirty ++ limOf (wLo j)).all (covered σLM [] (cL j) (cM j)) = true := by
  match j, hj with
  | 0, _ => decide +kernel
  | 1, _ => decide +kernel
  | 2, _ => decide +kernel
  | 3, _ => decide +kernel
  | 4, _ => decide +kernel
  | 5, _ => decide +kernel
  | 6, _ => decide +kernel
  | 7, _ => decide +kernel

theorem eMLa {j : Nat} (hj : j < 7) :
    edgeOkF 18 (σMLa j) (cM j) (cL (j + 1)) 9 (wMa j) (limOf (wMa j)) = true ∧
    ((cM j).dirty ++ limOf (wMa j)).all (covered (σMLa j) [] (cM j) (cL (j + 1))) = true := by
  match j, hj with
  | 0, _ => exact ⟨by have := eM0_La; rwa [show σOf (cM 0) (cL 1) wM0.S0 = σMLa 0 from rfl,
      show pOf (σMLa 0) (cM 0) (cL 1) = 9 from rfl] at this, by decide +kernel⟩
  | 1, _ => exact ⟨by have := eM1_La; rwa [show σOf (cM 1) (cL 2) wM1.S0 = σMLa 1 from rfl,
      show pOf (σMLa 1) (cM 1) (cL 2) = 9 from rfl] at this, by decide +kernel⟩
  | 2, _ => exact ⟨by have := eM2_La; rwa [show σOf (cM 2) (cL 3) wM2.S0 = σMLa 2 from rfl,
      show pOf (σMLa 2) (cM 2) (cL 3) = 9 from rfl] at this, by decide +kernel⟩
  | 3, _ => exact ⟨by have := eM3_La; rwa [show σOf (cM 3) (cL 4) wM3.S0 = σMLa 3 from rfl,
      show pOf (σMLa 3) (cM 3) (cL 4) = 9 from rfl] at this, by decide +kernel⟩
  | 4, _ => exact ⟨by have := eM4_La; rwa [show σOf (cM 4) (cL 5) wM4.S0 = σMLa 4 from rfl,
      show pOf (σMLa 4) (cM 4) (cL 5) = 9 from rfl] at this, by decide +kernel⟩
  | 5, _ => exact ⟨by have := eM5_La; rwa [show σOf (cM 5) (cL 6) wM5.S0 = σMLa 5 from rfl,
      show pOf (σMLa 5) (cM 5) (cL 6) = 9 from rfl] at this, by decide +kernel⟩
  | 6, _ => exact ⟨by have := eM6_La; rwa [show σOf (cM 6) (cL 7) wM6.S0 = σMLa 6 from rfl,
      show pOf (σMLa 6) (cM 6) (cL 7) = 9 from rfl] at this, by decide +kernel⟩

theorem eMLb {j : Nat} (hj : j < 7) :
    edgeOkF 18 (σMLb j) (cM j) (cL (j + 1)) 9 (wMb j) (limOf (wMb j)) = true ∧
    ((cM j).dirty ++ limOf (wMb j)).all (covered (σMLb j) [] (cM j) (cL (j + 1))) = true := by
  match j, hj with
  | 0, _ => exact ⟨by have := eM0_Lb; rwa [show σOf (cM 0) (cL 1) wM0.S2 = σMLb 0 from rfl,
      show pOf (σMLb 0) (cM 0) (cL 1) = 9 from rfl] at this, by decide +kernel⟩
  | 1, _ => exact ⟨by have := eM1_Lb; rwa [show σOf (cM 1) (cL 2) wM1.S2 = σMLb 1 from rfl,
      show pOf (σMLb 1) (cM 1) (cL 2) = 9 from rfl] at this, by decide +kernel⟩
  | 2, _ => exact ⟨by have := eM2_Lb; rwa [show σOf (cM 2) (cL 3) wM2.S2 = σMLb 2 from rfl,
      show pOf (σMLb 2) (cM 2) (cL 3) = 9 from rfl] at this, by decide +kernel⟩
  | 3, _ => exact ⟨by have := eM3_Lb; rwa [show σOf (cM 3) (cL 4) wM3.S2 = σMLb 3 from rfl,
      show pOf (σMLb 3) (cM 3) (cL 4) = 9 from rfl] at this, by decide +kernel⟩
  | 4, _ => exact ⟨by have := eM4_Lb; rwa [show σOf (cM 4) (cL 5) wM4.S2 = σMLb 4 from rfl,
      show pOf (σMLb 4) (cM 4) (cL 5) = 9 from rfl] at this, by decide +kernel⟩
  | 5, _ => exact ⟨by have := eM5_Lb; rwa [show σOf (cM 5) (cL 6) wM5.S2 = σMLb 5 from rfl,
      show pOf (σMLb 5) (cM 5) (cL 6) = 9 from rfl] at this, by decide +kernel⟩
  | 6, _ => exact ⟨by have := eM6_Lb; rwa [show σOf (cM 6) (cL 7) wM6.S2 = σMLb 6 from rfl,
      show pOf (σMLb 6) (cM 6) (cL 7) = 9 from rfl] at this, by decide +kernel⟩

theorem eM7 : callOk2 σM7 [] [] (cM 7) (cR1 0) 9 wM7.S0 (limOf wM7.S0) [] [] = true ∧
    ((cM 7).dirty ++ limOf wM7.S0 ++ []).all (covered σM7 [] (cM 7) (cR1 0)) = true := by
  refine ⟨?_, by decide +kernel⟩
  have := cM7_R1
  rwa [show σOf (cM 7) (cR1 0) wM7.S0 = σM7 from rfl, show pOf σM7 (cM 7) (cR1 0) = 9 from rfl] at this

theorem eR1T0 : edgeOkF 18 [] (cR1 0) (cT 0) 9 wR1_0.S0 (limOf wR1_0.S0) = true ∧
    ((cR1 0).dirty ++ limOf wR1_0.S0).all (covered [] [] (cR1 0) (cT 0)) = true := by
  refine ⟨?_, by decide +kernel⟩
  have := eR1_0_T
  rwa [show σOf (cR1 0) (cT 0) wR1_0.S0 = [] from rfl,
    show pOf [] (cR1 0) (cT 0) = 9 from rfl] at this

theorem eR1N0 : edgeOkF 18 σR1N0 (cR1 0) (cN 0) 9 wR1_0.S1 (limOf wR1_0.S1) = true ∧
    ((cR1 0).dirty ++ limOf wR1_0.S1).all (covered σR1N0 [] (cR1 0) (cN 0)) = true := by
  refine ⟨?_, by decide +kernel⟩
  have := eR1_0_N
  rwa [show σOf (cR1 0) (cN 0) wR1_0.S1 = σR1N0 from rfl,
    show pOf σR1N0 (cR1 0) (cN 0) = 9 from rfl] at this

theorem eNT0 : edgeOkF 18 [] (cN 0) (cT 0) 9 wN0.S0 (limOf wN0.S0) = true ∧
    (cN 0).dirty.all (covered [] [] (cN 0) (cT 0)) = true := by
  refine ⟨?_, by decide +kernel⟩
  have := eN0_T
  rwa [show σOf (cN 0) (cT 0) wN0.S0 = [] from rfl,
    show pOf [] (cN 0) (cT 0) = 9 from rfl] at this

theorem eT0 : callOk2 σT0 [] [] (cT 0) (cR2 0) 9 wT0.S0 (limOf wT0.S0) [] [] = true ∧
    ((cT 0).dirty ++ limOf wT0.S0 ++ []).all (covered σT0 [] (cT 0) (cR2 0)) = true := by
  refine ⟨?_, by decide +kernel⟩
  have := cT0_R2
  rwa [show σOf (cT 0) (cR2 0) wT0.S0 = σT0 from rfl,
    show pOf σT0 (cT 0) (cR2 0) = 9 from rfl] at this

theorem eR1T1 : edgeOkF 18 [(41, .var 40)] (cR1 1) (cT 1) 9 wR1_1.S0 (limOf wR1_1.S0) = true ∧
    ((cR1 1).dirty ++ limOf wR1_1.S0).all (covered [(41, .var 40)] [] (cR1 1) (cT 1)) = true := by
  refine ⟨?_, by decide +kernel⟩
  have := eR1_1_T
  rwa [show σOf (cR1 1) (cT 1) wR1_1.S0 = [(41, .var 40)] from rfl,
    show pOf [(41, .var 40)] (cR1 1) (cT 1) = 9 from rfl] at this

theorem eR1N1 : edgeOkF 18 σR1N (cR1 1) (cN 1) 9 wR1_1.S1 (limOf wR1_1.S1) = true ∧
    ((cR1 1).dirty ++ limOf wR1_1.S1).all (covered σR1N [] (cR1 1) (cN 1)) = true := by
  refine ⟨?_, by decide +kernel⟩
  have := eR1_1_N
  rwa [show σOf (cR1 1) (cN 1) wR1_1.S1 = σR1N from rfl,
    show pOf σR1N (cR1 1) (cN 1) = 9 from rfl] at this

theorem eNT1 : edgeOkF 18 [] (cN 1) (cT 1) 9 wN1.S0 (limOf wN1.S0) = true ∧
    (cN 1).dirty.all (covered [] [] (cN 1) (cT 1)) = true := by
  refine ⟨?_, by decide +kernel⟩
  have := eN1_T
  rwa [show σOf (cN 1) (cT 1) wN1.S0 = [] from rfl,
    show pOf [] (cN 1) (cT 1) = 9 from rfl] at this

theorem eT1 : callOk2 σT12 [] [] (cT 1) (cR2 1) 9 wT1.S0 (limOf wT1.S0) [] [] = true ∧
    ((cT 1).dirty ++ limOf wT1.S0 ++ []).all (covered σT12 [] (cT 1) (cR2 1)) = true := by
  refine ⟨?_, by decide +kernel⟩
  have := cT1_R2
  rwa [show σOf (cT 1) (cR2 1) wT1.S0 = σT12 from rfl,
    show pOf σT12 (cT 1) (cR2 1) = 9 from rfl] at this

theorem eR1T2 : edgeOkF 18 [(41, .var 40)] (cR1 2) (cT 2) 9 wR1_2.S0 (limOf wR1_2.S0) = true ∧
    ((cR1 2).dirty ++ limOf wR1_2.S0).all (covered [(41, .var 40)] [] (cR1 2) (cT 2)) = true := by
  refine ⟨?_, by decide +kernel⟩
  have := eR1_2_T
  rwa [show σOf (cR1 2) (cT 2) wR1_2.S0 = [(41, .var 40)] from rfl,
    show pOf [(41, .var 40)] (cR1 2) (cT 2) = 9 from rfl] at this

theorem eR1N2 : edgeOkF 18 σR1N (cR1 2) (cN 2) 9 wR1_2.S1 (limOf wR1_2.S1) = true ∧
    ((cR1 2).dirty ++ limOf wR1_2.S1).all (covered σR1N [] (cR1 2) (cN 2)) = true := by
  refine ⟨?_, by decide +kernel⟩
  have := eR1_2_N
  rwa [show σOf (cR1 2) (cN 2) wR1_2.S1 = σR1N from rfl,
    show pOf σR1N (cR1 2) (cN 2) = 9 from rfl] at this

theorem eNT2 : edgeOkF 18 [] (cN 2) (cT 2) 9 wN2.S0 (limOf wN2.S0) = true ∧
    (cN 2).dirty.all (covered [] [] (cN 2) (cT 2)) = true := by
  refine ⟨?_, by decide +kernel⟩
  have := eN2_T
  rwa [show σOf (cN 2) (cT 2) wN2.S0 = [] from rfl,
    show pOf [] (cN 2) (cT 2) = 9 from rfl] at this

theorem eT2 : callOk2 σT12 [] [] (cT 2) (cR2 2) 9 wT2.S0 (limOf wT2.S0) [] [] = true ∧
    ((cT 2).dirty ++ limOf wT2.S0 ++ []).all (covered σT12 [] (cT 2) (cR2 2)) = true := by
  refine ⟨?_, by decide +kernel⟩
  have := cT2_R2
  rwa [show σOf (cT 2) (cR2 2) wT2.S0 = σT12 from rfl,
    show pOf σT12 (cT 2) (cR2 2) = 9 from rfl] at this

theorem eR1T3 : edgeOkF 18 [(45, .var 40)] (cR1 3) (cT 3) 9 wR1_3.S0 (limOf wR1_3.S0) = true ∧
    ((cR1 3).dirty ++ limOf wR1_3.S0).all (covered [(45, .var 40)] [] (cR1 3) (cT 3)) = true := by
  refine ⟨?_, by decide +kernel⟩
  have := eR1_3_T
  rwa [show σOf (cR1 3) (cT 3) wR1_3.S0 = [(45, .var 40)] from rfl,
    show pOf [(45, .var 40)] (cR1 3) (cT 3) = 9 from rfl] at this

theorem eR1N3 : edgeOkF 18 σR1N (cR1 3) (cN 3) 9 wR1_3.S1 (limOf wR1_3.S1) = true ∧
    ((cR1 3).dirty ++ limOf wR1_3.S1).all (covered σR1N [] (cR1 3) (cN 3)) = true := by
  refine ⟨?_, by decide +kernel⟩
  have := eR1_3_N
  rwa [show σOf (cR1 3) (cN 3) wR1_3.S1 = σR1N from rfl,
    show pOf σR1N (cR1 3) (cN 3) = 9 from rfl] at this

theorem eNT3 : edgeOkF 18 [(45, .var 41)] (cN 3) (cT 3) 9 wN3.S0 (limOf wN3.S0) = true ∧
    (cN 3).dirty.all (covered [(45, .var 41)] [] (cN 3) (cT 3)) = true := by
  refine ⟨?_, by decide +kernel⟩
  have := eN3_T
  rwa [show σOf (cN 3) (cT 3) wN3.S0 = [(45, .var 41)] from rfl,
    show pOf [(45, .var 41)] (cN 3) (cT 3) = 9 from rfl] at this

theorem eT3 : callOk2 σT3 [] [] (cT 3) (cR2 3) 9 wT3.S0 (limOf wT3.S0) [] [] = true ∧
    ((cT 3).dirty ++ limOf wT3.S0 ++ []).all (covered σT3 [] (cT 3) (cR2 3)) = true := by
  refine ⟨?_, by decide +kernel⟩
  have := cT3_R2
  rwa [show σOf (cT 3) (cR2 3) wT3.S0 = σT3 from rfl,
    show pOf σT3 (cT 3) (cR2 3) = 9 from rfl] at this

theorem eR2_0 : callOk2 (σR2 0) [] [] (cR2 0) (cR1 1) 9 wR2_0.S0 (limOf wR2_0.S0) [] [] = true ∧
    ((cR2 0).dirty ++ limOf wR2_0.S0 ++ []).all (covered (σR2 0) [] (cR2 0) (cR1 1)) = true := by
  refine ⟨?_, by decide +kernel⟩
  have := cR2_0_R1
  rwa [show σOf (cR2 0) (cR1 1) wR2_0.S0 = σR2 0 from rfl,
    show pOf (σR2 0) (cR2 0) (cR1 1) = 9 from rfl] at this

theorem eR2_1 : callOk2 (σR2 1) [] [] (cR2 1) (cR1 2) 9 wR2_1.S0 (limOf wR2_1.S0) [] [] = true ∧
    ((cR2 1).dirty ++ limOf wR2_1.S0 ++ []).all (covered (σR2 1) [] (cR2 1) (cR1 2)) = true := by
  refine ⟨?_, by decide +kernel⟩
  have := cR2_1_R1
  rwa [show σOf (cR2 1) (cR1 2) wR2_1.S0 = σR2 1 from rfl,
    show pOf (σR2 1) (cR2 1) (cR1 2) = 9 from rfl] at this

theorem eR2_2 : callOk2 (σR2 2) [] [] (cR2 2) (cR1 3) 9 wR2_2.S0 (limOf wR2_2.S0) [] [] = true ∧
    ((cR2 2).dirty ++ limOf wR2_2.S0 ++ []).all (covered (σR2 2) [] (cR2 2) (cR1 3)) = true := by
  refine ⟨?_, by decide +kernel⟩
  have := cR2_2_R1
  rwa [show σOf (cR2 2) (cR1 3) wR2_2.S0 = σR2 2 from rfl,
    show pOf (σR2 2) (cR2 2) (cR1 3) = 9 from rfl] at this

theorem eR23LH : edgeOkF 18 σR23LH (cR2 3) cLH 9 wR2_3.S0 (limOf wR2_3.S0) = true ∧
    ((cR2 3).dirty ++ limOf wR2_3.S0).all (covered σR23LH [] (cR2 3) cLH) = true := by
  refine ⟨?_, by decide +kernel⟩
  have := eR2_3_LH
  rwa [show σOf (cR2 3) cLH wR2_3.S0 = σR23LH from rfl, show pOf σR23LH (cR2 3) cLH = 9 from rfl] at this

theorem eR2338 : edgeOkF 18 [] (cR2 3) c38 9 wR2_3.S0 (limOf wR2_3.S0) = true ∧
    ((cR2 3).dirty ++ limOf wR2_3.S0).all (covered [] [] (cR2 3) c38) = true := by
  refine ⟨?_, by decide +kernel⟩
  have := eR2_3_38
  rwa [show σOf (cR2 3) c38 wR2_3.S0 = [] from rfl, show pOf [] (cR2 3) c38 = 9 from rfl] at this

theorem e38519 : edgeOkF 18 [] c38 c519 4 w38.S0 (limOf w38.S0) = true ∧
    (c38.dirty ++ limOf w38.S0).all (covered [] [] c38 c519) = true := by
  refine ⟨?_, by decide +kernel⟩
  have := e38_519
  rwa [show σOf c38 c519 w38.S0 = [] from rfl, show pOf [] c38 c519 = 4 from rfl] at this

theorem e3850 : edgeOkF 18 σ3850 c38 c50 8 w38.S0 (limOf w38.S0) = true ∧
    (c38.dirty ++ limOf w38.S0).all (covered σ3850 [] c38 c50) = true := by
  refine ⟨?_, by decide +kernel⟩
  have := e38_50
  rwa [show σOf c38 c50 w38.S0 = σ3850 from rfl, show pOf σ3850 c38 c50 = 8 from rfl] at this


/-! ## The copies' leaves, by column

The leaves of column `c`'s copies: after its first `memcpy` to its tail (`wR1t`, the line not aligned) or its
non-temporal copy (`wR1n`), the non-temporal copy (`wNs`), the tail's call of `memcpy` (`wTs`), the next
column's first call (`wR2s`). -/

/-- Column `c`'s address, in the columns' addresses (region `6`). -/
def colS (c : Nat) : Sym := .load 6 (8 * c) 8

/-- Column `c`'s line's first 64-byte boundary, `(col + lo + 63) & -64`. -/
def alS (c : Nat) : Sym := .bin .and .W64 (.bin .add .W64 (colS c) (.var 37)) (.lit 18446744073709551552)

/-- The tail's start, `A + ((col + lo + 64 - A) & 64)` in 32 bits; `eS3` for column `3`, as its walk writes it. -/
def eS : Sym :=
  .bin .add .W64 (.var 49) (.bin .and .W32 (.bin .sub .W32 (.bin .add .W32 (.var 44) (.var 38)) (.var 49)) (.lit 64))

def eS3 : Sym :=
  .bin .add .W64 (.var 49)
    (.bin .and .W32 (.bin .sub .W32 (.un .trunc .W32 (.bin .add .W64 (.var 44) (.var 38))) (.var 49)) (.lit 64))

/-- The first `memcpy` copied less than the line (`64 - h`, ghost `46`, has no bit `64`). -/
def ntC : SBool := .cmp .eq .W8 (.bin .and .W8 (.var 46) (.lit 64)) (.lit 0)

/-- The line was the block's last (RBP, `-64·L`, ghost `45`, less `64` is `-8192`). -/
def lastC : SBool :=
  .cmp .eq .W64 (.bin .add .W64 (.lit 18446744073709551552) (.var 45)) (.lit 18446744073709543424)

def wR1t : Nat → SState | 0 => wR1_0.S0 | 1 => wR1_1.S0 | 2 => wR1_2.S0 | _ => wR1_3.S0
def wR1n : Nat → SState | 0 => wR1_0.S1 | 1 => wR1_1.S1 | 2 => wR1_2.S1 | _ => wR1_3.S1
def wNs : Nat → SState | 0 => wN0.S0 | 1 => wN1.S0 | 2 => wN2.S0 | _ => wN3.S0
def wTs : Nat → SState | 0 => wT0.S0 | 1 => wT1.S0 | 2 => wT2.S0 | _ => wT3.S0
def wR2s : Nat → SState | 0 => wR2_0.S0 | 1 => wR2_1.S0 | _ => wR2_2.S0

theorem wR1_leaves {c : Nat} (hc : c < 4) : run code jt cuts (cR1 c).i (cR1 c).S =
    some [⟨[(ntC, true)], wR1t c, .at (tAt c)⟩, ⟨[(ntC, false)], wR1n c, .at (nAt c)⟩] := by
  match c, hc with
  | 0, _ => exact wR1_0 | 1, _ => exact wR1_1 | 2, _ => exact wR1_2 | 3, _ => exact wR1_3

theorem wN_leaves {c : Nat} (hc : c < 4) : run code jt cuts (cN c).i (cN c).S = some [⟨[], wNs c, .at (tAt c)⟩] := by
  match c, hc with
  | 0, _ => exact wN0 | 1, _ => exact wN1 | 2, _ => exact wN2 | 3, _ => exact wN3

theorem wT_leaves {c : Nat} (hc : c < 4) :
    run code jt cuts (cT c).i (cT c).S = some [⟨[], wTs c, .call "memcpy" (r2At c)⟩] := by
  match c, hc with
  | 0, _ => exact wT0 | 1, _ => exact wT1 | 2, _ => exact wT2 | 3, _ => exact wT3

/-- The ghost of column `c + 1`'s call target (`memcpy`): RBX (`44`) after column `0`, RBP (`45`) after the others. -/
def tgtG (c : Nat) : Nat := if c = 0 then 44 else 45

theorem wR2_leaves {c : Nat} (hc : c < 3) :
    run code jt cuts (cR2 c).i (cR2 c).S = some [⟨[], wR2s c, .callAt (.var (tgtG c)) (r1At (c + 1))⟩] := by
  match c, hc with
  | 0, _ => exact wR2_0 | 1, _ => exact wR2_1 | 2, _ => exact wR2_2

theorem wR2_3_leaves : run code jt cuts (cR2 3).i (cR2 3).S =
    some [⟨[(lastC, true)], wR2_3.S0, .at 38⟩, ⟨[(lastC, false)], wR2_3.S0, .at 113⟩] := wR2_3

theorem wM7_leaves : run code jt cuts (cM 7).i (cM 7).S = some [⟨[], wM7.S0, .call "memcpy" 355⟩] := wM7

/-! The registers of the calls of `memcpy`: the destination, the source, the count, RSP. -/

/-- Column `c`'s tail's destination and source, as the walks compute them. -/
def tDst : Nat → Sym
  | 0 => .bin .add .W64 (.bin .sub .W64 (.bin .add .W64 eS (.var 43)) (.var 44)) (.var 47)
  | 3 => .bin .add .W64 (.bin .add .W64 (.bin .sub .W64 eS3 (.var 44)) (.var 43)) (.var 48)
  | _ => .bin .add .W64 (.bin .add .W64 (.var 43) (.bin .sub .W64 eS (.var 44))) (.var 48)

def tSrc : Nat → Sym
  | 0 => .bin .add .W64 eS (.bin .add .W64 (.var 40) (.bin .add .W64 (.var 30) (.var 48)))
  | 3 => .bin .add .W64 (.lit 192) (.bin .add .W64 (.bin .add .W64 (.var 30) (.bin .sub .W64 eS3 (.var 44))) (.var 45))
  | c => .bin .add .W64 (.lit (64 * c)) (.bin .add .W64 (.bin .add .W64 (.var 30) (.bin .sub .W64 eS (.var 44)))
      (.var 41))

/-- The tail's count, `(64 - h) & 63`. -/
def tLen : Sym := .bin .and .W32 (.var 46) (.lit 63)

theorem wT_regs {c : Nat} (hc : c < 4) :
    (wTs c).reg .rdi = some (tDst c) ∧ (wTs c).reg .rsi = some (tSrc c) ∧ (wTs c).reg .rdx = some tLen ∧
      (wTs c).reg .rsp = some (.ptr 0 0) := by
  match c, hc with
  | 0, _ | 1, _ | 2, _ | 3, _ => exact ⟨rfl, rfl, rfl, rfl⟩

/-- Column `c`'s first call's count: the next boundary less the destination, `h`. -/
def hSym (c : Nat) (v : Sym) : Sym := .bin .sub .W64 (.bin .add .W64 (alS c) v) (colS c)

theorem wR2_regs {c : Nat} (hc : c < 3) :
    (wR2s c).reg .rdi = some (.bin .add .W64 (colS (c + 1)) (.var 36)) ∧
      (wR2s c).reg .rsi = some (.ptr 0 ((232 + 64 * c : Nat) : Int)) ∧
      (wR2s c).reg .rdx = some (hSym (c + 1) (.var (if c = 0 then 45 else 47))) ∧
      (wR2s c).reg .rsp = some (.ptr 0 0) := by
  match c, hc with
  | 0, _ | 1, _ | 2, _ => exact ⟨rfl, rfl, rfl, rfl⟩

theorem wM7_regs : wM7.S0.reg .rdi = some (.bin .add .W64 (colS 0) (.var 36)) ∧ wM7.S0.reg .rsi = some (.ptr 0 168) ∧
    wM7.S0.reg .rdx = some (.bin .sub .W64 (.bin .add .W64 (.bin .add .W64 (.var 40) (.var 35)) (alS 0)) (colS 0)) ∧
        wM7.S0.reg .rsp = some (.ptr 0 0) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! The leaves' writes: the frame's scratch bytes, or the non-temporal copy's `64` bytes of region `9`. -/

theorem lim_wR1 {c : Nat} (hc : c < 4) :
    (limOf (wR1t c)).all (fun q ↦ q.1 == 0 && decide (q.2.2 ≤ 480)) = true ∧
      (limOf (wR1n c)).all (fun q ↦ q.1 == 0 && decide (q.2.2 ≤ 480)) = true := by
  match c, hc with
  | 0, _ | 1, _ | 2, _ | 3, _ => exact ⟨by decide +kernel, by decide +kernel⟩

theorem lim_wT {c : Nat} (hc : c < 4) : (limOf (wTs c)).all (fun q ↦ q.1 == 0 && decide (q.2.2 ≤ 480)) = true := by
  match c, hc with
  | 0, _ | 1, _ | 2, _ | 3, _ => decide +kernel

theorem lim_wR2 {c : Nat} (hc : c < 3) : (limOf (wR2s c)).all (fun q ↦ q.1 == 0 && decide (q.2.2 ≤ 480)) = true := by
  match c, hc with
  | 0, _ | 1, _ | 2, _ => decide +kernel

theorem lim_wR2_3 : (limOf wR2_3.S0).all (fun q ↦ q.1 == 0 && decide (q.2.2 ≤ 480)) = true := by decide +kernel

theorem lim_wM7 : (limOf wM7.S0).all (fun q ↦ q.1 == 0 && decide (q.2.2 ≤ 480)) = true := by decide +kernel

/-- The non-temporal copy writes region `9`'s 64 bytes, byte `i` of the line buffer's word `i / 8` of column `c`. -/
theorem wN_writes {c : Nat} (hc : c < 4) :
    (limOf (wNs c)).all (fun q ↦ q.1 == 9 && decide (q.2.2 ≤ 64)) = true ∧
      writesWithin (wNs c) [(9, 0, 64)] = true ∧
      ∀ i < 64, findWrite 9 i (wNs c).mem = some (.var (50 + 8 * c + i / 8), i % 8) := by
  match c, hc with
  | 0, _ | 1, _ | 2, _ | 3, _ => exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## The copies' edges, by column -/

def σR1T : Nat → List (Nat × Sym) | 0 => [] | 3 => [(45, .var 40)] | _ => [(41, .var 40)]
def σR1Nc (c : Nat) : List (Nat × Sym) := if c = 0 then σR1N0 else σR1N
def σNT (c : Nat) : List (Nat × Sym) := if c = 3 then [(45, .var 41)] else []
def σTc : Nat → List (Nat × Sym) | 0 => σT0 | 3 => σT3 | _ => σT12

theorem eR1T {c : Nat} (hc : c < 4) :
    edgeOkF 18 (σR1T c) (cR1 c) (cT c) 9 (wR1t c) (limOf (wR1t c)) = true ∧
      ((cR1 c).dirty ++ limOf (wR1t c)).all (covered (σR1T c) [] (cR1 c) (cT c)) = true := by
  match c, hc with
  | 0, _ => exact eR1T0 | 1, _ => exact eR1T1 | 2, _ => exact eR1T2 | 3, _ => exact eR1T3

theorem eR1N {c : Nat} (hc : c < 4) :
    edgeOkF 18 (σR1Nc c) (cR1 c) (cN c) 9 (wR1n c) (limOf (wR1n c)) = true ∧
      ((cR1 c).dirty ++ limOf (wR1n c)).all (covered (σR1Nc c) [] (cR1 c) (cN c)) = true := by
  match c, hc with
  | 0, _ => exact eR1N0 | 1, _ => exact eR1N1 | 2, _ => exact eR1N2 | 3, _ => exact eR1N3

theorem eNT {c : Nat} (hc : c < 4) :
    edgeOkF 18 (σNT c) (cN c) (cT c) 9 (wNs c) (limOf (wNs c)) = true ∧
      (cN c).dirty.all (covered (σNT c) [] (cN c) (cT c)) = true := by
  match c, hc with
  | 0, _ => exact eNT0 | 1, _ => exact eNT1 | 2, _ => exact eNT2 | 3, _ => exact eNT3

theorem eTc {c : Nat} (hc : c < 4) :
    callOk2 (σTc c) [] [] (cT c) (cR2 c) 9 (wTs c) (limOf (wTs c)) [] [] = true ∧
      ((cT c).dirty ++ limOf (wTs c) ++ []).all (covered (σTc c) [] (cT c) (cR2 c)) = true := by
  match c, hc with
  | 0, _ => exact eT0 | 1, _ => exact eT1 | 2, _ => exact eT2 | 3, _ => exact eT3

theorem eR2c {c : Nat} (hc : c < 3) :
    callOk2 (σR2 c) [] [] (cR2 c) (cR1 (c + 1)) 9 (wR2s c) (limOf (wR2s c)) [] [] = true ∧
      ((cR2 c).dirty ++ limOf (wR2s c) ++ []).all (covered (σR2 c) [] (cR2 c) (cR1 (c + 1))) = true := by
  match c, hc with
  | 0, _ => exact eR2_0 | 1, _ => exact eR2_1 | 2, _ => exact eR2_2

/-! ## Facts of the leaves -/

theorem wLo_rax {j : Nat} (hj : j < 8) : (wLo j).reg .rax = some (.reg .rax) := by
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

theorem wLo_lim {j : Nat} (hj : j < 8) :
    (limOf (wLo j)).all (fun q ↦ q.1 == 0 && decide (q.2.2 ≤ 480)) = true := by
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => decide +kernel

theorem wM_facts {j : Nat} (hj : j < 7) :
    (wMa j).reg .rax = some (.reg .rax) ∧ (wMb j).reg .rax = some (.reg .rax) ∧
    (limOf (wMa j)).all (fun q ↦ q.1 == 0 && decide (q.2.2 ≤ 480)) = true ∧
    (limOf (wMb j)).all (fun q ↦ q.1 == 0 && decide (q.2.2 ≤ 480)) = true := by
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => exact ⟨rfl, rfl, by decide +kernel, by decide +kernel⟩

theorem wLH_rax : wLH.S0.reg .rax = some (.load 5 8 8) ∧ wLH.S2.reg .rax = some (.load 5 8 8) := ⟨rfl, rfl⟩

/-! ## Facts of the leaves

The registers the steps' proofs read, the non-temporal copies' words. -/

/-- The leaves that write only the frame's scratch bytes (region `0`, below `480`), checked here
because the leaves' states do not reduce in other modules. -/
theorem lim_wEntry1 : (limOf wEntry.S1).all (fun q ↦ q.1 == 0 && decide (q.2.2 ≤ 480)) = true := by
  decide +kernel
theorem lim_w50_1 : (limOf w50.S1).all (fun q ↦ q.1 == 0 && decide (q.2.2 ≤ 480)) = true := by decide +kernel
theorem lim_w50_2 : (limOf w50.S2).all (fun q ↦ q.1 == 0 && decide (q.2.2 ≤ 480)) = true := by decide +kernel
theorem lim_w61_1 : (limOf w61.S1).all (fun q ↦ q.1 == 0 && decide (q.2.2 ≤ 480)) = true := by decide +kernel
theorem lim_w38_0 : (limOf w38.S0).all (fun q ↦ q.1 == 0 && decide (q.2.2 ≤ 480)) = true := by decide +kernel
theorem lim_wLH_0 : (limOf wLH.S0).all (fun q ↦ q.1 == 0 && decide (q.2.2 ≤ 480)) = true := by decide +kernel
theorem lim_wLH_2 : (limOf wLH.S2).all (fun q ↦ q.1 == 0 && decide (q.2.2 ≤ 480)) = true := by decide +kernel

theorem w519_ret : run code jt cuts c519.i c519.S = some [⟨[], w519.S0, .ret (.var 16)⟩] := w519

theorem w519_exit : exitOk 480 c519.toCut w519.S0 (.var 16) (limOf w519.S0) = true ∧
    (limOf w519.S0).all (fun q ↦ q.1 == 0 && decide (q.2.2 ≤ 480)) = true := by
  decide +kernel

end

end ProverAsm.Layout.X64.Build.Jobs.MemoryImage
