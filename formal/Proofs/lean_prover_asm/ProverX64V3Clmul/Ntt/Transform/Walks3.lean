module

public import ProverX64V3Clmul.Ntt.Transform.Walks2
public meta import ProverX64V3Clmul.Ntt.Transform.Walks2

/-!
# `transform`'s gathered passes: the walks around their dispatch

The passes' loop (`.L…_80`, `c461`) from the dispatch's `__tls_get_addr` (`c439`): a pass's setup to
its dispatch's head (`c602`), through the division at 485 (`divq`, ghosts `90`, `91`, `w486`) or 490
(`divl`, `92`, `93`, `w491`); from the dispatch's end (`c457`) to the next pass (`c461`) or the
passes' end (`c816`). The dispatch itself, `c602` to `c457`, is a segment (`Segments.gathered`). The
leaf at 473's panic (`.L…_312`) is a stop.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Ntt.AdditiveNttF64Transform

set_option Elab.async false

@[expose] public section

/-- The walks' cuts: the passes' loop's and the stops. -/
def gCuts : List Nat := [461, 602, 457, 816] ++ stopSites

/-- The 8-byte word a state wrote at region `r`'s `off` (`0` if none). -/
def wordV (S : SState) (r off : Nat) : Sym :=
  match findWrite r off S.mem with
  | some (v, 0) => v
  | _ => .lit 0

/-! ## `c439` to the passes' loop (`c461`) -/

sym_walk w439 := run code jt gCuts c439.i c439.S

/-- R9 `start`, `IN_TASK`'s address at `(%rsp)` (440), the source's tag. -/
theorem w439_0 : edgeOk2 [(80, regV w439.S0 .r9), (81, wordV w439.S0 0 8), (82, .var 32)] c439 c461 7
    w439.S0 limF = true := by
  decide +kernel

/-! ## A pass's setup (`c461`) to its dispatch's head (`c602`) -/

sym_walk w461 := run code jt gCuts c461.i c461.S

sym_walk w486 := run code jt gCuts 486 (afterDiv 90 91 w461.S1)

sym_walk w491 := run code jt gCuts 491 (afterDiv 92 93 w461.S1)

/-- The edge into `c602`: R12, R14, RBX, R15, the pass's words. -/
def σ602 (S : SState) : List (Nat × Sym) :=
  [(83, regV S .r12), (84, regV S .r14), (85, regV S .rbx), (86, regV S .r15), (130, wordV S 0 16),
    (131, wordV S 0 520)] ++ passOffs.mapIdx fun i o ↦ (100 + i, wordV S 0 o)

theorem w486_0 : edgeOk2 (σ602 w486.S0) c461 c602 7 w486.S0 limS = true := by decide +kernel
theorem w486_1 : edgeOk2 (σ602 w486.S1) c461 c602 7 w486.S1 limS = true := by decide +kernel
theorem w486_2 : edgeOk2 (σ602 w486.S2) c461 c602 7 w486.S2 limS = true := by decide +kernel
theorem w486_3 : edgeOk2 (σ602 w486.S3) c461 c602 7 w486.S3 limS = true := by decide +kernel
theorem w486_4 : edgeOk2 (σ602 w486.S4) c461 c602 7 w486.S4 limS = true := by decide +kernel
theorem w486_5 : edgeOk2 (σ602 w486.S5) c461 c602 7 w486.S5 limS = true := by decide +kernel

theorem w491_0 : edgeOk2 (σ602 w491.S0) c461 c602 7 w491.S0 limS = true := by decide +kernel
theorem w491_1 : edgeOk2 (σ602 w491.S1) c461 c602 7 w491.S1 limS = true := by decide +kernel
theorem w491_2 : edgeOk2 (σ602 w491.S2) c461 c602 7 w491.S2 limS = true := by decide +kernel
theorem w491_3 : edgeOk2 (σ602 w491.S3) c461 c602 7 w491.S3 limS = true := by decide +kernel
theorem w491_4 : edgeOk2 (σ602 w491.S4) c461 c602 7 w491.S4 limS = true := by decide +kernel
theorem w491_5 : edgeOk2 (σ602 w491.S5) c461 c602 7 w491.S5 limS = true := by decide +kernel

/-! ## A pass's end (`c457`): the next pass (`c461`) or the passes' end (`c816`) -/

sym_walk w457 := run code jt gCuts c457.i c457.S

theorem w457_0 : edgeOk2 [(33, .lit 0)] c457 c816 7 w457.S0 limF = true := by decide +kernel

theorem w457_1 : edgeOk2 [(80, regV w457.S0 .r9), (82, .lit 0)] c457 c461 7 w457.S0 limF = true := by
  decide +kernel

end

end ProverX64V3Clmul.Ntt.Transform
