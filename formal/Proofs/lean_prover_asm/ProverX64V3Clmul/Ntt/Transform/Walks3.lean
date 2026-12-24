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

/-- The edge into the loop: R9 `start` (ghost `2`), `IN_TASK`'s address at `(%rsp)` (440, the block of thread-local
storage, ghost `30`, plus `IN_TASK`'s offset), the source's tag. -/
def σ461 : List (Nat × Sym) :=
  [(80, .var 2), (81, .bin .add .W64 (.var 30) (.label ProverAsm.Runtime.inTaskDtpoffLabel)), (82, .var 32)]

theorem w439_0 : edgeOk2 σ461 c439 c461 7 w439.S0 limF = true := by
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

/-! ## The pass's batch at `c602` -/

/-- A byte merged into a word is its low byte. -/
theorem replaceLow8 (x : BitVec 64) (v : BitVec 8) : (x.replaceLow v).toNat % 256 = v.toNat := by
  have h : (x.replaceLow v).setWidth 8 = v := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [BitVec.replaceLow, BitVec.drop, hi, show i < 64 by omega]
    rw [BitVec.getElem_append]
    simp [hi]
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_setWidth] at this

/-- The batch's registers at a leaf: R15 `8` or `1` and RBX's low byte `1` or `0` under one test. -/
def tagOk (S : SState) : Bool :=
  match regV S .r15, regV S .rbx with
  | .ite c (.lit 8) (.lit 1), .bin .merge .W8 _ (.ite c' (.lit 1) (.lit 0)) => decide (c' = c)
  | _, _ => false

/-- **The pass's batch** at a leaf with `tagOk`: RBX's low byte `1` and R15 `8`, or `0` and `1`
(the ghosts `85`, `86` of `σ602`, `Ntt.Transform.GaTag`). -/
theorem tag_of_ok [Kraken.Labels] {S : SState} (h : tagOk S = true) (env : Env) :
    (((regV S .rbx).eval env).toNat % 256 = 1 ∧ (regV S .r15).eval env = 8#64) ∨
      (((regV S .rbx).eval env).toNat % 256 = 0 ∧ (regV S .r15).eval env = 1#64) := by
  unfold tagOk at h
  split at h
  next c x c' h15 hbx =>
    rw [h15, hbx]
    simp only [decide_eq_true_eq] at h
    subst h
    show ((x.eval env).replaceLow (low .W8 (if c'.eval env then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))).toNat % 256 = 1 ∧
        (if c'.eval env then BitVec.ofNat 64 8 else BitVec.ofNat 64 1) = 8#64 ∨
      ((x.eval env).replaceLow (low .W8 (if c'.eval env then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))).toNat % 256 = 0 ∧
        (if c'.eval env then BitVec.ofNat 64 8 else BitVec.ofNat 64 1) = 1#64
    rw [replaceLow8]
    cases c'.eval env
    · exact .inr ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
  next => exact absurd h Bool.false_ne_true

/-- Each leaf into `c602` has `tagOk`. -/
theorem w602_tag : [w486.S0, w486.S1, w486.S2, w486.S3, w486.S4, w486.S5, w491.S0, w491.S1, w491.S2,
    w491.S3, w491.S4, w491.S5].all tagOk = true := by
  decide +kernel

/-! ## A pass's end (`c457`): the next pass (`c461`) or the passes' end (`c816`) -/

sym_walk w457 := run code jt gCuts c457.i c457.S

theorem w457_0 : edgeOk2 [(33, .lit 0)] c457 c816 7 w457.S0 limF = true := by decide +kernel

/-- The edge to the next pass: its first layer the pass's plus its layers (R9), the source's tag `0`. -/
def σ457 : List (Nat × Sym) := [(80, .bin .add .W64 (.var 80) (.var 83)), (82, .lit 0)]

theorem w457_1 : edgeOk2 σ457 c457 c461 7 w457.S0 limF = true := by
  decide +kernel

end

end ProverX64V3Clmul.Ntt.Transform
